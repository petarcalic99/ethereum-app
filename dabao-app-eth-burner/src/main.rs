//! Ethereum policy signer for the dabao (no screen, no PIN).
//!
//! The host talks to it over USB HID (a single vendor-defined interface) or,
//! in the emulator, a TCP socket; see `protocol.cddl`. A random seed is created
//! on the first boot from the chip TRNG and kept in the keystore's application
//! slots; it is never shown.
//!
//! Every sign request goes through the spending policy (`policy-core`): small
//! payments within the budget are signed at once, their value and fee charged
//! to one-way counters first, others wait for a button press, and the rest are
//! refused.
//! Changing the policy, refilling the budget and setting the whitelisted
//! address need a long press.
mod hw;
mod policy;
#[allow(dead_code)] // error codes and helpers the signer doesn't use
mod protocol;
mod transport;

use std::time::{Duration, Instant};

use hw::{Button, Counters};
use policy_core::Decision;
use protocol::{ErrorCode, Request, TYPE_CUSTOM, TYPE_ERC4527};
use sha2::{Digest, Sha256};
use signer_core::{DerivationPath, MessageKind};
use signer_signing::PublicNode;
use zeroize::Zeroizing;

/// A press: held at least the debounce time.
const PRESS: Duration = Duration::from_millis(50);
/// Config changes need a long press, so a press meant for a signature can't approve one.
const LONG_PRESS: Duration = Duration::from_secs(3);

/// How long a request waits for the button: 30 s (the emulator can shorten it
/// with `ETH_BURNER_BUTTON_TIMEOUT_MS`, for tests).
fn button_timeout() -> Duration {
    #[cfg(not(target_os = "xous"))]
    if let Some(ms) = std::env::var("ETH_BURNER_BUTTON_TIMEOUT_MS").ok().and_then(|v| v.parse().ok()) {
        return Duration::from_millis(ms);
    }
    Duration::from_secs(30)
}

pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// The burner's seed storage: two 32-byte slots.
/// * slot 0: the entropy (that of a 24-word BIP-39 phrase);
/// * slot 1: `MAGIC` and the first 24 bytes of SHA-256(entropy), written last,
///   so a seed is only used once it is completely stored.
mod store {
    pub const MAGIC: &[u8; 8] = b"ETHBURN1";
    pub type Slot = [u8; 32];

    pub trait Slots {
        fn read(&mut self, i: usize) -> Option<Slot>;
        fn write(&mut self, i: usize, data: &Slot) -> bool;
    }

    /// Keystore application slots (`_Keystore server_`, `AppKeyOp`), as the
    /// keystore crate's client does. Dabao's BIO configuration uses 0..123.
    #[cfg(target_os = "xous")]
    pub struct Keystore(xous::CID);

    #[cfg(target_os = "xous")]
    impl Keystore {
        const BASE: usize = 132;

        pub fn open() -> Self {
            let xns = xous_names::XousNames::new().unwrap();
            Keystore(xns.request_connection_blocking(keystore_api::SERVER_NAME_KEYS).expect("keystore"))
        }

        /// The keystore connection, shared with the one-way counters.
        pub fn conn(&self) -> xous::CID {
            self.0
        }

        fn call(&self, op: keystore_api::AppKey) -> keystore_api::AppKey {
            use keystore_api::AppKey;
            let Ok(mut buf) = xous_ipc::Buffer::into_buf(op) else { return AppKey::InternalError };
            if buf.lend_mut(self.0, keystore_api::Opcode::AppKeyOp as u32).is_err() {
                return AppKey::InternalError;
            }
            buf.to_original::<AppKey, _>().unwrap_or(AppKey::InternalError)
        }
    }

    #[cfg(target_os = "xous")]
    impl Slots for Keystore {
        fn read(&mut self, i: usize) -> Option<Slot> {
            use keystore_api::{AppKey, APPKEY_GUARD};
            match self.call(AppKey::ReadRequest { guard: APPKEY_GUARD, index: Self::BASE + i }) {
                AppKey::ReadResponse { data } => Some(data),
                e => {
                    log::error!("keystore read: {e:?}");
                    None
                }
            }
        }

        fn write(&mut self, i: usize, data: &Slot) -> bool {
            use keystore_api::{AppKey, APPKEY_GUARD};
            match self.call(AppKey::Write { guard: APPKEY_GUARD, index: Self::BASE + i, data: *data }) {
                AppKey::Success => true,
                // not `{e:?}`: an unanswered request still holds the data
                e @ (AppKey::AccessDenied | AppKey::WriteError | AppKey::InternalError) => {
                    log::error!("keystore write: {e:?}");
                    false
                }
                _ => {
                    log::error!("keystore write: unexpected reply");
                    false
                }
            }
        }
    }

    /// Emulator: a host file, `ETH_BURNER_SEED` or `target/eth-burner-seed.bin`
    /// in this crate, slot `i` at offset `32 * i`. Not secret.
    #[cfg(not(target_os = "xous"))]
    pub struct HostFile(std::path::PathBuf);

    #[cfg(not(target_os = "xous"))]
    impl HostFile {
        pub fn open() -> Self {
            let path = std::env::var_os("ETH_BURNER_SEED")
                .map(std::path::PathBuf::from)
                .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("target/eth-burner-seed.bin"));
            log::info!("emulated seed storage: {path:?} (not secret)");
            HostFile(path)
        }
    }

    #[cfg(not(target_os = "xous"))]
    impl Slots for HostFile {
        fn read(&mut self, i: usize) -> Option<Slot> {
            let d = std::fs::read(&self.0).unwrap_or_default();
            Some(d.get(32 * i..32 * i + 32).map_or([0; 32], |s| s.try_into().unwrap()))
        }

        fn write(&mut self, i: usize, data: &Slot) -> bool {
            let mut d = std::fs::read(&self.0).unwrap_or_default();
            if d.len() < 32 * i + 32 {
                d.resize(32 * i + 32, 0);
            }
            d[32 * i..32 * i + 32].copy_from_slice(data);
            if let Some(dir) = self.0.parent() {
                std::fs::create_dir_all(dir).ok();
            }
            std::fs::write(&self.0, d).map_err(|e| log::error!("can't write {:?}: {e}", self.0)).is_ok()
        }
    }
}

use store::Slots;

fn header(entropy: &[u8; 32]) -> store::Slot {
    let mut h = [0u8; 32];
    h[..8].copy_from_slice(store::MAGIC);
    h[8..].copy_from_slice(&Sha256::digest(entropy)[..24]);
    h
}

/// The stored entropy, if a complete seed is stored.
fn load(slots: &mut dyn Slots) -> Option<Zeroizing<[u8; 32]>> {
    let h = slots.read(1)?;
    if &h[..8] != store::MAGIC {
        return None;
    }
    let entropy = Zeroizing::new(slots.read(0)?);
    (header(&entropy) == h).then_some(entropy)
}

/// 32 bytes from the chip TRNG: the TRNG service (`getrandom`) and the
/// kernel's hardware entropy pool (server IDs), mixed with SHA-256.
fn fresh_entropy() -> Zeroizing<[u8; 32]> {
    let mut pool = Zeroizing::new([0u8; 64]);
    getrandom::getrandom(&mut pool[..32]).expect("TRNG");
    for chunk in pool[32..].chunks_mut(16) {
        let id = xous::create_server_id().expect("kernel entropy").to_array();
        for (j, w) in id.iter().enumerate() {
            chunk[4 * j..4 * j + 4].copy_from_slice(&w.to_le_bytes());
        }
    }
    let mut h = Sha256::new();
    h.update(b"eth-burner/v1");
    h.update(&pool[..]);
    Zeroizing::new(h.finalize().into())
}

/// The stored seed, or a new one stored on first boot.
fn load_or_create(slots: &mut dyn Slots) -> Zeroizing<[u8; 32]> {
    if let Some(e) = load(slots) {
        log::info!("burner seed loaded");
        return e;
    }
    let entropy = fresh_entropy();
    // entropy first, header last: a power cut in between leaves no seed
    if !(slots.write(0, &entropy) && slots.write(1, &header(&entropy))) {
        panic!("can't store the burner seed");
    }
    match load(slots) {
        Some(e) if *e == *entropy => log::info!("new burner seed created and stored"),
        _ => panic!("the burner seed doesn't read back"),
    }
    entropy
}

struct Burner {
    seed: Zeroizing<[u8; 64]>,
    slots: Box<dyn Slots>,
    counters: Box<dyn Counters>,
    button: Box<dyn Button>,
}

fn error(code: ErrorCode, msg: &str) -> Vec<u8> {
    protocol::encode_frame(TYPE_CUSTOM, &protocol::error_response(code, msg))
}

impl Burner {
    fn node(&self, path: &DerivationPath) -> Result<PublicNode, Vec<u8>> {
        PublicNode::from_seed(&self.seed, path).map_err(|_| error(ErrorCode::InvalidRequest, "invalid path"))
    }

    fn get_address(&self, path: &DerivationPath) -> Result<Vec<u8>, Vec<u8>> {
        let node = self.node(path)?;
        let address = node.address().to_checksum(None);
        log::info!("get-address {path}: {address}");
        let reply = protocol::address_response(&node.uncompressed(), &address, &node.chain_code());
        Ok(protocol::encode_frame(TYPE_CUSTOM, &reply))
    }

    /// ERC-4527 `eth-sign-request`: signed if the policy allows it.
    fn sign(&mut self, message: &[u8], arrived: Instant) -> Result<Vec<u8>, Vec<u8>> {
        let req = signer_decoding::decode_sign_request(message)
            .map_err(|e| error(ErrorCode::InvalidRequest, &e.to_string()))?;
        let key = signer_signing::key_from_seed(&self.seed, &req.derivation_path)
            .map_err(|_| error(ErrorCode::InvalidRequest, "invalid path"))?;
        if req.address.is_some_and(|a| a != signer_signing::address_of(&key)) {
            return Err(error(ErrorCode::InvalidRequest, "address mismatch: not this device's key"));
        }
        self.approve(&req.message, arrived)?;
        let sig = signer_signing::sign_request(&req, &key).map_err(|e| {
            log::error!("signing failed: {e}");
            error(ErrorCode::Internal, &e.to_string())
        })?;
        log::info!("sign-request {}: signed", req.derivation_path);
        Ok(protocol::encode_frame(TYPE_ERC4527, &signer_decoding::encode_eth_signature(req.request_id, &sig, None)))
    }

    /// The policy gate: returns once the request may be signed. An automatic
    /// signature is charged to the counters before it exists; a press is
    /// recorded in the audit counter and not charged.
    fn approve(&mut self, msg: &MessageKind, arrived: Instant) -> Result<(), Vec<u8>> {
        let (req, data) = policy::request_of(msg);
        let st = policy::State::load(&mut *self.slots, &mut *self.counters).map_err(|e| error(ErrorCode::NotReady, e))?;
        let d = policy_core::decide(&st.cfg, &st.whitelisted, &st.spent, st.epoch_ok, &req, data);
        log::info!("policy: {d:?}");
        match d {
            Decision::Sign { asset, units, fee_asset, fee_units } => {
                policy::charge(&mut *self.slots, &mut *self.counters, fee_asset, fee_units)
                    .and_then(|()| policy::charge(&mut *self.slots, &mut *self.counters, asset, units))
                    .map_err(|e| error(ErrorCode::Internal, e))
            }
            Decision::NeedsButton(r) => {
                if !self.button.wait_press(arrived, PRESS, button_timeout()) {
                    return Err(error(ErrorCode::UserRejected, &format!("no press: {r:?}")));
                }
                if !self.counters.increment(policy::AUDIT) {
                    return Err(error(ErrorCode::Internal, "audit counter"));
                }
                Ok(())
            }
            Decision::Refuse(r) => Err(error(ErrorCode::PolicyRefused, &format!("{r:?}"))),
        }
    }

    /// Wait for a long press, then apply a config change.
    fn admin(&mut self, arrived: Instant, what: &str, apply: impl FnOnce(&mut Self) -> Result<(), &'static str>) -> Result<Vec<u8>, Vec<u8>> {
        log::info!("{what}: waiting for a long press");
        if !self.button.wait_press(arrived, LONG_PRESS, button_timeout()) {
            return Err(error(ErrorCode::UserRejected, "no long press"));
        }
        apply(self).map_err(|e| error(ErrorCode::Internal, e))?;
        log::info!("{what}: done");
        Ok(protocol::encode_frame(TYPE_CUSTOM, &protocol::ok_response()))
    }

    fn get_policy(&mut self) -> Result<Vec<u8>, Vec<u8>> {
        let fail = |e| error(ErrorCode::Internal, e);
        let (slots, counters) = (&mut *self.slots, &mut *self.counters);
        let stored = policy::read_policy(slots).map_err(fail)?;
        let epoch = counters.read(policy::EPOCH).ok_or("counters unavailable").map_err(fail)?;
        // spent units of each configured asset
        let spent: Option<Vec<u32>> = match &stored {
            Some((_, blob)) => {
                let n = policy::decode_config(blob).map_err(fail)?.n_assets;
                Some(policy::spent(slots, counters).map_err(fail)?.units[..n].to_vec())
            }
            None => None,
        };
        let locked = stored.as_ref().is_some_and(|(e, _)| *e != epoch);
        let w = policy::whitelisted(slots).map_err(fail)?;
        let reply = protocol::policy_response(stored.as_ref().map(|(_, b)| &b[..]), epoch, locked, spent.as_deref(), w.as_ref());
        Ok(protocol::encode_frame(TYPE_CUSTOM, &reply))
    }

    fn custom(&mut self, message: &[u8], arrived: Instant) -> Result<Vec<u8>, Vec<u8>> {
        match protocol::decode_request(message).map_err(|e| error(e, "bad request"))? {
            Request::GetAddress(path) => self.get_address(&path),
            Request::GetVersion => Ok(protocol::encode_frame(TYPE_CUSTOM, &protocol::version_response(VERSION))),
            Request::GetPolicy => self.get_policy(),
            Request::SetPolicy(blob) => {
                // checked before the press, and stored in canonical form
                let cfg = policy::decode_config(&blob).map_err(|e| error(ErrorCode::InvalidRequest, e))?;
                let blob = policy::encode_config(&cfg);
                if blob.len() > policy::MAX_BLOB {
                    return Err(error(ErrorCode::InvalidRequest, "policy too large"));
                }
                self.admin(arrived, "set-policy", |b| {
                    policy::write_policy(&mut *b.slots, &mut *b.counters, &cfg, &blob).map(|e| log::info!("policy epoch {e}"))
                })
            }
            Request::RefillBudget => self.admin(arrived, "refill-budget", |b| policy::refill(&mut *b.slots, &mut *b.counters)),
            Request::SetWhitelisted(a) => {
                if policy::whitelisted(&mut *self.slots).map_err(|e| error(ErrorCode::Internal, e))?.is_some() {
                    return Err(error(ErrorCode::InvalidRequest, "whitelisted address already set"));
                }
                self.admin(arrived, "set-whitelisted", |b| policy::write_whitelisted(&mut *b.slots, &a))
            }
        }
    }
}

impl transport::Handler for Burner {
    fn request(&mut self, ty: u8, message: &[u8]) -> Vec<u8> {
        let arrived = Instant::now();
        let r = match ty {
            TYPE_CUSTOM => self.custom(message, arrived),
            TYPE_ERC4527 => self.sign(message, arrived),
            _ => Err(error(ErrorCode::Unsupported, "")),
        };
        r.unwrap_or_else(|e| e)
    }
}

fn main() -> ! {
    log_server::init_wait().unwrap();
    log::set_max_level(log::LevelFilter::Info);
    log::info!("eth-burner {VERSION}, PID {}", xous::process::id());

    #[cfg(target_os = "xous")]
    let mut slots = store::Keystore::open();
    #[cfg(target_os = "xous")]
    let mut counters = hw::KeystoreCounters(slots.conn());
    #[cfg(target_os = "xous")]
    hw::bootwait_off(&mut counters);
    #[cfg(not(target_os = "xous"))]
    let mut slots = store::HostFile::open();
    let entropy = load_or_create(&mut slots);
    let seed = Zeroizing::new(signer_signing::seed_from_entropy(&entropy[..], "").expect("seed"));
    drop(entropy);
    #[cfg(target_os = "xous")]
    let (counters, button) = (Box::new(counters), Box::new(hw::GpioButton::open()));
    #[cfg(not(target_os = "xous"))]
    let (counters, button) = (Box::new(hw::FileCounters::open()), Box::new(hw::SocketButton::open()));
    let burner = Burner { seed, slots: Box::new(slots), counters, button };
    let first = [(44, true), (60, true), (0, true), (0, false), (0, false)];
    let path = DerivationPath {
        components: first.iter().map(|&(index, hardened)| signer_core::ChildNumber { index, hardened }).collect(),
    };
    if let Ok(node) = burner.node(&path) {
        log::info!("burner address m/44'/60'/0'/0/0: {}", node.address().to_checksum(None));
    }
    transport::serve(burner)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Default)]
    struct Mem([store::Slot; 2]);

    impl Slots for Mem {
        fn read(&mut self, i: usize) -> Option<store::Slot> {
            Some(self.0[i])
        }

        fn write(&mut self, i: usize, data: &store::Slot) -> bool {
            self.0[i] = *data;
            true
        }
    }

    #[test]
    fn a_seed_is_only_used_once_its_header_is_stored() {
        let mut m = Mem::default();
        assert!(load(&mut m).is_none());
        m.0[0] = [7; 32];
        assert!(load(&mut m).is_none(), "entropy without header");
        m.0[1] = header(&[7; 32]);
        assert_eq!(*load(&mut m).unwrap(), [7; 32]);
        m.0[0][5] ^= 1;
        assert!(load(&mut m).is_none(), "header of another seed");
    }
}
