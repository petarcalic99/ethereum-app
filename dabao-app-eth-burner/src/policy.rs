//! The spending policy around `policy_core::decide`: where the config, the
//! whitelisted address and the spending live, how a decoded request becomes a
//! policy request, and charge-then-sign.
//!
//! Keystore app slots, numbered from the burner's base (132):
//! * 2: policy header, `ETHPOL01 || epoch u32 || length u16 || SHA-256(blob)[..18]`, written last;
//! * 3..=18: the policy blob (CBOR, at most 512 bytes);
//! * 19..=23: budget baselines, one `u32` per spend counter;
//! * 27: the whitelisted address, written once.
//!
//! One-way counters: 128 config epoch, 129 button approvals, 130.. spend
//! counters, a bank of `BANK` per asset position; `spent = sum(counter - baseline)`.
//! A new policy moves the spending to its own asset positions by token.
use ciborium::value::{Integer, Value};
use policy_core::{self as pc, Addr, AssetRule, Config, Spent, MAX_ADDRS, MAX_ASSETS};
use sha2::{Digest, Sha256};
use signer_core::alloy_primitives::Address;
use signer_core::{DecodedTx, MessageKind};

use crate::hw::Counters;
use crate::store::{Slot, Slots};

const HEADER: usize = 2;
const BLOB: usize = 3;
pub const MAX_BLOB: usize = 16 * 32;
const BASELINES: usize = 19;
const WHITELISTED: usize = 27;
const MAGIC: &[u8; 8] = b"ETHPOL01";

pub const EPOCH: usize = 128;
pub const AUDIT: usize = 129;
const SPEND: usize = 130;
const BANK: usize = 10;
/// Increments per counter before charging moves to the next one in the bank.
const COUNTER_LIFE: u32 = 10_000;

/// Everything `decide` needs, read fresh for each request.
pub struct State {
    pub cfg: Config,
    pub whitelisted: Option<Addr>,
    pub spent: Spent,
    pub epoch_ok: bool,
}

impl State {
    pub fn load(slots: &mut dyn Slots, counters: &mut dyn Counters) -> Result<State, &'static str> {
        let (epoch, blob) = read_policy(slots)?.ok_or("no policy set")?;
        let cfg = decode_config(&blob)?;
        let epoch_ok = counters.read(EPOCH).ok_or("counters unavailable")? == epoch;
        let spent = spent(slots, counters)?;
        Ok(State { cfg, whitelisted: whitelisted(slots)?, spent, epoch_ok })
    }
}

/// `(epoch, blob)` of the stored policy, `None` if none is stored. A blob that
/// doesn't match its header is an error: the device stays locked until a new
/// `set-policy`.
pub fn read_policy(slots: &mut dyn Slots) -> Result<Option<(u32, Vec<u8>)>, &'static str> {
    let h = slots.read(HEADER).ok_or("slot read")?;
    if &h[..8] != MAGIC {
        return Ok(None);
    }
    let epoch = u32::from_be_bytes(h[8..12].try_into().unwrap());
    let len = u16::from_be_bytes(h[12..14].try_into().unwrap()) as usize;
    if len > MAX_BLOB {
        return Err("policy blob corrupt");
    }
    let mut blob = Vec::with_capacity(MAX_BLOB);
    for i in 0..len.div_ceil(32) {
        blob.extend_from_slice(&slots.read(BLOB + i).ok_or("slot read")?);
    }
    blob.truncate(len);
    if Sha256::digest(&blob)[..18] != h[14..] {
        return Err("policy blob corrupt");
    }
    Ok(Some((epoch, blob)))
}

/// Store a new policy: the epoch counter first, then the spending carried
/// over, the blob, and the header. A power cut in between leaves the device
/// locked, never on an older policy, and the next `set-policy` then starts
/// with every budget used up. `blob` must be `encode_config(cfg)`.
pub fn write_policy(slots: &mut dyn Slots, counters: &mut dyn Counters, cfg: &Config, blob: &[u8]) -> Result<u32, &'static str> {
    let carried = carried_spending(slots, counters, cfg);
    if !counters.increment(EPOCH) {
        return Err("counter increment failed");
    }
    let epoch = counters.read(EPOCH).ok_or("counters unavailable")?;
    refill(slots, counters)?;
    for (asset, &units) in carried.iter().enumerate() {
        charge(slots, counters, asset, units)?;
    }
    for (i, chunk) in blob.chunks(32).enumerate() {
        let mut s = [0u8; 32];
        s[..chunk.len()].copy_from_slice(chunk);
        if !slots.write(BLOB + i, &s) {
            return Err("slot write");
        }
    }
    let mut h: Slot = [0; 32];
    h[..8].copy_from_slice(MAGIC);
    h[8..12].copy_from_slice(&epoch.to_be_bytes());
    h[12..14].copy_from_slice(&(blob.len() as u16).to_be_bytes());
    h[14..].copy_from_slice(&Sha256::digest(blob)[..18]);
    if !slots.write(HEADER, &h) {
        return Err("slot write");
    }
    Ok(epoch)
}

/// The current spending, moved to the asset positions of `new` by token: the
/// old units times the old unit, rounded up to the new unit, at most the new
/// budget (enough to use it up). If the device is locked, or spending is
/// recorded without a policy to say whose it is, every new budget starts used up.
fn carried_spending(slots: &mut dyn Slots, counters: &mut dyn Counters, new: &Config) -> [u32; MAX_ASSETS] {
    let used_up: [u32; MAX_ASSETS] =
        core::array::from_fn(|j| if j < new.n_assets { new.assets[j].budget_units } else { 0 });
    let (Some(epoch), Ok(spent)) = (counters.read(EPOCH), spent(slots, counters)) else { return used_up };
    let old = match read_policy(slots) {
        Ok(Some((e, blob))) if e == epoch => match decode_config(&blob) {
            Ok(c) => c,
            Err(_) => return used_up,
        },
        Ok(None) if spent.units == [0; MAX_ASSETS] => return [0; MAX_ASSETS],
        _ => return used_up,
    };
    let mut out = [0; MAX_ASSETS];
    for (j, rule) in new.assets[..new.n_assets].iter().enumerate() {
        let Some(i) = old.assets[..old.n_assets].iter().position(|r| r.token == rule.token) else { continue };
        let amount = (spent.units[i] as u128).checked_mul(old.assets[i].unit);
        let units = amount.and_then(|a| pc::charge(a, rule.unit)).unwrap_or(u32::MAX);
        out[j] = units.min(rule.budget_units);
    }
    out
}

pub fn whitelisted(slots: &mut dyn Slots) -> Result<Option<Addr>, &'static str> {
    let s = slots.read(WHITELISTED).ok_or("slot read")?;
    Ok((s[20] == 1).then(|| s[..20].try_into().unwrap()))
}

/// Set once: refused when an address is already stored.
pub fn write_whitelisted(slots: &mut dyn Slots, a: &Addr) -> Result<(), &'static str> {
    if whitelisted(slots)?.is_some() {
        return Err("whitelisted address already set");
    }
    let mut s: Slot = [0; 32];
    s[..20].copy_from_slice(a);
    s[20] = 1;
    if slots.write(WHITELISTED, &s) { Ok(()) } else { Err("slot write") }
}

fn baselines(slots: &mut dyn Slots) -> Result<[u32; MAX_ASSETS * BANK], &'static str> {
    let mut b = [0u32; MAX_ASSETS * BANK];
    for (i, chunk) in b.chunks_mut(8).enumerate() {
        let s = slots.read(BASELINES + i).ok_or("slot read")?;
        for (j, v) in chunk.iter_mut().enumerate() {
            *v = u32::from_le_bytes(s[4 * j..4 * j + 4].try_into().unwrap());
        }
    }
    Ok(b)
}

/// Units signed without a press since the last refill, per asset.
pub fn spent(slots: &mut dyn Slots, counters: &mut dyn Counters) -> Result<Spent, &'static str> {
    let base = baselines(slots)?;
    let mut units = [0u32; MAX_ASSETS];
    for (k, b) in base.iter().enumerate() {
        let c = counters.read(SPEND + k).ok_or("counters unavailable")?;
        // a baseline above its counter was not written by this device
        let d = c.checked_sub(*b).ok_or("budget baseline corrupt")?;
        units[k / BANK] = units[k / BANK].checked_add(d).ok_or("budget overflow")?;
    }
    Ok(Spent { units })
}

/// Charge `units` to `asset`, one increment each on the bank's first counter
/// that isn't worn out, then check that exactly `units` were added.
pub fn charge(slots: &mut dyn Slots, counters: &mut dyn Counters, asset: usize, units: u32) -> Result<(), &'static str> {
    let before = spent(slots, counters)?.units[asset];
    for _ in 0..units {
        let bank = SPEND + BANK * asset;
        let Some(c) = (bank..bank + BANK).find(|&c| counters.read(c).is_some_and(|v| v < COUNTER_LIFE)) else {
            return Err("spend counters worn out");
        };
        if !counters.increment(c) {
            return Err("counter increment failed");
        }
    }
    if spent(slots, counters)?.units[asset] != before.checked_add(units).ok_or("budget overflow")? {
        return Err("charge did not read back");
    }
    Ok(())
}

/// Refill every budget: the baselines become the current counter values.
pub fn refill(slots: &mut dyn Slots, counters: &mut dyn Counters) -> Result<(), &'static str> {
    let mut b = [0u32; MAX_ASSETS * BANK];
    for (k, v) in b.iter_mut().enumerate() {
        *v = counters.read(SPEND + k).ok_or("counters unavailable")?;
    }
    for (i, chunk) in b.chunks(8).enumerate() {
        let mut s: Slot = [0; 32];
        for (j, v) in chunk.iter().enumerate() {
            s[4 * j..4 * j + 4].copy_from_slice(&v.to_le_bytes());
        }
        if !slots.write(BASELINES + i, &s) {
            return Err("slot write");
        }
    }
    Ok(())
}

/// The policy view of a decoded sign request, and the calldata it carries.
pub fn request_of(msg: &MessageKind) -> (pc::Request, &[u8]) {
    let tx = |chain_id, to: Option<&Address>, value, gas_limit, max_fee_per_gas| match u128::try_from(value) {
        Ok(value) => pc::Request::Tx { chain_id, to: to.map(|a| a.0 .0), value, gas_limit, max_fee_per_gas },
        Err(_) => pc::Request::Oversized,
    };
    match msg {
        MessageKind::Eip191(_) | MessageKind::Eip712(_) => (pc::Request::Message, &[]),
        MessageKind::Transaction(DecodedTx::Eip7702(_)) => (pc::Request::Eip7702, &[]),
        MessageKind::Transaction(DecodedTx::Legacy(t)) => match t.chain_id {
            None => (pc::Request::PreEip155, &[]),
            Some(c) => (tx(c, t.to.to(), t.value, t.gas_limit, t.gas_price), &t.input[..]),
        },
        MessageKind::Transaction(DecodedTx::Eip1559(t)) => {
            (tx(t.chain_id, t.to.to(), t.value, t.gas_limit, t.max_fee_per_gas), &t.input[..])
        }
    }
}

// ---------------------------------------------------------------------------
// The policy blob: CBOR `{1: chain-id, 2: [* asset], 3: [* recipient],
// 4: [* spender], 5: max-fee, 6: button-enabled}`, with
// asset = [token / null, unit, per-tx-cap, budget-units, button-cap];
// amounts are big-endian byte strings (wei amounts don't fit CBOR integers).
// ---------------------------------------------------------------------------

/// Parse and check a policy; only what passes is ever stored.
pub fn decode_config(blob: &[u8]) -> Result<Config, &'static str> {
    const BAD: &str = "bad policy";
    let v: Value = ciborium::from_reader(blob).map_err(|_| BAD)?;
    let Value::Map(map) = v else { return Err(BAD) };
    if map.len() != 6 {
        return Err(BAD);
    }
    let get = |k: u64| map.iter().find(|(key, _)| uint(key) == Some(k)).map(|(_, v)| v).ok_or(BAD);
    let list = |k: u64, max: usize| match get(k)? {
        Value::Array(a) if a.len() <= max => Ok(a),
        _ => Err("too many entries"),
    };
    let addrs = |k: u64| -> Result<([Addr; MAX_ADDRS], usize), &'static str> {
        let a = list(k, MAX_ADDRS)?;
        let mut out = [[0u8; 20]; MAX_ADDRS];
        for (o, v) in out.iter_mut().zip(a) {
            *o = addr(v).ok_or(BAD)?;
        }
        Ok((out, a.len()))
    };
    let assets = list(2, MAX_ASSETS)?;
    let mut rules: [AssetRule; MAX_ASSETS] =
        core::array::from_fn(|_| AssetRule { token: None, unit: 1, per_tx_cap: 0, budget_units: 0, button_cap: 0 });
    for (r, v) in rules.iter_mut().zip(assets) {
        let Value::Array(f) = v else { return Err(BAD) };
        let [token, unit, cap, budget, ceiling] = &f[..] else { return Err(BAD) };
        *r = AssetRule {
            token: if token.is_null() { None } else { Some(addr(token).ok_or(BAD)?) },
            unit: amount(unit).ok_or(BAD)?,
            per_tx_cap: amount(cap).ok_or(BAD)?,
            budget_units: uint(budget).and_then(|b| u32::try_from(b).ok()).ok_or(BAD)?,
            button_cap: amount(ceiling).ok_or(BAD)?,
        };
        // Safety and wear rules: a ceiling at least the cap, and at most 100
        // increments per payment and 1000 per budget.
        if r.unit == 0
            || r.per_tx_cap > r.button_cap
            || r.unit.checked_mul(100).is_some_and(|m| r.per_tx_cap > m)
            || r.budget_units > 1000
        {
            return Err("unsafe asset rule");
        }
    }
    // one rule per token: spending is kept and carried over by token
    let rules_set = &rules[..assets.len()];
    if rules_set.iter().enumerate().any(|(i, r)| rules_set[..i].iter().any(|q| q.token == r.token)) {
        return Err("duplicate token");
    }
    // fees are charged to the ETH budget: at most 100 increments, like a payment
    let max_fee = amount(get(5)?).ok_or(BAD)?;
    if let Some(eth) = rules_set.iter().find(|r| r.token.is_none()) {
        if eth.unit.checked_mul(100).is_some_and(|m| max_fee > m) {
            return Err("unsafe max fee");
        }
    }
    let (recipients, n_recipients) = addrs(3)?;
    let (spenders, n_spenders) = addrs(4)?;
    Ok(Config {
        chain_id: uint(get(1)?).ok_or(BAD)?,
        assets: rules,
        n_assets: assets.len(),
        recipients,
        n_recipients,
        spenders,
        n_spenders,
        max_fee,
        button_enabled: get(6)?.as_bool().ok_or(BAD)?,
    })
}

pub fn encode_config(c: &Config) -> Vec<u8> {
    let int = |n: u64| Value::Integer(Integer::from(n));
    let amt = |n: u128| Value::Bytes(n.to_be_bytes().iter().copied().skip_while(|&b| b == 0).collect());
    let addrs = |a: &[Addr]| Value::Array(a.iter().map(|x| Value::Bytes(x.to_vec())).collect());
    let assets = c.assets[..c.n_assets]
        .iter()
        .map(|r| {
            Value::Array(vec![
                r.token.map_or(Value::Null, |t| Value::Bytes(t.to_vec())),
                amt(r.unit),
                amt(r.per_tx_cap),
                int(r.budget_units as u64),
                amt(r.button_cap),
            ])
        })
        .collect();
    let v = Value::Map(vec![
        (int(1), int(c.chain_id)),
        (int(2), Value::Array(assets)),
        (int(3), addrs(&c.recipients[..c.n_recipients])),
        (int(4), addrs(&c.spenders[..c.n_spenders])),
        (int(5), amt(c.max_fee)),
        (int(6), Value::Bool(c.button_enabled)),
    ]);
    let mut out = Vec::new();
    ciborium::into_writer(&v, &mut out).expect("CBOR into a Vec cannot fail");
    out
}

fn uint(v: &Value) -> Option<u64> {
    v.as_integer().and_then(|i| u64::try_from(i).ok())
}

fn amount(v: &Value) -> Option<u128> {
    let b = v.as_bytes().filter(|b| b.len() <= 16)?;
    Some(b.iter().fold(0u128, |a, &x| a << 8 | x as u128))
}

fn addr(v: &Value) -> Option<Addr> {
    v.as_bytes()?.as_slice().try_into().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Mem {
        slots: Vec<Slot>,
    }

    impl Slots for Mem {
        fn read(&mut self, i: usize) -> Option<Slot> {
            Some(self.slots[i])
        }
        fn write(&mut self, i: usize, d: &Slot) -> bool {
            self.slots[i] = *d;
            true
        }
    }

    struct C(Vec<u32>);
    impl Counters for C {
        fn read(&mut self, i: usize) -> Option<u32> {
            Some(self.0[i])
        }
        fn increment(&mut self, i: usize) -> bool {
            self.0[i] += 1;
            true
        }
    }

    #[test]
    fn budget_survives_worn_counters_and_baseline_rollback() {
        let mut m = Mem { slots: vec![[0; 32]; 32] };
        let mut c = C(vec![0; 256]);
        c.0[SPEND] = COUNTER_LIFE - 3;
        refill(&mut m, &mut c).unwrap();
        assert_eq!(spent(&mut m, &mut c).unwrap().units[0], 0);

        // 7 units: 3 on the nearly worn counter, then 4 on the next one
        charge(&mut m, &mut c, 0, 7).unwrap();
        assert_eq!((c.0[SPEND], c.0[SPEND + 1]), (COUNTER_LIFE, 4));
        assert_eq!(spent(&mut m, &mut c).unwrap().units, [7, 0, 0, 0]);

        // restoring an older baseline slot makes spending look larger, never smaller
        let old = m.slots.clone();
        refill(&mut m, &mut c).unwrap();
        charge(&mut m, &mut c, 0, 2).unwrap();
        assert_eq!(spent(&mut m, &mut c).unwrap().units[0], 2);
        m.slots = old;
        assert_eq!(spent(&mut m, &mut c).unwrap().units[0], 9);

        // a baseline above its counter wasn't written by this device
        m.slots[BASELINES][4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(spent(&mut m, &mut c).is_err());
    }

    #[test]
    fn only_safe_policies_are_accepted() {
        let addr = |b: u8| Value::Bytes(vec![b; 20]);
        let amt = |n: u128| Value::Bytes(n.to_be_bytes().to_vec());
        let int = |n: u64| Value::Integer(n.into());
        let blob = |cap: u128, recipients: usize| {
            let eth = Value::Array(vec![Value::Null, amt(1_000), amt(cap), int(50), amt(100_000)]);
            let v = Value::Map(vec![
                (int(1), int(11_155_111)),
                (int(2), Value::Array(vec![eth])),
                (int(3), Value::Array((0..recipients).map(|i| addr(i as u8)).collect())),
                (int(4), Value::Array(vec![])),
                (int(5), amt(2_000)),
                (int(6), Value::Bool(true)),
            ]);
            let mut out = Vec::new();
            ciborium::into_writer(&v, &mut out).unwrap();
            out
        };
        let cfg = decode_config(&blob(10_000, 2)).unwrap();
        assert_eq!((cfg.chain_id, cfg.n_assets, cfg.assets[0].per_tx_cap, cfg.n_recipients), (11_155_111, 1, 10_000, 2));
        // the stored form decodes to the same policy
        assert_eq!(encode_config(&decode_config(&encode_config(&cfg)).unwrap()), encode_config(&cfg));

        assert!(decode_config(&blob(200_000, 2)).is_err(), "cap above the button ceiling");
        assert!(decode_config(&blob(101_000, 2)).is_err(), "more than 100 increments per payment");
        assert!(decode_config(&blob(10_000, MAX_ADDRS + 1)).is_err(), "too many recipients");

        let mut twice = decode_config(&blob(10_000, 2)).unwrap();
        twice.assets[1] = AssetRule { token: None, unit: 1, per_tx_cap: 0, budget_units: 0, button_cap: 0 };
        twice.n_assets = 2;
        assert_eq!(decode_config(&encode_config(&twice)).err(), Some("duplicate token"));
    }

    #[test]
    fn spending_follows_the_token_across_policies() {
        let mut m = Mem { slots: vec![[0; 32]; 32] };
        let mut c = C(vec![0; 256]);
        let rule = |token, unit| AssetRule { token, unit, per_tx_cap: unit, budget_units: 50, button_cap: unit };
        let usdc = Some([0x1c; 20]);
        let policy = |assets: [AssetRule; 2]| {
            let [a, b] = assets;
            let filler = || rule(None, 1);
            Config {
                chain_id: 1,
                assets: [a, b, filler(), filler()],
                n_assets: 2,
                recipients: [[0; 20]; MAX_ADDRS],
                n_recipients: 0,
                spenders: [[0; 20]; MAX_ADDRS],
                n_spenders: 0,
                max_fee: 0,
                button_enabled: true,
            }
        };
        let set = |m: &mut Mem, c: &mut C, cfg: &Config| write_policy(m, c, cfg, &encode_config(cfg)).unwrap();

        // a fresh device has spent nothing
        set(&mut m, &mut c, &policy([rule(None, 1_000), rule(usdc, 10)]));
        assert_eq!(spent(&mut m, &mut c).unwrap().units, [0; MAX_ASSETS]);
        charge(&mut m, &mut c, 0, 7).unwrap();
        charge(&mut m, &mut c, 1, 3).unwrap();

        // swapped, with a coarser ETH unit: 7 x 1000 wei is 4 units of 2000, rounded up
        set(&mut m, &mut c, &policy([rule(usdc, 10), rule(None, 2_000)]));
        assert_eq!(spent(&mut m, &mut c).unwrap().units, [3, 4, 0, 0]);

        // interrupted after the epoch increment: locked, so the next policy starts used up
        assert!(c.increment(EPOCH));
        set(&mut m, &mut c, &policy([rule(usdc, 10), rule(None, 2_000)]));
        assert_eq!(spent(&mut m, &mut c).unwrap().units, [50, 50, 0, 0]);
    }
}
