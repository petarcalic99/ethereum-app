//! Spending policy for the dabao Ethereum signer.
//!
//! Pure and dependency-free so the same code is compiled for the chip and
//! translated to Lean with Aeneas. Rules for that: `while` loops, explicit
//! `match` instead of `?`, checked arithmetic, no slices inside structs.

#![no_std]

pub type Addr = [u8; 20];

pub const MAX_ASSETS: usize = 4;
pub const MAX_ADDRS: usize = 8;

// ---------------------------------------------------------------------------
// Function table: the token calls the signer understands.
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FnKind {
    /// Moves tokens to the destination.
    Pay,
    /// Lets the destination spend tokens.
    Grant,
}

pub struct FnRow {
    pub selector: [u8; 4],
    /// Number of 32-byte arguments; calldata length is `4 + 32 * n_args`.
    pub n_args: usize,
    pub dest_arg: usize,
    pub amount_arg: usize,
    pub kind: FnKind,
}

pub const N_FUNCTIONS: usize = 2;

pub const FUNCTIONS: [FnRow; N_FUNCTIONS] = [
    // transfer(address,uint256)
    FnRow { selector: [0xa9, 0x05, 0x9c, 0xbb], n_args: 2, dest_arg: 0, amount_arg: 1, kind: FnKind::Pay },
    // approve(address,uint256)
    FnRow { selector: [0x09, 0x5e, 0xa7, 0xb3], n_args: 2, dest_arg: 0, amount_arg: 1, kind: FnKind::Grant },
];

// ---------------------------------------------------------------------------
// Config, state and requests.
// ---------------------------------------------------------------------------

pub struct AssetRule {
    /// `None` is ETH, `Some(addr)` an ERC-20 token contract.
    pub token: Option<Addr>,
    /// Budget step in base units; must be > 0.
    pub unit: u128,
    /// Largest amount signed without a press.
    pub per_tx_cap: u128,
    /// Units that may be signed without a press since the last refill.
    pub budget_units: u32,
    /// Hard maximum, even with a press (except to the whitelisted address).
    pub button_cap: u128,
}

pub struct Config {
    pub chain_id: u64,
    pub assets: [AssetRule; MAX_ASSETS],
    pub n_assets: usize,
    pub recipients: [Addr; MAX_ADDRS],
    pub n_recipients: usize,
    pub spenders: [Addr; MAX_ADDRS],
    pub n_spenders: usize,
    /// Wei; bound on `gas_limit * max_fee_per_gas`. Fees signed without a press are
    /// also charged to the ETH asset's budget.
    pub max_fee: u128,
    pub button_enabled: bool,
}

/// Units already signed without a press, per asset (counter minus baseline).
pub struct Spent {
    pub units: [u32; MAX_ASSETS],
}

pub enum Request {
    Tx { chain_id: u64, to: Option<Addr>, value: u128, gas_limit: u64, max_fee_per_gas: u128 },
    /// EIP-191 or EIP-712.
    Message,
    Eip7702,
    PreEip155,
    /// A value or fee that does not fit in `u128`.
    Oversized,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Class {
    Eth { to: Addr, amount: u128 },
    /// A call to row `func` of `FUNCTIONS`.
    Call { func: usize, token: Addr, dest: Addr, amount: u128 },
    Unknown,
    Creation,
    Malformed,
    EthWithCall,
    Oversized,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reason {
    // Always refused.
    ConfigLocked,
    Eip7702,
    PreEip155,
    Oversized,
    Message,
    ChainNotAllowed,
    Creation,
    Malformed,
    EthWithCall,
    UnknownCall,
    AssetNotAllowed,
    AboveButtonCap,
    // Button, or refused when the button is disabled.
    RecipientNotAllowed,
    AboveTxCap,
    BudgetExhausted,
    /// The fee is above `max_fee`, or there is no ETH rule whose budget could pay it.
    FeeTooHigh,
    ToWhitelisted,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Decision {
    /// Charge `units` (at least one) to `asset` and `fee_units` to `fee_asset`,
    /// the ETH asset, then sign.
    Sign { asset: usize, units: u32, fee_asset: usize, fee_units: u32 },
    NeedsButton(Reason),
    Refuse(Reason),
}

// ---------------------------------------------------------------------------
// Decoding.
// ---------------------------------------------------------------------------

fn addr_eq(a: &Addr, b: &Addr) -> bool {
    let mut i = 0;
    while i < 20 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Address in the 32-byte word at `off`; its 12 high bytes must be zero.
fn word_to_addr(data: &[u8], off: usize) -> Option<Addr> {
    let mut i = 0;
    while i < 12 {
        if data[off + i] != 0 {
            return None;
        }
        i += 1;
    }
    let mut a = [0u8; 20];
    let mut j = 0;
    while j < 20 {
        a[j] = data[off + 12 + j];
        j += 1;
    }
    Some(a)
}

/// Integer in the 32-byte word at `off`; `None` if it is above `u128::MAX`.
fn word_to_u128(data: &[u8], off: usize) -> Option<u128> {
    let mut i = 0;
    while i < 16 {
        if data[off + i] != 0 {
            return None;
        }
        i += 1;
    }
    let mut v: u128 = 0;
    let mut j = 16;
    while j < 32 {
        v = (v << 8) | (data[off + j] as u128);
        j += 1;
    }
    Some(v)
}

fn find_fn(data: &[u8]) -> Option<usize> {
    let mut f = 0;
    while f < N_FUNCTIONS {
        let s = &FUNCTIONS[f].selector;
        if data[0] == s[0] && data[1] == s[1] && data[2] == s[2] && data[3] == s[3] {
            return Some(f);
        }
        f += 1;
    }
    None
}

/// What a transaction does, decided from its recipient, ETH value and data.
/// Strict: a table call must have exactly `4 + 32 * n_args` bytes.
pub fn classify(to: Option<Addr>, value: u128, data: &[u8]) -> Class {
    let to = match to {
        Some(t) => t,
        None => return Class::Creation,
    };
    if data.len() == 0 {
        return Class::Eth { to, amount: value };
    }
    if data.len() < 4 {
        return Class::Unknown;
    }
    let func = match find_fn(data) {
        Some(f) => f,
        None => return Class::Unknown,
    };
    if value != 0 {
        return Class::EthWithCall;
    }
    let row = &FUNCTIONS[func];
    if data.len() != 4 + 32 * row.n_args {
        return Class::Malformed;
    }
    let dest = match word_to_addr(data, 4 + 32 * row.dest_arg) {
        Some(a) => a,
        None => return Class::Malformed,
    };
    let amount = match word_to_u128(data, 4 + 32 * row.amount_arg) {
        Some(n) => n,
        None => return Class::Oversized,
    };
    Class::Call { func, token: to, dest, amount }
}

// ---------------------------------------------------------------------------
// Budget arithmetic and lookups.
// ---------------------------------------------------------------------------

/// `ceil(amount / unit)` as budget units; `None` if `unit == 0` or out of range.
pub fn charge(amount: u128, unit: u128) -> Option<u32> {
    if unit == 0 {
        return None;
    }
    let q = amount / unit;
    let u = if amount % unit == 0 {
        q
    } else {
        match q.checked_add(1) {
            Some(v) => v,
            None => return None,
        }
    };
    if u > u32::MAX as u128 {
        return None;
    }
    Some(u as u32)
}

fn token_eq(a: &Option<Addr>, b: &Option<Addr>) -> bool {
    match a {
        None => match b {
            None => true,
            Some(_) => false,
        },
        Some(x) => match b {
            None => false,
            Some(y) => addr_eq(x, y),
        },
    }
}

fn find_asset(cfg: &Config, token: &Option<Addr>) -> Option<usize> {
    let mut i = 0;
    while i < cfg.n_assets && i < MAX_ASSETS {
        if token_eq(&cfg.assets[i].token, token) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `spent + a + b <= budget`, without overflow.
fn fits(spent: u32, a: u32, b: u32, budget: u32) -> bool {
    match spent.checked_add(a) {
        None => false,
        Some(t) => match t.checked_add(b) {
            None => false,
            Some(t) => t <= budget,
        },
    }
}

fn contains(list: &[Addr; MAX_ADDRS], n: usize, a: &Addr) -> bool {
    let mut i = 0;
    while i < n && i < MAX_ADDRS {
        if addr_eq(&list[i], a) {
            return true;
        }
        i += 1;
    }
    false
}

// ---------------------------------------------------------------------------
// The policy.
// ---------------------------------------------------------------------------

/// A rule a press may override: button when enabled, otherwise refuse.
fn soft(cfg: &Config, r: Reason) -> Decision {
    if cfg.button_enabled {
        Decision::NeedsButton(r)
    } else {
        Decision::Refuse(r)
    }
}

/// Decide what to do with a request. `whitelisted` comes from its own
/// set-once slot; `epoch_ok` is false when the config epoch does not match
/// its one-way counter.
pub fn decide(
    cfg: &Config,
    whitelisted: &Option<Addr>,
    spent: &Spent,
    epoch_ok: bool,
    req: &Request,
    data: &[u8],
) -> Decision {
    if !epoch_ok {
        return Decision::Refuse(Reason::ConfigLocked);
    }
    match req {
        Request::Message => Decision::Refuse(Reason::Message),
        Request::Eip7702 => Decision::Refuse(Reason::Eip7702),
        Request::PreEip155 => Decision::Refuse(Reason::PreEip155),
        Request::Oversized => Decision::Refuse(Reason::Oversized),
        Request::Tx { chain_id, to, value, gas_limit, max_fee_per_gas } => {
            decide_tx(cfg, whitelisted, spent, *chain_id, to, *value, *gas_limit, *max_fee_per_gas, data)
        }
    }
}

fn decide_tx(
    cfg: &Config,
    whitelisted: &Option<Addr>,
    spent: &Spent,
    chain_id: u64,
    to: &Option<Addr>,
    value: u128,
    gas_limit: u64,
    max_fee_per_gas: u128,
    data: &[u8],
) -> Decision {
    if chain_id != cfg.chain_id {
        return Decision::Refuse(Reason::ChainNotAllowed);
    }
    let fee = match (gas_limit as u128).checked_mul(max_fee_per_gas) {
        Some(f) => f,
        None => return Decision::Refuse(Reason::Oversized),
    };
    match classify(*to, value, data) {
        Class::Creation => Decision::Refuse(Reason::Creation),
        Class::Malformed => Decision::Refuse(Reason::Malformed),
        Class::EthWithCall => Decision::Refuse(Reason::EthWithCall),
        Class::Oversized => Decision::Refuse(Reason::Oversized),
        Class::Unknown => Decision::Refuse(Reason::UnknownCall),
        Class::Eth { to, amount } => payment(cfg, whitelisted, spent, &None, &to, amount, FnKind::Pay, fee),
        Class::Call { func, token, dest, amount } => {
            payment(cfg, whitelisted, spent, &Some(token), &dest, amount, FUNCTIONS[func].kind, fee)
        }
    }
}

fn payment(
    cfg: &Config,
    whitelisted: &Option<Addr>,
    spent: &Spent,
    token: &Option<Addr>,
    dest: &Addr,
    amount: u128,
    kind: FnKind,
    fee: u128,
) -> Decision {
    // Without a rule there is no ceiling, so an unknown asset is refused outright.
    let asset = match find_asset(cfg, token) {
        Some(a) => a,
        None => return Decision::Refuse(Reason::AssetNotAllowed),
    };
    let rule = &cfg.assets[asset];

    // Button ceiling: only a payment to the whitelisted address may exceed it.
    if amount > rule.button_cap {
        let to_whitelisted = match whitelisted {
            Some(w) => kind == FnKind::Pay && addr_eq(w, dest),
            None => false,
        };
        if !to_whitelisted {
            return Decision::Refuse(Reason::AboveButtonCap);
        }
        if fee > cfg.max_fee {
            return Decision::Refuse(Reason::FeeTooHigh);
        }
        return soft(cfg, Reason::ToWhitelisted);
    }

    // Revoking an approval only reduces risk: any spender. It is still charged below.
    let revoke = kind == FnKind::Grant && amount == 0;
    if !revoke {
        let listed = match kind {
            FnKind::Pay => contains(&cfg.recipients, cfg.n_recipients, dest),
            FnKind::Grant => contains(&cfg.spenders, cfg.n_spenders, dest),
        };
        if !listed {
            return soft(cfg, Reason::RecipientNotAllowed);
        }
        if amount > rule.per_tx_cap {
            return soft(cfg, Reason::AboveTxCap);
        }
    }
    charge_payment(cfg, spent, asset, amount, fee)
}

/// Sign if the fee is within its cap and both charges fit their budgets: `amount` on
/// `asset` (at least one unit, so zero-value signatures are bounded too) and the fee on
/// the ETH asset, which pays it. `asset` is an index `find_asset` returned.
fn charge_payment(cfg: &Config, spent: &Spent, asset: usize, amount: u128, fee: u128) -> Decision {
    if fee > cfg.max_fee {
        return soft(cfg, Reason::FeeTooHigh);
    }
    let units = match charge(amount, cfg.assets[asset].unit) {
        Some(u) => u,
        None => return Decision::Refuse(Reason::Oversized),
    };
    let units = if units == 0 { 1 } else { units };
    // Without an ETH rule no budget bounds the fee.
    let eth = match find_asset(cfg, &None) {
        Some(e) => e,
        None => return soft(cfg, Reason::FeeTooHigh),
    };
    let fee_units = match charge(fee, cfg.assets[eth].unit) {
        Some(u) => u,
        None => return soft(cfg, Reason::BudgetExhausted),
    };
    // For an ETH payment both charges go to the same budget.
    let same = asset == eth;
    let asset_ok = fits(spent.units[asset], units, if same { fee_units } else { 0 }, cfg.assets[asset].budget_units);
    let eth_ok = fits(spent.units[eth], fee_units, if same { units } else { 0 }, cfg.assets[eth].budget_units);
    if !asset_ok || !eth_ok {
        return soft(cfg, Reason::BudgetExhausted);
    }
    Decision::Sign { asset, units, fee_asset: eth, fee_units }
}

// ---------------------------------------------------------------------------
// Key unit tests: decoding strictness and rounding. Scenarios live in tests/.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn call(sel: [u8; 4], addr_word: [u8; 32], amount_word: [u8; 32]) -> [u8; 68] {
        let mut d = [0u8; 68];
        d[..4].copy_from_slice(&sel);
        d[4..36].copy_from_slice(&addr_word);
        d[36..].copy_from_slice(&amount_word);
        d
    }

    #[test]
    fn classify_is_strict() {
        let token = Some([0x1c; 20]);
        let mut addr = [0u8; 32];
        addr[12..].copy_from_slice(&[0xab; 20]);
        let mut amount = [0u8; 32];
        amount[31] = 10;
        let good = call(FUNCTIONS[0].selector, addr, amount);

        assert_eq!(
            classify(token, 0, &good),
            Class::Call { func: 0, token: [0x1c; 20], dest: [0xab; 20], amount: 10 }
        );
        // One trailing byte, which Solidity would ignore, is rejected.
        let mut long = [0u8; 69];
        long[..68].copy_from_slice(&good);
        assert_eq!(classify(token, 0, &long), Class::Malformed);
        // Dirty high byte in the address word.
        let mut dirty = good;
        dirty[4] = 1;
        assert_eq!(classify(token, 0, &dirty), Class::Malformed);
        // ETH value on a token call, even malformed.
        assert_eq!(classify(token, 1, &good), Class::EthWithCall);
        assert_eq!(classify(token, 1, &good[..10]), Class::EthWithCall);
        // Unlimited approval does not fit in u128.
        assert_eq!(classify(token, 0, &call(FUNCTIONS[1].selector, addr, [0xff; 32])), Class::Oversized);
        // Short or unknown data, and contract creation.
        assert_eq!(classify(token, 0, &[0xa9, 0x05]), Class::Unknown);
        assert_eq!(classify(token, 0, &call([1, 2, 3, 4], addr, amount)), Class::Unknown);
        assert_eq!(classify(None, 0, &[]), Class::Creation);
    }

    #[test]
    fn charge_rounds_up_exactly() {
        assert_eq!(charge(0, 10), Some(0));
        assert_eq!(charge(10, 10), Some(1));
        assert_eq!(charge(11, 10), Some(2));
        assert_eq!(charge(1, 10), Some(1));
        assert_eq!(charge(5, 0), None);
        assert_eq!(charge(u128::MAX, 1), None);
    }
}
