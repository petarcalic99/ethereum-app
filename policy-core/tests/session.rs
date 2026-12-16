//! End-to-end sessions: a Sepolia config, wallet-encoded requests, and a
//! ledger that charges units on `Sign` like the firmware's one-way counters.

use policy_core::*;

const SEPOLIA: u64 = 11_155_111;
const GWEI: u128 = 1_000_000_000;
const MILLI_ETH: u128 = 1_000_000_000_000_000;
const USDC: Addr = [0x1c; 20];
const ALICE: Addr = [0xa1; 20];
const BOB: Addr = [0xb0; 20];
const DEX: Addr = [0xde; 20];
const COLD: Addr = [0xc0; 20];
const STRANGER: Addr = [0x66; 20];

fn rule(token: Option<Addr>, unit: u128) -> AssetRule {
    AssetRule { token, unit, per_tx_cap: 10 * unit, budget_units: 50, button_cap: 100 * unit }
}

fn config(button_enabled: bool) -> Config {
    let mut recipients = [[0u8; 20]; MAX_ADDRS];
    recipients[0] = ALICE;
    recipients[1] = BOB;
    let mut spenders = [[0u8; 20]; MAX_ADDRS];
    spenders[0] = DEX;
    Config {
        chain_id: SEPOLIA,
        // 0.001 ETH and 1 USDC units: cap 10 units, budget 50, ceiling 100.
        assets: [rule(None, MILLI_ETH), rule(Some(USDC), 1_000_000), rule(None, 1), rule(None, 1)],
        n_assets: 2,
        recipients,
        n_recipients: 2,
        spenders,
        n_spenders: 1,
        max_fee: 2 * MILLI_ETH,
        button_enabled,
    }
}

/// ABI-encode `selector(address,uint256)` as a wallet would.
fn erc20(selector: [u8; 4], dest: Addr, amount: u128) -> Vec<u8> {
    let mut d = selector.to_vec();
    d.extend_from_slice(&[0u8; 12]);
    d.extend_from_slice(&dest);
    d.extend_from_slice(&[0u8; 16]);
    d.extend_from_slice(&amount.to_be_bytes());
    d
}
const TRANSFER: [u8; 4] = [0xa9, 0x05, 0x9c, 0xbb];
const APPROVE: [u8; 4] = [0x09, 0x5e, 0xa7, 0xb3];

fn tx(to: Addr, value: u128) -> Request {
    // 21k gas at 30 gwei: 0.00063 ETH, under the 0.002 ETH fee cap.
    Request::Tx { chain_id: SEPOLIA, to: Some(to), value, gas_limit: 21_000, max_fee_per_gas: 30 * GWEI }
}

/// The firmware side: holds the counters and applies decisions.
struct Device {
    cfg: Config,
    whitelisted: Option<Addr>,
    spent: Spent,
    /// Value and fees signed without a press, per asset.
    signed_auto: [u128; MAX_ASSETS],
}

impl Device {
    fn new(cfg: Config) -> Self {
        Device { cfg, whitelisted: Some(COLD), spent: Spent { units: [0; MAX_ASSETS] }, signed_auto: [0; MAX_ASSETS] }
    }

    /// Returns the decision; charges the ledger before "signing", as the firmware must.
    fn send(&mut self, req: &Request, data: &[u8], amount: u128) -> Decision {
        let d = decide(&self.cfg, &self.whitelisted, &self.spent, true, req, data);
        if let Decision::Sign { asset, units, fee_asset, fee_units } = d {
            assert!(units >= 1);
            self.spent.units[asset] += units;
            self.spent.units[fee_asset] += fee_units;
            self.signed_auto[asset] += amount;
            if let Request::Tx { gas_limit, max_fee_per_gas, .. } = req {
                self.signed_auto[fee_asset] += *gas_limit as u128 * max_fee_per_gas;
            }
        }
        d
    }

    /// Everything signed without a press is covered by the units charged.
    fn within_budget(&self) -> bool {
        (0..self.cfg.n_assets).all(|i| {
            let r = &self.cfg.assets[i];
            self.spent.units[i] <= r.budget_units && self.signed_auto[i] <= self.spent.units[i] as u128 * r.unit
        })
    }
}

/// Signed without a press: `units` of the asset, and one 0.001 ETH unit for the fee.
fn sign(asset: usize, units: u32) -> Decision {
    Decision::Sign { asset, units, fee_asset: 0, fee_units: 1 }
}

#[test]
fn demo_session() {
    use Decision::*;
    use Reason::*;
    let mut dev = Device::new(config(true));

    // Small payment to a listed recipient: signed at once, 5 units plus 1 for the fee.
    assert_eq!(dev.send(&tx(ALICE, 5 * MILLI_ETH), &[], 5 * MILLI_ETH), sign(0, 5));

    // Above the per-transaction cap: needs a press, and a press does not charge the budget.
    assert_eq!(dev.send(&tx(ALICE, 20 * MILLI_ETH), &[], 0), NeedsButton(AboveTxCap));
    // Above the ceiling: refused even with a press.
    assert_eq!(dev.send(&tx(ALICE, 200 * MILLI_ETH), &[], 0), Refuse(AboveButtonCap));

    for _ in 0..3 {
        assert_eq!(dev.send(&tx(BOB, 10 * MILLI_ETH), &[], 10 * MILLI_ETH), sign(0, 10));
    }
    assert_eq!(dev.spent.units[0], 39);

    // Tokens have their own budget; their fees come out of the ETH budget.
    let pay_usdc = erc20(TRANSFER, BOB, 7_000_000);
    assert_eq!(dev.send(&tx(USDC, 0), &pay_usdc, 7_000_000), sign(1, 7));

    // Unknown recipient: button. Unknown token: refused, it has no ceiling.
    assert_eq!(dev.send(&tx(STRANGER, MILLI_ETH), &[], 0), NeedsButton(RecipientNotAllowed));
    assert_eq!(dev.send(&tx(STRANGER, 0), &erc20(TRANSFER, BOB, 1), 0), Refuse(AssetNotAllowed));

    // Approvals: to a listed spender, charged; unlimited, refused; revocation, any spender,
    // one unit and the fee.
    assert_eq!(dev.send(&tx(USDC, 0), &erc20(APPROVE, DEX, 3_000_000), 3_000_000), sign(1, 3));
    let unlimited = [&APPROVE[..], &[0u8; 12], &DEX[..], &[0xff; 32]].concat();
    assert_eq!(dev.send(&tx(USDC, 0), &unlimited, 0), Refuse(Oversized));
    assert_eq!(dev.send(&tx(USDC, 0), &erc20(APPROVE, STRANGER, 0), 0), sign(1, 1));
    assert_eq!(dev.spent.units, [42, 11, 0, 0]);

    // 10 units and the fee no longer fit in the 8 ETH units left.
    assert_eq!(dev.send(&tx(BOB, 10 * MILLI_ETH), &[], 0), NeedsButton(BudgetExhausted));

    // Whitelisted cold wallet: above the ceiling with a press, never automatic,
    // never with an over-cap fee, and approvals get no exemption.
    assert_eq!(dev.send(&tx(COLD, 1_000 * MILLI_ETH), &[], 0), NeedsButton(ToWhitelisted));
    let pricey = Request::Tx { chain_id: SEPOLIA, to: Some(COLD), value: 1_000 * MILLI_ETH, gas_limit: 21_000, max_fee_per_gas: 1_000 * GWEI };
    assert_eq!(dev.send(&pricey, &[], 0), Refuse(FeeTooHigh));
    assert_eq!(dev.send(&tx(USDC, 0), &erc20(TRANSFER, COLD, 500_000_000), 0), NeedsButton(ToWhitelisted));
    assert_eq!(dev.send(&tx(USDC, 0), &erc20(APPROVE, COLD, 500_000_000), 0), Refuse(AboveButtonCap));

    // Refused whatever happens: custom call, ETH hidden in a token call, 7702, messages,
    // contract creation, another chain.
    assert_eq!(dev.send(&tx(USDC, 0), &[0x23, 0xb8, 0x72, 0xdd, 0, 0], 0), Refuse(UnknownCall));
    assert_eq!(dev.send(&tx(USDC, MILLI_ETH), &pay_usdc, 0), Refuse(EthWithCall));
    assert_eq!(dev.send(&Request::Eip7702, &[], 0), Refuse(Eip7702));
    assert_eq!(dev.send(&Request::Message, &[], 0), Refuse(Message));
    let deploy = Request::Tx { chain_id: SEPOLIA, to: None, value: 0, gas_limit: 21_000, max_fee_per_gas: GWEI };
    assert_eq!(dev.send(&deploy, &[0x60, 0x80], 0), Refuse(Creation));
    let mainnet = Request::Tx { chain_id: 1, to: Some(ALICE), value: MILLI_ETH, gas_limit: 21_000, max_fee_per_gas: GWEI };
    assert_eq!(dev.send(&mainnet, &[], 0), Refuse(ChainNotAllowed));

    // A restored older config locks the device.
    let locked = decide(&dev.cfg, &dev.whitelisted, &dev.spent, false, &tx(ALICE, MILLI_ETH), &[]);
    assert_eq!(locked, Refuse(ConfigLocked));

    // Nothing above, value or fees, went over the budget without a press.
    assert!(dev.within_budget());
}

#[test]
fn spam_cannot_beat_the_budget() {
    let mut dev = Device::new(config(true));
    // A host sends a thousand each of 1-wei payments, zero-value payments, zero-token
    // transfers and revokes: each costs at least a unit, and its fee is charged to ETH.
    let zero_usdc = erc20(TRANSFER, ALICE, 0);
    let revoke = erc20(APPROVE, STRANGER, 0);
    let spam: [(Request, &[u8], u128); 4] =
        [(tx(ALICE, 1), &[], 1), (tx(BOB, 0), &[], 0), (tx(USDC, 0), &zero_usdc, 0), (tx(USDC, 0), &revoke, 0)];
    let mut signed = 0;
    for (req, data, amount) in &spam {
        for _ in 0..1_000 {
            if let Decision::Sign { .. } = dev.send(req, data, *amount) {
                signed += 1;
            }
        }
    }
    // 50 ETH units at two units (value and fee) per payment, then nothing is left for fees.
    assert_eq!(signed, 25);
    assert!(dev.within_budget());
}

#[test]
fn fees_need_an_eth_budget() {
    let mut cfg = config(true);
    cfg.assets.swap(0, 1);
    cfg.n_assets = 1; // USDC only
    let mut dev = Device::new(cfg);
    let pay_usdc = erc20(TRANSFER, BOB, 1_000_000);
    assert_eq!(dev.send(&tx(USDC, 0), &pay_usdc, 0), Decision::NeedsButton(Reason::FeeTooHigh));
}

#[test]
fn button_disabled_refuses_instead_of_waiting() {
    let mut dev = Device::new(config(false));
    assert_eq!(dev.send(&tx(ALICE, 20 * MILLI_ETH), &[], 0), Decision::Refuse(Reason::AboveTxCap));
    assert_eq!(dev.send(&tx(COLD, 1_000 * MILLI_ETH), &[], 0), Decision::Refuse(Reason::ToWhitelisted));
    assert_eq!(dev.send(&tx(ALICE, MILLI_ETH), &[], MILLI_ETH), sign(0, 1));
}
