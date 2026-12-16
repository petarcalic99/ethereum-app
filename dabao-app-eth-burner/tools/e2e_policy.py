#!/usr/bin/env python3
"""End-to-end test of the policy signer in the hosted Xous emulator.

Starts the emulator (kernel, ticktimer, log, names and the signer) on a fresh
seed, counters and slots, then plays the demo session over the TCP port, with
button presses on the emulated button. Every signature is checked to recover to
the device's address.

Needs the emulator built: `../../run-emu.sh` once, or the cargo builds it runs.

`--hid` plays the same session on a freshly flashed Dabao over USB HID (no
policy and no whitelisted address yet): you press the button on PB4 when asked,
and it waits the real 30 s. The slot-restore rollback case is skipped, since
slots can't be dumped and restored over USB.
"""
import argparse, contextlib, io, json, os, shutil, socket, subprocess, sys, tempfile, threading, time
from argparse import Namespace

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import eth_client as ec  # noqa: E402
from press import press  # noqa: E402

XOUS = os.path.join(HERE, "../../../xous-core/target/release")
APP = os.path.join(HERE, "../target/release/eth-burner")
PORT, BUTTON = 7680, 7681
TIMEOUT_S = 5  # button timeout in the emulator (30 s on the device)

SEPOLIA, MILLI = 11155111, 10**15
USDC, ALICE, BOB, DEX, COLD, STRANGER = ("0x" + b * 20 for b in ("1c", "a1", "b0", "de", "c0", "66"))
# Fees are charged to the ETH budget: at 20 gwei, 1 unit for a plain transfer (21k gas),
# 2 for a token call (60k gas).
POLICY = {
    "chain_id": SEPOLIA, "max_fee": 2 * MILLI, "button_enabled": True,
    "assets": [  # cap 10 units, budget 50, ceiling 100
        {"token": None, "unit": MILLI, "per_tx_cap": 10 * MILLI, "budget_units": 50, "button_cap": 100 * MILLI},
        {"token": USDC, "unit": 10**6, "per_tx_cap": 10 * 10**6, "budget_units": 50, "button_cap": 100 * 10**6},
    ],
    "recipients": [ALICE, BOB], "spenders": [DEX],
}
TRANSFER, APPROVE = "a9059cbb", "095ea7b3"


def erc20(selector, dest, amount):
    return "0x" + selector + "00" * 12 + dest[2:] + amount.to_bytes(32, "big").hex()


class Device:
    hid = False

    def __init__(self, tmp):
        self.slots = os.path.join(tmp, "slots.bin")
        env = dict(os.environ, ETH_BURNER_SEED=self.slots, ETH_BURNER_COUNTERS=os.path.join(tmp, "counters.bin"),
                   ETH_BURNER_PORT=str(PORT), ETH_BURNER_BUTTON_PORT=str(BUTTON),
                   ETH_BURNER_BUTTON_TIMEOUT_MS=str(TIMEOUT_S * 1000))
        bins = [os.path.join(XOUS, b) for b in ("xous-kernel", "xous-ticktimer", "xous-log", "xous-names")]
        self.log = open(os.path.join(tmp, "emulator.log"), "w")
        self.proc = subprocess.Popen(bins + [APP], env=env, stdout=self.log, stderr=subprocess.STDOUT)
        for _ in range(100):
            try:
                self.t = ec.TcpTransport(f"127.0.0.1:{PORT}")
                break
            except OSError:
                time.sleep(0.1)
        else:
            raise SystemExit("emulator did not start")
        self.address = self.quiet(ec.request, self.t, {1: 1, 2: ec.keypath("m/44'/60'/0'/0/0")})[3]

    def stop(self):
        self.proc.kill()
        self.proc.wait()

    @staticmethod
    def quiet(f, *args):
        with contextlib.redirect_stdout(io.StringIO()):
            return f(*args)

    def note(self, text):
        pass

    def call(self, f, *args, press_s=None):
        """Run a request; with `press_s`, press the button that long while it waits."""
        if press_s is None:
            return self.quiet(f, *args)
        th = threading.Thread(target=lambda: (time.sleep(0.3), press(press_s, BUTTON)))
        th.start()
        try:
            return self.quiet(f, *args)
        finally:
            th.join()

    def command(self, msg, press_s=None):
        return self.call(ec.request, self.t, msg, press_s=press_s)

    def tx(self, to, value=0, data="", fee_gwei=20, legacy=False, press_s=None):
        a = Namespace(legacy=legacy, chain_id=SEPOLIA, nonce=0, gas=60000 if data else 21000, to=to, value_wei=value,
                      data=data, path="m/44'/60'/0'/0/0", address=None, expect=self.address, max_fee_gwei=fee_gwei)
        return self.call(ec.sign_tx, self.t, a, press_s=press_s)

    def policy(self):
        return self.command({1: 5})


class Board(Device):
    """The Dabao over USB HID; a person presses the button when asked."""
    hid = True

    def __init__(self):
        self.t = ec.HidTransport()
        self.address = self.quiet(ec.request, self.t, {1: 1, 2: ec.keypath("m/44'/60'/0'/0/0")})[3]

    def stop(self):
        pass

    def note(self, text):
        print(f"  >> {text}", flush=True)

    def call(self, f, *args, press_s=None):
        if press_s is not None:
            self.note("hold the button 3 s" if press_s >= LONG else "press the button now")
        global elapsed
        start = time.monotonic()
        try:
            return self.quiet(f, *args)
        finally:
            elapsed = f" ({time.monotonic() - start:.2f} s)"


SHORT, LONG = 0.1, 3.5
checks = 0
elapsed = ""  # time of the last request, on the board


def signed(r, what):
    global checks
    assert r is not None, f"{what}: expected a signature, got {ec.LAST_ERROR}"
    checks += 1
    print(f"  signed    {what}{elapsed}")


def refused(r, code, reason, what):
    global checks
    assert r is None and ec.LAST_ERROR is not None, f"{what}: expected error {code}, got a signature"
    got_code, msg = ec.LAST_ERROR
    assert got_code == code and reason in msg, f"{what}: expected {code} {reason!r}, got {ec.LAST_ERROR}"
    checks += 1
    print(f"  {ec.ERRORS[code]:<9} {what}: {msg}{elapsed}")


def main():
    ap = argparse.ArgumentParser(description="end-to-end policy session, in the emulator or on the board")
    ap.add_argument("--hid", action="store_true", help="run on the board over USB HID, pressing by hand")
    if ap.parse_args().hid:
        print("board over USB HID: button on PB4, 30 s timeout")
        run(Board(), None)
        print(f"all {checks} checks passed")
        return
    tmp = tempfile.mkdtemp(prefix="policy-e2e-")
    dev = Device(tmp)
    try:
        run(dev, tmp)
    finally:
        dev.stop()
    shutil.rmtree(tmp)
    print(f"all {checks} checks passed")


def run(d, tmp):
    print("setup")
    e0 = d.policy()[8]
    refused(d.tx(ALICE, MILLI), 6, "no policy set", "a payment before any policy")
    signed(d.command({1: 6, 10: ec.hexarg(COLD)}, press_s=LONG), "set-whitelisted, long press")
    refused(d.command({1: 6, 10: ec.hexarg(STRANGER)}), 2, "already set", "a second set-whitelisted")
    blob = ec.policy_blob(POLICY)
    d.note("a short press only: it then waits for the timeout")
    refused(d.command({1: 3, 7: blob}, press_s=SHORT), 1, "no long press", "set-policy with a short press")
    signed(d.command({1: 3, 7: blob}, press_s=LONG), "set-policy, long press")
    p = d.policy()
    assert (p[8], p[11], p[9], p[10], ec.policy_json(p[7])) == (e0 + 1, False, [0, 0], ec.hexarg(COLD), POLICY), p

    print("payments")
    signed(d.tx(ALICE, 5 * MILLI, legacy=True), "0.005 ETH to a listed recipient (legacy tx): 5 units and 1 for the fee")
    d.note("don't press: this one waits for the timeout")
    refused(d.tx(ALICE, 20 * MILLI), 1, "AboveTxCap", "0.02 ETH, nobody presses")
    signed(d.tx(ALICE, 20 * MILLI, press_s=SHORT), "0.02 ETH with a press")
    refused(d.tx(ALICE, 200 * MILLI, press_s=SHORT), 7, "AboveButtonCap", "0.2 ETH, even with a press")
    for _ in range(3):
        signed(d.tx(BOB, 10 * MILLI), "0.01 ETH")
    signed(d.tx(USDC, data=erc20(TRANSFER, BOB, 7 * 10**6)), "7 USDC transfer, its fee charged to ETH")
    assert d.policy()[9] == [41, 7], "presses are not charged, automatic payments and their fees are"
    d.note("don't press: this one waits for the timeout")
    refused(d.tx(BOB, 10 * MILLI), 1, "BudgetExhausted", "0.01 ETH: 10 units and the fee don't fit in the 9 left")
    d.note("don't press: this one waits for the timeout")
    refused(d.tx(STRANGER, MILLI), 1, "RecipientNotAllowed", "0.001 ETH to an unknown address")

    print("refused whatever happens")
    refused(d.tx(USDC, data=erc20(APPROVE, DEX, 2**256 - 1), press_s=SHORT), 7, "Oversized", "unlimited approve")
    refused(d.tx(USDC, data="0x23b872dd" + "00" * 96, press_s=SHORT), 7, "UnknownCall", "transferFrom")
    m = Namespace(arg="hello", path="m/44'/60'/0'/0/0", address=None, expect=None)
    refused(d.call(ec.sign_message, d.t, m, press_s=SHORT), 7, "Message", "EIP-191 message")
    m.arg = "mail"
    refused(d.call(ec.sign_typed_data, d.t, m, press_s=SHORT), 7, "Message", "EIP-712 typed data")

    print("whitelisted address")
    signed(d.tx(COLD, 1000 * MILLI, press_s=SHORT), "1 ETH to the whitelisted address with a press")
    refused(d.tx(COLD, 1000 * MILLI, fee_gwei=1000, press_s=SHORT), 7, "FeeTooHigh", "the same with a 0.021 ETH fee")

    print("refill and config change")
    signed(d.command({1: 4}, press_s=LONG), "refill-budget, long press")
    assert d.policy()[9] == [0, 0]
    signed(d.tx(BOB, 10 * MILLI), "0.01 ETH after the refill")
    signed(d.tx(USDC, data=erc20(TRANSFER, ALICE, 3 * 10**6)), "3 USDC")
    assert d.policy()[9] == [13, 3]
    old_slots = None if d.hid else open(d.slots, "rb").read()
    strict = dict(POLICY, button_enabled=False, assets=POLICY["assets"][::-1])
    signed(d.command({1: 3, 7: ec.policy_blob(strict)}, press_s=LONG), "set-policy: USDC first, button disabled")
    p = d.policy()
    assert (ec.policy_json(p[7]), p[9]) == (strict, [3, 13]), "spending follows the token, not the position"
    refused(d.tx(ALICE, 20 * MILLI), 7, "AboveTxCap", "0.02 ETH, refused at once")

    print("zero-value spam")
    spam = [d.tx(ALICE, 0) for _ in range(18)]
    signed(all(spam) or None, "18 zero-value payments: 1 unit and 1 fee unit each")
    refused(d.tx(ALICE, 0), 7, "BudgetExhausted", "a 19th: 49 of the 50 ETH units are used")
    refused(d.tx(USDC, data=erc20(TRANSFER, ALICE, 0)), 7, "BudgetExhausted", "a 0 USDC transfer: no room for its fee")
    refused(d.tx(USDC, data=erc20(APPROVE, STRANGER, 0)), 7, "BudgetExhausted", "a revoke: no room for its fee")
    assert d.policy()[9] == [3, 49]

    print("config rollback")
    if d.hid:
        p = d.policy()
        assert (p[8], p[11]) == (e0 + 2, False), p
        return print("  skipped   slot restore (emulator only)")
    open(d.slots, "wb").write(old_slots)  # an attacker restores the slots dumped before
    refused(d.tx(ALICE, MILLI), 7, "ConfigLocked", "0.001 ETH after restoring the older policy")
    p = d.policy()
    assert (p[8], p[11]) == (e0 + 2, True), p


if __name__ == "__main__":
    main()
