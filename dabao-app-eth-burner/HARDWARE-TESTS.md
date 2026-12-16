# Hardware tests on dabao: generic HID and the burner

The burner was first developed in the emulator (`cargo xtask dabao-emu`, where the app uses a TCP socket
instead of USB and a host file instead of the keystore). This file lists the checks on a real board and
their results. First board run: 2026-12-16, image built from this repository at 5b92972 and xous-core
`devcon8-workshop` (d1d4b9bc), on a new dabao.

**Keeping it current:**
- When a feature is added, add its hardware checks here.
- When a check passes on hardware, set its status to ✅ with the date and board revision.
- Record failures in the Notes column.

Status: ⬜ not run · ✅ pass · ❌ fail · ⚠️ pass with remarks

## 1. Image

Built in xous-core with this crate's device binary (see the [README](README.md)):

```sh
cargo xtask dabao <path>/eth-burner --feature usb-bao1x/generic-hid
```

| # | Check | Status | Notes |
|---|---|---|---|
| 1.1 | `loader.uf2`, `xous.uf2`, `apps.uf2` flash with the usual dabao procedure; the prebuilt `eth-burner` binary is in `apps.uf2` (xtask log: "PID 1: eth-burner") | ✅ 2026-12-16 | Copied the 3 files to the BAOCHIP drive of a new board, then PROG: boots into eth-burner (built from ethereum-app 5b92972) |
| 1.2 | Boot log on the DUART: no panics; keystore, USB and `eth-burner` start | ⬜ | No USB-serial adapter yet |

## 2. USB (`usb-bao1x/generic-hid`)

| # | Check | How | Status | Notes |
|---|---|---|---|---|
| 2.1 | Default composite | Without `generic-hid`: the board still enumerates as "Dabao" with keyboard, FIDO and CDC serial; console works | ⬜ | |
| 2.2 | Generic HID enumeration | With `generic-hid`: one interface, product "Dabao HID", VID 0x1d50 / PID 0x6197, release 2.00. `lsusb -v` shows a single HID interface with usage page 0xFF00 and 64-byte IN/OUT interrupt endpoints | ⚠️ 2026-12-16 | macOS ioreg/hidapi: "Dabao HID", 0x1d50/0x6197, bcdDevice 2.00, one interface, usage page 0xFF00. Endpoint sizes not inspected (no lsusb) |
| 2.3 | Host access | `hidapi` opens the device (Linux may need a udev rule for hidraw) | ✅ 2026-12-16 | macOS, hidapi 0.16, no driver or permission needed |
| 2.4 | Report path | 64-byte OUT reports reach the app and IN reports reach the host, both directions, many times in a row | ✅ 2026-12-16 | 100 get-address round trips in a row, 80 ms each, all the same answer |
| 2.5 | Re-plug | Unplug and replug while idle: the device re-enumerates and the app keeps working | ✅ 2026-12-16 | Unplugged and replugged (power cycle): re-enumerates as Dabao HID and answers at once |

## 3. Ethereum burner (`eth-burner`)

No screen: watch the serial console (PB14 TX / PB13 RX, header pins 15 and 16, 1 Mbaud). The host client is [`tools/eth_client.py`](tools/eth_client.py).

| # | Check | How | Status | Notes |
|---|---|---|---|---|
| 3.1 | First boot | Console: "new burner seed created and stored", then "burner address m/44'/60'/0'/0/0: 0x…" | ⚠️ 2026-12-16 | No console: get-address answers, so a seed was created; the log lines themselves not seen |
| 3.2 | Persistence | Power-cycle: "burner seed loaded", same address | ⚠️ 2026-12-16 | Power cycle: same address 0xA6C2…9Fb0 over HID; the "burner seed loaded" line not seen (no console) |
| 3.3 | Different chips / fresh slots | Two boards (or after erasing app slots 132..133) give different addresses | ⬜ | One board only |
| 3.4 | USB | `eth_client.py --hid get-version` → 0.1.0; `get-address` → the boot address, at once | ✅ 2026-12-16 | 0.1.0 and 0xA6C2F822039eE89d73Ed3D643eC3b9Bdfe099Fb0, each in about 0.1 s |
| 3.5 | Signing | `sign-tx`, `sign-typed-data mail`, `sign-message 'Hello'`, each with `--expect <boot address>`: answered at once, signer recovered | ✅ 2026-12-16 | Before a policy: all three refused with error 6 "no policy set" (expected). With a policy (4.4): payments signed and every signature recovered to the device address; messages refused by the policy |
| 3.6 | Wrong key | `sign-tx --address 0xA27DF20E6579aC472481F0Ea918165d24bFb713b` → error 2 "address mismatch" | ✅ 2026-12-16 | error 2 "address mismatch: not this device's key" |
| 3.7 | Keystore errors | Console has no "keystore read/write" error at boot (the app slots are open to apps on dabao) | ⚠️ 2026-12-16 | No console; keystore slot write/read and the one-way counter read (epoch 0) work |
| 3.8 | Speed | Time of the first boot's seed creation + BIP-39 (2048 PBKDF2 rounds) before "burner address"; time of a sign request | ⚠️ 2026-12-16 | get-address 80 ms; first-boot seed creation time not measured (no console) |

## 4. Spending policy on the board (eth-burner with `policy-core`)

The policy session (`tools/e2e_policy.py --hid`) needs a board on which no policy and no whitelisted address
were ever set: those can't be cleared. It is also the only way to drive the counters and the button, so
the counter and button checks are read from that session and from `get-policy` around it.

| # | Check | How | Status | Notes |
|---|---|---|---|---|
| 4.1 | Bootwait off | First boot turns bootwait (OWC 80) off ("bootwait was on: turned it off"); after a power cycle the board runs the signer at once, without the BAOCHIP drive; PROG while plugging in still gives the drive | ✅ 2026-12-16 | Power cycle: no BAOCHIP drive, the signer runs at once; PROG held while plugging in gives the drive. The log line not seen (no console) |
| 4.2 | Button on PB4 | Button between PB4 and GND (header pins 34 and 33): a short press approves a payment, a short press is refused for set-policy, a 3 s press is accepted; a press already held when the request arrives doesn't count | ✅ 2026-12-16 | 6 mm tactile switch on jumper wires to the PB4 and GND rows. 5 s holds accepted (4 times); a short press refused for set-policy; a press approves a payment above the cap; hands off, refused after 30.06 s. PROG on the board is not this button: pressing it resets the board |
| 4.3 | One-way counters | `get-policy` epoch goes 0 → 1 with set-policy; automatic payments raise the spent units, presses don't | ✅ 2026-12-16 | Epoch 0 → 1 → 2 with the two set-policy; 0.005 ETH charged 6 units; payments approved by a press not charged; refill back to [0, 0] |
| 4.4 | Policy session | `e2e_policy.py --hid` on a fresh board: all checks pass, every signature recovers to the device address | ⚠️ 2026-12-16 | All 30 checks passed (slot restore skipped, emulator only), but in three runs: PROG pressed by mistake (nothing written), then the set-policy long press missed its 30 s window after set-whitelisted. The rest ran with the script's own steps, waiting for Enter before each press; one accidental press during a hands-off step was rerun |
| 4.5 | Counters persist | Power cycle after 4.4: `get-policy` shows the same epoch, spent units and whitelisted address | ✅ 2026-12-16 | Power cycle after 4.4: epoch 2, spent [3, 49], whitelisted address, policy blob and device address unchanged |
| 4.6 | Counter speed | Time of an automatic payment (one counter increment) against get-address | ✅ 2026-12-16 | Automatic 0.01 ETH payment (11 increments + signature) 0.11-0.12 s, a request refused at once 0.08 s: at most about 4 ms per increment |

## Known emulator-only gaps

- The emulator has no USB: the burner uses a TCP socket instead, so section 2 and the HID side of section 3
  are never exercised before hardware.
- The burner's seed is in a host file in the emulator; the keystore slots and the chip TRNG only run on
  hardware (3.1-3.3, 3.7).
