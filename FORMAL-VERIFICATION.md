# Formal verification: the Dabao policy signer

The Dabao signer is a Rust policy (`policy-core`) running on the Baochip-1x chip. Both are open source: the signer's code and the chip's hardware code ([baochip-1x](https://github.com/baochip/baochip-1x), commit `750f0e8`). We used that to check them directly rather than trust their documentation, using formal tools that consider every possible input, not just the ones a test thinks of:

- **The policy** is proven in Lean, on code translated automatically from the real Rust. Details: [`policy-core/VERIFICATION.md`](policy-core/VERIFICATION.md).
- **The chip** is checked with SymbiYosys, directly on its hardware code (SystemVerilog). Details: [`chip-formal/fv-report.md`](chip-formal/fv-report.md).

The properties checked are the ones in the personal wiki (`policy-signer-properties/`): 12 for the policy, H1–H11 for the chip, plus H12–H13 added after a review.

## What is proven

**Policy: 11 of 12 properties proven, the last one tested.**

The policy is the signer's money logic. For every transaction the laptop sends, it decides whether the Dabao signs it on its own, waits for a button press, or refuses. It checks which token and function are called, who receives the money, the amount against a spending budget kept in the chip's one-way counters, the fee, and the config version. A bug here could sign a transaction the owner never allowed. With the Lean proofs, the decision code that runs on the device is shown to follow these rules for every possible input, and not to crash or overflow in every case a theorem describes (a no-crash proof for *every* input exists for decoding only). In particular, for every possible request:

- decoding never crashes, and accepts only exactly-formed payment and approval calls;
- the amount charged against the budget is exact, and splitting a payment never charges less.;
- the device signs without a button press **if and only if** every rule holds;
- nothing is signed above the button ceiling except a payment to the whitelisted address after a press, and the button can only override the five "soft" rules;
- an outdated config locks the device, and some requests (other chains, fee overflow, non-payments) are always refused.

The one tested property (the function table matches the keccak-256 hashes) needs keccak, which the Lean proofs don't include.

**Chip: what the signer relies on holds, within the limits below.**

The policy is only as safe as the chip underneath it. The chip must keep the budget counters honest, keep the seed in protected memory slots, resist glitching and probing, provide good random numbers for key generation, and recover if the software hangs. Rather than trust the datasheet, we checked these mechanisms in the chip's own hardware code. Most of them hold, several proven for all time. Where they don't, the checks show exactly where and why (the findings below).

| What the signer needs | Chip property | Result |
|---|---|---|
| The one-way counters holding the budget and config version only go up | H1, H2 | Holds for every input up to 64 steps (not yet for all time) |
| A refused key-slot access does nothing, and protected slots need a proven key | H3, H4 | Holds for data reads and writes up to 64 steps; **not for instruction fetches (F1)** |
| The live slot rules change only at boot or by an allowed rule write | H12 | **Fails (F6):** a refused rule write still changes them, until the next reboot |
| The seed's data slots follow their rules | H13 | Refused reads return zeros; **a write checked for one slot can land on another (F7)** |
| A voltage glitch resets the chip | H6 | **Proven for all time**, once the glitch reset is turned on (paranoid mode, see F3) |
| A stuck random-number source is caught and reported to software | H8, H9 | **Proven for all time** |
| A hung CPU is reset by the watchdog | H10 | **Proven for all time** |
| A cut tamper mesh raises the alarm | H11 | **Proven for all time** (on a 4 × 8 copy of the mesh, where the control registers are free inputs) |

## Findings

**None of the findings puts the signer at risk today.** They are improvements to the chip's quality, and points to document and be careful about in future firmware. Each is explained, with its severity and a fix, in the chip report.

| | Finding | Practical impact today | What to do |
|---|---|---|---|
| **F1** | The memory controller applies its slot rules to data accesses only, so a CPU *fetching code* from a key or data slot gets its contents. | **Low.** Exploiting it needs a malicious app on the device, and such an app can already read the seed through the keystore (see below). It becomes the main gap once Xous separates apps. | Xous: refuse executable mappings of the slot area. Future chip: apply slot rules to code fetches too. |
| **F2** | A key proven trusted in the crypto engine's secure mode stays trusted after secure mode ends. | **None for the signer:** its seed is in a data slot, which doesn't use trust. Possibly intended by the chip designers. | Ask the chip makers whether it is intended. |
| **F3** | Masking a single voltage sensor turns off the glitch reset for *all* sensors. | **Low:** nothing in Xous masks a single sensor. But the glitch reset is only on in "paranoid mode", which is off by default. | Turn on paranoid mode for the signer and check it at start. Never mask a single sensor. |
| **F4** | The crypto engine's memory access-error flag can never rise (dead logic). | **Low:** refused accesses are still blocked; software just never hears about them. | Don't rely on the flag. Fix in a future chip. |
| **F5** | The memory controller relies on the bus to send only valid addresses; an out-of-range address could write a counter. | **None:** the real bus never sends one. | Hardening for a future chip. |
| **F6** | A rule write the memory controller refuses still changes the live slot rules, until the next reboot. | **Low.** Only the keystore can reach the seed's rule row, and it already reads the seed. Like F1, it becomes a main gap once Xous separates apps. | Xous: the keystore claims all of the controller's register pages and the key-slot rule rows. Future chip: apply only allowed rule writes (patch in the chip report). |
| **F7** | When bus transfers come back to back, a write checked for one slot can be committed to another. | **None today:** it needs write access to a slot (only the keystore has it), and a closed bus bridge that sends transfers that close together. | Future chip: hold the bus until a write is decided (same patch). |

**Found along the way (software, not chip):**

- **The keystore gives app slots to any app that asks.** It checks only a fixed, public guard value, not which app is calling (`xous-core/services/keystore/.../server.rs:173`). Any installed app could read the signer's seed. This is the most practical point here, limited by the fact that installing an app needs a signed image and the owner's button press (the signer keeps bootwait off for that reason).
- **Counters are only correct at the default memory clock settings.** Xous never changes them; firmware should keep them and could check them at boot.
- **Policy config:** a config that lists the same token twice silently ignores the second rule. Config validation should reject duplicates.

## Gaps

- **Policy:** the proofs trust the Rust-to-Lean translation (Charon, Aeneas), Lean's kernel and the compiler. The code around the policy (parsing the transaction, reading the counters, the button) is covered by end-to-end tests, not proofs. Each proof is about one request: that spending stays within the budget across requests also relies on the firmware charging the counters for each signature, which is not proven.
- **Chip:** H1–H4 are checked for 64 steps, not proven for all time. Closed parts of the chip (the memory cells, the analog sensors) are modelled as "anything can happen", and the memory is trusted to return what it stores. The full-size tamper mesh was too large for the tools. Except for H6 and H9, the checks use synchronous resets, while the chip's are asynchronous. H3's read half and H4 for reads largely restate the chip's own logic. The seed's data slots (`0x603E`) have no property of their own.
- **Between the two:** the CPU, Xous and the signer's firmware are not formally checked. Where a finding depended on them (F1, F3), the code was read by hand.
- **Physical attacks** beyond what the chip's own sensors detect (side channels, laser fault injection) are out of scope.
