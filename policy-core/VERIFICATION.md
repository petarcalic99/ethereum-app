# policy-core: formal verification report

## Summary

`policy-core` decides, for every request the laptop sends, whether the Dabao signs it, waits for the button, or refuses. It is the part of the signer that holds the money rules, so we checked it against the twelve properties in the personal wiki (`policy-signer-properties/design/function-properties.md`). Properties 2–12 are proven in Lean. Property 1 is checked by a test.

**Why Lean with Aeneas.** Charon extracts the compiler's MIR of the Rust crate, and Aeneas translates it into Lean functions. The proofs are therefore about the code that runs on the chip, not a hand-written model of it. In the translation every function returns `ok v` or fails, and a failure means a panic or an overflow. So a theorem of the form `decide … = ok d` also proves that the code doesn't crash on that input. Only decoding is proven not to crash for every input (property 2); the theorems about `decide` cover the cases they state. Lean checks every step of every proof. The Rust is kept in the subset Aeneas handles: `while` loops, checked arithmetic and no slices inside structs.

**How to check.** Run `lean/translate.sh`. It regenerates the Lean from the Rust and builds the proofs. It fails on any `sorry` and on any axiom beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). The proofs are in `lean/Basics.lean` (helpers), `lean/Decoding.lean` (2–3) and `lean/Proofs.lean` (4–12).

**Trusted.** Trusted without proof: Charon and Aeneas (the translation), Lean's kernel, and what runs after MIR (rustc, LLVM and the chip).

## Properties

1. **The function table is well formed.** Test: `tests/function_table.rs`. Each id is checked against keccak-256 of its signature, which Lean can't compute without a keccak implementation.
2. **Decoding never crashes.** `classify_never_fails`, `classify_total`. No assumptions.
3. **Decoding accepts only exact calls.** `exact_calls_only`, `selectors_differ`. An accepted call has no ETH, exactly 68 bytes, the table's id, zero padding, and an address and amount read from fixed bytes; the amount is pinned exactly as big-endian.
4. **Charging is exact and splitting doesn't lower it.** `charge_spec`, `charge_covers_amount`, `charge_monotone`, `charge_split`. The last three apply when a charge is returned. Too many units to count gives no charge, and the request is refused as `Oversized`. Only the amount is charged, not the fee: a zero-amount transfer to a listed recipient is signed without a press for 0 units, so repeated ones spend fees (each up to `max_fee`) outside the budget. A fix is in progress.
5. **An outdated config locks the device.** `outdated_config_locks`. Proven for `epoch_ok = false`. Comparing the config with its one-way counter to compute `epoch_ok` happens in the burner and is outside this proof.
6. **Some requests are always refused.** `non_payment_requests_refused`, `other_chain_refused`, `fee_overflow_refused`, `rejected_calls_refused`. Which kind a request is (message, EIP-7702, no chain id, value too large) is decided by the burner's parser, outside this proof.
7. **An automatic signature means every rule held.** `auto_sign_all_rules`, plus the converse `all_rules_auto_sign`. Together they say exactly when the device signs without a press, with the exact units charged. Recording the charge in the counters is the burner's job.
8. **More spending never helps.** `more_spending_never_helps`. A signature after spending more is also a signature, with the same charge, after spending less. `spent` (counter minus baseline) is computed in the burner.
9. **The button ceiling is hard.** `above_button_ceiling`. It gives the exact answer above the ceiling: nothing is signed there, except a payment to the whitelisted address after a press (property 10). The asset rule is the first one matching the token, so a config that lists a token twice would shadow the second rule; config validation should forbid duplicates.
10. **The whitelisted address is a narrow exception.** `above_button_ceiling`. Only a payment to it may wait for a press; it is refused if the fee is too high, and an approval to it is refused.
11. **Revoking an approval is always allowed.** `revoke_always_allowed`. This holds when the token has a rule and the fee is within its cap. With a higher fee it waits for a press, which the wiki wording leaves out.
12. **The button only covers soft rules.** `button_only_soft_rules`. A press is asked only when the button is enabled, and only for the five soft reasons.

## Out of scope

- **The burner around `policy-core`:** turning the RLP transaction into a `Request`, computing `epoch_ok` and `spent` from the one-way counters, charging after a signature, the button, and checking a config before it is stored (integration properties I1–I9). These are covered by the end-to-end tests (`e2e_policy.py`), not by proofs. Every proof is about a single request, so that spending stays within the budget over many requests rests on this unproven code.
- **The chip:** the one-way counters and key slots are checked separately with SymbiYosys (`chip-formal/`).
