# Universal Ethereum Signer

## This fork: a policy signer for Dabao, verified from policy to silicon

Built for the CrossBar Dabao hackathon. The starting point is [`dabao-app-eth-burner`](dabao-app-eth-burner/README.md): a screenless burner on the open-source Baochip-1x chip (Xous) that signed every request over USB HID without review.

**Goal.** The chip is open source, down to its hardware code, and we use that for two things. *Innovation:* a spending policy on the device, a better model than signing everything blind. *Security:* open source is the basis of security in the age of AI and formal verification. Anyone can check the stack instead of trusting it, as we did from the policy down to the silicon without being hardware experts. The key skill is thinking about properties and invariants. The chip properties are limited to those the signer relies on; deeper ones need hardware-design expertise.

**What we added.**

- [`policy-core`](policy-core/): a pure Rust policy (allowlists, per-transaction caps, budgets kept in the chip's one-way counters, a button on PB4 for soft overrides), wired into the burner.
- Lean proofs of the policy, on code translated from the Rust with Aeneas: [`policy-core/VERIFICATION.md`](policy-core/VERIFICATION.md).
- SymbiYosys checks of the chip's own RTL for what the signer relies on: [`chip-formal/fv-report.md`](chip-formal/fv-report.md).
- Summary of both: [`FORMAL-VERIFICATION.md`](FORMAL-VERIFICATION.md).

**Limits.**

- Never run on hardware yet, only in the emulator.
- The proofs trust Charon/Aeneas and Lean; each covers one request, and fees are not yet counted in the budget.
- Chip results are bounded (64 steps) or on reduced models.
- Xous's keystore gives app slots to any app that asks, so another installed app could read the seed.
- Physical attacks beyond the chip's own sensors are out of scope.

## The Universal Ethereum Signer

The Universal Ethereum Signer is a reference implementation for Ethereum hardware signers. 

This monorepo is opinionated towards Rust and feature rich ("Mb RAM class") embedded multi applications Operating Systems, reuse of existing well maintained libraries (such as [alloy](https://alloy.rs/)), and development fully driven by automatic programming.

## common-eth-signer 

This crate contains abstractions of the different Ethereum primitives needed for a wallet

It has no dependencies on the underlying Operating System

## keyos-app-eth-signer

An implementation of the signer for [Foundation](https://foundation.xyz/) Passport Prime for KeyOS

In this version the signer is airgapped using [ERC-4527](https://github.com/ethereum/ercs/blob/master/ERCS/erc-4527.md) QR codes and implements [Verifiable Signing](verifiable_signing/README.md) using [ERC-8213](https://erc8213.eth.limo/) - it has no dependencies whatsoever on any external data source.  

Future versions will implement different bearers and optionally [Clear Signing](https://clearsigning.org/), with additional third party dependencies

## dc34-app-eth-signer

An implementation of the signer for the [Xous microkernel](https://github.com/betrusted-io/xous-core) running of the [Def Con 34 badge](https://defcon.org/34b/) (baosec-lite)

In this version the signer is airgapped using [ERC-4527](https://github.com/ethereum/ercs/blob/master/ERCS/erc-4527.md) QR codes and implements [Verifiable Signing](verifiable_signing/README.md) using [ERC-8213](https://erc8213.eth.limo/) - it has no dependencies whatsoever on any external data source.  

Future versions will implement different bearers and optionally [Clear Signing](https://clearsigning.org/), with additional third party dependencies

## dabao-app-eth-burner

A burner signer for the [Xous microkernel](https://github.com/betrusted-io/xous-core) on a bare dabao (no screen): a random seed is created on the first boot from the chip TRNG, and every request received over USB HID goes through a spending policy: signed at once, after a button press, or refused. For test networks and small amounts only; see its [README](dabao-app-eth-burner/README.md)

## Security

See [SECURITY.md](SECURITY.md) for up to date information

At this time, this project has not yet been audited by a dedicated human. Use only with assets you can afford to lose.  
