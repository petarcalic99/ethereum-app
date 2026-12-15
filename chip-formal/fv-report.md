# Formal verification report: Baochip-1x security RTL

## Tools

The signer keeps its budget and config version in the chip's one-way counters and its keys in the chip's key slots, so we check the chip's open hardware code (baochip-1x, commit `750f0e8`) for the behaviour the signer relies on. The properties are the chip properties H1–H11 of the wiki page `policy-signer-properties/design/chip-properties.md`. We use **SymbiYosys**, an open-source formal tool for hardware: the rules are written in SystemVerilog next to the chip code, and a solver (bitwuzla, plus ABC's PDR engine) searches every possible input sequence for one that breaks a rule. Hardware has no functions to call: the whole chip steps on every clock tick, so every rule is an invariant, checked at every step.

Three kinds of run:

- **bmc:** every input sequence up to N steps. Always finishes; says nothing beyond N.
- **pdr:** tries to prove the rule for all time.
- **cover:** shows a scenario can actually happen, so a passing rule isn't passing just because nothing ever happens.

Run with `./run.sh <file>.sby <task>`, for example `./run.sh rrc_key.sby bmc`.

## Properties

| | Property | Result |
|---|---|---|
| **H1** | Counters only go up: outside the wipe, only a counter update loads or writes a counter row, and the value it loads is the value read back + 1. | Holds for every input up to 64 steps; no failure in 378 PDR steps, but no proof for all time |
| **H2a** | An update stays on its own counter: an update reads before it loads or writes, and loads and writes the same row it read. | Same as H1 |
| **H2b** | The boot loader and the normal bus never drive the memory at the same time. | **Proven for all time** |
| **H3** | A refused key-slot access does nothing: a refused read hands the bus zeros, and a refused write never reaches the memory. | Holds for every input up to 64 steps (`rrc_key.sby`) |
| **H4** | A key slot that has an owner and is linked to key k can be used only while trust bit k is set (slots 0 and 1 are exempt). | Holds for data reads and writes up to 64 steps; **fails for instruction fetches** (step 25, finding) |
| **H5** | When the crypto engine leaves secure mode, every proven key is forgotten. | **Fails at step 4** (expected finding, `sce_ts.sby`) |
| **H6** | With every voltage sensor's reset enabled, an alarm resets the chip; and masking one sensor leaves the others able to reset it. | First part **proven for all time**; second part **fails at step 8** (expected finding, `sensorc.sby`) |
| **H7** | Every memory access the crypto engine's check refuses raises the error flag. | **Fails at step 2** (expected finding); the flag is **proven never to rise**; a refused read **provably** returns zeros (`scedma_ac.sby`) |
| **H8** | A stuck noise source is caught: L+1 repeats of the previous random bit raise the health-test error, and it never rises otherwise. | **Proven for all time**, every L (`healthtest.sby`) |
| **H9** | The health-test error reaches software: after an error, the error count in the status register stays non-zero until software restarts the TRNG, or the overflow flag fires. | **Proven for all time** (`trng.sby`) |
| **H10** | A watchdog timeout resets the core: once the watchdog fires, the core reset holds until 2048 clocks after it lets go. | **Proven for all time** (`resetgen.sby`); the two wires into it checked by reading the code |
| **H11** | A cut tamper mesh raises the alarm: a tap point on a checked line that reads anything but the driven value raises the mesh interrupt, and the interrupt never rises otherwise. | **Proven for all time** on a 4 × 8 instance of the real module (`mesh.sby`) |

All covers are reached: a counter load (step 25), a counter write (41), a normal write (44), the boot loader reading (16), a refused key read (7), a refused key write (10), an allowed key write (12), a read of a trusted key slot (27), a trust bit set in secure mode (3), an alarm resetting the chip (10), a refused crypto memory read (2), a stuck noise source caught (6), two errors counted for software (9), the core held in reset by the watchdog (7) and a broken mesh line raising the alarm (4).

## The rules

- Files: `props/rrc_counter_props.sv` (H1, H2a), `props/rrc_boot_props` in the same file (H2b), and `props/rrc_env.sv` (the assumptions). They are attached to the chip code with `bind`, so the chip code is not edited.
- The rules watch the command port into the RRAM memory, which every memory access has to go through. A counter row is any row at `0x603D_A000`–`0x603D_BFFF`.
- H2a uses two helper registers that remember whether the current update has read yet, and which row it read: the hardware version of a ghost variable.
- H3 (`props/rrc_key_props.sv`): the controller decides whether to refuse a write when it leaves idle, so a helper register keeps that decision and the rule checks it whenever a load or write reaches a key-slot row (`0x603F_xxxx`). The slot rules come from a closed lookup memory that is stubbed, so H3 holds for every possible rule table.
- H4 (same file): "needs trust" means the slot is a key slot with an owner, is not slot 0 or 1, and its linked trust bit is clear. Reads must then return zeros, and a write started in that state must never reach the memory. The trust bits are a free input here; where they come from is H5.
- H5 (`props/sce_ts_props.sv`, `sce_ts.sby`): a small standalone check of `sce_ts` (in `sce_sec.sv`), wired as `sce.sv:294` wires it and with the chip's 256 trust bits (`soc_coresub.sv:517`). Every input is free; the chip reset fires once at the start.
- H6 (`props/sensorc_props.sv`, `sensorc.sby`): bound into `sensorc`, which is the top module, so its register bus and the sensor inputs are free. Two helper registers carry "an alarm with every reset enabled" across the two clock edges the reset takes to come out. Only power-on resets this block (`secsub.sv:73`), so the masks survive the system reset the alarm causes (`sysctrl.sv:794`).
- H7 (`props/scedma_ac_props.sv`, `scedma_ac.sby`): a standalone check of `scedma_ac` with every input free (any rules, any requests on all 8 channels). "Refused" is read off the module's own outputs: a request that came in but was not passed on to memory.
- H8 (`props/healthtest_props.sv`, `healthtest.sby`): bound into `healthtest`, with the noise bits, their valid strobe and the run length L free, and the test enabled. A ghost counter counts valid samples in a row that repeat the previous one; the rules tie the error flag to that count in both directions.
- H9 (`props/trng_props.sv`, `trng.sby`): bound into `trng.sv` itself. Its analog entropy cells, random core and DMA channel are stubbed (`env/stubs_trng.sv`), so the health-test error is a free input. Ghost registers remember that an error rose and that the overflow flag fired since the last restart.
- H10 (`props/resetgen_props.sv`, `resetgen.sby`): the real `resetgen` from `sysctrl.sv`, built as the core reset generator is (5 inputs, 2048-cycle hold), with the watchdog on input 3. PDR could not get through the 2048-cycle counter, so the proof is by k-induction with two helper facts, which are checked too. The wiring around it is read from the code: `wdg_intf.wdgrst` is registered as `wdtresetn` (`soc_top.sv:519`) and feeds input 3 of the core reset generator (`sysctrl.sv:803`).
- H11 (`props/mesh_props.sv`, `mesh.sby`): bound into `mesh`. The mesh wires are a closed hard macro, so the script disconnects their model and every tap point reads a free value, as a cut or bridged wire would. Software has set the drive pattern and per-line checking before the check starts and leaves them alone. The chip's mesh is 64 lines × 32 taps; freeing all 2048 taps crashes yosys's SMT2 export, so the check runs on a 4 × 8 instance of the same module, whose lines are all built by one loop.

## Assumptions

- The RRAM memory itself, its SRAM buffer, the slot-rule lookup memory and the AXI bus bridge are closed, so they are replaced by stubs whose outputs are free. The memory is modelled only loosely: it answers "ready" only after a read and holds it for at least 2 RRAM clocks.
- The chip is in normal user mode (no test or self-test modes), and starts in the idle state left after boot.
- Clock settings as Xous uses them: the RRAM clock divider stays at its default (7), and the bus clock enable comes on at least once every 4 controller clocks.
- Hardware counter events are off, and the core reset stays released after start-up. Both are also checked turned on, to 64 steps, and pass (those scenario runs, like `shortready`, predate the bus write-data fix and were not rerun).
- The system bus sends the controller only addresses in its own window, `0x6000_0000`–`0x607F_FFFF` (the bus map in `daric_cfg_pkg.sv`).

## Gaps and findings

- **Fixed harness bug (H3):** the bus write data is declared `bit`, so the empty bridge stub held it at 0 and no write command could ever be sent; the covers showed it. The stub now drives it freely, and H1/H2 were rerun with the fix.
- **Note: the controller trusts the bus decoder for the top address bits.** Once write commands could carry data, H1 failed at step 10: a write command to `0x20BD_A400` lands on a counter row, because the row comes from address bits 21:10 while the "this is a counter" test looks at bits 23:16. The real bus never sends such an address (the RRAM window is 4 MB), so the checks now assume the bus window and H1/H2 pass again. It is a defence-in-depth gap, not a reachable bug.
- **Finding: key-slot rules ignore instruction fetches (H4).** `rrc.sv:717` applies every key-slot rule only to data accesses (`data_op`), and the code-region checks stop below `0x603D_A000`. So an instruction fetch from a key slot is never refused: the counterexample reads a slot with an owner and an untrusted key at step 25. Whether software can use it depends on the CPUs' own memory protection forbidding execution from `0x603F_xxxx`, which these checks don't cover.
- **Finding: trust outlives secure mode (H5).** The trust bits are reset only by the chip reset (`sce.sv:298`), not by the reset `sce_sec` raises when secure mode ends (`sce_sec.sv:83`). In the counterexample key 1 is proven in secure mode, the engine drops to normal mode, and the bit is still set: key slots linked to key 1 stay usable outside secure mode.
- **Finding: one masked sensor disables the whole tamper reset (H6).** `sensorc.sv` builds the reset as `cr_vdmask1 ? '1 : ~vdflag`, testing the 8-bit mask as one condition, so any mask bit set turns off the reset for every sensor. Software that masks one noisy sensor silently loses voltage-tamper reset on all of them.
- **Finding: the crypto memory-access error flag is dead logic (H7).** `scedma_ac.sv:60` computes the error from the request after it has already been masked (`chnloutreq.segrd & ~chnlac`, where `chnloutreq.segrd = segrd & chnlac`), so the flag can never rise; this is proven for all time. Refused accesses are still blocked and return zeros (also proven); software just never learns of them.
- **Note: the TRNG error is a count, not a sticky flag (H9).** Software sees the number of errors since the last restart (status bits 27:16), and an overflow flag after 4095 of them. An error that rises in the same cycle software restarts the TRNG is not counted. These checks don't cover whether the TRNG stops handing out random data after an error.
- **Note: the watchdog resets the core, not the whole chip (H10).** It feeds the core reset generator only; the system reset (and the RRAM controller's sysresetn-clocked state) is untouched.
- **Note: the tamper mesh only raises an interrupt (H11).** The mesh alarm goes to `irq8` (`secsub.sv:100`); unlike the voltage sensors it does not reset the chip, so the response is up to software. In an `MPW` build the mesh is left out and its interrupt tied to 0 (`secsub.sv:50`).
- **Note: the always-trusted key is 255, not 127.** `sce_ts` ties its top bit to 1, and the chip builds it with 256 bits, so key id 255 is always trusted; the wiki says 127.
- **No proof for all time for H1–H4.** (H2b, H6, H7b, H8, H9, H10 and H11 are proven for all time.) H1 and H2a have no failure in 378 PDR steps; H3 and H4 were checked to 64 steps. Failures that need a longer history are not ruled out. The controller goes back to idle after each update, so this seems unlikely, but it isn't proven.
- **"Old value" means what the memory returned.** The rules trust the closed memory to hand back the value it really stores.
- **A counter at its 256-bit maximum wraps to 0.** Not flagged; it would take 2^256 updates.
- **Finding: H2a depends on clock settings.** With a faster RRAM clock divider (`fastclock`, fails at step 18) or a bus clock enable that comes on too rarely (`slowbus`, fails at step 113), the controller can miss the memory's "ready" and write a value from an earlier read. Xous never changes the divider, so the signer is in the safe range.
- **Note:** a second hardware counter event during an update rewrites the address in use (`rrc.sv:542`). It matters only if event-driven counter updates are used; the signer doesn't use them.
