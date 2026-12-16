# Formal verification report: Baochip-1x security RTL

## Tools

The signer keeps its budget and config version in the chip's one-way counters and its keys in the chip's key slots, so we check the chip's open hardware code (baochip-1x, commit `750f0e8`) for the behaviour the signer relies on. The properties are the chip properties H1–H11 of the wiki page `policy-signer-properties/design/chip-properties.md`, plus H12 and H13, added after a review found a hole that the stubbed slot-rule table hid. We use **SymbiYosys**, an open-source formal tool for hardware: the rules are written in SystemVerilog next to the chip code, and a solver (bitwuzla, plus ABC's PDR engine) searches every possible input sequence for one that breaks a rule. Hardware has no functions to call: the whole chip steps on every clock tick, so every rule is an invariant, checked at every step.

Three kinds of run:

- **bmc:** every input sequence up to N steps. Always finishes; says nothing beyond N.
- **pdr:** tries to prove the rule for all time.
- **cover:** shows a scenario can actually happen, so a passing rule isn't passing just because nothing ever happens.

Run with `./run.sh <file>.sby <task>`, for example `./run.sh rrc_key.sby bmc`.

## Properties

| | Property | Result |
|---|---|---|
| **H1** | Counters only go up: outside the wipe, only a counter update loads or writes a counter row, and the value it loads is the value read back + 1. | Holds for every input up to 64 steps; no failure in 581 PDR steps, but no proof for all time |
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
| **H11** | A cut tamper mesh raises the alarm: a tap point on a checked line that reads anything but the driven value raises the mesh interrupt, and the interrupt never rises otherwise. | **Proven for all time** on a 4 × 8 instance of the real module (`mesh.sby`), whose control registers are free inputs |
| **H12** | The slot rules change only at boot or by an allowed rule write: a row of the live rule table changes only in the boot load, or through a rule write the controller allows, addressed to that row. | **Fails at step 12** (finding F6, `rrc_acl.sby`); holds up to 40 steps on the fixed code |
| **H13** | The data slots, where the seed lives, follow their rules: a refused read hands the bus zeros, and a slot whose rule has an owner and "CPU write disabled" is never written by a CPU. | **Fails at step 10** for writes (finding F7, `rrc_data.sby`); holds up to 40 steps on the fixed code |

All covers are reached: a normal write (step 10), a counter load (25), a counter write (41), the boot loader reading (16), a refused key read (7), a refused key write (10), an allowed key write (12), a read of a trusted key slot (27), a trust bit set in secure mode (3), an alarm resetting the chip (10), a refused crypto memory read (2), a stuck noise source caught (6), two errors counted for software (9), the core held in reset by the watchdog (7), a broken mesh line raising the alarm (4), a refused rule write (10), a rule changed by an allowed write (12), a refused write changing a rule (12) and clearing a slot's owner (12), a refused slot read allowed after a refused rule write (37), a refused data-slot read (7), an allowed CPU write to an owned data slot (12) and a program-only data write (30).

## Findings

Each finding is a place where the chip's code does not do what a property asks. Each comes with a concrete failing trace from the solver, or a proof that the flaw is always there.

### F1. Key and data slots can be read as code (H4)

- **Context:** The chip's memory has special slots for keys and secrets; the signer's seed is kept there. The memory controller checks every access against the slot's rules: which software owns it, and whether its key has been proven trusted.
- **Property:** a protected key slot can only be used while its key is proven trusted.
- **Finding:** the slot rules are applied only to data reads and writes. When a CPU fetches *instructions* from a slot, nothing is checked and the slot's contents are returned (`rrc.sv:717`). The same holds for the data slots at `0x603E_xxxx` (`rrc.sv:726`), where the keystore keeps the signer's seed.
- **What it breaks:** H4 for instruction fetches. The slot protection has a side door.
- **Is it reachable? Yes, checked by reading the code:**
  - *Chip:* the VexRiscv marks every instruction fetch as "not a data access" (`VexRiscv_CramSoC.v:7508`), and its fetch port is wired to the memory controller through the bus matrix (`bmxcore.sv:293`).
  - *Xous:* the whole RRAM, slots included, is listed as memory any program may map (`bao1x_peri.svd`, region `RERAM`), and the kernel's map call passes the "executable" flag through without checking it (`kernel/src/arch/riscv/mem.rs:86`).
- **In practice:** the chip's per-slot rules do not protect the signer's seed from another program running on the same device; only Xous could, and today it does not.
- **Severity:** high for the chip, low in practice today. On Dabao the keystore hands app slots to any app that asks (`keystore/.../server.rs:173`), so a malicious app could already get the seed without F1; it would also need a signed app and the owner's button press to get installed. Once the keystore checks which app is calling, the chip's slot rules become the last line of defence, and F1 lets any app get around them: it must be fixed before relying on that separation.
- **Fix:** in Xous, refuse executable mappings of the slot area (`0x603D_A000` and up); this works on chips already made. In a future chip, apply the slot rules to instruction fetches too (drop the `data_op` condition), or refuse every instruction fetch from the slot area.

### F2. Trust survives leaving secure mode (H5)

- **Context:** The crypto engine has a secure mode for sensitive work. While in it, software can prove that a key is trusted, which unlocks the memory slots linked to that key.
- **Property:** when the crypto engine leaves secure mode, every key it had proven trusted is forgotten. This comes from the wiki; no chip document we found says trust should end with secure mode.
- **Finding:** the trust bits are only cleared by a full chip reset (`sce.sv:298`), not by the reset that runs when secure mode ends (`sce_sec.sv:83`). In the trace, a key is proven trusted in secure mode, the engine drops back to normal mode, and the key is still trusted. The rest of the crypto engine *is* reset on leaving secure mode, so keeping trust looks like a deliberate choice: trust can still be withdrawn one key at a time by a failed proof in secure mode.
- **What it breaks:** H5, and through it the guarantee H4 gives: key slots linked to that key stay unlocked outside secure mode.
- **In practice:** code running in normal mode can keep using key slots unlocked during secure mode, until the next chip reset. The signer is not affected: it keeps its seed in a data slot (`0x603E`), whose rules don't use trust at all (`rrc.sv:723`).
- **Severity:** low, and possibly intended. It only matters if a future design keeps the signing key in a key slot unlocked through secure mode, and even then an attacker first needs their own code on the device.
- **Fix:** first ask the chip makers whether this is intended. If trust should end with secure mode, firmware resets the chip, or clears the trust bits another way, whenever the crypto engine leaves secure mode. In a future chip, wire the secure-mode-exit reset from `sce_sec` into `sce_ts`, so trust is cleared automatically.

### F3. Masking one voltage sensor turns all of them off (H6)

- **Context:** The chip has voltage sensors that catch glitching: an attacker briefly drops the supply voltage to make the chip skip an instruction. When a sensor fires, the chip can reset itself or just interrupt the software; a mask register picks which.
- **Property:** each voltage sensor can reset the chip on an alarm, and masking one sensor leaves the others working.
- **Finding:** the reset is built as "if any mask bit is set, no reset at all" (`sensorc.sv`). The 8 mask bits are tested as one switch, not one per sensor.
- **What it breaks:** the second half of H6. The first half is fine: with no mask bit set, an alarm always resets the chip (proven for all time).
- **In practice:** today this flaw doesn't bite. The mask starts with every bit set (`sensorc.sv:68`), so the reset is off by default. Boot0 turns it on only in "paranoid mode", an opt-in one-way counter, and then clears every bit (`hardening.rs:159`); nothing in Xous sets just one bit. Without paranoid mode, a glitch only raises an interrupt that software has to handle, which is a weaker defence against an attacker holding the device.
- **Severity:** low today, a trap for future firmware: anyone masking one noisy sensor would silently lose the glitch reset on all of them. The more practical point for the signer is to run with paranoid mode on. This is the only finding that needs no code on the device, just physical access.
- **Fix:** turn on paranoid mode for the signer (and check it at start, as it already does for bootwait), and never set a single mask bit. In a future chip, apply the mask per sensor (an alarm resets unless *its own* mask bit is set) instead of using the whole mask as one switch.

### F4. The crypto engine's access-error flag can never rise (H7)

- **Context:** The crypto engine reads and writes memory on its own. A checker sits in between, blocks the accesses it is not allowed to make, and should raise a flag so software knows.
- **Property:** every memory access the crypto engine's check refuses raises an error flag that software can see.
- **Finding:** the flag is computed from the request *after* the refused part has already been removed (`scedma_ac.sv:60`), so it is always 0. This is proven for all time.
- **What it breaks:** H7's reporting half. The protection itself works: a refused read is blocked and returns zeros (also proven for all time).
- **In practice:** no data leaks, but software is never told that the crypto engine tried to touch memory it should not. A misconfigured or attacked crypto program goes unnoticed.
- **Severity:** low. The memory is still protected; only the alarm is missing.
- **Fix:** firmware doesn't rely on this flag and checks the crypto engine's memory rules itself before starting a job. In a future chip, compute the flag from the request *before* the refused part is removed (`segrd & ~chnlac`).

### F5. The memory controller trusts the bus to send only valid addresses (H1)

- **Context:** Every memory access comes with an address. The controller uses it both to pick the memory row and to decide whether that row is a counter, which only a counter update may change.
- **Property:** only a counter update can change a counter.
- **Finding:** the controller picks the memory row from some address bits and decides "is this a counter?" from others. An address outside the memory's window can therefore write a counter row while being treated as a normal write. The solver found this at step 10.
- **What it breaks:** H1, but only for addresses the real bus never sends (the memory window is 4 MB, and the bus decoder routes only that window here). With the bus window assumed, H1 holds again.
- **In practice:** not reachable on the chip as built. It is a missing safety net: if the bus decoder were ever changed or faulted, counters would lose their protection.
- **Severity:** none in practice; a hardening point for a future chip.
- **Fix:** nothing needed for the signer. In a future chip, decide "is this a counter?" from the same address bits that pick the row, or refuse any address outside the memory's window.

### F6. A refused rule write still changes the live slot rules (H12)

- **Context:** Each key and data slot has a rule: which software owns it and what it may do. The rules are kept in the RRAM (`0x603D_C000`–`0x603D_FFFF`) and copied at boot into a small lookup memory, the rule table, which the memory controller checks on every slot access. Only the boot stages may change a rule: every other rule write is refused.
- **Property:** a rule in the live table changes only at boot, or through a rule write that the controller allows, to that rule's own row.
- **Finding:** the refusal only stops the write to the RRAM (`rrc.sv:853`). The copy into the live table (`rrc.sv:360-365`) happens for every rule write, allowed or not. In the trace, a refused rule write never starts an RRAM write, and two steps later the rule row is rewritten. A rule whose owner field is 0 turns every check off for its slot (`rrc.sv:717`, `rrc.sv:726`), and a refused write can set it: the solver clears a slot's owner at step 12, and shows a CPU read of a data slot that was refused being allowed after a refused rule write, same CPU and same address (step 37). Two side effects: since the controller stays ready after a refusal, the next bus transfer can move the update to another row (`rrc.sv:393`), and during the update a slot access is checked against whatever rule the table last returned (`rrc.sv:390-395`).
- **What it breaks:** H12, and through it every slot rule: the boot-only protection of the rules does not hold for the live copy the controller actually checks. The change lasts until the next reboot reloads the table, and leaves no trace in the RRAM.
- **Is it reachable? Today only by the keystore, checked by reading the code:**
  - *Chip:* the control register that enables rule writes has no lock (`rrc.sv:274`), and it repeats every 4 KiB across the controller's 64 KiB register window (`rrc.sv:1142` decodes 12 address bits, `daric_cfg_pkg.sv:55`).
  - *Xous:* once boot1 seals the core-user table, no Xous code runs as boot0 or boot1 (`bao1x-hal/src/coreuser.rs:119-170`), so every rule write from Xous is refused, and this flaw makes it count anyway. The keystore claims the first register page and the data-slot rule rows at start (`bao1x-hal/src/rram.rs:120-165`, `acram.rs:283-337`), and the kernel gives a page to whoever claims it first (`kernel/src/mem.rs:735-754`). The other 15 register pages and the key-slot rule rows are claimed by no one.
- **In practice:** the only process that can reach the seed's rule row is the keystore, which already reads the seed.
- **Severity:** high for the chip, low in practice today, like F1. It becomes the weak point as soon as Xous separates apps by slot rules: whoever holds a rule page could then switch off any slot's protection.
- **Fix:** in Xous, have the keystore claim all 16 register pages and the key-slot rule rows at start (or have the kernel refuse them to other processes), and check the seed slot's rule when it starts. In a future chip, copy a rule write into the live table only when it is allowed and no update is running, latch its row with the command, and hold the bus while the table is written (`env/rrc_fix.patch`; with it H12 holds up to 40 steps).

### F7. A write checked for one slot can land on another (H13)

- **Context:** For a slot write, the memory controller first checks the slot's rule, then starts the RRAM write.
- **Property:** a data slot whose rule has an owner and "CPU write disabled" is never written by a CPU.
- **Finding:** while it decides on a write, the controller still accepts the next bus transfer (`rrc.sv:582`), which replaces the address register on the same clock edge (`rrc.sv:541`). The check and the start decision were made for the first transfer, but the RRAM row comes from the address register (`rrc.sv:871-872`), which now holds the second transfer's address. In the trace, a write checked for an allowed slot (`0x603E_8070`) is committed to a slot whose rule forbids it (`0x603E_0070`).
- **What it breaks:** H13 for writes. Reads hold: a refused read hands the bus zeros.
- **Is it reachable? Not known:** only if the bus bridge ever starts a new transfer in the cycle right after a write. The bridge is a closed Arm block (stubbed here), so this could not be checked.
- **In practice:** it needs write access to some data slot, and on Dabao only the keystore has the slot pages.
- **Severity:** medium for the chip if the bridge does send transfers that close together; none in practice today.
- **Fix:** nothing in firmware beyond F6. In a future chip, hold the bus until a write is decided (part of `env/rrc_fix.patch`; with it H13 holds up to 40 steps).

### Smaller notes

- **Counters are only correct at the default memory clock settings (H2a).** With a faster memory clock divider (fails at step 18) or a bus clock enable that comes too rarely (step 71), the controller can miss the memory's "ready" signal and write a value from an earlier read, so a counter could go back. Xous never changes these settings; firmware should keep the defaults and ideally check them at boot. Not a security finding: code able to change them could already read the seed through the keystore.
- **The watchdog resets only the CPU core (H10).** The rest of the chip, including the memory controller, keeps running. Enough for a hung signer, but not a full chip reset.
- **The tamper mesh only raises an interrupt (H11).** Unlike the voltage sensors, a cut mesh does not reset the chip; software has to react. In an `MPW` build the mesh is left out entirely (`secsub.sv:50`).
- **The TRNG error is a count, not a sticky flag (H9).** Software sees how many errors happened since the last restart; an error in the exact cycle of a restart is not counted.
- **The always-trusted key is 255, not 127.** The wiki says 127; the chip has 256 trust bits with the top one fixed on.
- **A second hardware counter event during an update changes the address in use** (`rrc.sv:542`). With events on, H2a fails at step 12. The signer does not use these events.

## Gaps and assumptions

- **Not proven for all time:** H1–H4 are checked up to 64 steps (H1/H2a: no failure in 581 PDR steps either). A failure needing a longer history is unlikely but not ruled out.
- **Closed blocks are stubbed:** the memory, its buffer, the key-slot rule table (modelled for H12 and H13), the TRNG's analog parts and the bus bridge are closed, so their outputs are free. We trust the memory to return what it stores.
- **Operating assumptions:** normal user mode, the default memory clock settings (see the notes), only in-window bus addresses (see F5), counter events off.
- **Synchronous resets:** the chip's registers reset asynchronously (`posedge clk or negedge resetn`). H6 and H9 use the chip's own template and keep that. The memory-controller checks (H1–H4) use a copy with synchronous resets (`env/template.sv`): with the original, yosys turns the reset of one indexed row of the boot-loader array (`rrc.sv:156`) into thousands of logic loops and never reaches the solver. The single-clock checks (H5, H7, H8, H10, H11) get synchronous resets from SymbiYosys anyway. So for those, nothing a reset does between clock edges is checked, which matters most for H10.
- **Smaller models:** H11 runs on a 4 × 8 copy of the 64 × 32 mesh, because the full size crashes the tools. At that size the drive and check-enable registers don't exist (`SFRCNT(LC/32)` is 0), so they are free inputs, held still after setup. H5, H7 and H10 check one module on its own; the wires around H10 were checked by reading the code.
- **Rerun after a fix to the setup:** until commit `6eabea0`, our model of the memory controller left the bus write data stuck at 0, so every write in the checks wrote zero. That commit made it free and added the bus-window assumption (F5). Every H1, H2a and H2b run was redone since; the results hold, except the events-on scenario, which now fails (see the notes).
- **Weak checks:** H3's read half and H4 for reads largely restate the controller's own logic (`hrdata` is forced to zero on `key_access_error`, which already includes the trust test), so they add little beyond reading `rrc.sv`.
- **Could improve:** full-length proofs for H1–H4, the full-size mesh, and a fix in Xous for F1.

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
- H12 (`props/rrc_acl_props.sv`, `rrc_acl.sby`): the rule table is modelled (`env/acram_model.sv`) as a memory that keeps one row, at an address the solver picks and never changes, so the rule holds for every row; reads of other rows return anything. A helper register keeps the controller's verdict, and the row, for the rule write that starts each table update. The `bmc` and `cover` tasks add clean-bus assumptions (`props/rrc_clean_bus.sv`) so the traces show what plain software does: the write data stays still between clock edges, and the control register, the AXI attributes and the core-user ids don't change under a pending transfer. `raw_bmc` drops them and fails too (step 10). The `fixed_*` tasks run on `rrc.sv` with `env/rrc_fix.patch` applied (`run.sh` does it).
- H13 (`props/rrc_data_props.sv`, `rrc_data.sby`): the same model and assumptions. The rule is read from the modelled table itself, not from the controller's copy, so a stale or misdirected lookup shows up. `write_bmc` checks the commit command alone.
