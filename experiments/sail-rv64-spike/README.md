# Isolated Sail RV64 Research Spike (`SailRv64Spike`)

Exploratory, self-contained Lean 4 subproject inside `FerrethLeanLab` evaluating
whether the pre-generated Sail RISC-V RV64D Lean model (`LeanRV64D` from
`LayerZero-Labs/jolt-qed` + `rems-project/lean-sail`) can decode and verify
actual RV64 machine-code words extracted from Ferreth's `EVM NOT` fragment.

## Isolation Contract

- **Not a production dependency**: neither `ferreth` nor the root
  `FerrethLeanLab/lakefile.toml` depends on Sail or on this directory.
- **No Mathlib**: this subproject imports only `FerrethLeanLab` (for the
  Strategy A0 extracted fixture `FerrethLeanLab.Extracted.NotImage`),
  `vendor/lean-sail`, and `vendor/jolt-qed`.
- **Single toolchain**: builds on `leanprover/lean4:v4.37.1` (matching root
  `FerrethLeanLab/lean-toolchain`), with zero extra `elan` toolchains.
- **Reproducible vendoring**: `vendor/`, `.lake/`, and `lake-manifest.json` are
  gitignored and reconstructed deterministically from `PROVENANCE.toml` via
  `scripts/fetch_sail_model.py`.

## Reproduction

From the `FerrethLeanLab` repository root (with a sibling `../ferreth` checkout
at the pinned Strategy A0 revision for `--check` of extraction):

```bash
# 1. Verify Strategy A0 extraction fixture (requires sibling ../ferreth checkout)
python3 scripts/extract_not.py --check

# 2. Fetch pinned Sail runtime + LeanRV64D model and verify canonical tree SHA-256
python3 experiments/sail-rv64-spike/scripts/fetch_sail_model.py
python3 experiments/sail-rv64-spike/scripts/fetch_sail_model.py --check

# 3. Build the isolated spike (prints axioms for all main theorems)
lake --dir experiments/sail-rv64-spike build
```

Exact upstream repositories, commits, patches, and canonical tree SHA-256
digests are pinned in [`PROVENANCE.toml`](PROVENANCE.toml).

## Sail Memory Model Compatibility with Ferreth

Primary-source inspection of `vendor/jolt-qed/LeanRV64D/` and
`vendor/lean-sail/Sail/ConcurrencyInterfaceV1.lean` confirms compatibility with
Ferreth's ADR-001 guest memory ABI across all four required axes:

1. **Stack address range (`[0x8010_1000, 0x8010_9000)` inside `[0x8000_0000, 0xc000_0000)` DRAM)**:
   - `pma_regions` is an architectural register (`Register.pma_regions`) checked
     by `pmaCheck` via `matching_pma`. Configuring `[ferrethDramPma]` with
     `base = 0x8000_0000#64`, `size = 0x4000_0000#64` (readable/writable/executable)
     covers Ferreth's entire 1 GiB DRAM and aligns with Jolt's RAM base.
   - `pmpCheck` returns `none` immediately (`sys_pmp_count == 0`).
   - Under `cur_privilege = .Machine` and `mstatus.MPRV = 0#1`, `effectivePrivilege`
     returns `.Machine`, `translationMode .Machine` returns `SATPMode.Bare`
     (without reading `satp`), and `translateAddr` maps virtual addresses
     identically to physical addresses.
   - MMIO ranges do not collide: CLINT (`[0x0200_0000, 0x020c_0000)`) is strictly
     below `0x8000_0000`, and HTIF is disabled when `htif_tohost_base = some none`.
2. **Alignment**:
   - `plat_enable_misaligned_access = false`, requiring 8-byte alignment for `LD`/`SD`.
   - Ferreth's ADR-001 stack invariant (`s0 = 0x8010_1000`,
     `s0 + 32 ≤ s1 ≤ 0x8010_9000`, `32 | (s1 - s0)`) guarantees `s1 - 32` is
     8-byte (and 32-byte) aligned, so `access_causes_misaligned_exception = false`
     and `split_misaligned` produces a single 8-byte memory operation (`(1, 8)`).
3. **Little-endian representation**:
   - `SequentialState.mem : Std.ExtHashMap Nat (BitVec 8)` is byte-addressed.
   - `readBytes 8 base` reads `mem[base .. base+7]` and concatenates
     `b7 ++ b6 ++ ... ++ b0` (little-endian).
   - `writeBytes base v` writes `(base + i, v.extractLsb' (8 * i) 8)` for
     `i ∈ 0..7` and leaves every address outside `[base, base + 8)` unchanged.
   - This matches Ferreth's `encode_evm_word`/`decode_evm_word` and `ferrum-rv`.
4. **`LD` / `SD` decoding and execution**:
   - Both `LOAD` (`0x03`) and `STORE` (`0x23`) appear in `encdec_backwards`
     before the second extension guard, so `ext_decode` reduces purely on
     `0xfe04b283#32` (`ld t0, -32(s1)`) and `0xfe54b023#32` (`sd t0, -32(s1)`).
   - `execute_LOAD` and `execute_STORE` flow through Sail's full `vmem_read` /
     `vmem_write` → `translateAddr` → `phys_access_check` (`pmpCheck` + `pmaCheck`)
     → MMIO check → `readBytes` / `writeBytes` pipeline.

## Proven Theorems

All theorems below are checked by Lean's kernel using only standard axioms
`[propext, Classical.choice, Quot.sound]` (no `sorry`, no `native_decide`, no
`bv_decide` / `Lean.ofReduceBool`):

- **`SailRv64Spike/XoriSpike.lean`** (preserved single-instruction spike on
  `NotImage.bodyWords[1] = 0xfff2c293#32`, `xori t0, t0, -1`):
  - `decode_extracted_xori`
  - `execute_extracted_xori`
  - `decode_and_execute_extracted_xori`
- **`SailRv64Spike/LimbNotTriplet.lean`** (extracted 1-limb `LD → XORI → SD`
  triplet on `NotImage.bodyWords[0..2] = [0xfe04b283#32, 0xfff2c293#32, 0xfe54b023#32]`):
  - `decode_extracted_ld`, `decode_extracted_sd`
  - `execute_extracted_ld`, `execute_extracted_sd`
  - `extracted_ld_xori_sd_limb_not`: under `LimbTripletAssumptions s s1 limb0`,
    sequentially running Sail's `ext_decode` + `execute` on all three extracted
    words retires with `RETIRE_SUCCESS`, transforms the 64-bit little-endian
    limb at `[s1 - 32, s1 - 24)` from `limb0` to `~~~limb0`, preserves every
    byte outside `[s1 - 32, s1 - 24)`, sets `x5` (`t0`) to `~~~limb0`, and
    preserves every other register (`r ≠ Register.x5`).

## Explicit Scope Boundary: Instruction Fetching and PC Advancement

**Instruction fetching (`fetch`) and PC advancement (`PC → nextPC = PC + 4`)
are NOT included in `XoriSpike` or `LimbNotTriplet`.**

- Each theorem takes the concrete 32-bit instruction word(s) directly from
  `FerrethLeanLab.Extracted.NotImage.bodyWords` and invokes Sail's `ext_decode`
  followed by `execute`.
- Sail's `execute_LOAD`, `execute_ITYPE`, and `execute_STORE` do not fetch
  instruction bytes from memory and do not mutate `Register.PC` or
  `Register.nextPC`; those live one layer higher in `LeanRV64D/Step.lean`
  (`try_step` / `run_hart_active`), which performs an instruction-fetch memory
  read at `PC` (`MemoryAccessType.InstructionFetch`), checks executable PMA
  permissions, advances `nextPC := PC + 4`, decodes, executes, and commits
  `PC := nextPC` (plus `minstret` / interrupt checks).
- Including `try_step` in a future iteration is straightforward on top of the
  memory lemmas already proved here, and would additionally require:
  1. Assuming the extracted `NotImage` bytes are mapped in `s.mem` at
     `[pc, pc + 12)` within executable DRAM (`[0x8000_0000, 0xc000_0000)`) and
     disjoint from the stack limb `[s1 - 32, s1 - 24)` (true in Ferreth's
     memory layout where code sits at `0x8000_0000` and the stack sits at
     `[0x8010_1000, 0x8010_9000)`).
  2. Assuming no pending interrupts (`dispatchInterrupt = none`), `PC` 4-byte
     aligned, and `mstatus`/`mip`/`mie` configured accordingly.
