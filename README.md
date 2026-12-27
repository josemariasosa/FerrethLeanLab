# FerrethLeanLab

Experimental Lean 4 research laboratory for investigating formal verification of
Ferreth's EVM-to-RV64 instruction expansions.

> **Research status:** Exploratory laboratory only. Neither `ferreth` nor the
> root `FerrethLeanLab` Lake package adopts Sail or a production formal
> verification architecture. No complete EVM opcode or compiler correctness
> theorem has been established here.

## Toolchain

Pinned in [`lean-toolchain`](lean-toolchain) and
[`experiments/sail-rv64-spike/lean-toolchain`](experiments/sail-rv64-spike/lean-toolchain):

```text
leanprover/lean4:v4.37.1
```

## Contents

### 1. Initial Mathematical Equivalence Theorems

- [`FerrethLeanLab/FirstTheorem.lean`](FerrethLeanLab/FirstTheorem.lean) —
  64-bit bitwise `NOT` as `XOR` with all-ones (`not_as_xor` via `bv_decide`,
  and `not_as_xor_lemma` over arbitrary width `w` using `BitVec.xor_allOnes`).
- [`FerrethLeanLab/NotExpansion.lean`](FerrethLeanLab/NotExpansion.lean) —
  256-bit `evmNot` over four concatenated 64-bit limbs equals four independent
  64-bit `rv64Not` (`x ^^^ allOnes`) operations (`not_expansion_equiv`, standard
  Lean axioms only).

### 2. Strategy A0 — Reproducible Extraction Pipeline (`NOT`, `0x19`)

Extracts the actual emitted RV64 machine-code bytes for EVM `NOT` (`0x19`)
through `ferreth_compiler`'s public API (`compile_evm_bytecode`), verifies
SHA-256 digests and slice boundaries, cross-checks all 52 decoded instructions
against an independent RV64 disassembler
(`llvm-objdump --triple=riscv64 -d -M no-aliases --no-print-imm-hex`), and
generates [`FerrethLeanLab/Extracted/NotImage.lean`](FerrethLeanLab/Extracted/NotImage.lean)
directly from the extracted binary without manual transcription.

- Extractor crate: [`tools/extract-not/`](tools/extract-not/Cargo.toml)
  (expects a sibling `../ferreth` checkout at pinned commit
  `6da2664192920d01cc35aeadbcbb697e19521b6c`).
- Driver and verifier: [`scripts/extract_not.py`](scripts/extract_not.py).
- Generated artifacts in [`artifacts/not/`](artifacts/not/):
  - `not.bin` — Full verified RV64 image (52 words / 208 bytes).
  - `not_fragment.bin` — Complete `NOT` fragment slice (words `0..23`, 92 bytes).
  - `not_body.bin` — Straight-line computational body slice (words `9..21`, 48 bytes).
  - `not.elf` — Minimal ELF64 RISC-V container carrying `not.bin` verbatim in `.text` at `0x80000000`.
  - `not.ferreth.asm` — Ferreth's reported assembly for cross-checking.
  - `not.llvm-objdump.txt` — Independent `llvm-objdump` RV64 disassembly.
  - `not.disasm-crosscheck.json` — Machine-readable 52/52 disassembly cross-check report.
  - `not.manifest.json` — Compiler HEAD, PCs, slice bounds, and SHA-256 digests.

### 3. Isolated Sail RV64 Research Spike (`experiments/sail-rv64-spike/`)

Self-contained subproject evaluating the pre-generated Sail RISC-V RV64D Lean
model (`LeanRV64D` from `LayerZero-Labs/jolt-qed` + `rems-project/lean-sail`)
against actual extracted machine-code words from `NotImage.bodyWords`.

- [`experiments/sail-rv64-spike/README.md`](experiments/sail-rv64-spike/README.md) —
  Isolation contract, Sail memory-model compatibility analysis, and explicit
  instruction-fetch / PC-advancement scope boundary.
- [`experiments/sail-rv64-spike/PROVENANCE.toml`](experiments/sail-rv64-spike/PROVENANCE.toml) —
  Pinned upstream repositories, commits, Sail compiler version, patches, and
  canonical tree SHA-256 digests.
- [`experiments/sail-rv64-spike/scripts/fetch_sail_model.py`](experiments/sail-rv64-spike/scripts/fetch_sail_model.py) —
  Deterministically fetches and verifies `vendor/lean-sail` and `vendor/jolt-qed`
  (gitignored).
- [`experiments/sail-rv64-spike/SailRv64Spike/XoriSpike.lean`](experiments/sail-rv64-spike/SailRv64Spike/XoriSpike.lean) —
  Sail `ext_decode` + `execute` theorem on extracted `bodyWords[1]` (`xori t0, t0, -1`).
- [`experiments/sail-rv64-spike/SailRv64Spike/LimbNotTriplet.lean`](experiments/sail-rv64-spike/SailRv64Spike/LimbNotTriplet.lean) —
  Sail `ext_decode` + `execute` equivalence theorem on extracted `bodyWords[0..2]`
  (`ld t0, -32(s1); xori t0, t0, -1; sd t0, -32(s1)`), proving one 64-bit
  little-endian stack limb is negated and all unrelated memory and registers
  (`r ≠ x5`) are preserved.

## Verification & Reproduction

From the `FerrethLeanLab` root:

```bash
# 1. Build root laboratory and check initial mathematical theorems
lake build
lake build FerrethLeanLab.NotExpansion FerrethLeanLab.FirstTheorem

# 2. Verify Strategy A0 extraction bit-for-bit (requires sibling ../ferreth checkout)
python3 scripts/extract_not.py --check

# 3. Fetch/verify pinned Sail vendor trees and build the isolated Sail spike
python3 experiments/sail-rv64-spike/scripts/fetch_sail_model.py
python3 experiments/sail-rv64-spike/scripts/fetch_sail_model.py --check
lake --dir experiments/sail-rv64-spike build
```
