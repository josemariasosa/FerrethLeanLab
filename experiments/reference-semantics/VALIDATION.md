# Verification Expansion, Step 1 — validation report

**Result** — PASS (ready for maintainer acceptance).  
**Date** — 27 December 2026.

## Common environment

The isolated package built on Lean 4.36.0
(`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Darwin arm64) with EVMLean
`771bd5b`, Mathlib `fc4f59e`, Sail v8 `1e5b216` and the generated
Jolt-QED model `40b42a1`. The original Jolt-QED build options were preserved.
All eleven dependency URLs, commits and Git tree identities were verified
against the resolved manifest. See [provenance](PROVENANCE.json) and
[dependency receipt](receipts/dependencies.json).

No local compatibility patch was required. All five original proof modules
were rebuilt from the published source under both Lean 4.37.1 and Lean 4.36.0.

## Gate results

| Check | Result |
|---|---|
| Isolated 4.37.1 baseline source rebuild | PASS, 177 Lake jobs |
| Original mathematical and Sail modules on 4.36.0 | PASS, 166 jobs |
| Targeted cache readiness (`--no-build`) | PASS, 2,234 jobs up-to-date |
| EVMLean `Ethereum.Theory.OpcodeLemmas` and common integration module | PASS, 2,520 jobs |
| Direct `lake env lean ReferenceSemantics.lean` | PASS |
| Canonical declaration/type and definition comparison | PASS, 87 original declarations |
| Fail-closed transitive axiom audit | PASS, 54 hard-gated theorems |
| Existing NotImage structural theorems | PASS, all 16 |
| Audit verifier self-tests | PASS, 7 cases |
| Fresh locked-manifest reproduction | PASS, 2,520 jobs |
| Original environments' before/after digests | PASS, 866 files |
| Source snapshots, external checkouts and artifact/cache integrity | PASS |

The theorem audit allows only `propext`, `Classical.choice` and
`Quot.sound` in the hard-gated dependency sets. `Ethereum.EVM.step_not`,
`not_expansion_equiv`, `not_as_xor_lemma`, both main Sail results, the
named private helpers and all structural fixture theorems pass. The
observational `not_as_xor` experiment retains its pre-existing generated
native axiom `not_as_xor._native.bv_decide.ax_1_5` under both toolchains.
It is outside the hard-gated theorem set.

The canonical audit includes 54 original theorem statements (one
observational), 33 definition/structure declarations and the upstream
`step_not` theorem. The 88 declaration records match in the common build,
direct audit and locked reproduction. All 87 original statement/definition
hashes match the isolated 4.37.1 baseline. No new equivalence theorem was
created.

## Resource and reproduction evidence

| Measure | Observed |
|---|---:|
| Targeted cache objects | 1,110 |
| Exact compressed bytes (HEAD and archive verification) | 84,875,826 |
| Expansion pilot | 23 archives |
| Estimated peak from pilot | 7,754,245,045 bytes |
| Final sampled peak experiment allocation | 7,074,615,296 bytes |
| Approved hard ceiling | 21,474,836,480 bytes (20 GiB) |

Only the targeted official upstream cache was fetched. The cache hook was
disabled during resolution, and preflight checked that the selected cache
roots were up-to-date before either EVMLean build. There was no full Mathlib
download or compilation. The small cache utility and one of its Batteries
helper modules were built from source for inventory/acquisition.

The fresh reproduction copied pristine Git checkouts with symlinks preserved,
excluding their build directories, used the exact recorded lock and verified
compressed cache, and rebuilt the local proofs and both reference model
closures. The locked manifest SHA-256 is
`b5082b0a5583d562a6034b1744781d0d564d486d04e0905fc349c6fdd7fcf6c6`.
It did not run `lake update` or download additional cache objects. The
reproduction's audit matches the first build exactly.

## Isolation and provenance

The existing root laboratory and original Sail experiment still reference Lean
4.37.1. Hash inventories of their original build products, configurations,
sources, vendor inputs and published artifacts matched before and after the
experiment. The original laboratory HEAD remains `e3380e6`. Ferreth and
ferrum-rv HEADs match the recorded pre-experiment HEADs; no operations wrote
to either repository. An unrelated untracked Ferreth bitácora entry was
observed during the final check and left untouched.

The fixture source and entire extracted artifact set match the published
checkpoint. All generated RV64D and Sail runtime sources satisfy their
published canonical digests. The sparse model and local proof snapshot
remain immutable. The toolchain release archive digest in provenance is the
published release metadata; installed tool executable digests are in the
validation receipt.

## Recorded recoverable issues and limitations

- The first snapshot hash check used string sorting in place of the
  published path-component sort. Correcting the verifier reproduced the
  published canonical digest.
- The initial audit helper attempted to stringify a universe metavariable ID
  using an unavailable instance. Its serializer now emits a forbidden
  metavariable tag, rejected by the fail-closed verifier. The baseline proof
  sources had already compiled successfully.
- The disk monitor encountered an atomic cache temporary-file rename.
  A bounded retry was added; download resumed and the complete archive
  inventory was verified.
- The first locked reproduction caught a copied documentation symlink
  whose file mode had changed in the copied dependency. The fresh copy
  was retried preserving symlinks; all dependency checks and the build
  succeeded. The failed scratch directory is ignored.
- EVMLean emits upstream module-system and linter/deprecation warnings.
  The cache utility linker reports an absent optional library search
  directory. These warnings did not require any changes to external
  sources, project semantics or theorem statements.

The trusted Mathlib cache boundary remains as documented in the README.
This compatibility checkpoint relies on the pinned official upstream cache
and Lean's import and axiom-collection mechanism. Neither source-to-target
refinement nor EVM/Sail specification correctness is established here.

## Deliverables and replay

- [Validation receipt](receipts/validation.json)
- [Locked reproduction](receipts/reproduction.json)
- [Target axiom and statement audit](receipts/target-audit.json)
- [Baseline theorem and definition hashes](audit/statements.json)
- [Published source and artifact digests](receipts/source-inputs.json)
- [Exact compressed cache objects and SHA-256 digests](receipts/cache-archives.json)
- [Isolation before](receipts/isolation-before.json) and
  [isolation after](receipts/isolation-after.json)

Raw command logs are retained locally in `receipts/logs/` (ignored).
Their SHA-256 digests are in the validation receipt. A reviewer can rerun
`python3 -B scripts/final_verify.py` to check the gate against the retained
artifacts and logs. The [README](README.md) includes the separate dependency
bootstrap and locked replay procedure.

**Publication** — Pending maintainer acceptance. No commits or pushes were
performed. The original checkpoint and both external semantic models have
been preserved.

