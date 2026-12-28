# Verification Expansion, Step 2A — UInt256–BitVec 256 Representation Bridge

**Baseline** — FerrethLeanLab `71d0163e6c10daf56d4b246dc4feacf823799236` (Step 1).  
**Environment** — Isolated Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) with unchanged pinned dependencies (`lake-manifest.json` SHA-256 `b5082b0a5583d562a6034b1744781d0d564d486d04e0905fc349c6fdd7fcf6c6`).  
**Module** — [`Bridge/UInt256BitVec.lean`](Bridge/UInt256BitVec.lean) (exported via [`Bridge.lean`](Bridge.lean), isolated `[[lean_lib]] name = "Bridge"` target in [`lakefile.toml`](lakefile.toml)).

## Scope and reuse

This module defines and verifies the formal representation bridge between
EVMLean's pinned `Ethereum.UInt256` (commit `771bd5b`) and Lean 4 core's
`BitVec 256`. It imports only `Ethereum.UInt256`, makes no changes to external
models or dependencies, and reuses EVMLean's upstream lemmas
`Ethereum.UInt256.toNat_ofNat_of_lt` and `Ethereum.UInt256.toNat_sub_ofNat_of_le`
alongside Lean core's `BitVec.toNat_ofNat`, `BitVec.toNat_not`, `BitVec.toNat_neg`,
and `BitVec.eq_of_toNat_eq`.

Audit enforcement reuses Step 1's strict axiom policy
([`audit/axiom-policy.json`](audit/axiom-policy.json)), canonical hashing,
dependency verifier, source-tree verifier, cache-archive verifier, isolation
inventory, and disk-budget runner.

## Definitions and theorem statements

Namespace: `FerrethLeanLab.Bridge.UInt256BitVec`.

### Conversions

- `toBitVec (x : Ethereum.UInt256) : BitVec 256 := BitVec.ofNat 256 x.toNat`
- `ofBitVec (x : BitVec 256) : Ethereum.UInt256 := Ethereum.UInt256.ofNat x.toNat`

### Universal bridge theorems

- `uint256_size_eq_pow : Ethereum.UInt256.size = 2 ^ 256`
- `toNat_toBitVec (x : Ethereum.UInt256) : (toBitVec x).toNat = x.toNat`
- `toNat_ofBitVec (x : BitVec 256) : (ofBitVec x).toNat = x.toNat`
- `ofBitVec_toBitVec (x : Ethereum.UInt256) : ofBitVec (toBitVec x) = x`  
  *(Round-trip `UInt256 → BitVec 256 → UInt256`)*
- `toBitVec_ofBitVec (x : BitVec 256) : toBitVec (ofBitVec x) = x`  
  *(Round-trip `BitVec 256 → UInt256 → BitVec 256`)*
- `toNat_lnot (x : Ethereum.UInt256) : (Ethereum.UInt256.lnot x).toNat = Ethereum.UInt256.size - 1 - x.toNat`
- `toBitVec_lnot (x : Ethereum.UInt256) : toBitVec (Ethereum.UInt256.lnot x) = ~~~(toBitVec x)`  
  *(Preservation of EVMLean's actual `Ethereum.UInt256.lnot`)*
- `ofBitVec_not (x : BitVec 256) : ofBitVec (~~~x) = Ethereum.UInt256.lnot (ofBitVec x)`
- `private ofNat_toNat (x : Ethereum.UInt256) : Ethereum.UInt256.ofNat x.toNat = x`

### Concrete counterexample (intentionally incorrect complement mapping)

- `counterexample_lnot_ne_neg_zero : toBitVec (Ethereum.UInt256.lnot (Ethereum.UInt256.ofNat 0)) ≠ -(toBitVec (Ethereum.UInt256.ofNat 0))`  
  *(At `x = 0`, `toBitVec (UInt256.lnot 0)` has value `2^256 - 1`, whereas `-(toBitVec 0)` has value `0`.)*
- `not_forall_toBitVec_lnot_eq_neg : ¬ (∀ x : Ethereum.UInt256, toBitVec (Ethereum.UInt256.lnot x) = -(toBitVec x))`

## Verification enforcement and axiom inventory

[`scripts/AuditBridge.lean`](scripts/AuditBridge.lean) and
[`scripts/verify_bridge_audit.py`](scripts/verify_bridge_audit.py) enforce an
explicitly constrained Step 2A boundary:

1. **Permitted Lake configuration:** Rejects any `lakefile.lean` shadow,
   symlinked configuration/source files, or deviation from the exact permitted
   Step 2A [`lakefile.toml`](lakefile.toml) (`--tstack=400000`,
   `pp.unicode.fun = true`, pinned `evmlean`/`mathlib`/`Sail`, unchanged Step 1
   libs, and isolated `Bridge` lib with no `srcDir`/`roots`/`globs`/option
   overrides).
2. **Complete local module and import inventory:** Enforces the exact local
   `.lean`/`.olean` files on disk (`Bridge.lean`, `Bridge/UInt256BitVec.lean`)
   and classifies every transitively imported module in `env.header.moduleNames`
   by its canonical `.olean` path (`local .lake/build/lib/lean`, pinned
   `.lake/packages`, or pinned `.toolchains`), rejecting any module resolved
   outside those roots, any unexpected local module, or any direct import other
   than `Bridge → {Bridge.UInt256BitVec, Init}` and
   `Bridge.UInt256BitVec → {Ethereum.UInt256, Init}`.
3. **Resolved compilation input binding:** Executes a fresh
   `lake --no-cache build Bridge` and fresh `lake env lean scripts/AuditBridge.lean`
   (refusing external logs on CLI) with a per-run nonce and pre/post TOCTOU
   input hashing. Cross-checks actual resolved source and `.olean` canonical
   paths and SHA-256 digests reported by Lean (`Lean.findLean`, `Lean.findOLean`,
   pure-Lean FIPS 180-4 SHA-256) against Lake's `.trace` compilation records
   (`synthetic: false`, compiled `.lean` path, options, `leanArgs`, imports,
   `.olean.hash`).
4. **Authoritative declaration, AST, and axiom validation:** Enumerates every
   `constNames` and `extraConstNames` entry from Lean's elaborated `moduleData`
   (zero regex discovery), validates every `Level`/`Expr` against a closed
   whitelist with binder-depth tracking, verifies exact structural ASTs for all
   core bridge obligations (`toBitVec`, `ofBitVec`, round-trips,
   `toBitVec_lnot`, `ofBitVec_not`, counterexample, and universal refutation),
   and checks `Lean.collectAxioms` against [`audit/axiom-policy.json`](audit/axiom-policy.json)
   on all 15 enumerated declarations:

| Declaration | Kind | Axioms |
|---|---|---|
| `toBitVec` | `definition` | *(none)* |
| `ofBitVec` | `definition` | `propext` |
| `uint256_size_eq_pow` | `theorem` | `propext` |
| `toNat_toBitVec` | `theorem` | `propext` |
| `toNat_ofBitVec` | `theorem` | `propext` |
| `ofBitVec_toBitVec` | `theorem` | `propext` |
| `toBitVec_ofBitVec` | `theorem` | `propext` |
| `private ofNat_toNat` | `theorem` | `propext` |
| `toNat_lnot` | `theorem` | `Classical.choice`, `Quot.sound`, `propext` |
| `toBitVec_lnot` | `theorem` | `Classical.choice`, `Quot.sound`, `propext` |
| `ofBitVec_not` | `theorem` | `Classical.choice`, `Quot.sound`, `propext` |
| `counterexample_lnot_ne_neg_zero` | `theorem` | `Classical.choice`, `Quot.sound`, `propext` |
| `not_forall_toBitVec_lnot_eq_neg` | `theorem` | `Classical.choice`, `Quot.sound`, `propext` |
| `toBitVec._boxed` | `compiler_extra` | *(none)* |
| `ofBitVec._boxed` | `compiler_extra` | *(none)* |

Machine-readable receipts and regression suite:
- Declaration, module, and import inventory: [`audit/step2a-declarations.json`](audit/step2a-declarations.json)
- Per-declaration hashes and axioms: [`receipts/step2a-bridge-audit.json`](receipts/step2a-bridge-audit.json)
- Validation summary: [`receipts/step2a-validation.json`](receipts/step2a-validation.json)
- Unit and end-to-end bypass regression suite (19 test methods): [`scripts/test_bridge_audit.py`](scripts/test_bridge_audit.py)

## Reproduction commands

Run from `experiments/reference-semantics/`:

```sh
python3 -B scripts/verify_bridge_audit.py
python3 -B scripts/test_bridge_audit.py -v
```

## Trusted verification boundary

This Step 2A gate is deliberately scoped to this fixed package and relies on
the following explicit trust assumptions:

- **Verification code and policies:** [`scripts/verify_bridge_audit.py`](scripts/verify_bridge_audit.py),
  [`scripts/AuditBridge.lean`](scripts/AuditBridge.lean),
  [`audit/step2a-declarations.json`](audit/step2a-declarations.json),
  [`audit/axiom-policy.json`](audit/axiom-policy.json), and the reused Step 1
  helper scripts (`prepare_sources.py`, `verify_dependencies.py`,
  `cache_preflight.py`, `budget_run.py`, `verify_audit.py`) are part of the
  trusted computing base and must be reviewed directly.
- **Lean, Lake, and host runtime:** Trusts the pinned Lean 4.36.0 kernel,
  elaborator, `Lean.collectAxioms`, Lake's build and `.trace` recording, and
  the host Python/OS execution environment.
- **Upstream cache and models:** Inherits Step 1's trust boundary for the
  pinned official upstream Mathlib cache (`leanprover-community/mathlib4`
  master container) and EVMLean's pinned `Ethereum.UInt256` definitions
  (`771bd5b`). Cached Mathlib proofs are not independently recompiled or
  rechecked.
- **Non-adversarial host assumption:** TOCTOU pre/post hashing and per-run
  nonces detect accidental or stale evidence reuse, not a concurrent attacker
  with write access to the host filesystem during execution.

## Limitations and remaining obligations

- **No EVM opcode step proof (Step 2B):** Does not connect
  `Ethereum.EVM.step_not` to a four-limb `BitVec 64` expansion or to Sail RV64D
  execution.
- **No source-to-target state relation:** EVM stack/memory/gas state and
  Ferreth's RV64 guest-ABI memory/register layout are not yet related.
- **Single operation covered:** Only conversions, round-trips, and
  `Ethereum.UInt256.lnot` preservation are proved here.
- **Step 1 isolation note:** All 866 original Lean 4.37.1 files match the Step 1
  digest (`74e5472eb11e3ab64267d7f52968419161a5127abc7593762a66354dc8d2829f`)
  and all Step 1 audit, dependency, source-tree, cache, and build gates remain
  passing. Running Step 1's `final_verify.py` verbatim compares Git `HEAD`
  against pre-publication `isolation-before.json` (`e3380e6` / `d43c895`),
  which reflects the published Step 1 commits (`71d0163` / `720e02b`) rather
  than any modification to the preserved 4.37.1 environments.
