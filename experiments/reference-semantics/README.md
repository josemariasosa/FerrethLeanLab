# Common reference semantics environment

Verification Expansion, Step 1. This isolated Lake package uses EVMLean and the
pre-generated Sail RV64D model with Lean 4.36.0. It imports and audits existing
theorems only. Its original source dependencies, the laboratory checkpoint,
and the extracted fixture are pinned in [PROVENANCE.json](PROVENANCE.json).
The original Jolt-QED options `pp.unicode.fun`, `--tstack=400000`,
`-fbracket-depth=500` and weak name linter configuration are retained.

The experiment uses a dedicated `.toolchains`, `.lake`, `.baseline` and
`.cache`. The root laboratory and its published Sail spike remain on Lean
4.37.1. There are no dependency edges from either Ferreth repository.

## Bootstrap and locked build

Run from this directory. Commands that acquire tooling or dependencies require
authorization and network access. Keep the existing Lean 4.37.1 installation
available for the isolated baseline.

```sh
env ELAN_HOME="$PWD/.toolchains" elan toolchain install leanprover/lean4:v4.36.0
python3 -B scripts/prepare_sources.py
(cd .baseline && lake --no-cache build Baseline > ../receipts/logs/baseline-build.log 2>&1)
python3 -B scripts/verify_audit.py baseline receipts/logs/baseline-build.log
```

The source preparation script reads the immutable Git commits and copies only
the required source files. Existing pinned Sail vendor checkouts can be used
as inputs; otherwise the script fetches pinned sources into the isolated
experiment. Its snapshots must satisfy the canonical tree digests.
The published original compiler bytes and all extracted artifact digests are
recorded in [receipts/source-inputs.json](receipts/source-inputs.json).

The recorded lock is the output of the initial resolution. To repeat that
resolution deliberately in an empty experimental package only, use:

```sh
env ELAN_HOME="$PWD/.toolchains" MATHLIB_NO_CACHE_ON_UPDATE=1 \
  lake --no-cache --keep-toolchain update
```

For locked use, keep the provided manifest and use `lake env lean --version`
to materialize the pinned dependencies, then verify the lock and checkouts.
Do not run `lake update` in locked reproduction. Set process-local environment
variables for the common-toolchain commands below (do not set the global
elan default):

```sh
export ELAN_HOME="$PWD/.toolchains"
export MATHLIB_NO_CACHE_ON_UPDATE=1
export MATHLIB_CACHE_DIR="$PWD/.cache/mathlib"
lake env lean --version
python3 -B scripts/verify_dependencies.py
```

The approved cache roots and official source are fixed in provenance. Explicitly
disable Mathlib's full-cache update hook. Clear any inherited custom Mathlib
cache URL/container/scope overrides before the following commands.

```sh
lake --no-cache build @mathlib/+Cache.Hashing @mathlib/cache
lake env lean --run scripts/CacheInventory.lean \
  Batteries Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.BitVec \
  Mathlib.Data.Finmap Mathlib.Data.Multiset.Sort Mathlib.Data.Nat.Log \
  Mathlib.Data.Vector.Basic Mathlib.Tactic.Ring > receipts/logs/cache-inventory.log
python3 -B scripts/cache_preflight.py head
python3 -B scripts/budget_run.py lake --no-cache exe cache get- \
  --repo=leanprover-community/mathlib4 --cache-from=master \
  Batteries Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.BitVec \
  Mathlib.Data.Finmap Mathlib.Data.Multiset.Sort Mathlib.Data.Nat.Log \
  Mathlib.Data.Vector.Basic Mathlib.Tactic.Ring
python3 -B scripts/cache_preflight.py pilot
python3 -B scripts/budget_run.py lake --no-cache exe cache get \
  --repo=leanprover-community/mathlib4 --cache-from=master \
  Batteries Mathlib.Algebra.Order.Floor.Ring Mathlib.Data.BitVec \
  Mathlib.Data.Finmap Mathlib.Data.Multiset.Sort Mathlib.Data.Nat.Log \
  Mathlib.Data.Vector.Basic Mathlib.Tactic.Ring
lake --no-cache --no-build build +Batteries +Mathlib.Algebra.Order.Floor.Ring \
  +Mathlib.Data.BitVec +Mathlib.Data.Finmap +Mathlib.Data.Multiset.Sort \
  +Mathlib.Data.Nat.Log +Mathlib.Data.Vector.Basic +Mathlib.Tactic.Ring
python3 -B scripts/budget_run.py lake --no-cache build \
  +Ethereum.Theory.OpcodeLemmas ReferenceSemantics > receipts/logs/common-build.log 2>&1
python3 -B scripts/verify_audit.py target receipts/logs/common-build.log
python3 -B scripts/test_audit_gate.py
python3 -B scripts/prepare_sources.py --verify-sources
python3 -B scripts/verify_dependencies.py
python3 -B scripts/cache_preflight.py verify
python3 -B scripts/prepare_sources.py --verify-isolation
```

Missing cache objects or unsuccessful freshness checks block the build. Do not
fall back to building all of Mathlib. The preflight estimates the expansion
peak before extraction; the budget runner interrupts a process group when
sampled project disk usage reaches the 20 GiB ceiling.

## Fresh reproduction

```sh
python3 -B scripts/reproduce.py
```

This requires an accepted common build, the locked manifest, pristine source
inputs and the exact verified cache archives. It creates a fresh
`.reproduction` directory, copies Git checkouts preserving symlinks and modes,
excludes all existing build products, verifies the dependency lock, and
rebuilds the same focused import closure. The verified compressed Mathlib
archives are reused without installing a different toolchain or resolving
dependencies. The independently emitted audit must match the first common
build and the original statement ledger.

The script refuses to overwrite an existing reproduction directory. A failed
attempt may be retained under an ignored directory for diagnosis.

## Audit and trust boundary

[AuditCommon.lean](AuditCommon.lean) queries the elaborated declaration types
and axiom dependencies. The [declaration inventory](audit/declarations.json)
covers every explicit theorem in the five published proof modules, including
private lemmas, and 33 local definitions/structures. EVMLean's `step_not`
is added in the common build. The canonical serialized types preserve universe
levels, binder information, bound-variable indices, constants, projections and
literals while discarding binder names and source metadata. Definition values
are compared as well for local non-inductive definitions. The immutable
source snapshots also preserve all fields of the local assumptions structure.

The fail-closed gate verifies the manifest against source, compares hashes
with [the baseline](audit/statements.json), checks every expected declaration
exactly once, and restricts hard-gated axioms to the [policy](audit/axiom-policy.json).
The original `not_as_xor` demonstration is observational-only. The verifier
also rejects a `sorryAx` anywhere in the audited declarations.

Mathlib cache objects come exclusively from the official upstream master
container for the pinned source closure. Cache keys and SHA-256 archives are
recorded in [receipts/cache-archives.json](receipts/cache-archives.json).
This trusts upstream CI, cache distribution, Lean's import mechanism and the
correspondence between cached objects and sources. Imported axiom metadata
can be produced by the upstream cache; this checkpoint does not independently
recheck all cached Mathlib proofs.

See [VALIDATION.md](VALIDATION.md) for the checkpoint results.

