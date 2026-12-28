# Verification Expansion, Step 2B — EVM NOT Source Semantics

**Result — Corrected verification gate PASS, pending independent re-review.**  
**Baseline —** FerrethLeanLab `662f48c27bb3573ae530ea5ce2f16f678f100878` (accepted Step 2A).  
**Environment —** Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), EVMLean `771bd5bfa1043f8bfec69bba2f6f4c71e12fdcc0`, unchanged locked manifest SHA-256 `b5082b0a5583d562a6034b1744781d0d564d486d04e0905fc349c6fdd7fcf6c6`.

## Source artifact and execution boundary

The Strategy A0 manifest [not.manifest.json](../../artifacts/not/not.manifest.json)
at published checkpoint `e3380e6dfad3b4014e378c13a3e918c31bd78fc2`
records `opcode = NOT`, `evm_bytecode_hex = 19`, and compiler revision
`6da2664192920d01cc35aeadbcbb697e19521b6c`. Its SHA-256 is
`285483efb2feb91643e1e72ed04aefb36af10f5bc6b9e4a93cf3715775238c66`.
The verifier checks the complete eight-file artifact set against both the
published checkpoint and the accepted Step 2B baseline, and matches every
hash against Step 1's [source-inputs receipt](receipts/source-inputs.json).

The verified manifest byte is materialized in
[A0NotArtifact.lean](SourceSemantics/A0NotArtifact.lean). The verifier
derives the expected Lean byte literal directly from the manifest hex and
checks the entire definition source for exact equality. Lean then proves
decoding through `Ethereum.EVM.decode`, which calls upstream
`Ethereum.EVM.parseInstr` for the byte at the program counter.

[Not.lean](SourceSemantics/Not.lean) instantiates `Ethereum.EVM.step_not`
under `Fork.cancun`. Its conclusion concerns
`Ethereum.EVM.Xstep` with the jump-destination array obtained by
`Ethereum.EVM.D_J` from the actual code. The input state is arbitrary
subject to these explicit preconditions.

- Its execution code equals the single-byte A0 artifact.
- Its program counter equals zero.
- Its stack consists of an arbitrary `UInt256` word and arbitrary tail.
- Gas available is at least 3.
- Total stack length is at most 1024.

These conditions satisfy the normal branches of the upstream opcode theorem.
The full returned state replaces the top word with `UInt256.lnot x`, preserves
the tail, deducts exactly 3 gas (since `Sat256.subNat` computes natural
subtraction and gas sufficiency holds), advances the PC from 0 to 1 and
increments `execLength` by one. `accountMap`, `substate`, the entire
`executionEnv`, `activeWords`, `memory`, `returnData` and `H_return`
retain their input values. The result is `.ok (state, none)`, with no halt
cause or output. The BitVec result uses the accepted Step 2A
`toBitVec_lnot` theorem on this actual successful stack, including the
representation of its unchanged tail.

## Exact declarations

All declarations below are in namespace `FerrethLeanLab.SourceSemantics`,
with `Ethereum` and `FerrethLeanLab.Bridge.UInt256BitVec` open in the
proof module.

```lean
def a0NotBytecode : ByteArray := ⟨#[0x19]⟩

theorem a0_not_decode :
    EVM.decode a0NotBytecode (UInt256.ofNat 0) = some (.NOT, none)

theorem a0_not_step (s : State) (x : UInt256) (tail : Stack UInt256)
    (hcode : s.executionEnv.code = a0NotBytecode)
    (hpc : s.machineState.pc = UInt256.ofNat 0)
    (hstack : s.machineState.stack = x :: tail)
    (hgas : 3 ≤ s.machineState.gasAvailable.toNat)
    (hsize : tail.length + 1 ≤ 1024) :
    EVM.Xstep (fork := Fork.cancun) (EVM.D_J s.executionEnv.code 0) s =
      .ok ({s with
        machineState.stack := UInt256.lnot x :: tail
        machineState.gasAvailable := s.machineState.gasAvailable.subNat 3
        machineState.pc := UInt256.ofNat 1
        machineState.execLength := s.machineState.execLength + 1}, none)

theorem a0_not_step_bitvec (s : State) (x : UInt256) (tail : Stack UInt256)
    (hcode : s.executionEnv.code = a0NotBytecode)
    (hpc : s.machineState.pc = UInt256.ofNat 0)
    (hstack : s.machineState.stack = x :: tail)
    (hgas : 3 ≤ s.machineState.gasAvailable.toNat)
    (hsize : tail.length + 1 ≤ 1024) :
    ∃ s' : State,
      EVM.Xstep (fork := Fork.cancun) (EVM.D_J s.executionEnv.code 0) s =
        .ok (s', none) ∧
      s'.machineState.stack.map toBitVec = ~~~(toBitVec x) :: tail.map toBitVec

theorem a0_not_step_negative_control :
    let s : State := { (default : State) with
      executionEnv.code := a0NotBytecode
      machineState.pc := UInt256.ofNat 0
      machineState.stack := [UInt256.ofNat 0]
      machineState.gasAvailable := 3 }
    ∀ s' : State,
      EVM.Xstep (fork := Fork.cancun) (EVM.D_J s.executionEnv.code 0) s =
        .ok (s', none) →
      s'.machineState.stack.map toBitVec ≠ [-(toBitVec (UInt256.ofNat 0))]
```

The negative control instantiates the universal successful-step theorem on
a concrete valid entry state with one zero operand and gas exactly 3. Its
proof obtains the actual successful result and uses the accepted Step 2A
counterexample to refute arithmetic negation of the bridged stack word.
At zero, bitwise complement yields the 256-bit all-ones word and arithmetic
negation yields zero.

## Versioned verification gate

Step 2B uses its own [Lake configuration](lakefile.step2b.toml), selected
explicitly with `lake -f lakefile.step2b.toml`, and a schema-version-2
[Step 2B inventory](audit/step2b-declarations.json). The original
`lakefile.toml`, `Bridge` sources, Step 2A inventory, Lean auditor and
published receipts are byte-identical to the accepted baseline. The shared
Python trace and evidence-validation functions were factored out of the
Step 2A verifier. Its original entry points continue to enforce the same
fixed Step 2A module set, configuration, direct imports and declaration
structures. In particular, its gate rejects a Step 2B transcript.

The expected Step 2B local closure is fixed as follows.

| Module | Direct imports |
|---|---|
| `Bridge` | `Bridge.UInt256BitVec`, `Init` |
| `Bridge.UInt256BitVec` | `Ethereum.UInt256`, `Init` |
| `SourceSemantics.A0NotArtifact` | `Init` |
| `SourceSemantics.Not` | `Bridge`, `Ethereum.Theory.OpcodeLemmas`, `Init`, `SourceSemantics.A0NotArtifact` |

[verify_step2b_audit.py](scripts/verify_step2b_audit.py) runs a fresh
`lake --no-cache --rehash build` invocation and a fresh nonce-bound Lean
audit. It instantiates the unchanged Step 2A elaborated-declaration emitter
with the new import root and appends the
[upstream input audit](scripts/AuditStep2BInputs.lean). The gate enforces
the exact source and compiled module inventory, checks all elaborated constants
and compiler extras, recursively validates canonical expression and universe
structures, applies the strict Step 1 axiom policy, and compares the canonical
new-declaration hashes to the versioned inventory. The inventory is loaded
from the trusted verifier root, and any isolated workspace inventory must
match that canonical file byte-for-byte. The exact module, import and
declaration inventories are enforced. All 15 Step 2A records are checked
against the accepted receipt, including their axioms and hashes, with new
record keys required to be disjoint from the accepted Step 2A keys. The
workspace copies of the Step 2B audit emitter and Python verification scripts
must also match the trusted root copies.

For the local closure, Lean reports canonical resolved source and olean
paths and independent SHA-256 digests. The gate checks the source paths,
output hashes, toolchain revision, options, arguments and imports in Lake's
non-synthetic compilation traces. For eleven upstream EVMLean modules it
also checks the actual resolved paths, source and olean SHA-256 digests,
Lake trace source, output, and import records against Lean's elaborated
import metadata, and the pinned dependency checkout. Upstream evidence
must follow `BRIDGE_AUDIT_END`. Each upstream input or axiom record has
a closed JSON schema with unique fields, and each universe count is a
nonnegative integer. The canonical inventory pins the ordered direct import
lists (including the Init imports) for all eleven upstream modules and
pins the signature hashes, declaration kinds and exact axiom sets for
all eight audited upstream declarations. Lake trace imports are derived
from these verified lists. Pre/post input hashing covers the source and
audit inputs, local and upstream oleans and traces, and the artifact set.
The upstream `step_not` statement hash and axioms match Step 1's accepted
audit exactly. The validation receipt reports upstream resolved paths and
traces relative to the canonical EVMLean package root, with its logical
workspace location recorded as `.lake/packages/evmlean`.

### Independent review corrections

The independent review passed the mathematics, axiom dependencies, A0
binding and preservation checks, and identified three verification enforcement
defects. The corrections are confined to the Step 2B gate, its canonical
inventory and its regression suite.

| Finding | Enforcement after correction |
|---|---|
| Malformed or weakened upstream evidence | Closed schemas, integer universe validation, exact ordered import lists, signature and axiom hashes, and evidence ordering after the local audit envelope |
| Workspace-controlled acceptance policy | Trusted root inventory loaded independently of the workspace, exact byte comparison of workspace policy, complete inventory enforcement, and explicit rejection of overlapping Step 2A declaration keys |
| Stray compiled root and isolated path failure | Reject a regular or symlinked `SourceSemantics.olean` at the compiled root, and relativize upstream paths against the resolved EVMLean package |

The previously reviewed mathematical files retain their exact SHA-256 digests.

| File | SHA-256 |
|---|---|
| `SourceSemantics/A0NotArtifact.lean` | `7306d00147ba52a3997c11acd5bd5209b20c98dd3b846dd7e4190d1f48d9400f` |
| `SourceSemantics/Not.lean` | `fc8fa43de0e5f6886e56b0d8b6b0986807ec05741168e117e87da648e2e7dc51` |
| `receipts/step2b-source-audit.json` | `dd4d96f254537097aa53ac4a3a0a9d6c909c6b7167d57e97eae12f7953faa2de` |
| `scripts/verify_bridge_audit.py` | `643a88725573018ef4dab6b6782c21a2c5bac445ebbbfa2edc4407b235531a9e` |

The schema-version-2 inventory preserves all six new declaration records
from schema version 1 verbatim and adds the previously reviewed upstream
signatures and import inventories. The shared Step 2A verifier has the
same bytes as in the independent review.

## Axiom inventories

The only allowed axioms for hard-gated Step 2B declarations are
`propext`, `Classical.choice` and `Quot.sound`. The gate checks every local
declaration through `Lean.collectAxioms`. All 15 accepted Step 2A entries
and all six new entries pass.

| New declaration | Kind | Axioms |
|---|---|---|
| `a0NotBytecode` | definition | None |
| `a0NotBytecode._closed_0` | compiler extra | None |
| `a0_not_decode` | theorem | `propext` |
| `a0_not_step` | theorem | `Classical.choice`, `Quot.sound`, `propext` |
| `a0_not_step_bitvec` | theorem | `Classical.choice`, `Quot.sound`, `propext` |
| `a0_not_step_negative_control` | theorem | `Classical.choice`, `Quot.sound`, `propext` |

The live upstream inventory also passes the same policy.

| Upstream declaration | Axioms |
|---|---|
| `Ethereum.EVM.step_not` | `Classical.choice`, `Quot.sound`, `propext` |
| `Ethereum.EVM.Xstep` | `Classical.choice`, `Quot.sound`, `propext` |
| `Ethereum.EVM.decode` | `propext` |
| `Ethereum.EVM.parseInstr` | None |
| `Ethereum.EVM.D_J` | `Quot.sound`, `propext` |
| `GasConstants.Gverylow` | None |
| `Ethereum.UInt256.lnot` | `propext` |
| `Ethereum.Sat256.subNat` | None |

## Machine-checked validation

| Check | Result |
|---|---|
| Step 2B Lake build | PASS, 2,359 jobs |
| Live Step 2B axiom and declaration audit | PASS, 15 theorems, 3 definitions, 3 compiler extras |
| Selected upstream input and axiom audit | PASS, 11 modules, 8 declarations |
| A0 artifact binding | PASS, all 8 published artifact files |
| Concrete execution-level negative control | PASS, proved in Lean |
| Step 2B regression controls | PASS, 27 tests (all original 7 preserved) |
| Clean isolated Step 2B live verification | PASS, 21 local records, 8 upstream records |
| Step 2A declaration comparison | PASS, all 15 records |
| Step 2A gate regression suite | PASS, 19 tests |
| Step 1 live rebuild and direct audit | PASS, 2,520 jobs, 88 declaration records, 87 original hashes |
| Step 1 audit regression suite | PASS, 7 tests |
| Original Lean 4.37.1 isolation | PASS, all 866 files |
| Pinned dependency checkouts and cache archives | PASS, 11 dependencies, 1,110 archives |

The [regression suite](scripts/test_step2b_audit.py) retains all seven
original tests and executes the independently reproduced bypasses with
checks for their specific rejection reason. All upstream signature mutations
are tested individually across the eight audited declarations.

| Control | Observed result |
|---|---|
| Upstream extra, missing, or duplicate JSON fields and malformed record shapes | Rejected by the closed-schema checks |
| Upstream universes `True`, `-1`, string and float | Rejected by universe-count validation |
| Upstream weakened signature or altered axiom inventory | Rejected by the pinned canonical records |
| Spoofed `Init.*`, removed/reordered import or non-string import | Rejected by the exact import inventory or import schema |
| Upstream evidence before or without `BRIDGE_AUDIT_END` | Rejected by the envelope-order check |
| Workspace drops three theorems, weakens `a0_not_step` to `True` and rewrites inventory | Rejected by the canonical workspace-policy check before building |
| Caller rewrites the expected Step 2B record | Rejected by the trusted canonical policy check |
| Caller overwrites accepted `toBitVec_lnot` hash | Rejected by the explicit Step 2A key-disjointness check |
| Workspace changes the upstream emitter | Rejected by the trusted audit-input check before building |
| Regular or dangling-symlink compiled `SourceSemantics.olean` | Rejected by the compiled root inventory |
| Redirected `srcDir` | Rejected by both configuration and actual Lake compilation trace checks |
| Symlinked `SourceSemantics/Not.lean`, imported extra module, top-level extra source | Rejected by the source path or module inventory check |
| Attribute-prefixed extra theorem and generated simp theorem | Both enumerated, rejected by the declaration inventory |
| Real `sorry` and real `native_decide` in isolated Lean proofs | Rejected by the axiom policy |
| Clean isolated workspace sharing pinned packages via symlink | Live gate passes, including portable upstream input paths |
| Original artifact mutation, unimported extra module, weakened local statement, forbidden axioms and fixed Step 2A gate | Original regression coverage passes |

Reproduce from `experiments/reference-semantics/`.

```sh
python3 -B scripts/verify_step2b_audit.py
python3 -B scripts/test_step2b_audit.py -v
```

Machine-readable receipts contain the complete declaration hashes and axiom
inventories, resolved compilation inputs, verified artifact hashes and
validation results.

- [Step 2B source audit](receipts/step2b-source-audit.json)
- [Step 2B validation receipt](receipts/step2b-validation.json)
- [Regression and prior-step replay receipt](receipts/step2b-regressions.json)

Raw logs are retained under `receipts/logs/step2b/`.

## Remaining boundaries and trust assumptions

The verified scope is a single normal `Xstep` from PC zero on the immutable
A0 source byte under Cancun with a valid nonempty stack and sufficient gas.
Exceptional-frame refinement, the guest ABI relation, Sail execution
composition, four-limb expansion and compiler correctness remain separate
obligations. EVMLean's model is trusted at the pinned revision.

The verification inherits the Step 1 pinned official Mathlib cache and the
Step 2A trusted Lean/Lake, host runtime, and non-adversarial filesystem
assumptions. The audit scripts and versioned inventory are part of the
reviewable trusted computing base. The upstream compiled artifacts are
checked through Lake's compilation records and pinned dependencies.
The theorem establishes the source-step result in EVMLean's reference model.

The 866 original Lean 4.37.1 files retain their accepted isolation digest
`74e5472eb11e3ab64267d7f52968419161a5127abc7593762a66354dc8d2829f`.
The historic Step 1 isolation receipt predates the later publication commits,
as noted in Step 2A. During the Step 2B gate the laboratory and external
repository HEADs are checked before and after. No Ferreth or ferrum-rv
sources, EVMLean semantics, pinned dependencies or toolchains were modified.
No commits or pushes were performed.

