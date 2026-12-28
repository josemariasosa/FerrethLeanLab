import Ethereum.Theory.OpcodeLemmas
import Bridge
import SourceSemantics.A0NotArtifact

namespace FerrethLeanLab.SourceSemantics

open Ethereum
open FerrethLeanLab.Bridge.UInt256BitVec

/-- The immutable A0 source byte decodes using the upstream decoder. -/
theorem a0_not_decode :
    EVM.decode a0NotBytecode (UInt256.ofNat 0) = some (.NOT, none) := by
  rfl

/-- Normal execution of the actual A0 bytecode at entry PC zero, under Cancun.
    The record update specifies the entire resulting state and absence of a halt. -/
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
        machineState.execLength := s.machineState.execLength + 1}, none) := by
  have hdecode : EVM.decode s.executionEnv.code s.machineState.pc = some (.NOT, none) := by
    rw [hcode, hpc]
    exact a0_not_decode
  have h := EVM.step_not (fork := Fork.cancun) s hdecode
  have hpc' : s.machineState.pc + ⟨1⟩ = UInt256.ofNat 1 := by
    rw [hpc]
    rfl
  simpa [hstack, Nat.not_lt.mpr hgas, Nat.not_lt.mpr hsize, GasConstants.Gverylow, hpc'] using h

/-- The actual successful result has the complemented top word in the accepted
    BitVec representation, with the entire remaining stack mapped unchanged. -/
theorem a0_not_step_bitvec (s : State) (x : UInt256) (tail : Stack UInt256)
    (hcode : s.executionEnv.code = a0NotBytecode)
    (hpc : s.machineState.pc = UInt256.ofNat 0)
    (hstack : s.machineState.stack = x :: tail)
    (hgas : 3 ≤ s.machineState.gasAvailable.toNat)
    (hsize : tail.length + 1 ≤ 1024) :
    ∃ s' : State,
      EVM.Xstep (fork := Fork.cancun) (EVM.D_J s.executionEnv.code 0) s =
        .ok (s', none) ∧
      s'.machineState.stack.map toBitVec = ~~~(toBitVec x) :: tail.map toBitVec := by
  refine ⟨_, a0_not_step s x tail hcode hpc hstack hgas hsize, ?_⟩
  simp only [List.map_cons, toBitVec_lnot]

/-- A concrete valid entry state refutes a two's-complement-negation result
    at the actual execution boundary. -/
theorem a0_not_step_negative_control :
    let s : State := { (default : State) with
      executionEnv.code := a0NotBytecode
      machineState.pc := UInt256.ofNat 0
      machineState.stack := [UInt256.ofNat 0]
      machineState.gasAvailable := 3 }
    ∀ s' : State,
      EVM.Xstep (fork := Fork.cancun) (EVM.D_J s.executionEnv.code 0) s =
        .ok (s', none) →
      s'.machineState.stack.map toBitVec ≠ [-(toBitVec (UInt256.ofNat 0))] := by
  intro s s' hstep hneg
  obtain ⟨result, hresult, hstack⟩ := a0_not_step_bitvec s (UInt256.ofNat 0) []
    rfl rfl rfl (by decide) (by decide)
  rw [hstep] at hresult
  have heq : s' = result := congrArg Prod.fst (Except.ok.inj hresult)
  rw [heq, hstack] at hneg
  exact counterexample_lnot_ne_neg_zero ((toBitVec_lnot _).trans (List.cons.inj hneg).1)

end FerrethLeanLab.SourceSemantics
