import FerrethLeanLab.Extracted.NotImage
import LeanRV64D.DecodeExt

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D
open LeanRV64D.Functions

noncomputable section

namespace SailRv64Spike.XoriSpike

abbrev SailState := SequentialState RegisterType trivialChoiceSource

/-- Actual extracted `xori t0, t0, -1` instruction word from Strategy A0 `NotImage.bodyWords[1]`. -/
def extractedXoriWord : BitVec 32 :=
  FerrethLeanLab.Extracted.NotImage.bodyWords[1]'(by
    rw [FerrethLeanLab.Extracted.NotImage.bodyWords_length]; decide)

theorem extractedXoriWord_eq : extractedXoriWord = 0xfff2c293#32 := rfl

theorem zicsr_enabled : currentlyEnabled .Ext_Zicsr = pure true := by
  rw [currentlyEnabled]
  simp only [hartSupports]

theorem zicfilp_disabled : currentlyEnabled .Ext_Zicfilp = pure false := by
  rw [currentlyEnabled]
  simp only [zicsr_enabled, hartSupports, andM, pure_bind]
  rfl

/-- Sail's own `ext_decode` (`encdec_backwards`) decodes the extracted Strategy A0 word
    to `ITYPE (0xfff#12, x5, x5, XORI)` for every Sail state `s`, without modifying state. -/
theorem decode_extracted_xori (s : SailState) :
    (ext_decode extractedXoriWord).run s =
      .ok (.ITYPE (0xfff#12, .Regidx 5#5, .Regidx 5#5, .XORI)) s := by
  rw [extractedXoriWord_eq]
  unfold ext_decode encdec_backwards
  rw [zicfilp_disabled]
  rfl

/-- Sail's own `execute` (`execute_ITYPE`) on the decoded `xori t0, t0, -1` instruction
    reads `x5` (`t0`), computes `v ^^^ sign_extend 0xfff#12 = ~~~v`, writes `~~~v` to `x5`,
    preserves all other state fields and registers, and retires with `RETIRE_SUCCESS`. -/
theorem execute_extracted_xori (s : SailState) (v : BitVec 64)
    (hx5 : s.regs.get? Register.x5 = some v) :
    (execute (.ITYPE (0xfff#12, .Regidx 5#5, .Regidx 5#5, .XORI))).run s =
      .ok (.Retire_Success ()) { s with regs := s.regs.insert Register.x5 (~~~v) } := by
  have h5 : (Int.ofNat (5#5 : BitVec 5).toNat).toNat = 5 := rfl
  have hbits5 : (to_bits 5 : BitVec 5) = 5#5 := by decide
  have hsext : sign_extend (m := 64) (0xfff#12 : BitVec 12) = BitVec.allOnes 64 := by decide
  simp only [execute, execute_ITYPE, rX_bits, wX_bits, rX, wX,
    regval_from_reg, regval_into_reg, RETIRE_SUCCESS,
    LeanRV64D.readReg, LeanRV64D.writeReg, PreSail.readReg, PreSail.writeReg,
    BitVec.toNatInt, h5, hbits5, hsext, BitVec.xor_allOnes,
    get, getThe, MonadStateOf.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.run, EStateM.get, EStateM.modifyGet, bind, EStateM.bind, pure, EStateM.pure]
  rw [hx5]
  rfl

/-- End-to-end Sail decode + execute theorem directly on the Strategy A0 extracted word.
    Scope: covers Sail `ext_decode` + `execute` directly; does NOT include instruction fetch
    or PC advancement (`try_step`). -/
theorem decode_and_execute_extracted_xori (s : SailState) (v : BitVec 64)
    (hx5 : s.regs.get? Register.x5 = some v) :
    (do
      let instr ← ext_decode extractedXoriWord
      execute instr).run s =
      .ok (.Retire_Success ()) { s with regs := s.regs.insert Register.x5 (~~~v) } := by
  change (EStateM.bind (ext_decode extractedXoriWord) execute).run s = _
  simp only [EStateM.run, EStateM.bind]
  have hd := decode_extracted_xori s
  simp only [EStateM.run] at hd
  rw [hd]
  exact execute_extracted_xori s v hx5

#print axioms decode_extracted_xori
#print axioms execute_extracted_xori
#print axioms decode_and_execute_extracted_xori

end SailRv64Spike.XoriSpike
end
