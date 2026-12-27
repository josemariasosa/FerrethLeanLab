import Std.Tactic.BVDecide

theorem not_as_xor (x : BitVec 64) :
    (~~~x) = (x ^^^ 0xffffffffffffffff#64) := by
  bv_decide

#check not_as_xor
#print axioms not_as_xor

theorem not_as_xor_lemma (w : Nat) (x : BitVec w) :
    (~~~x) = (x ^^^ BitVec.allOnes w) := by
  exact (BitVec.xor_allOnes (x := x)).symm

#print axioms not_as_xor_lemma
