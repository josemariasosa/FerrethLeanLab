import Std.Tactic.BVDecide

def evmNot (x : BitVec 256) : BitVec 256 :=
  ~~~x

def rv64Not (x : BitVec 64) : BitVec 64 :=
  x ^^^ BitVec.allOnes 64

def joinLimbs (l3 l2 l1 l0 : BitVec 64) : BitVec 256 :=
  ((l3 ++ l2) ++ l1) ++ l0

theorem not_expansion_equiv (l3 l2 l1 l0 : BitVec 64) :
    evmNot (joinLimbs l3 l2 l1 l0) =
    joinLimbs (rv64Not l3) (rv64Not l2)
              (rv64Not l1) (rv64Not l0) := by
  simp only [evmNot, rv64Not, joinLimbs, BitVec.xor_allOnes]
  rw [BitVec.not_append, BitVec.not_append, BitVec.not_append]

#print axioms not_expansion_equiv
#check BitVec.not_append
