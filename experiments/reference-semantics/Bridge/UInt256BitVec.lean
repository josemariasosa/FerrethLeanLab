import Ethereum.UInt256

/-!
# UInt256–BitVec 256 Representation Bridge (Verification Expansion, Step 2A)

Isolated representation bridge connecting EVMLean's pinned `Ethereum.UInt256`
type and `Ethereum.UInt256.lnot` operation to Lean's core `BitVec 256` and
bitwise complement (`~~~`).

Scope boundary:
- Proves conversions, both universal round-trip identities, preservation of
  `Ethereum.UInt256.lnot`, and a concrete counterexample to an intentionally
  incorrect complement mapping (two's-complement negation instead of bitwise
  complement).
- Does NOT establish EVM opcode step equivalence (`Step 2B`), source-to-target
  state relations, or compiler/executor correctness.
-/

namespace FerrethLeanLab.Bridge.UInt256BitVec

/-- EVMLean's literal `Ethereum.UInt256.size` equals `2 ^ 256`. -/
theorem uint256_size_eq_pow : Ethereum.UInt256.size = 2 ^ 256 := by
  decide

/-- Convert an EVMLean `Ethereum.UInt256` to Lean's `BitVec 256`. -/
def toBitVec (x : Ethereum.UInt256) : BitVec 256 :=
  BitVec.ofNat 256 x.toNat

/-- Convert Lean's `BitVec 256` to an EVMLean `Ethereum.UInt256`. -/
def ofBitVec (x : BitVec 256) : Ethereum.UInt256 :=
  Ethereum.UInt256.ofNat x.toNat

/-- `toBitVec` preserves the underlying natural-number value without wraparound. -/
theorem toNat_toBitVec (x : Ethereum.UInt256) : (toBitVec x).toNat = x.toNat := by
  unfold toBitVec
  rw [BitVec.toNat_ofNat]
  have hlt : x.toNat < 2 ^ 256 := by
    rw [← uint256_size_eq_pow]
    exact x.val.isLt
  exact Nat.mod_eq_of_lt hlt

/-- `ofBitVec` preserves the underlying natural-number value without wraparound,
    reusing EVMLean's `Ethereum.UInt256.toNat_ofNat_of_lt`. -/
theorem toNat_ofBitVec (x : BitVec 256) : (ofBitVec x).toNat = x.toNat := by
  unfold ofBitVec
  have hlt : x.toNat < Ethereum.UInt256.size := by
    rw [uint256_size_eq_pow]
    exact x.isLt
  exact Ethereum.UInt256.toNat_ofNat_of_lt hlt

/-- Round-trip identity: `UInt256 → BitVec 256 → UInt256`. -/
theorem ofBitVec_toBitVec (x : Ethereum.UInt256) : ofBitVec (toBitVec x) = x := by
  cases x with
  | mk v =>
    apply congrArg Ethereum.UInt256.mk
    apply Fin.ext
    change (ofBitVec (toBitVec ⟨v⟩)).toNat = v.val
    rw [toNat_ofBitVec, toNat_toBitVec]
    rfl

/-- Round-trip identity: `BitVec 256 → UInt256 → BitVec 256`. -/
theorem toBitVec_ofBitVec (x : BitVec 256) : toBitVec (ofBitVec x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toBitVec, toNat_ofBitVec]

/-- Reconstructing an `Ethereum.UInt256` from its own `toNat` is the identity. -/
private theorem ofNat_toNat (x : Ethereum.UInt256) : Ethereum.UInt256.ofNat x.toNat = x := by
  cases x with
  | mk v =>
    apply congrArg Ethereum.UInt256.mk
    apply Fin.ext
    exact Ethereum.UInt256.toNat_ofNat_of_lt v.isLt

/-- Numeric characterization of EVMLean's `Ethereum.UInt256.lnot`, reusing
    `Ethereum.UInt256.toNat_ofNat_of_lt` and `Ethereum.UInt256.toNat_sub_ofNat_of_le`. -/
theorem toNat_lnot (x : Ethereum.UInt256) :
    (Ethereum.UInt256.lnot x).toNat = Ethereum.UInt256.size - 1 - x.toNat := by
  unfold Ethereum.UInt256.lnot
  have hmax_lt : Ethereum.UInt256.size - 1 < Ethereum.UInt256.size := by
    rw [uint256_size_eq_pow]
    decide
  have hmax : (Ethereum.UInt256.ofNat (Ethereum.UInt256.size - 1)).toNat =
      Ethereum.UInt256.size - 1 :=
    Ethereum.UInt256.toNat_ofNat_of_lt hmax_lt
  have hle : x.toNat ≤ (Ethereum.UInt256.ofNat (Ethereum.UInt256.size - 1)).toNat := by
    rw [hmax]
    exact Nat.le_sub_one_of_lt x.val.isLt
  conv_lhs => rw [← ofNat_toNat x]
  rw [Ethereum.UInt256.toNat_sub_ofNat_of_le hle, hmax]

/-- Bitwise complement preservation: EVMLean's `Ethereum.UInt256.lnot` corresponds
    exactly to Lean's `BitVec` bitwise complement (`~~~`). -/
theorem toBitVec_lnot (x : Ethereum.UInt256) :
    toBitVec (Ethereum.UInt256.lnot x) = ~~~(toBitVec x) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_toBitVec, toNat_lnot, BitVec.toNat_not, toNat_toBitVec, uint256_size_eq_pow]

/-- Inverse-direction complement preservation under `ofBitVec`. -/
theorem ofBitVec_not (x : BitVec 256) :
    ofBitVec (~~~x) = Ethereum.UInt256.lnot (ofBitVec x) := by
  calc
    ofBitVec (~~~x) = ofBitVec (~~~(toBitVec (ofBitVec x))) := by
      rw [toBitVec_ofBitVec]
    _ = ofBitVec (toBitVec (Ethereum.UInt256.lnot (ofBitVec x))) := by
      rw [toBitVec_lnot]
    _ = Ethereum.UInt256.lnot (ofBitVec x) :=
      ofBitVec_toBitVec _

/-- Concrete counterexample refuting an intentionally incorrect complement mapping
    (two's-complement arithmetic negation `-` instead of bitwise complement `~~~`):
    at `x = 0`, `toBitVec (UInt256.lnot 0) = 2^256 - 1 ≠ 0 = -(toBitVec 0)`. -/
theorem counterexample_lnot_ne_neg_zero :
    toBitVec (Ethereum.UInt256.lnot (Ethereum.UInt256.ofNat 0)) ≠
      -(toBitVec (Ethereum.UInt256.ofNat 0)) := by
  intro h
  have hnat := congrArg BitVec.toNat h
  rw [toBitVec_lnot, BitVec.toNat_not, BitVec.toNat_neg, toNat_toBitVec] at hnat
  have h0 : (Ethereum.UInt256.ofNat 0).toNat = 0 := by
    exact Ethereum.UInt256.toNat_ofNat_of_lt (by rw [uint256_size_eq_pow]; decide)
  rw [h0] at hnat
  have hne : (2 ^ 256 - 1 - 0) ≠ ((2 ^ 256 - 0) % 2 ^ 256) := by decide
  exact hne hnat

/-- Universal refutation of the incorrect two's-complement mapping, witnessed by `0`. -/
theorem not_forall_toBitVec_lnot_eq_neg :
    ¬ (∀ x : Ethereum.UInt256, toBitVec (Ethereum.UInt256.lnot x) = -(toBitVec x)) := by
  intro hall
  exact counterexample_lnot_ne_neg_zero (hall (Ethereum.UInt256.ofNat 0))

end FerrethLeanLab.Bridge.UInt256BitVec
