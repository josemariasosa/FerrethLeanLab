import FerrethLeanLab.Extracted.NotImage
import LeanRV64D.DecodeExt
import SailRv64Spike.XoriSpike

open Sail
open Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D
open LeanRV64D.Functions
open SailRv64Spike.XoriSpike

noncomputable section

namespace SailRv64Spike.LimbNotTriplet

/-- Actual extracted `ld t0, -32(s1)` word from Strategy A0 `NotImage.bodyWords[0]`. -/
def extractedLdWord : BitVec 32 :=
  FerrethLeanLab.Extracted.NotImage.bodyWords[0]'(by
    rw [FerrethLeanLab.Extracted.NotImage.bodyWords_length]; decide)

/-- Actual extracted `sd t0, -32(s1)` word from Strategy A0 `NotImage.bodyWords[2]`. -/
def extractedSdWord : BitVec 32 :=
  FerrethLeanLab.Extracted.NotImage.bodyWords[2]'(by
    rw [FerrethLeanLab.Extracted.NotImage.bodyWords_length]; decide)

theorem extractedLdWord_eq : extractedLdWord = 0xfe04b283#32 := rfl
theorem extractedSdWord_eq : extractedSdWord = 0xfe54b023#32 := rfl

/-- Ferreth's 1 GiB DRAM PMA region `[0x8000_0000, 0xc000_0000)` configured as
    readable, writable, executable main RAM (consistent with ADR-001 and Jolt's RAM base). -/
def ferrethDramPma : PMA_Region :=
  { base := 0x80000000#64
    size := 0x40000000#64
    attributes :=
      { cacheable := true
        coherent := true
        executable := true
        readable := true
        writable := true
        read_idempotent := true
        write_idempotent := true
        misaligned_fault := .AccessFault
        atomic_support := .AMONone
        reservability := .RsrvNone
        supports_cbo_zero := false
        supports_pte_read := false
        supports_pte_write := false }
    include_in_device_tree := true }

/-- Little-endian 64-bit word stored across `[base, base + 8)` in Sail's byte-addressed memory. -/
def memHasU64LE (mem : Std.ExtHashMap Nat (BitVec 8)) (base : Nat) (v : BitVec 64) : Prop :=
  ∀ i : Fin 8, mem.get? (base + i.val) = some (v.extractLsb' (8 * i.val) 8)

/-- Explicit Sail hart and Ferreth guest-ABI assumptions for executing the extracted
    `ld t0, -32(s1) ; xori t0, t0, -1 ; sd t0, -32(s1)` triplet on limb 0 of the top stack word. -/
structure LimbTripletAssumptions (s : SailState) (s1 limb0 : BitVec 64) : Prop where
  /-- `s1` (`x9`) holds the next-free EVM stack pointer. -/
  hs1 : s.regs.get? Register.x9 = some s1
  /-- Stack depth is at least 1 (`s1 ≥ s0 + 32 = 0x8010_1020`, ADR-001). -/
  h_stack_lo : 0x80101020 ≤ s1.toNat
  /-- Stack pointer does not exceed stack limit (`s1 ≤ 0x8010_9000`, ADR-001). -/
  h_stack_hi : s1.toNat ≤ 0x80109000
  /-- Stack pointer is 8-byte aligned (implied by ADR-001's 32-byte word alignment). -/
  h_aligned : s1.toNat % 8 = 0
  /-- Hart executes in Machine mode with bare addressing (MPRV = 0). -/
  h_priv : s.regs.get? Register.cur_privilege = some .Machine
  h_mstatus : ∃ m, s.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1
  /-- HTIF MMIO is disabled (matching Jolt-QED's `rv64d_jolt.json` hart). -/
  h_htif : s.regs.get? Register.htif_tohost_base = some none
  /-- PMA table covers Ferreth's `[0x8000_0000, 0xc000_0000)` DRAM region. -/
  h_pma : s.regs.get? Register.pma_regions = some [ferrethDramPma]
  /-- Target 64-bit limb at `[s1 - 32, s1 - 24)` is mapped in little-endian byte order. -/
  h_mem : memHasU64LE s.mem (s1 - 32#64).toNat limb0

/-! ### 1. Sail Binary Decoding of the Extracted Triplet Words -/

theorem decode_extracted_ld (s : SailState) :
    (ext_decode extractedLdWord).run s =
      .ok (.LOAD (0xfe0#12, .Regidx 9#5, .Regidx 5#5, false, 8)) s := by
  rw [extractedLdWord_eq]
  unfold ext_decode encdec_backwards
  rw [zicfilp_disabled]
  rfl

theorem decode_extracted_sd (s : SailState) :
    (ext_decode extractedSdWord).run s =
      .ok (.STORE (0xfe0#12, .Regidx 5#5, .Regidx 9#5, 8)) s := by
  rw [extractedSdWord_eq]
  unfold ext_decode encdec_backwards
  rw [zicfilp_disabled]
  rfl

/-! ### 2. Address, Alignment, PMA, MMIO, and Little-Endian Helper Lemmas -/

private theorem sign_extend_neg32 :
    sign_extend (m := 64) (0xfe0#12 : BitVec 12) = (-32#64 : BitVec 64) := by
  decide

private theorem effective_addr_eq (s1 : BitVec 64) :
    s1 + sign_extend (m := 64) (0xfe0#12 : BitVec 12) = s1 - 32#64 := by
  rw [sign_extend_neg32]
  bv_omega

private theorem effective_addr_toNat (s1 : BitVec 64)
    (hlo : 0x80101020 ≤ s1.toNat) :
    (s1 - 32#64).toNat = s1.toNat - 32 := by
  have hle : (32#64 : BitVec 64) ≤ s1 := BitVec.le_def.mpr (by change 32 ≤ s1.toNat; omega)
  rw [BitVec.toNat_sub_of_le hle]
  rfl

private theorem effective_addr_aligned (addr : BitVec 64) (h : addr.toNat % 8 = 0) :
    is_aligned_vaddr (.Virtaddr addr) 8 = true ∧ is_aligned_paddr (.Physaddr addr) 8 = true := by
  have htmod : (Int.ofNat addr.toNat).tmod (Int.ofNat 8) = 0 := by
    change Int.ofNat (addr.toNat % 8) = 0
    rw [h]
    rfl
  constructor <;> {
    simp only [is_aligned_vaddr, is_aligned_paddr, BitVec.toNatInt, beq_iff_eq]
    exact htmod
  }

private theorem range_subset_ferreth (addr : BitVec 64)
    (hlo : 0x80101000 ≤ addr.toNat) (hhi : addr.toNat ≤ 0x80108fe0) :
    range_subset addr 8#64 0x80000000#64 0x40000000#64 = true := by
  have h1 : (addr - 0x80000000#64).toNat = addr.toNat - 0x80000000 := by
    have hle : (0x80000000#64 : BitVec 64) ≤ addr :=
      BitVec.le_def.mpr (by change 0x80000000 ≤ addr.toNat; omega)
    rw [BitVec.toNat_sub_of_le hle]; rfl
  have h2 : (addr + 8#64 - 0x80000000#64).toNat = addr.toNat + 8 - 0x80000000 := by
    have hadd : (addr + 8#64).toNat = addr.toNat + 8 := by
      rw [BitVec.toNat_add]; change (addr.toNat + 8) % 2^64 = addr.toNat + 8; omega
    have hle : (0x80000000#64 : BitVec 64) ≤ addr + 8#64 :=
      BitVec.le_def.mpr (by rw [hadd]; change 0x80000000 ≤ addr.toNat + 8; omega)
    rw [BitVec.toNat_sub_of_le hle, hadd]; rfl
  have h3 : ((0x80000000#64 : BitVec 64) + 0x40000000#64 - 0x80000000#64).toNat = 0x40000000 := by
    decide
  have hle_a : zopz0zIzJ_u (addr - 0x80000000#64) ((0x80000000#64 : BitVec 64) + 0x40000000#64 - 0x80000000#64) = true := by
    unfold zopz0zIzJ_u
    exact decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]; omega)
  have hle_b : zopz0zIzJ_u (addr + 8#64 - 0x80000000#64) ((0x80000000#64 : BitVec 64) + 0x40000000#64 - 0x80000000#64) = true := by
    unfold zopz0zIzJ_u
    exact decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]; omega)
  have hle_c : zopz0zIzJ_u (addr - 0x80000000#64) (addr + 8#64 - 0x80000000#64) = true := by
    unfold zopz0zIzJ_u
    exact decide_eq_true (by simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]; omega)
  unfold range_subset
  dsimp only
  rw [hle_a, hle_b, hle_c]
  rfl

private theorem ferreth_addr_in_pma (addr : BitVec 64)
    (hlo : 0x80101000 ≤ addr.toNat) (hhi : addr.toNat ≤ 0x80108fe0) :
    matching_pma [ferrethDramPma] (.Physaddr addr) 8 = some ferrethDramPma := by
  unfold matching_pma matching_pma_bits_range
  have hze : zero_extend (m := 64) (bits_of_physaddr (.Physaddr addr)) = addr := by
    simp [bits_of_physaddr, zero_extend, Sail.BitVec.zeroExtend]
  have h8 : to_bits (l := 64) 8 = 8#64 := by decide
  rw [hze, h8]
  change (if range_subset addr 8#64 0x80000000#64 0x40000000#64 = true then some ferrethDramPma else none) = some ferrethDramPma
  rw [range_subset_ferreth addr hlo hhi]
  rfl

private theorem ferreth_addr_not_clint (addr : BitVec 64) (hlo : 0x80101000 ≤ addr.toNat)
    (s : SailState) :
    (within_clint (.Physaddr addr) 8).run s = .ok false s := by
  have hbase : BitVec.toNatInt plat_clint_base = (33554432 : Int) := by decide
  have hsize : BitVec.toNatInt plat_clint_size = (786432 : Int) := by decide
  have hnotle : ¬ (BitVec.toNatInt addr + (8 : Int) ≤
      BitVec.toNatInt plat_clint_base + BitVec.toNatInt plat_clint_size) := by
    rw [hbase, hsize]
    simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
    omega
  have hfalse2 : decide (BitVec.toNatInt addr + (8 : Int) ≤
      BitVec.toNatInt plat_clint_base + BitVec.toNatInt plat_clint_size) = false :=
    decide_eq_false hnotle
  unfold within_clint
  change EStateM.Result.ok
      (decide (BitVec.toNatInt plat_clint_base ≤ BitVec.toNatInt addr) &&
        decide (BitVec.toNatInt addr + (8 : Int) ≤
          BitVec.toNatInt plat_clint_base + BitVec.toNatInt plat_clint_size)) s =
    EStateM.Result.ok false s
  rw [hfalse2, Bool.and_false]

private theorem getLsbD_bv_append {n m : Nat} (x : BitVec n) (y : BitVec m) (i : Nat) :
    (x.append y).getLsbD i = if i < m then y.getLsbD i else x.getLsbD (i - m) :=
  BitVec.getLsbD_append

private theorem u64_reassemble_le (v : BitVec 64) :
    (((((((v.extractLsb' 56 8).append (v.extractLsb' 48 8)).append
          (v.extractLsb' 40 8)).append (v.extractLsb' 32 8)).append
        (v.extractLsb' 24 8)).append (v.extractLsb' 16 8)).append
      (v.extractLsb' 8 8)).append (v.extractLsb' 0 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLsbD_bv_append, BitVec.getLsbD_extractLsb']
  by_cases h0 : i < 8
  · simp [h0]
  · by_cases h1 : i < 16
    · have c1 : i - 8 < 8 := by omega
      simp [h0, c1]; congr 1; omega
    · by_cases h2 : i < 24
      · have c1 : ¬(i - 8 < 8) := by omega
        have c2 : i - 8 - 8 < 8 := by omega
        simp [h0, c1, c2]; congr 1; omega
      · by_cases h3 : i < 32
        · have c1 : ¬(i - 8 < 8) := by omega
          have c2 : ¬(i - 8 - 8 < 8) := by omega
          have c3 : i - 8 - 8 - 8 < 8 := by omega
          simp [h0, c1, c2, c3]; congr 1; omega
        · by_cases h4 : i < 40
          · have c1 : ¬(i - 8 < 8) := by omega
            have c2 : ¬(i - 8 - 8 < 8) := by omega
            have c3 : ¬(i - 8 - 8 - 8 < 8) := by omega
            have c4 : i - 8 - 8 - 8 - 8 < 8 := by omega
            simp [h0, c1, c2, c3, c4]; congr 1; omega
          · by_cases h5 : i < 48
            · have c1 : ¬(i - 8 < 8) := by omega
              have c2 : ¬(i - 8 - 8 < 8) := by omega
              have c3 : ¬(i - 8 - 8 - 8 < 8) := by omega
              have c4 : ¬(i - 8 - 8 - 8 - 8 < 8) := by omega
              have c5 : i - 8 - 8 - 8 - 8 - 8 < 8 := by omega
              simp [h0, c1, c2, c3, c4, c5]; congr 1; omega
            · by_cases h6 : i < 56
              · have c1 : ¬(i - 8 < 8) := by omega
                have c2 : ¬(i - 8 - 8 < 8) := by omega
                have c3 : ¬(i - 8 - 8 - 8 < 8) := by omega
                have c4 : ¬(i - 8 - 8 - 8 - 8 < 8) := by omega
                have c5 : ¬(i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have c6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0, c1, c2, c3, c4, c5, c6]; congr 1; omega
              · have c1 : ¬(i - 8 < 8) := by omega
                have c2 : ¬(i - 8 - 8 < 8) := by omega
                have c3 : ¬(i - 8 - 8 - 8 < 8) := by omega
                have c4 : ¬(i - 8 - 8 - 8 - 8 < 8) := by omega
                have c5 : ¬(i - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have c6 : ¬(i - 8 - 8 - 8 - 8 - 8 - 8 < 8) := by omega
                have c7 : i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 := by omega
                simp [h0, c1, c2, c3, c4, c5, c6, c7]; congr 1; omega

private theorem readBytes_u64LE (s : SailState) (base : Nat) (v : BitVec 64)
    (hmem : memHasU64LE s.mem base v) :
    ((readBytes 8 base : SailM (BitVec 64 × Option Bool))).run s = .ok (v, none) s := by
  have hb0 : s.mem.get? base = some (v.extractLsb' 0 8) := by
    simpa using hmem ⟨0, by decide⟩
  have hb1 : s.mem.get? (base + 1) = some (v.extractLsb' 8 8) := hmem ⟨1, by decide⟩
  have hb2 : s.mem.get? (base + 1 + 1) = some (v.extractLsb' 16 8) := by
    simpa [Nat.add_assoc] using hmem ⟨2, by decide⟩
  have hb3 : s.mem.get? (base + 1 + 1 + 1) = some (v.extractLsb' 24 8) := by
    simpa [Nat.add_assoc] using hmem ⟨3, by decide⟩
  have hb4 : s.mem.get? (base + 1 + 1 + 1 + 1) = some (v.extractLsb' 32 8) := by
    simpa [Nat.add_assoc] using hmem ⟨4, by decide⟩
  have hb5 : s.mem.get? (base + 1 + 1 + 1 + 1 + 1) = some (v.extractLsb' 40 8) := by
    simpa [Nat.add_assoc] using hmem ⟨5, by decide⟩
  have hb6 : s.mem.get? (base + 1 + 1 + 1 + 1 + 1 + 1) = some (v.extractLsb' 48 8) := by
    simpa [Nat.add_assoc] using hmem ⟨6, by decide⟩
  have hb7 : s.mem.get? (base + 1 + 1 + 1 + 1 + 1 + 1 + 1) = some (v.extractLsb' 56 8) := by
    simpa [Nat.add_assoc] using hmem ⟨7, by decide⟩
  simp only [readBytes, readByte, get, getThe, MonadStateOf.get,
    EStateM.run, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
    hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  congr 1
  congr 1
  exact u64_reassemble_le v

private theorem mem_get?_insert (m : Std.ExtHashMap Nat (BitVec 8)) (k1 k2 : Nat) (x : BitVec 8) :
    (m.insert k1 x).get? k2 = if k1 = k2 then some x else m.get? k2 := by
  change (m.insert k1 x)[k2]? = if k1 = k2 then some x else m[k2]?
  rw [Std.ExtHashMap.getElem?_insert]
  simp [beq_iff_eq]

private theorem mem_get?_insert_ne (m : Std.ExtHashMap Nat (BitVec 8)) (k1 k2 : Nat) (x : BitVec 8)
    (hne : k1 ≠ k2) :
    (m.insert k1 x).get? k2 = m.get? k2 := by
  rw [mem_get?_insert]
  simp [hne]

private theorem mem_get?_insert_self (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) (x : BitVec 8) :
    (m.insert k x).get? k = some x := by
  rw [mem_get?_insert]
  simp

private theorem writeBytes_u64LE (s : SailState) (base : Nat) (v : BitVec 64) :
    ∃ mem',
      ((writeBytes (n := 8) base v : SailM Bool)).run s = .ok true { s with mem := mem' } ∧
      memHasU64LE mem' base v ∧
      (∀ a : Nat, (a < base ∨ base + 8 ≤ a) → mem'.get? a = s.mem.get? a) := by
  let m0 := s.mem.insert base (v.extractLsb' 0 8)
  let m1 := m0.insert (base + 1) (v.extractLsb' 8 8)
  let m2 := m1.insert (base + 2) (v.extractLsb' 16 8)
  let m3 := m2.insert (base + 3) (v.extractLsb' 24 8)
  let m4 := m3.insert (base + 4) (v.extractLsb' 32 8)
  let m5 := m4.insert (base + 5) (v.extractLsb' 40 8)
  let m6 := m5.insert (base + 6) (v.extractLsb' 48 8)
  let m7 := m6.insert (base + 7) (v.extractLsb' 56 8)
  refine ⟨m7, rfl, ?_, ?_⟩
  · intro ⟨i, hi⟩
    match i, hi with
    | 0, _ =>
      simp only [m7, m6, m5, m4, m3, m2, m1, m0, Nat.add_zero]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_self]
    | 1, _ =>
      simp only [m7, m6, m5, m4, m3, m2, m1]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_self]
    | 2, _ =>
      simp only [m7, m6, m5, m4, m3, m2]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_self]
    | 3, _ =>
      simp only [m7, m6, m5, m4, m3]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_self]
    | 4, _ =>
      simp only [m7, m6, m5, m4]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_self]
    | 5, _ =>
      simp only [m7, m6, m5]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
          mem_get?_insert_self]
    | 6, _ =>
      simp only [m7, m6]
      rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_self]
    | 7, _ =>
      simp only [m7]
      rw [mem_get?_insert_self]
  · intro a ha
    simp only [m7, m6, m5, m4, m3, m2, m1, m0]
    rw [mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
        mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
        mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega),
        mem_get?_insert_ne _ _ _ _ (by omega), mem_get?_insert_ne _ _ _ _ (by omega)]

/-! ### 3. Modular Sail Memory-Pipeline Lemmas -/

private theorem effectivePrivilege_machine (access : MemoryAccessType mem_payload)
    (m : BitVec 64) (hmprv : _get_Mstatus_MPRV m = 0#1) (s : SailState) :
    (effectivePrivilege access m .Machine).run s = .ok .Machine s := by
  have hne : (_get_Mstatus_MPRV m == 1#1) = false := by rw [hmprv]; decide
  simp only [effectivePrivilege, hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    EStateM.run, pure, EStateM.pure]

private theorem translateAddr_machine_bare (addr : BitVec 64)
    (access : MemoryAccessType mem_payload)
    (hnotss : access = .Load .Data ∨ access = .Store .Data)
    (s : SailState)
    (hpriv : s.regs.get? Register.cur_privilege = some .Machine)
    (hm : ∃ m, s.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1) :
    (translateAddr (.Virtaddr addr) access).run s =
      .ok (.Ok (.Physaddr addr, ())) s := by
  rcases hm with ⟨m, hm_get, hmprv⟩
  have hss : (is_shadow_stack_access access).run s = .ok false s := by
    rcases hnotss with rfl | rfl <;> rfl
  have heff := effectivePrivilege_machine access m hmprv s
  have hze : zero_extend (m := 64) (bits_of_virtaddr (.Virtaddr addr)) = addr := by
    simp [bits_of_virtaddr, zero_extend, Sail.BitVec.zeroExtend]
  have hm_eq : (Privilege.Machine == Privilege.Machine) = true := rfl
  have hbare_eq : (SATPMode.Bare == SATPMode.Bare) = true := rfl
  unfold translateAddr
  simp only [SailME.run, PreSailME.run, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
    ExceptT.lift, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, Functor.map,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.run, EStateM.get, EStateM.map, bind, EStateM.bind, pure, EStateM.pure,
    hpriv, hm_get] at heff hss ⊢
  rw [heff]
  dsimp only
  simp only [translationMode, hm_eq, ↓reduceIte, EStateM.map, EStateM.bind, ExceptT.bindCont,
    pure, EStateM.pure]
  rw [hss]
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte, hbare_eq, hze, init_ext_ptw, EStateM.pure]

private theorem phys_access_check_ferreth (addr : BitVec 64)
    (access : MemoryAccessType mem_payload)
    (hacc : access = .Load .Data ∨ access = .Store .Data)
    (s : SailState)
    (hlo : 0x80101000 ≤ addr.toNat) (hhi : addr.toNat ≤ 0x80108fe0)
    (hal : addr.toNat % 8 = 0)
    (hpma_reg : s.regs.get? Register.pma_regions = some [ferrethDramPma]) :
    (phys_access_check access .Machine (.Physaddr addr) 8 false).run s = .ok none s := by
  have hpma := ferreth_addr_in_pma addr hlo hhi
  have ⟨_, hal_p⟩ := effective_addr_aligned addr hal
  have hpma_chk : (pmaCheck (.Physaddr addr) 8 access false).run s = .ok none s := by
    rcases hacc with rfl | rfl <;> {
      unfold pmaCheck
      simp only [LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
        EStateM.run, EStateM.get, bind, EStateM.bind, pure, EStateM.pure, hpma_reg]
      rw [hpma]
      dsimp only
      simp only [ferrethDramPma, LeanRV64D.sail_assert, PreSail.sail_assert, Functions.not]
      rw [hal_p]
      rfl
    }
  have hpmp_chk : (pmpCheck (.Physaddr addr) 8 access .Machine).run s = .ok none s := by
    simp only [pmpCheck, SailME.run, PreSailME.run, ExceptT.run, ExceptT.pure,
      sys_pmp_count, EStateM.run, pure]
    rfl
  unfold phys_access_check
  simp only [EStateM.run, bind, EStateM.bind, pure] at hpma_chk hpmp_chk ⊢
  rw [hpmp_chk]
  dsimp only
  rw [hpma_chk]
  rfl

private theorem mem_read_ferreth_u64 (s : SailState) (addr limb0 : BitVec 64)
    (hlo : 0x80101000 ≤ addr.toNat) (hhi : addr.toNat ≤ 0x80108fe0)
    (hal : addr.toNat % 8 = 0)
    (hpriv : s.regs.get? Register.cur_privilege = some .Machine)
    (hm : ∃ m, s.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1)
    (hhtif : s.regs.get? Register.htif_tohost_base = some none)
    (hpma : s.regs.get? Register.pma_regions = some [ferrethDramPma])
    (hmem : memHasU64LE s.mem addr.toNat limb0) :
    (mem_read (.Load .Data) (.Physaddr addr) 8 false false false).run s =
      .ok (.Ok limb0) s := by
  rcases hm with ⟨m, hm_get, hmprv⟩
  have heff := effectivePrivilege_machine (.Load .Data) m hmprv s
  have hpac := phys_access_check_ferreth addr (.Load .Data) (Or.inl rfl) s hlo hhi hal hpma
  have hclint := ferreth_addr_not_clint addr hlo s
  have hread := readBytes_u64LE s addr.toNat limb0 hmem
  unfold mem_read mem_read_priv mem_read_priv_meta checked_mem_read
  simp only [LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.run, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
    hpriv, hm_get] at heff hpac hclint hread ⊢
  rw [heff]
  dsimp only
  simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, EStateM.bind]
  rw [hpac]
  dsimp only
  simp only [within_mmio_readable, within_htif_readable, within_htif_writable,
    get_config_rvfi, orM, toBool, Bool.false_eq_true, ↓reduceIte,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    bind, EStateM.bind, pure]
  rw [hclint]
  dsimp only
  simp only [EStateM.get, EStateM.bind, EStateM.pure, hhtif,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    read_kind_of_flags, Functions.read_ram, sail_mem_read, default_meta,
    MemoryOpResult_drop_meta, bind, pure]
  rw [hread]
  rfl

private theorem mem_write_ferreth_u64 (s : SailState) (addr val : BitVec 64)
    (hlo : 0x80101000 ≤ addr.toNat) (hhi : addr.toNat ≤ 0x80108fe0)
    (hal : addr.toNat % 8 = 0)
    (hpriv : s.regs.get? Register.cur_privilege = some .Machine)
    (hm : ∃ m, s.regs.get? Register.mstatus = some m ∧ _get_Mstatus_MPRV m = 0#1)
    (hhtif : s.regs.get? Register.htif_tohost_base = some none)
    (hpma : s.regs.get? Register.pma_regions = some [ferrethDramPma]) :
    ∃ mem',
      (mem_write_value (.Physaddr addr) 8 val (.Store .Data) false false false).run s =
        .ok (.Ok true) { s with mem := mem' } ∧
      memHasU64LE mem' addr.toNat val ∧
      (∀ a : Nat, (a < addr.toNat ∨ addr.toNat + 8 ≤ a) → mem'.get? a = s.mem.get? a) := by
  rcases hm with ⟨m, hm_get, hmprv⟩
  have heff := effectivePrivilege_machine (.Store .Data) m hmprv s
  have hpac := phys_access_check_ferreth addr (.Store .Data) (Or.inr rfl) s hlo hhi hal hpma
  have hclint := ferreth_addr_not_clint addr hlo s
  obtain ⟨mem', hwrite, hmem_new, hmem_frame⟩ := writeBytes_u64LE s addr.toNat val
  refine ⟨mem', ?_, hmem_new, hmem_frame⟩
  unfold mem_write_value mem_write_value_meta mem_write_value_priv_meta checked_mem_write
  simp only [LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.run, EStateM.get, bind, EStateM.bind, pure, EStateM.pure,
    hpriv, hm_get] at heff hpac hclint hwrite ⊢
  rw [heff]
  dsimp only
  simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, EStateM.bind]
  rw [hpac]
  dsimp only
  simp only [within_mmio_writable, within_htif_writable,
    get_config_rvfi, orM, toBool, Bool.false_eq_true, ↓reduceIte,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    bind, EStateM.bind, pure]
  rw [hclint]
  dsimp only
  simp only [EStateM.get, EStateM.bind, EStateM.pure, hhtif,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    write_kind_of_flags, Functions.write_ram, sail_mem_write,
    bind, pure]
  rw [hwrite]
  rfl

/-! ### 4. Sail Execution of Extracted `LD` and `SD` -/

theorem execute_extracted_ld (s : SailState) (s1 limb0 : BitVec 64)
    (h : LimbTripletAssumptions s s1 limb0) :
    (execute (.LOAD (0xfe0#12, .Regidx 9#5, .Regidx 5#5, false, 8))).run s =
      .ok (.Retire_Success ()) { s with regs := s.regs.insert Register.x5 limb0 } := by
  have hstack_lo := h.h_stack_lo
  have hstack_hi := h.h_stack_hi
  have hstack_al := h.h_aligned
  have haddr_eq : s1 + sign_extend (m := 64) (0xfe0#12 : BitVec 12) = s1 - 32#64 :=
    effective_addr_eq s1
  have haddr_nat : (s1 - 32#64).toNat = s1.toNat - 32 :=
    effective_addr_toNat s1 hstack_lo
  have haddr_lo : 0x80101000 ≤ (s1 - 32#64).toNat := by omega
  have haddr_hi : (s1 - 32#64).toNat ≤ 0x80108fe0 := by omega
  have haddr_al_nat : (s1 - 32#64).toNat % 8 = 0 := by omega
  have ⟨h_al_v, _⟩ := effective_addr_aligned (s1 - 32#64) haddr_al_nat
  have htrans := translateAddr_machine_bare (s1 - 32#64) (.Load .Data) (Or.inl rfl) s h.h_priv h.h_mstatus
  have hmread := mem_read_ferreth_u64 s (s1 - 32#64) limb0 haddr_lo haddr_hi haddr_al_nat
    h.h_priv h.h_mstatus h.h_htif h.h_pma h.h_mem
  have h9 : (Int.ofNat (9#5 : BitVec 5).toNat).toNat = 9 := rfl
  have h5 : (Int.ofNat (5#5 : BitVec 5).toNat).toNat = 5 := rfl
  have hbits5 : (to_bits 5 : BitVec 5) = 5#5 := by decide
  have hupd : Sail.BitVec.updateSubrange (zeros (n := 64)) 63 0 limb0 = limb0 := by
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros]
  have hext : extend_value false limb0 = limb0 := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  have hadd0 : BitVec.addInt (s1 - 32#64) 0 = s1 - 32#64 := by
    simp [BitVec.addInt]
  have h0nat : Int.toNat (0 : Int) = 0 := rfl
  have h1nat : Int.toNat (1 : Int) = 1 := rfl
  have h8nat : Int.toNat (8 : Int) = 8 := rfl
  have h8le : ((8 : Nat) ≤b (8 : Nat)) = true := rfl
  have h0mul8 : ((0 : Nat) : Int) * ((8 : Nat) : Int) = 0 := rfl
  have h1sub1 : Int.toNat ((1 : Int) - 1) = 0 := rfl
  have h0eq0 : ((0 : Nat) == (0 : Nat)) = true := rfl
  have hupd_full :
      BitVec.setWidth (8 * Int.toNat 8)
        (BitVec.updateSubrange (zeros (n := 64))
          (8 * (((0 : Nat) : Int) + 1) * ((8 : Nat) : Int) - 1).toNat
          (8 * ((0 : Nat) : Int) * ((8 : Nat) : Int)).toNat
          (BitVec.setWidth ((8 * (((0 : Nat) : Int) + 1) * ((8 : Nat) : Int) - 1).toNat -
            (8 * ((0 : Nat) : Int) * ((8 : Nat) : Int)).toNat + 1) limb0)) = limb0 := by
    change BitVec.setWidth 64 (Sail.BitVec.updateSubrange (zeros (n := 64)) 63 0
      (BitVec.setWidth 64 limb0)) = limb0
    simp only [BitVec.setWidth_eq, hupd]
  have hsetW_res : ∀ (w : BitVec 64), BitVec.setWidth (8 * 1 * ((8 : Nat) : Int)).toNat w = w := fun w =>
    BitVec.setWidth_eq w
  have hsetW_res2 : ∀ (w : BitVec 64), BitVec.setWidth (8 * Int.toNat 1 * 8) w = w := fun w =>
    BitVec.setWidth_eq w
  unfold execute execute_LOAD vmem_read ext_data_get_addr vmem_read_addr
  simp only [rX_bits, rX, regval_from_reg, BitVec.toNatInt, h9, h0nat, h1nat, h8nat,
    Int.toNat_natCast, h0mul8, h1sub1, h0eq0,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
    ExceptT.lift, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, Functor.map,
    EStateM.run, EStateM.get, EStateM.map, bind, EStateM.bind, pure, EStateM.pure,
    LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes, h8le, ↓reduceIte,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_or,
    h.hs1, haddr_eq,
    access_causes_misaligned_exception, Functions.not, h_al_v,
    split_misaligned, misaligned_order, sys_misaligned_order_decreasing,
    bits_of_virtaddr, untilFuelM, untilFuelM.go, hadd0] at htrans hmread ⊢
  rw [htrans]
  dsimp only
  simp only [EStateM.map, EStateM.bind, ExceptT.bindCont]
  rw [hmread]
  dsimp only
  simp only [hsetW_res, hsetW_res2, hupd_full, hext, BitVec.toNatInt, h5, hbits5,
    wX_bits, wX, regval_into_reg, xreg_write_callback, RETIRE_SUCCESS,
    LeanRV64D.writeReg, PreSail.writeReg, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, EStateM.bind, EStateM.pure, bind, pure,
    ↓reduceIte, ExceptT.bindCont]
  rfl

theorem execute_extracted_sd (s : SailState) (s1 limb0 val : BitVec 64)
    (h : LimbTripletAssumptions s s1 limb0)
    (hx5 : s.regs.get? Register.x5 = some val) :
    ∃ mem',
      (execute (.STORE (0xfe0#12, .Regidx 5#5, .Regidx 9#5, 8))).run s =
        .ok (.Retire_Success ()) { s with mem := mem' } ∧
      memHasU64LE mem' (s1 - 32#64).toNat val ∧
      (∀ a : Nat, (a < (s1 - 32#64).toNat ∨ (s1 - 32#64).toNat + 8 ≤ a) →
        mem'.get? a = s.mem.get? a) := by
  have hstack_lo := h.h_stack_lo
  have hstack_hi := h.h_stack_hi
  have hstack_al := h.h_aligned
  have haddr_eq : s1 + sign_extend (m := 64) (0xfe0#12 : BitVec 12) = s1 - 32#64 :=
    effective_addr_eq s1
  have haddr_nat : (s1 - 32#64).toNat = s1.toNat - 32 :=
    effective_addr_toNat s1 hstack_lo
  have haddr_lo : 0x80101000 ≤ (s1 - 32#64).toNat := by omega
  have haddr_hi : (s1 - 32#64).toNat ≤ 0x80108fe0 := by omega
  have haddr_al_nat : (s1 - 32#64).toNat % 8 = 0 := by omega
  have ⟨h_al_v, _⟩ := effective_addr_aligned (s1 - 32#64) haddr_al_nat
  have htrans := translateAddr_machine_bare (s1 - 32#64) (.Store .Data) (Or.inr rfl) s h.h_priv h.h_mstatus
  obtain ⟨mem', hmwrite, hmem_new, hmem_frame⟩ := mem_write_ferreth_u64 s (s1 - 32#64) val
    haddr_lo haddr_hi haddr_al_nat h.h_priv h.h_mstatus h.h_htif h.h_pma
  have h9 : (Int.ofNat (9#5 : BitVec 5).toNat).toNat = 9 := rfl
  have h5 : (Int.ofNat (5#5 : BitVec 5).toNat).toNat = 5 := rfl
  have hadd0 : BitVec.addInt (s1 - 32#64) 0 = s1 - 32#64 := by
    simp [BitVec.addInt]
  have h0nat : Int.toNat (0 : Int) = 0 := rfl
  have h1nat : Int.toNat (1 : Int) = 1 := rfl
  have h8nat : Int.toNat (8 : Int) = 8 := rfl
  have h8le : ((8 : Nat) ≤b (8 : Nat)) = true := rfl
  have h0mul8 : ((0 : Nat) : Int) * ((8 : Nat) : Int) = 0 := rfl
  have h1sub1 : Int.toNat ((1 : Int) - 1) = 0 := rfl
  have h0eq0 : ((0 : Nat) == (0 : Nat)) = true := rfl
  have hextract_core : BitVec.extractLsb 63 0 val = val := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.extractLsb, Nat.sub_zero]
    have : i < 64 := by omega
    simp [this]
  have hval_sd :
      BitVec.setWidth (8 * 8)
        (BitVec.extractLsb (8 * (((0 : Nat) : Int) + 1) * ((8 : Nat) : Int) - 1).toNat
          (8 * ((0 : Nat) : Int) * ((8 : Nat) : Int)).toNat
          (BitVec.setWidth (8 * Int.toNat 8)
            (BitVec.extractLsb (((Int.toNat 8 : Nat) : Int) * 8 - 1).toNat 0 val))) = val := by
    change BitVec.setWidth 64 (BitVec.extractLsb 63 0 (BitVec.setWidth 64 (BitVec.extractLsb 63 0 val))) = val
    simp only [BitVec.setWidth_eq, hextract_core]
  refine ⟨mem', ?_, hmem_new, hmem_frame⟩
  unfold execute execute_STORE vmem_write ext_data_get_addr vmem_write_addr
  simp only [rX_bits, rX, regval_from_reg, BitVec.toNatInt, h5, h9, h0nat, h1nat, h8nat,
    Int.toNat_natCast, h0mul8, h1sub1, h0eq0,
    LeanRV64D.readReg, PreSail.readReg, get, getThe, MonadStateOf.get,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.pure,
    ExceptT.lift, ExceptT.mk, liftM, monadLift, MonadLift.monadLift, Functor.map,
    EStateM.run, EStateM.get, EStateM.map, bind, EStateM.bind, pure, EStateM.pure,
    LeanRV64D.sail_assert, PreSail.sail_assert, Functions.xlen_bytes, h8le, ↓reduceIte,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_or, beq_self_eq_true, toBool,
    hx5, h.hs1, haddr_eq,
    access_causes_misaligned_exception, Functions.not, h_al_v,
    split_misaligned, misaligned_order, sys_misaligned_order_decreasing,
    bits_of_virtaddr, untilFuelM, untilFuelM.go, hadd0,
    is_store_conditional, andM, mem_write_ea, write_kind_of_flags, write_ram_ea,
    RETIRE_SUCCESS] at htrans hmwrite ⊢
  rw [htrans]
  dsimp only
  simp only [Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    EStateM.map, EStateM.bind, EStateM.pure, ExceptT.bindCont, Sail.BitVec.extractLsb, hval_sd]
  rw [hmwrite]
  dsimp only
  simp only [EStateM.bind, EStateM.pure, ExceptT.bindCont, Bool.true_and, ↓reduceIte]

/-! ### 5. Main Machine-Checked Triplet Theorem: Extracted `LD → XORI → SD` -/

private theorem reg_get?_insert_ne {r1 r2 : Register} (hne : r1 ≠ r2)
    (regs : Std.ExtDHashMap Register RegisterType) (v : RegisterType r1) :
    (regs.insert r1 v).get? r2 = regs.get? r2 := by
  simp [Std.ExtDHashMap.get?_insert, hne]

private theorem reg_insert_overwrite (regs : Std.ExtDHashMap Register RegisterType)
    (r : Register) (v1 v2 : RegisterType r) :
    (regs.insert r v1).insert r v2 = regs.insert r v2 := by
  apply Std.ExtDHashMap.ext_get?
  intro k
  by_cases hk : r = k
  · subst hk
    simp [Std.ExtDHashMap.get?_insert_self]
  · simp [Std.ExtDHashMap.get?_insert, hk]

/-- Updating scratch register `x5` preserves all `LimbTripletAssumptions` (since `x5` is
    distinct from `x9`, `cur_privilege`, `mstatus`, `htif_tohost_base`, and `pma_regions`). -/
private theorem assumptions_after_x5_write (s : SailState) (s1 limb0 newX5 : BitVec 64)
    (h : LimbTripletAssumptions s s1 limb0) :
    LimbTripletAssumptions { s with regs := s.regs.insert Register.x5 newX5 } s1 limb0 where
  hs1 := by rw [reg_get?_insert_ne (by decide)]; exact h.hs1
  h_stack_lo := h.h_stack_lo
  h_stack_hi := h.h_stack_hi
  h_aligned := h.h_aligned
  h_priv := by rw [reg_get?_insert_ne (by decide)]; exact h.h_priv
  h_mstatus := by
    rcases h.h_mstatus with ⟨m, hm, hmprv⟩
    exact ⟨m, by rw [reg_get?_insert_ne (by decide)]; exact hm, hmprv⟩
  h_htif := by rw [reg_get?_insert_ne (by decide)]; exact h.h_htif
  h_pma := by rw [reg_get?_insert_ne (by decide)]; exact h.h_pma
  h_mem := h.h_mem

/-- **Main Theorem (Extracted `LD → XORI → SD` Triplet Equivalence under Sail RISC-V):**

    Executing Sail's `ext_decode` + `execute` sequentially on the three actual extracted
    machine-code words `NotImage.bodyWords[0..2]` (`0xfe04b283`, `0xfff2c293`, `0xfe54b023`):
    1. Retires all three instructions with `RETIRE_SUCCESS`.
    2. Replaces the 64-bit little-endian limb at `[s1 - 32, s1 - 24)` with `~~~limb0`.
    3. Preserves every unrelated byte in memory (`∀ a ∉ [s1 - 32, s1 - 24)`).
    4. Writes `~~~limb0` into scratch register `x5` (`t0`) and preserves every other register
       (including `s0`/`x8`, `s1`/`x9`, and all CSRs).

    **Explicit scope boundary:** Instruction fetching (`fetch`) and PC advancement
    (`PC → nextPC = PC + 4` in Sail `try_step`) are **NOT** included in this theorem;
    each instruction word is supplied directly from the Strategy A0 fixture into `ext_decode`
    followed by `execute`. -/
theorem extracted_ld_xori_sd_limb_not (s : SailState) (s1 limb0 : BitVec 64)
    (h : LimbTripletAssumptions s s1 limb0) :
    ∃ s' : SailState,
      (do
        let i0 ← ext_decode extractedLdWord
        let r0 ← execute i0
        let i1 ← ext_decode extractedXoriWord
        let r1 ← execute i1
        let i2 ← ext_decode extractedSdWord
        let r2 ← execute i2
        pure (r0, r1, r2)).run s =
          .ok (.Retire_Success (), .Retire_Success (), .Retire_Success ()) s' ∧
      memHasU64LE s'.mem (s1 - 32#64).toNat (~~~limb0) ∧
      (∀ a : Nat, (a < (s1 - 32#64).toNat ∨ (s1 - 32#64).toNat + 8 ≤ a) →
        s'.mem.get? a = s.mem.get? a) ∧
      s'.regs.get? Register.x5 = some (~~~limb0) ∧
      (∀ r : Register, r ≠ Register.x5 → s'.regs.get? r = s.regs.get? r) := by
  let s1_state : SailState := { s with regs := s.regs.insert Register.x5 limb0 }
  have hx5_1 : s1_state.regs.get? Register.x5 = some limb0 := by
    simp [s1_state, Std.ExtDHashMap.get?_insert_self]
  let s2_state : SailState := { s1_state with regs := s1_state.regs.insert Register.x5 (~~~limb0) }
  have hx5_2 : s2_state.regs.get? Register.x5 = some (~~~limb0) := by
    simp [s2_state, Std.ExtDHashMap.get?_insert_self]
  have hs2_regs : s2_state.regs = s.regs.insert Register.x5 (~~~limb0) :=
    reg_insert_overwrite s.regs Register.x5 limb0 (~~~limb0)
  have h2_assump : LimbTripletAssumptions s2_state s1 limb0 := by
    have hEq : s2_state = { s with regs := s.regs.insert Register.x5 (~~~limb0) } := by
      cases s; simp [s2_state, s1_state, reg_insert_overwrite]
    rw [hEq]
    exact assumptions_after_x5_write s s1 limb0 (~~~limb0) h
  obtain ⟨mem', hsd, hmem_new, hmem_frame⟩ :=
    execute_extracted_sd s2_state s1 limb0 (~~~limb0) h2_assump hx5_2
  refine ⟨{ s2_state with mem := mem' }, ?_, hmem_new, hmem_frame, hx5_2, ?_⟩
  · have hd0 := decode_extracted_ld s
    have he0 := execute_extracted_ld s s1 limb0 h
    have hd1 := decode_extracted_xori s1_state
    have he1 := execute_extracted_xori s1_state limb0 hx5_1
    have hd2 := decode_extracted_sd s2_state
    simp only [EStateM.run, bind, EStateM.bind, pure, EStateM.pure] at hd0 he0 hd1 he1 hd2 hsd ⊢
    rw [hd0]
    dsimp only
    rw [he0]
    dsimp only
    rw [hd1]
    dsimp only
    rw [he1]
    dsimp only
    rw [hd2]
    dsimp only
    rw [hsd]
  · intro r hr
    show s2_state.regs.get? r = s.regs.get? r
    rw [hs2_regs]
    exact reg_get?_insert_ne hr.symm s.regs (~~~limb0)

#print axioms decode_extracted_ld
#print axioms decode_extracted_sd
#print axioms execute_extracted_ld
#print axioms execute_extracted_sd
#print axioms extracted_ld_xori_sd_limb_not

end SailRv64Spike.LimbNotTriplet
end
