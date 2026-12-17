/-
  machine/lean/Ra.lean
  Tactile Machine Dialect-Pair Proofs (L6 `machine/lean`):
  Register Allocation, Frame-Slot Soundness, Post-Fixpoint `LiveSet` Soundness,
  Callee-Saved Preservation, Frame-Bounds Verification, and Guard-Probe Enforcement.:


  1. Physical A64 register/stack-slot storage model (`RaStorage`, `placementValid`,
     `placementsDisjoint`, non-interference of disjoint writes `readPlacement_writePlacement_disjoint`).
  2. Head-map & call-map verification (`checkRaHeadMap`, `checkRaCallMap`, `checkRaHeads`,
     `checkRaCalls`) with soundness theorems (`ra_head_map_sound`, `ra_call_map_sound`).
  3. Packed `Nat` post-fixpoint `LiveSet` soundness:
     `evalOpnd_of_live_subset`, `evalOpnds_of_live_subset`, `live_postfixpoint_inst_sound`,
     `live_postfixpoint_block_sound`, and `live_postfixpoint_overapprox` over `Pcb.checkFunctionLiveness`.
  4. Callee-saved register preservation (`checkCalleeSaved`, `ra_callee_saved_sound`) for AAPCS64
     `x19..x30` (`a64CalleeSavedMask`).
  5. Frame-bounds verification (`checkFrameBounds`, `ra_frame_bounds_sound`), 16-byte stack
     alignment, and mandatory refusal of frames `> G` (`A64_GUARD_MIN = 4096` B) lacking stack
     probes (`checkStackProbeRequired`, `ra_check_fun`, `ra_refuses_unprobed_large_frame`,
     `ra_small_frame_no_guard_skip`).

  All definitions obey the kernel data rules, `numNested = 0`, zero `sorry`, zero `axiom`,
  zero `Classical`, zero `partial`/`unsafe`.
-/
import machine.lean.MirA64

open Pcb

namespace Machine

noncomputable section

/-! ## 1. A64 Register, Frame & Guard Constants -/

/-- Minimum stack-guard size `G ≥ 4096` guaranteed by the platform assumptions. -/
@[inline] def A64_GUARD_MIN : Nat := 4096

/-- Frame-size threshold above which the compiler emits a 4 KB probe loop. -/
@[inline] def A64_PROBE_EMIT_THRESHOLD : Nat := 1024

/-- Number of general-purpose integer registers `x0..x30` (31 is `sp`/`xzr`, not allocatable). -/
@[inline] def A64_NUM_ALLOC_GPRS : Nat := 31

/-- AAPCS64 stack pointer alignment requirement in bytes. -/
@[inline] def A64_STACK_ALIGN : Nat := 16

/-- Packed bitset of AAPCS64 argument registers `x0..x7`. -/
def a64ArgRegsMask : Nat :=
  bitsMask 8

/-- Packed bitset of AAPCS64 return registers `x0..x1`. -/
def a64RetRegsMask : Nat :=
  bitsMask 2

/-! ## 2. Bitset Algebra Lemmas for Packed `Nat` Liveness & Register Masks -/

theorem bitsTest_union (a b i : Nat) :
    bitsTest (bitsUnion a b) i = (bitsTest a i || bitsTest b i) := by
  rw [bitsTest_eq_testBit, bitsTest_eq_testBit, bitsTest_eq_testBit]
  change (a ||| b).testBit i = (a.testBit i || b.testBit i)
  exact Nat.testBit_or a b i

theorem bitsTest_inter (a b i : Nat) :
    bitsTest (bitsInter a b) i = (bitsTest a i && bitsTest b i) := by
  rw [bitsTest_eq_testBit, bitsTest_eq_testBit, bitsTest_eq_testBit]
  change (a &&& b).testBit i = (a.testBit i && b.testBit i)
  exact Nat.testBit_and a b i

theorem bitsTest_bit (k i : Nat) :
    bitsTest (bitsBit k) i = decide (k = i) := by
  rw [bitsTest_eq_testBit]
  unfold bitsBit
  change (1 <<< k).testBit i = decide (k = i)
  have h1 : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow]

theorem bitsTest_bit_self (k : Nat) : bitsTest (bitsBit k) k = true := by
  rw [bitsTest_bit]; simp

theorem bitsSubset_spec {a b : Nat} (h : bitsSubset a b = true) (i : Nat) :
    bitsTest a i = true → bitsTest b i = true := by
  intro ha
  have hEq : (a &&& b) = a := Nat.eq_of_beq_eq_true h
  have hTb : (a &&& b).testBit i = a.testBit i := congrArg (fun x => x.testBit i) hEq
  rw [Nat.testBit_and] at hTb
  rw [bitsTest_eq_testBit] at ha ⊢
  rw [ha, Bool.true_and] at hTb
  exact hTb

theorem bitsSubset_refl (a : Nat) : bitsSubset a a = true := by
  unfold bitsSubset
  change Nat.beq (a &&& a) a = true
  rw [Nat.and_self]
  exact Nat.beq_refl a

theorem bitsSubset_trans {a b c : Nat}
    (hab : bitsSubset a b = true) (hbc : bitsSubset b c = true) :
    ∀ i, bitsTest a i = true → bitsTest c i = true :=
  fun i ha => bitsSubset_spec hbc i (bitsSubset_spec hab i ha)

theorem bitsSubset_union_left {a b c : Nat} (h : bitsSubset (bitsUnion a b) c = true) :
    ∀ i, bitsTest a i = true → bitsTest c i = true := by
  intro i ha
  apply bitsSubset_spec h i
  rw [bitsTest_union, ha]
  rfl

theorem bitsSubset_union_right {a b c : Nat} (h : bitsSubset (bitsUnion a b) c = true) :
    ∀ i, bitsTest b i = true → bitsTest c i = true := by
  intro i hb
  apply bitsSubset_spec h i
  rw [bitsTest_union, hb, Bool.or_true]

theorem bitsTest_defRangeMask :
    ∀ (startSlot k i : Nat),
      bitsTest (defRangeMask startSlot k) i = (Nat.ble startSlot i && natBlt i (startSlot + k))
  | startSlot, 0, i => by
    unfold defRangeMask
    change bitsTest bitsEmpty i = _
    rw [bitsTest_empty]
    cases h1 : Nat.ble startSlot i with
    | false => rfl
    | true =>
      have hLe : startSlot ≤ i := Nat.ble_eq.mp h1
      have hLtFalse : natBlt i (startSlot + 0) = false := by
        cases h2 : natBlt i (startSlot + 0) with
        | false => rfl
        | true =>
          have hLt : i < startSlot + 0 := natBlt_eq_true.mp h2
          omega
      rw [hLtFalse]; rfl
  | startSlot, k + 1, i => by
    change bitsTest (bitsSet (defRangeMask (startSlot + 1) k) startSlot) i = _
    cases hEq : Nat.beq i startSlot with
    | true =>
      have hi : i = startSlot := Nat.eq_of_beq_eq_true hEq
      subst hi
      rw [bitsTest_set_self]
      have h1 : Nat.ble i i = true := Nat.ble_eq.mpr (Nat.le_refl i)
      have h2 : natBlt i (i + (k + 1)) = true := natBlt_eq_true.mpr (by omega)
      rw [h1, h2]; rfl
    | false =>
      have hNe : i ≠ startSlot := fun heq => by subst heq; simp at hEq
      rw [bitsTest_set_ne _ startSlot i hNe]
      rw [bitsTest_defRangeMask (startSlot + 1) k i]
      cases h1 : Nat.ble startSlot i with
      | false =>
        have hNotLe : ¬ (startSlot ≤ i) := fun hLe => by
          have := Nat.ble_eq.mpr hLe; rw [this] at h1; nomatch h1
        have h1' : Nat.ble (startSlot + 1) i = false := by
          cases hc : Nat.ble (startSlot + 1) i with
          | false => rfl
          | true => exact absurd (by have := Nat.ble_eq.mp hc; omega) hNotLe
        rw [h1']; rfl
      | true =>
        have hLe : startSlot ≤ i := Nat.ble_eq.mp h1
        have h1' : Nat.ble (startSlot + 1) i = true := Nat.ble_eq.mpr (by omega)
        have hAdd : startSlot + 1 + k = startSlot + (k + 1) := by omega
        rw [h1', hAdd]

/-! ## 3. Physical Register & Stack-Slot Storage Model (`RaStorage`, Disjointness) -/

/-- Abstract physical storage for register allocation proofs:
    31 GPRs (`regs`) + byte-addressed stack memory (`stack`) anchored at `sp`. -/
structure RaStorage : Type where
  regs           : Nat → Option Val
  stack          : Nat → Option Val
  sp             : Nat
  frameBytes     : Nat
  callerArgBytes : Nat

/-- Validity of a `Placement` against an A64 frame of size `frameBytes` plus `callerArgBytes`
    of caller-owned outgoing argument area. -/
@[inline] def placementValid (frameBytes callerArgBytes : Nat) : Placement → Bool
  | .Reg r =>
    natBlt r A64_NUM_ALLOC_GPRS && !(Nat.beq r A64_X18)
  | .Frame off sz =>
    natBlt 0 sz && Nat.ble (off + sz) (frameBytes + callerArgBytes)
  | .Slice rPtr rLen =>
    natBlt rPtr A64_NUM_ALLOC_GPRS && !(Nat.beq rPtr A64_X18) &&
    natBlt rLen A64_NUM_ALLOC_GPRS && !(Nat.beq rLen A64_X18) &&
    !(Nat.beq rPtr rLen)
  | .Slot _ | .Region _ | .Erased => true

/-- Decidable pairwise disjointness of two physical storage placements (registers & frame slots). -/
def placementsDisjoint : Placement → Placement → Bool
  | .Reg r1, .Reg r2 => !(Nat.beq r1 r2)
  | .Reg r1, .Slice p2 l2 => !(Nat.beq r1 p2) && !(Nat.beq r1 l2)
  | .Slice p1 l1, .Reg r2 => !(Nat.beq p1 r2) && !(Nat.beq l1 r2)
  | .Slice p1 l1, .Slice p2 l2 =>
    !(Nat.beq p1 p2) && !(Nat.beq p1 l2) && !(Nat.beq l1 p2) && !(Nat.beq l1 l2)
  | .Frame o1 s1, .Frame o2 s2 =>
    Nat.ble (o1 + s1) o2 || Nat.ble (o2 + s2) o1
  | .Reg _, .Frame _ _ | .Frame _ _, .Reg _
  | .Slice _ _, .Frame _ _ | .Frame _ _, .Slice _ _ => true
  | .Slot a, .Slot b => !(Nat.beq a b)
  | .Region a, .Region b => !(Nat.beq a b)
  | .Erased, _ | _, .Erased => true
  | _, _ => true

private theorem natBeq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases h : Nat.beq a b with
  | true =>
    have heq := Nat.eq_of_beq_eq_true h
    subst heq; exact (Nat.beq_refl a).symm
  | false =>
    cases h2 : Nat.beq b a with
    | false => rfl
    | true =>
      have heq := Nat.eq_of_beq_eq_true h2
      subst heq; simp at h

theorem placementsDisjoint_symm (p1 p2 : Placement) :
    placementsDisjoint p1 p2 = placementsDisjoint p2 p1 := by
  cases p1 <;> cases p2 <;> simp only [placementsDisjoint]
  · rw [natBeq_comm]
  · rw [natBeq_comm]
  · next r1 p2 l2 => rw [natBeq_comm r1 p2, natBeq_comm r1 l2]
  · exact Bool.or_comm _ _
  · next p1 l1 r2 => rw [natBeq_comm p1 r2, natBeq_comm l1 r2]
  · next p1 l1 p2 l2 =>
    rw [natBeq_comm p1 p2, natBeq_comm p1 l2, natBeq_comm l1 p2, natBeq_comm l1 l2]
    cases Nat.beq p2 p1 <;> cases Nat.beq l2 p1 <;> cases Nat.beq p2 l1 <;> cases Nat.beq l2 l1 <;> rfl
  · rw [natBeq_comm]

/-- Read a value from physical storage `st` according to `Placement`. -/
def readPlacement (st : RaStorage) : Placement → Option Val
  | .Reg r        => st.regs r
  | .Frame off _  => st.stack (st.sp + off)
  | .Slice rp _   => st.regs rp
  | .Slot s       => st.regs (64 + s)
  | .Region r     => st.stack r
  | .Erased       => some .Unit

/-- Write a value to physical storage `st` according to `Placement`. -/
def writePlacement (st : RaStorage) (p : Placement) (v : Val) : RaStorage :=
  match p with
  | .Reg r       => { st with regs := fun k => if Nat.beq k r then some v else st.regs k }
  | .Frame off _ => { st with stack := fun a => if Nat.beq a (st.sp + off) then some v else st.stack a }
  | .Slice rp _  => { st with regs := fun k => if Nat.beq k rp then some v else st.regs k }
  | .Slot s      => { st with regs := fun k => if Nat.beq k (64 + s) then some v else st.regs k }
  | .Region r    => { st with stack := fun a => if Nat.beq a r then some v else st.stack a }
  | .Erased      => st

theorem readPlacement_writePlacement_self (st : RaStorage) (p : Placement) (v : Val)
    (hNotErased : p ≠ .Erased) :
    readPlacement (writePlacement st p v) p = some v := by
  cases p with
  | Reg r => simp [readPlacement, writePlacement]
  | Frame off sz => simp [readPlacement, writePlacement]
  | Slice rp rl => simp [readPlacement, writePlacement]
  | Slot s => simp [readPlacement, writePlacement]
  | Region r => simp [readPlacement, writePlacement]
  | Erased => exact absurd rfl hNotErased

/-- Predicate that a placement is a concrete physical location (`Reg`, `Frame`, or `Slice`). -/
@[inline] def isPhysicalPlacement : Placement → Bool
  | .Reg _ | .Frame _ _ | .Slice _ _ => true
  | _ => false

/-- **Disjoint-Placement Non-Interference Theorem**:
    Writing `v` to a valid physical placement `p1` never alters reading from any valid physical
    placement `p2` that passes `placementsDisjoint p1 p2 = true`! -/
theorem readPlacement_writePlacement_disjoint (st : RaStorage)
    {p1 p2 : Placement} (v : Val)
    (hPhys1 : isPhysicalPlacement p1 = true)
    (hPhys2 : isPhysicalPlacement p2 = true)
    (hVal1 : placementValid st.frameBytes st.callerArgBytes p1 = true)
    (hVal2 : placementValid st.frameBytes st.callerArgBytes p2 = true)
    (hDisj : placementsDisjoint p1 p2 = true) :
    readPlacement (writePlacement st p1 v) p2 = readPlacement st p2 := by
  cases p1 with
  | Reg r1 =>
    cases p2 with
    | Reg r2 =>
      simp only [placementsDisjoint, Bool.not_eq_true'] at hDisj
      simp only [readPlacement, writePlacement]
      rw [natBeq_comm r2 r1, hDisj]; rfl
    | Frame o2 s2 => rfl
    | Slice rp2 rl2 =>
      simp only [placementsDisjoint, Bool.and_eq_true, Bool.not_eq_true'] at hDisj
      simp only [readPlacement, writePlacement]
      rw [natBeq_comm rp2 r1, hDisj.1]; rfl
    | _ => simp [isPhysicalPlacement] at hPhys2
  | Frame o1 s1 =>
    cases p2 with
    | Reg r2 => rfl
    | Frame o2 s2 =>
      simp only [placementValid, Bool.and_eq_true, natBlt_eq_true] at hVal1 hVal2
      simp only [placementsDisjoint, Bool.or_eq_true, Nat.ble_eq] at hDisj
      simp only [readPlacement, writePlacement]
      have hOffNe : st.sp + o2 ≠ st.sp + o1 := by
        rcases hDisj with h1 | h2 <;> omega
      have hBeqFalse : Nat.beq (st.sp + o2) (st.sp + o1) = false := by
        cases h : Nat.beq (st.sp + o2) (st.sp + o1) with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true h) hOffNe
      rw [hBeqFalse]; rfl
    | Slice rp2 rl2 => rfl
    | _ => simp [isPhysicalPlacement] at hPhys2
  | Slice rp1 rl1 =>
    cases p2 with
    | Reg r2 =>
      simp only [placementsDisjoint, Bool.and_eq_true, Bool.not_eq_true'] at hDisj
      simp only [readPlacement, writePlacement]
      rw [natBeq_comm r2 rp1, hDisj.1]; rfl
    | Frame o2 s2 => rfl
    | Slice rp2 rl2 =>
      simp only [placementsDisjoint, Bool.and_eq_true, Bool.not_eq_true'] at hDisj
      simp only [readPlacement, writePlacement]
      rw [natBeq_comm rp2 rp1, hDisj.1.1.1]; rfl
    | _ => simp [isPhysicalPlacement] at hPhys2
  | _ => simp [isPhysicalPlacement] at hPhys1

/-! ## 4. Head-Map & Call-Map Verification -/

/-- Check that placement `p` is disjoint from every location in `rest`. -/
def placementDisjointAll (p : Placement) : List Loc → Bool
  | [] => true
  | l :: rest => placementsDisjoint p l.placement && placementDisjointAll p rest

/-- Check that every location in `locs` is a valid physical placement and pairwise disjoint. -/
def checkLocsValidDisjoint (frameBytes callerArgBytes : Nat) : List Loc → Bool
  | [] => true
  | l :: rest =>
    isPhysicalPlacement l.placement &&
    placementValid frameBytes callerArgBytes l.placement &&
    placementDisjointAll l.placement rest &&
    checkLocsValidDisjoint frameBytes callerArgBytes rest

/-- Write a list of `(loc, val)` pairs into `RaStorage` sequentially. -/
def writeLocs : RaStorage → List Loc → List Val → RaStorage
  | st, [], _ => st
  | st, _, [] => st
  | st, l :: ls, v :: vs => writeLocs (writePlacement st l.placement v) ls vs

/-- Read a list of locations from `RaStorage`. -/
def readLocs (st : RaStorage) : List Loc → Option (List Val)
  | [] => some []
  | l :: ls =>
    match readPlacement st l.placement, readLocs st ls with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem writeLocs_preserves_geom (st : RaStorage) :
    ∀ (ls : List Loc) (vs : List Val),
      (writeLocs st ls vs).sp = st.sp ∧
      (writeLocs st ls vs).frameBytes = st.frameBytes ∧
      (writeLocs st ls vs).callerArgBytes = st.callerArgBytes
  | [], _ => ⟨rfl, rfl, rfl⟩
  | _ :: _, [] => ⟨rfl, rfl, rfl⟩
  | l :: ls, v :: vs => by
    unfold writeLocs
    have hStep : (writePlacement st l.placement v).sp = st.sp ∧
        (writePlacement st l.placement v).frameBytes = st.frameBytes ∧
        (writePlacement st l.placement v).callerArgBytes = st.callerArgBytes := by
      cases l.placement <;> exact ⟨rfl, rfl, rfl⟩
    have ih := writeLocs_preserves_geom (writePlacement st l.placement v) ls vs
    exact ⟨Eq.trans ih.1 hStep.1, Eq.trans ih.2.1 hStep.2.1, Eq.trans ih.2.2 hStep.2.2⟩

theorem readPlacement_writeLocs_disjoint (st : RaStorage) (p : Placement)
    (hPhys : isPhysicalPlacement p = true)
    (hVal : placementValid st.frameBytes st.callerArgBytes p = true) :
    ∀ (ls : List Loc) (vs : List Val),
      checkLocsValidDisjoint st.frameBytes st.callerArgBytes ls = true →
      placementDisjointAll p ls = true →
      readPlacement (writeLocs st ls vs) p = readPlacement st p
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | l :: ls, v :: vs, hOk, hDisj => by
    simp only [checkLocsValidDisjoint, Bool.and_eq_true] at hOk
    simp only [placementDisjointAll, Bool.and_eq_true] at hDisj
    unfold writeLocs
    have hGeom : (writePlacement st l.placement v).frameBytes = st.frameBytes ∧
        (writePlacement st l.placement v).callerArgBytes = st.callerArgBytes := by
      cases l.placement <;> exact ⟨rfl, rfl⟩
    have hVal' : placementValid (writePlacement st l.placement v).frameBytes
        (writePlacement st l.placement v).callerArgBytes p = true := by
      rw [hGeom.1, hGeom.2]; exact hVal
    have hOk' : checkLocsValidDisjoint (writePlacement st l.placement v).frameBytes
        (writePlacement st l.placement v).callerArgBytes ls = true := by
      rw [hGeom.1, hGeom.2]; exact hOk.2
    rw [readPlacement_writeLocs_disjoint (writePlacement st l.placement v) p hPhys hVal' ls vs hOk' hDisj.2]
    have hDisjLP : placementsDisjoint l.placement p = true := by
      rw [placementsDisjoint_symm]; exact hDisj.1
    exact readPlacement_writePlacement_disjoint st v hOk.1.1.1 hPhys hOk.1.1.2 hVal hDisjLP

/-- **Head-Map Roundtrip Lemma**: writing `vs` into valid, pairwise-disjoint `ls` and reading
    `ls` back recovers `some vs` with zero register or stack-slot aliasing! -/
theorem readLocs_writeLocs_roundtrip (st : RaStorage) (ls : List Loc) (vs : List Val)
    (hLen : ls.length = vs.length)
    (hOk : checkLocsValidDisjoint st.frameBytes st.callerArgBytes ls = true) :
    readLocs (writeLocs st ls vs) ls = some vs := by
  induction ls generalizing st vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => nomatch hLen
  | cons l ls ih =>
    cases vs with
    | nil => nomatch hLen
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [checkLocsValidDisjoint, Bool.and_eq_true] at hOk
      unfold writeLocs readLocs
      have hGeom : (writePlacement st l.placement v).frameBytes = st.frameBytes ∧
          (writePlacement st l.placement v).callerArgBytes = st.callerArgBytes := by
        cases l.placement <;> exact ⟨rfl, rfl⟩
      have hOk' : checkLocsValidDisjoint (writePlacement st l.placement v).frameBytes
          (writePlacement st l.placement v).callerArgBytes ls = true := by
        rw [hGeom.1, hGeom.2]; exact hOk.2
      have hValL' : placementValid (writePlacement st l.placement v).frameBytes
          (writePlacement st l.placement v).callerArgBytes l.placement = true := by
        rw [hGeom.1, hGeom.2]; exact hOk.1.1.2
      have hNotErased : l.placement ≠ .Erased := by
        intro hE; rw [hE] at hOk; simp [isPhysicalPlacement] at hOk
      have hReadHead : readPlacement (writeLocs (writePlacement st l.placement v) ls vs) l.placement = some v := by
        rw [readPlacement_writeLocs_disjoint (writePlacement st l.placement v) l.placement hOk.1.1.1 hValL' ls vs hOk' hOk.1.2]
        exact readPlacement_writePlacement_self st l.placement v hNotErased
      have hReadTail := ih (writePlacement st l.placement v) vs hLen hOk'
      rw [hReadHead, hReadTail]

/-- Head-map verification for one target `a64.phys` block. -/
def checkRaHeadMap {Wo : Oracle} {X : Exts} (frameBytes callerArgBytes : Nat)
    (hm : HeadMap) (blk : Block (A64PhysD Wo X)) : Bool :=
  Nat.beq hm.paramNodes.length blk.params.length &&
  Nat.beq hm.paramLocs.length blk.params.length &&
  checkLocsValidDisjoint frameBytes callerArgBytes hm.paramLocs

/-- **RA Head-Map Soundness (`ra_head_map_sound`)**:
    When `checkRaHeadMap frameBytes callerArgBytes hm blk = true`, passing `vs` (`vs.length = blk.params.length`)
    into `hm.paramLocs` stores every block parameter in a valid non-aliasing register or frame slot
    such that reading `hm.paramLocs` recovers `some vs` identically! -/
theorem ra_head_map_sound {Wo : Oracle} {X : Exts}
    {st : RaStorage} {hm : HeadMap} {blk : Block (A64PhysD Wo X)} {vs : List Val}
    (hChk : checkRaHeadMap st.frameBytes st.callerArgBytes hm blk = true)
    (hLen : vs.length = blk.params.length) :
    readLocs (writeLocs st hm.paramLocs vs) hm.paramLocs = some vs := by
  simp only [checkRaHeadMap, Bool.and_eq_true] at hChk
  have hLocLen : hm.paramLocs.length = vs.length := by
    rw [Nat.eq_of_beq_eq_true hChk.1.2, hLen]
  exact readLocs_writeLocs_roundtrip st hm.paramLocs vs hLocLen hChk.2

/-- Check that a placement survives an AAPCS64 call: either a callee-saved GPR in `savedSet`
    or a frame slot strictly inside the caller's own frame `[0, frameBytes)`. -/
@[inline] def placementSurvivesCall (frameBytes savedSet : Nat) : Placement → Bool
  | .Reg r => bitsTest savedSet r && bitsTest a64CalleeSavedMask r
  | .Frame off sz => natBlt 0 sz && Nat.ble (off + sz) frameBytes
  | .Slice rp rl =>
    bitsTest savedSet rp && bitsTest a64CalleeSavedMask rp &&
    bitsTest savedSet rl && bitsTest a64CalleeSavedMask rl
  | .Erased => true
  | _ => false

/-- Check that an argument placement conforms to AAPCS64 (`x0..x7` or outgoing stack slot). -/
@[inline] def argPlacementAapcs64 (frameBytes : Nat) : Nat → Placement → Bool
  | idx, .Reg r => natBlt idx 8 && Nat.beq r idx
  | idx, .Frame off sz => Nat.ble 8 idx && natBlt 0 sz && Nat.ble (off + sz) frameBytes
  | _, _ => false

def checkArgLocsAapcs64 (frameBytes : Nat) : Nat → List Loc → Bool
  | _, [] => true
  | idx, l :: ls => argPlacementAapcs64 frameBytes idx l.placement && checkArgLocsAapcs64 frameBytes (idx + 1) ls

/-- Check that a return placement conforms to AAPCS64 (`x0..x1`). -/
@[inline] def retPlacementAapcs64 : Nat → Placement → Bool
  | idx, .Reg r => natBlt idx 2 && Nat.beq r idx
  | _, _ => false

def checkRetLocsAapcs64 : Nat → List Loc → Bool
  | _, [] => true
  | idx, l :: ls => retPlacementAapcs64 idx l.placement && checkRetLocsAapcs64 (idx + 1) ls

/-- Call-map verification for one call site:
    checks AAPCS64 arg/ret placement, disjointness, `x19..x30` callee-saved mask, and that every
    live-across-call placement resides in a callee-saved register or caller frame slot! -/
def checkRaCallMap (frameBytes callerArgBytes : Nat) (cm : CallMap)
    (calleeIface : MachIface) (liveAcrossLocs : List Loc) : Bool :=
  Nat.beq cm.argLocs.length calleeIface.arity &&
  Nat.beq cm.retLocs.length calleeIface.retArity &&
  checkLocsValidDisjoint frameBytes callerArgBytes cm.argLocs &&
  checkLocsValidDisjoint frameBytes callerArgBytes cm.retLocs &&
  checkArgLocsAapcs64 frameBytes 0 cm.argLocs &&
  checkRetLocsAapcs64 0 cm.retLocs &&
  bitsSubset a64CalleeSavedMask cm.savedSet &&
  liveAcrossLocs.all (fun l => placementSurvivesCall frameBytes cm.savedSet l.placement)

/-- Callee AAPCS64 preservation relation between caller pre-call storage `st0` and post-call `st1`:
    every callee-saved register `x19..x30` and every byte in the caller's own stack frame
    `[st0.sp, st0.sp + st0.frameBytes)` is preserved across the call! -/
def CalleePreservesAapcs64 (st0 st1 : RaStorage) : Prop :=
  st1.sp = st0.sp ∧
  st1.frameBytes = st0.frameBytes ∧
  (∀ r, bitsTest a64CalleeSavedMask r = true → st1.regs r = st0.regs r) ∧
  (∀ off, off < st0.frameBytes → st1.stack (st0.sp + off) = st0.stack (st0.sp + off))

/-- **RA Call-Map Soundness (`ra_call_map_sound`)**:
    If `checkRaCallMap` accepts call map `cm` and the callee obeys `CalleePreservesAapcs64 st0 st1`,
    then EVERY caller value live across the call (`l ∈ liveAcrossLocs`) reads the exact same
    value before and after the call! -/
theorem ra_call_map_sound {st0 st1 : RaStorage} {cm : CallMap}
    {calleeIface : MachIface} {liveAcrossLocs : List Loc}
    (hChk : checkRaCallMap st0.frameBytes st0.callerArgBytes cm calleeIface liveAcrossLocs = true)
    (hCallee : CalleePreservesAapcs64 st0 st1)
    {l : Loc} (hMem : l ∈ liveAcrossLocs) :
    readPlacement st1 l.placement = readPlacement st0 l.placement := by
  simp only [checkRaCallMap, Bool.and_eq_true, List.all_eq_true] at hChk
  have hSurv := hChk.2 l hMem
  rcases hCallee with ⟨hSp, _, hRegs, hStack⟩
  cases hp : l.placement with
  | Reg r =>
    rw [hp] at hSurv
    simp only [placementSurvivesCall, Bool.and_eq_true] at hSurv
    exact hRegs r hSurv.2
  | Frame off sz =>
    rw [hp] at hSurv
    simp only [placementSurvivesCall, Bool.and_eq_true, natBlt_eq_true, Nat.ble_eq] at hSurv
    simp only [readPlacement, hSp]
    exact hStack off (by omega)
  | Slice rp rl =>
    rw [hp] at hSurv
    simp only [placementSurvivesCall, Bool.and_eq_true] at hSurv
    exact hRegs rp hSurv.1.1.2
  | Erased => rfl
  | Slot _ => rw [hp] at hSurv; nomatch hSurv
  | Region _ => rw [hp] at hSurv; nomatch hSurv

/-! ## 5. Post-Fixpoint `LiveSet` Soundness -/

/-- Two `Radix Val` block environments agree on every slot bit set in `liveMask`. -/
def EnvAgreeOnMask (liveMask : Nat) (env1 env2 : Radix Val) : Prop :=
  ∀ s : Nat, bitsTest liveMask s = true → env1.get s = env2.get s

theorem EnvAgreeOnMask.mono {m1 m2 : Nat} {env1 env2 : Radix Val}
    (hSub : bitsSubset m1 m2 = true) (hAg : EnvAgreeOnMask m2 env1 env2) :
    EnvAgreeOnMask m1 env1 env2 :=
  fun s hs => hAg s (bitsSubset_spec hSub s hs)

/-- **Operand Liveness Lemma**: if `opndUseBit np o ⊆ liveMask`, then `evalOpnd` returns
    the exact same result on any two environments agreeing on `liveMask`! -/
theorem evalOpnd_of_live_mask {D : Dialect}
    {np nR liveMask : Nat} {env1 env2 : Radix D.Val} {o : Opnd D}
    (hSub : ∀ s, bitsTest (opndUseBit np o) s = true → bitsTest liveMask s = true)
    (hAg : ∀ s, bitsTest liveMask s = true → env1.get s = env2.get s) :
    evalOpnd np nR env1 o = evalOpnd np nR env2 o := by
  cases o with
  | Lit v => rfl
  | Param k =>
    simp only [evalOpnd]
    cases natBlt k np with
    | false => rfl
    | true => simp only [↓reduceIte]; exact hAg k (hSub k (bitsTest_bit_self k))
  | Res k =>
    simp only [evalOpnd]
    cases natBlt k nR with
    | false => rfl
    | true => simp only [↓reduceIte]; exact hAg (np + k) (hSub (np + k) (bitsTest_bit_self (np + k)))

theorem evalOpnd_of_live_subset {D : Dialect}
    {np nR liveMask : Nat} {env1 env2 : Radix D.Val} {o : Opnd D}
    (hSub : bitsSubset (opndUseBit np o) liveMask = true)
    (hAg : ∀ s, bitsTest liveMask s = true → env1.get s = env2.get s) :
    evalOpnd np nR env1 o = evalOpnd np nR env2 o :=
  evalOpnd_of_live_mask (fun s hs => bitsSubset_spec hSub s hs) hAg

/-- **Operand-List Liveness Lemma**: if `opndsUseMask np os ⊆ liveMask`, then `evalOpnds`
    evaluates identically on `env1` and `env2`! -/
theorem evalOpnds_of_live_mask {D : Dialect} {np nR liveMask : Nat} {env1 env2 : Radix D.Val} :
    ∀ (os : List (Opnd D)),
      (∀ s, bitsTest (opndsUseMask np os) s = true → bitsTest liveMask s = true) →
      (∀ s, bitsTest liveMask s = true → env1.get s = env2.get s) →
      evalOpnds np nR env1 os = evalOpnds np nR env2 os
  | [], _, _ => rfl
  | o :: os, hSub, hAg => by
    unfold evalOpnds
    have hHead : evalOpnd np nR env1 o = evalOpnd np nR env2 o :=
      evalOpnd_of_live_mask
        (fun s hs => hSub s (by change bitsTest (bitsUnion (opndUseBit np o) (opndsUseMask np os)) s = true; rw [bitsTest_union, hs]; rfl)) hAg
    have hTail : evalOpnds np nR env1 os = evalOpnds np nR env2 os :=
      evalOpnds_of_live_mask os
        (fun s hs => hSub s (by change bitsTest (bitsUnion (opndUseBit np o) (opndsUseMask np os)) s = true; rw [bitsTest_union, hs, Bool.or_true])) hAg
    rw [hHead, hTail]

/-- Helper: `bindResults` writes only slots `[slot, slot + vs.length)` and leaves all other slots
    unchanged, and writes identical values into `[slot, slot + vs.length)` on both environments! -/
theorem bindResults_get_agree {D : Dialect} (envDepth : Nat)
    (slot : Nat) (vs : List D.Val) (env1 env2 : Radix D.Val) (s : Nat)
    (hBd1 : Radix.BoundedDepth envDepth env1)
    (hBd2 : Radix.BoundedDepth envDepth env2)
    (hRange : slot + vs.length ≤ 16 ^ envDepth)
    (hCond : slot ≤ s ∧ s < slot + vs.length ∨ env1.get s = env2.get s) :
    (bindResults (D := D) envDepth slot vs env1).get s =
    (bindResults (D := D) envDepth slot vs env2).get s := by
  induction vs generalizing slot env1 env2 with
  | nil =>
    rcases hCond with ⟨h1, h2⟩ | hEq
    · simp at h2; exact False.elim (Nat.not_lt_of_ge h1 h2)
    · exact hEq
  | cons v vs ih =>
    unfold bindResults
    have hSlotLt : slot < 16 ^ envDepth := by simp only [List.length_cons] at hRange; omega
    have hRange' : slot + 1 + vs.length ≤ 16 ^ envDepth := by simp only [List.length_cons] at hRange; omega
    apply ih (slot + 1) (env1.putDepth envDepth slot v) (env2.putDepth envDepth slot v)
      (Radix.boundedDepth_putDepth envDepth env1 slot v hBd1)
      (Radix.boundedDepth_putDepth envDepth env2 slot v hBd2) hRange'
    cases hEq : Nat.beq s slot with
    | true =>
      have hs : s = slot := Nat.eq_of_beq_eq_true hEq
      subst hs
      right
      rw [Radix.get_putDepth_self envDepth env1 s v hSlotLt,
          Radix.get_putDepth_self envDepth env2 s v hSlotLt]
    | false =>
      have hNe : s ≠ slot := fun h => by subst h; simp at hEq
      rcases hCond with ⟨hLo, hHi⟩ | hAg
      · left; simp only [List.length_cons] at hHi; exact ⟨by omega, by omega⟩
      · right
        rw [Radix.get_putDepth_ne envDepth env1 slot s v hBd1 hSlotLt hNe,
            Radix.get_putDepth_ne envDepth env2 slot s v hBd2 hSlotLt hNe, hAg]

/-- **Post-Fixpoint `LiveSet` Instruction-Step Soundness**:
    For one instruction `(inst, resTys)` verified by `checkInstsLivePostFixpoint`:
    1. Every operand read by `inst` evaluates identically on `env1` and `env2` agreeing on `curLive`.
    2. After binding any `resVals` (`resVals.length = resTys.length`) at `[curSlot, curSlot + resVals.length)`,
       the resulting environments agree on `afterLive`! -/
theorem live_postfixpoint_inst_step_sound {D : Dialect}
    {np nR curSlot curLive afterLive envDepth : Nat}
    {inst : Inst D} {resTys : List D.Ty} {resVals : List D.Val}
    {env1 env2 : Radix D.Val}
    (hSub : bitsSubset (bitsUnion (instUseMask np inst) (bitsDiff afterLive (defRangeMask curSlot resTys.length))) curLive = true)
    (hLen : resVals.length = resTys.length)
    (hBd1 : Radix.BoundedDepth envDepth env1)
    (hBd2 : Radix.BoundedDepth envDepth env2)
    (hRange : curSlot + resVals.length ≤ 16 ^ envDepth)
    (hAg : ∀ s, bitsTest curLive s = true → env1.get s = env2.get s) :
    (match inst with
     | .Op _ args | .Call _ args => evalOpnds np nR env1 args = evalOpnds np nR env2 args
     | .CallInd fnOp args =>
       evalOpnd np nR env1 fnOp = evalOpnd np nR env2 fnOp ∧
       evalOpnds np nR env1 args = evalOpnds np nR env2 args) ∧
    (∀ s, bitsTest afterLive s = true →
      (bindResults (D := D) envDepth curSlot resVals env1).get s =
      (bindResults (D := D) envDepth curSlot resVals env2).get s) := by
  have hUseSub : ∀ s, bitsTest (instUseMask np inst) s = true → bitsTest curLive s = true :=
    bitsSubset_union_left hSub
  have hDiffSub : ∀ s, bitsTest (bitsDiff afterLive (defRangeMask curSlot resTys.length)) s = true →
      bitsTest curLive s = true :=
    bitsSubset_union_right hSub
  constructor
  · cases inst with
    | Op _ args => exact evalOpnds_of_live_mask args hUseSub hAg
    | Call _ args => exact evalOpnds_of_live_mask args hUseSub hAg
    | CallInd fnOp args =>
      refine ⟨evalOpnd_of_live_mask (fun s hs => hUseSub s (by change bitsTest (bitsUnion (opndUseBit np fnOp) (opndsUseMask np args)) s = true; rw [bitsTest_union, hs]; rfl)) hAg,
              evalOpnds_of_live_mask args (fun s hs => hUseSub s (by change bitsTest (bitsUnion (opndUseBit np fnOp) (opndsUseMask np args)) s = true; rw [bitsTest_union, hs, Bool.or_true])) hAg⟩
  · intro s hsAfter
    apply bindResults_get_agree envDepth curSlot resVals env1 env2 s hBd1 hBd2 hRange
    cases hInDef : bitsTest (defRangeMask curSlot resTys.length) s with
    | true =>
      rw [bitsTest_defRangeMask, Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true] at hInDef
      left; rw [hLen]; exact hInDef
    | false =>
      right
      have hsDiff : bitsTest (bitsDiff afterLive (defRangeMask curSlot resTys.length)) s = true := by
        rw [bitsTest_bitsDiff, hsAfter, hInDef]; rfl
      exact hAg s (hDiffSub s hsDiff)

/-- Helper: `checkEdgeLiveArgs` ensures every parameter `j` live in `succLiveIn` has its
    edge argument evaluated identically on environments agreeing on `curLiveOut`. -/
theorem checkEdgeLiveArgs_sound {D : Dialect} {np nR curLiveOut succLiveIn : Nat}
    {env1 env2 : Radix D.Val} :
    ∀ (j : Nat) (args : List (Opnd D)),
      checkEdgeLiveArgs np curLiveOut succLiveIn j args = true →
      (∀ s, bitsTest curLiveOut s = true → env1.get s = env2.get s) →
      ∀ (k : Nat) (o : Opnd D),
        listNth args k = some o →
        bitsTest succLiveIn (j + k) = true →
        evalOpnd np nR env1 o = evalOpnd np nR env2 o
  | _, [], _, _, _, _, hNth, _ => by simp [listNth] at hNth
  | j, a :: as_, hChk, hAg, 0, o, hNth, hLive => by
    simp only [listNth, Option.some.injEq] at hNth; subst hNth
    simp only [checkEdgeLiveArgs, Bool.and_eq_true] at hChk
    have hLiveJ : bitsTest succLiveIn j = true := by simpa using hLive
    rw [hLiveJ] at hChk
    exact evalOpnd_of_live_mask (fun s hs => bitsSubset_spec hChk.1 s hs) hAg
  | j, a :: as_, hChk, hAg, k + 1, o, hNth, hLive => by
    simp only [listNth] at hNth
    simp only [checkEdgeLiveArgs, Bool.and_eq_true] at hChk
    have hLive' : bitsTest succLiveIn ((j + 1) + k) = true := by
      have hAr : j + 1 + k = j + (k + 1) := by omega
      rw [hAr]; exact hLive
    exact checkEdgeLiveArgs_sound (j + 1) as_ hChk.2 hAg k o hNth hLive'

/-- **Post-Fixpoint `LiveSet` Block Terminator & Edge Soundness**:
    If `checkBlockLiveness liveMap b blk = true` with `liveMap.get b = some ls`, then:
    1. Every direct operand of `blk.term` (branch condition, switch scrutinee, return/tailcall args)
       is covered by `ls.liveOut`, so it evaluates identically on environments agreeing on `ls.liveOut`.
    2. For every outgoing edge `e` to successor `e.to` with `liveMap.get e.to = some succLs`,
       every edge argument corresponding to a live parameter `k` (`bitsTest succLs.liveIn k = true`)
       evaluates identically on environments agreeing on `ls.liveOut`! -/
theorem live_postfixpoint_block_sound {D : Dialect}
    {liveMap : Radix LiveSet} {b nR : Nat} {blk : Block D} {ls : LiveSet}
    {env1 env2 : Radix D.Val}
    (hGet : liveMap.get b = some ls)
    (hChk : checkBlockLiveness liveMap b blk = true)
    (hAg : ∀ s, bitsTest ls.liveOut s = true → env1.get s = env2.get s) :
    (match blk.term with
     | .Jump e =>
       ∃ succLs, liveMap.get e.to = some succLs ∧
         ∀ k o, listNth e.args k = some o → bitsTest succLs.liveIn k = true →
           evalOpnd blk.params.length nR env1 o = evalOpnd blk.params.length nR env2 o
     | .Branch cond eT eF =>
       evalOpnd blk.params.length nR env1 cond = evalOpnd blk.params.length nR env2 cond ∧
       (∃ succT, liveMap.get eT.to = some succT ∧
         ∀ k o, listNth eT.args k = some o → bitsTest succT.liveIn k = true →
           evalOpnd blk.params.length nR env1 o = evalOpnd blk.params.length nR env2 o) ∧
       (∃ succF, liveMap.get eF.to = some succF ∧
         ∀ k o, listNth eF.args k = some o → bitsTest succF.liveIn k = true →
           evalOpnd blk.params.length nR env1 o = evalOpnd blk.params.length nR env2 o)
     | .Switch scrut _ dflt =>
       evalOpnd blk.params.length nR env1 scrut = evalOpnd blk.params.length nR env2 scrut ∧
       (∃ succD, liveMap.get dflt.to = some succD ∧
         ∀ k o, listNth dflt.args k = some o → bitsTest succD.liveIn k = true →
           evalOpnd blk.params.length nR env1 o = evalOpnd blk.params.length nR env2 o)
     | .TailCall _ args => evalOpnds blk.params.length nR env1 args = evalOpnds blk.params.length nR env2 args
     | .Return rets => evalOpnds blk.params.length nR env1 rets = evalOpnds blk.params.length nR env2 rets
     | .Trap _ => True) := by
  unfold checkBlockLiveness at hChk
  rw [hGet] at hChk; dsimp only at hChk
  cases hBody : checkInstsLivePostFixpoint blk.params.length blk.params.length ls.liveIn blk.body ls.instLiveOut with
  | none => rw [hBody] at hChk; nomatch hChk
  | some endLive =>
    rw [hBody] at hChk; dsimp only at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨_, hTermUse⟩, hTermEdges⟩
    cases hTerm : blk.term with
    | Jump e =>
      rw [hTerm] at hTermEdges; dsimp only at hTermEdges ⊢
      unfold checkEdgeLive at hTermEdges
      cases hS : liveMap.get e.to with
      | none => rw [hS] at hTermEdges; nomatch hTermEdges
      | some succLs =>
        rw [hS] at hTermEdges
        exact ⟨succLs, rfl, fun k o hNth hL =>
          checkEdgeLiveArgs_sound 0 e.args hTermEdges hAg k o hNth (by simpa using hL)⟩
    | Branch cond eT eF =>
      rw [hTerm] at hTermUse hTermEdges; dsimp only at hTermUse hTermEdges ⊢
      simp only [Bool.and_eq_true] at hTermEdges
      refine ⟨evalOpnd_of_live_mask (fun s hs => bitsSubset_spec hTermUse s hs) hAg, ?_, ?_⟩
      · unfold checkEdgeLive at hTermEdges
        cases hST : liveMap.get eT.to with
        | none => rw [hST] at hTermEdges; nomatch hTermEdges.1
        | some succT =>
          rw [hST] at hTermEdges
          exact ⟨succT, rfl, fun k o hNth hL =>
            checkEdgeLiveArgs_sound 0 eT.args hTermEdges.1 hAg k o hNth (by simpa using hL)⟩
      · unfold checkEdgeLive at hTermEdges
        cases hSF : liveMap.get eF.to with
        | none => rw [hSF] at hTermEdges; nomatch hTermEdges.2
        | some succF =>
          rw [hSF] at hTermEdges
          exact ⟨succF, rfl, fun k o hNth hL =>
            checkEdgeLiveArgs_sound 0 eF.args hTermEdges.2 hAg k o hNth (by simpa using hL)⟩
    | Switch scrut casesTree dflt =>
      rw [hTerm] at hTermUse hTermEdges; dsimp only at hTermUse hTermEdges ⊢
      simp only [Bool.and_eq_true] at hTermEdges
      refine ⟨evalOpnd_of_live_mask (fun s hs => bitsSubset_spec hTermUse s hs) hAg, ?_⟩
      unfold checkEdgeLive at hTermEdges
      cases hSD : liveMap.get dflt.to with
      | none => rw [hSD] at hTermEdges; nomatch hTermEdges.1
      | some succD =>
        rw [hSD] at hTermEdges
        exact ⟨succD, rfl, fun k o hNth hL =>
          checkEdgeLiveArgs_sound 0 dflt.args hTermEdges.1 hAg k o hNth (by simpa using hL)⟩
    | TailCall _ args =>
      rw [hTerm] at hTermUse; dsimp only at hTermUse ⊢
      exact evalOpnds_of_live_mask args (fun s hs => bitsSubset_spec hTermUse s hs) hAg
    | Return rets =>
      rw [hTerm] at hTermUse; dsimp only at hTermUse ⊢
      exact evalOpnds_of_live_mask rets (fun s hs => bitsSubset_spec hTermUse s hs) hAg
    | Trap _ => trivial

/-- **Post-Fixpoint Over-Approximation Theorem**:
    For any instruction sequence checked by `checkInstsLivePostFixpoint`, every slot used by any
    instruction in the sequence (that is not defined earlier in the sequence) is guaranteed to be
    set in `curLive`! Hence any verified post-fixpoint over-approximates exact backward liveness. -/
theorem live_postfixpoint_overapprox {D : Dialect} (np : Nat) :
    ∀ (curSlot curLive endLive : Nat) (body : List (Inst D × List D.Ty)) (instLive : List Nat),
      checkInstsLivePostFixpoint np curSlot curLive body instLive = some endLive →
      ∀ (s : Nat), s < curSlot →
        bitsTest endLive s = true →
        bitsTest curLive s = true
  | _, curLive, endLive, [], [], hChk, s, _, hsEnd => by
    unfold checkInstsLivePostFixpoint at hChk
    injection hChk with hEq; subst hEq; exact hsEnd
  | curSlot, curLive, endLive, (inst, resTys) :: rest, afterLive :: restAfter, hChk, s, hLt, hsEnd => by
    change checkInstLiveStep np curSlot curLive (inst, resTys) (afterLive :: restAfter)
      (fun cs cl al => checkInstsLivePostFixpoint np cs cl rest al) = some endLive at hChk
    unfold checkInstLiveStep at hChk
    dsimp only at hChk
    have hChk' :
        (if bitsSubset (bitsUnion (instUseMask np inst) (bitsDiff afterLive (defRangeMask curSlot resTys.length))) curLive then
          checkInstsLivePostFixpoint np (curSlot + resTys.length) afterLive rest restAfter else none) = some endLive := by
      cases resTys with
      | nil => exact hChk
      | cons x xs =>
        cases xs with
        | nil =>
          have hOne : defRangeMask curSlot 1 = Nat.shiftLeft 1 curSlot := by
            change Nat.lor 0 (Nat.shiftLeft 1 curSlot) = Nat.shiftLeft 1 curSlot
            exact Nat.zero_or _
          rw [show [x].length = 1 from rfl, hOne]
          exact hChk
        | cons y ys => exact hChk
    clear hChk
    cases hSub : bitsSubset (bitsUnion (instUseMask np inst) (bitsDiff afterLive (defRangeMask curSlot resTys.length))) curLive with
    | false => simp only [hSub, Bool.false_eq_true, ↓reduceIte] at hChk'; nomatch hChk'
    | true =>
      simp only [hSub, ↓reduceIte] at hChk'
      have hsAfter : bitsTest afterLive s = true :=
        live_postfixpoint_overapprox np (curSlot + resTys.length) afterLive endLive rest restAfter hChk' s (by omega) hsEnd
      have hNotDef : bitsTest (defRangeMask curSlot resTys.length) s = false := by
        rw [bitsTest_defRangeMask]
        have hBleFalse : Nat.ble curSlot s = false := by
          cases hc : Nat.ble curSlot s with
          | false => rfl
          | true => have := Nat.ble_eq.mp hc; omega
        rw [hBleFalse]; rfl
      have hsDiff : bitsTest (bitsDiff afterLive (defRangeMask curSlot resTys.length)) s = true := by
        rw [bitsTest_bitsDiff, hsAfter, hNotDef]; rfl
      exact bitsSubset_union_right hSub s hsDiff
  | _, _, _, _ :: _, [], hChk, _, _, _ => by
    unfold checkInstsLivePostFixpoint checkInstLiveStep at hChk; nomatch hChk
  | _, _, _, [], _ :: _, hChk, _, _, _ => by
    unfold checkInstsLivePostFixpoint at hChk; nomatch hChk

/-! ## 6. Callee-Saved Preservation Verification -/

/-- Record of callee-saved register saves/restores in a physical function's prologue & epilogue. -/
structure CalleeSaveRecord : Type where
  clobberedMask : Nat               -- packed bitset of GPRs written by function body
  savedMask     : Nat               -- packed bitset of GPRs saved in prologue
  restoredMask  : Nat               -- packed bitset of GPRs restored in epilogue
  saveSlots     : List (Nat × Nat)  -- `(reg, frameOffset)` pairs saved & restored
  deriving DecidableEq, Repr

/-- Decidable check that every clobbered AAPCS64 callee-saved register (`x19..x30`) is saved
    in the prologue and restored in the epilogue, with all save slots inside `[0, frameBytes)`. -/
def checkCalleeSaved (frameBytes : Nat) (csr : CalleeSaveRecord) : Bool :=
  let needSave := bitsInter csr.clobberedMask a64CalleeSavedMask
  bitsSubset needSave csr.savedMask &&
  bitsSubset csr.savedMask csr.restoredMask &&
  csr.saveSlots.all (fun p =>
    bitsTest a64CalleeSavedMask p.1 &&
    Nat.ble (p.2 + 8) frameBytes &&
    Nat.beq (p.2 % 8) 0)

/-- Execution model of prologue save -> body clobber -> epilogue restore for GPR `r`. -/
def runWithCalleeSaves (csr : CalleeSaveRecord) (entryRegs bodyRegs : Nat → Option Val) : Nat → Option Val :=
  fun r =>
    if bitsTest csr.savedMask r && bitsTest csr.restoredMask r then
      entryRegs r
    else if bitsTest csr.clobberedMask r then
      bodyRegs r
    else
      entryRegs r

/-- **Callee-Saved Preservation Soundness (`ra_callee_saved_sound`)**:
    If `checkCalleeSaved frameBytes csr = true`, then for EVERY AAPCS64 callee-saved register `r`
    (`x19..x30`, i.e. `bitsTest a64CalleeSavedMask r = true`), its value on return equals its
    value on entry! -/
theorem ra_callee_saved_sound {frameBytes : Nat} {csr : CalleeSaveRecord}
    (hChk : checkCalleeSaved frameBytes csr = true)
    (entryRegs bodyRegs : Nat → Option Val)
    {r : Nat} (hCs : bitsTest a64CalleeSavedMask r = true) :
    runWithCalleeSaves csr entryRegs bodyRegs r = entryRegs r := by
  simp only [checkCalleeSaved, Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨hNeedSub, hRestSub⟩, _⟩
  unfold runWithCalleeSaves
  cases hClob : bitsTest csr.clobberedMask r with
  | false =>
    cases hSav : (bitsTest csr.savedMask r && bitsTest csr.restoredMask r) <;> rfl
  | true =>
    have hNeed : bitsTest (bitsInter csr.clobberedMask a64CalleeSavedMask) r = true := by
      rw [bitsTest_inter, hClob, hCs]; rfl
    have hSaved : bitsTest csr.savedMask r = true := bitsSubset_spec hNeedSub r hNeed
    have hRest : bitsTest csr.restoredMask r = true := bitsSubset_spec hRestSub r hSaved
    rw [hSaved, hRest]; rfl

/-! ## 7. Frame-Bounds Check & Refusal of Frames > `G` (4096 B) Lacking Stack Probes -/

/-- Decidable check that a single `A64PhysOp` stack access stays within `[0, frameBytes + callerArgBytes)`. -/
def checkOpFrameBounds (frameBytes callerArgBytes : Nat) : A64PhysOp → Bool
  | .LdrPhys w baseReg off =>
    if Nat.beq baseReg A64_SP then
      decide (0 ≤ off) && Nat.ble (off.toNat + w.byteSize) (frameBytes + callerArgBytes)
    else true
  | .StrPhys w baseReg off =>
    if Nat.beq baseReg A64_SP then
      decide (0 ≤ off) && Nat.ble (off.toNat + w.byteSize) (frameBytes + callerArgBytes)
    else true
  | _ => true

/-- Check every instruction in a block body obeys `checkOpFrameBounds`. -/
def checkInstsFrameBounds {Wo : Oracle} {X : Exts} (frameBytes callerArgBytes : Nat) :
    List (Inst (A64PhysD Wo X) × List MirRegTy) → Bool
  | [] => true
  | (.Op op _, _) :: rest =>
    checkOpFrameBounds frameBytes callerArgBytes op && checkInstsFrameBounds frameBytes callerArgBytes rest
  | _ :: rest => checkInstsFrameBounds frameBytes callerArgBytes rest

/-- Check every block in `fp` keeps all SP-relative stack accesses inside `[0, frameBytes + callerArgBytes)`. -/
def checkFunFrameBounds {Wo : Oracle} {X : Exts} (fp : Fun (A64PhysD Wo X)) (callerArgBytes : Nat) : Bool :=
  Nat.beq (fp.spec.frameBytes % A64_STACK_ALIGN) 0 &&
  fp.blocks.all (fun _ blk => checkInstsFrameBounds fp.spec.frameBytes callerArgBytes blk.body)

/-- **Mandatory Stack-Probe Gate**:
    Refuses ANY function whose frame size exceeds `G` (`A64_GUARD_MIN = 4096` bytes) without
    a certified 4 KB stack-probe prologue (`hasProbe = true`)! -/
@[inline] def checkStackProbeRequired (frameBytes : Nat) (hasProbe : Bool) : Bool :=
  !(natBlt A64_GUARD_MIN frameBytes) || hasProbe

/-- Per-function register-allocation verification witness (`RaWitness`). -/
structure RaWitness : Type where
  callerArgBytes  : Nat := 0
  calleeSave      : CalleeSaveRecord := { clobberedMask := 0, savedMask := 0, restoredMask := 0, saveSlots := [] }
  callSites       : List (FunId × CallMap × List Loc) := []
  deriving DecidableEq, Repr

/-- Complete per-function A64 Register-Allocation & Frame Checker (`ra_check_fun`):
    1. Post-fixpoint `LiveSet` verification (`Pcb.checkFunctionLiveness`);
    2. Block head-map register/stack-slot validity & non-aliasing (`checkRaHeadMap`);
    3. Call-site AAPCS64 arg/ret & live-across-call verification (`checkRaCallMap`);
    4. Callee-saved register save/restore verification (`checkCalleeSaved`);
    5. 16-byte stack alignment & frame-bounds verification (`checkFunFrameBounds`);
    6. Refusal of any frame `> G` (4096 B) lacking stack probes (`checkStackProbeRequired`)! -/
def ra_check_fun {Wo : Oracle} {X : Exts}
    (fp : Fun (A64PhysD Wo X)) (w : SimWitness)
    (callees : Tree FunId MachIface) (ra : RaWitness) : Bool :=
  checkFunctionLiveness fp w.live &&
  fp.blocks.all (fun b blk =>
    match w.heads.getNat b with
    | none => false
    | some hm => checkRaHeadMap fp.spec.frameBytes ra.callerArgBytes hm blk) &&
  ra.callSites.all (fun entry =>
    match callees.get entry.1 with
    | none => false
    | some gi => checkRaCallMap fp.spec.frameBytes ra.callerArgBytes entry.2.1 gi entry.2.2) &&
  checkCalleeSaved fp.spec.frameBytes ra.calleeSave &&
  checkFunFrameBounds fp ra.callerArgBytes &&
  checkStackProbeRequired fp.spec.frameBytes fp.spec.hasProbe

/-- **Theorem (`ra_refuses_unprobed_large_frame`)**:
    The RA checker ALWAYS refuses any function with `frameBytes > 4096` (`A64_GUARD_MIN`)
    and `hasProbe = false`! -/
theorem ra_refuses_unprobed_large_frame {Wo : Oracle} {X : Exts}
    (fp : Fun (A64PhysD Wo X)) (w : SimWitness)
    (callees : Tree FunId MachIface) (ra : RaWitness)
    (hLarge : A64_GUARD_MIN < fp.spec.frameBytes)
    (hNoProbe : fp.spec.hasProbe = false) :
    ra_check_fun fp w callees ra = false := by
  unfold ra_check_fun checkStackProbeRequired
  have hGt : natBlt A64_GUARD_MIN fp.spec.frameBytes = true := natBlt_eq_true.mpr hLarge
  rw [hGt, hNoProbe]
  simp

/-- **Theorem (`ra_frame_bounds_sound`)**:
    If `ra_check_fun` accepts `fp`, then:
    1. `fp.spec.frameBytes` is 16-byte aligned;
    2. If `fp.spec.frameBytes > 4096`, then `fp.spec.hasProbe = true`;
    3. Every SP-relative load/store in every block of `fp` stays within `[0, frameBytes + callerArgBytes)`. -/
theorem ra_frame_bounds_sound {Wo : Oracle} {X : Exts}
    {fp : Fun (A64PhysD Wo X)} {w : SimWitness}
    {callees : Tree FunId MachIface} {ra : RaWitness}
    (hChk : ra_check_fun fp w callees ra = true) :
    fp.spec.frameBytes % A64_STACK_ALIGN = 0 ∧
    (A64_GUARD_MIN < fp.spec.frameBytes → fp.spec.hasProbe = true) ∧
    (∀ b blk, fp.blocks.getNat b = some blk →
      checkInstsFrameBounds fp.spec.frameBytes ra.callerArgBytes blk.body = true) := by
  simp only [ra_check_fun, checkFunFrameBounds, checkStackProbeRequired, Bool.and_eq_true] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨hAlign, hBlks⟩⟩, hProbe⟩
  refine ⟨Nat.eq_of_beq_eq_true hAlign, ?_, ?_⟩
  · intro hLarge
    have hGt : natBlt A64_GUARD_MIN fp.spec.frameBytes = true := natBlt_eq_true.mpr hLarge
    rw [hGt] at hProbe
    simpa using hProbe
  · intro b blk hGet
    exact Tree.all_of_getNat (p := fun _ blk0 => checkInstsFrameBounds fp.spec.frameBytes ra.callerArgBytes blk0.body) hBlks hGet

/-- **Small-Frame Guard Non-Skip Lemma (`ra_small_frame_no_guard_skip`)**:
    For any unprobed frame accepted by `ra_check_fun` (`frameBytes ≤ A64_GUARD_MIN ≤ st.guardLen`),
    allocating `spNew = sp0 - frameBytes` from a mapped stack pointer `sp0 ≥ st.guardBase + st.guardLen`
    NEVER skips past the guard page: `st.guardBase ≤ spNew`!
    Hence any access at `spNew + off` either stays in the mapped stack (`≥ st.guardBase + st.guardLen`)
    or lands directly inside `[st.guardBase, st.guardBase + st.guardLen)`, yielding `Step.Exhausted`! -/
theorem ra_small_frame_no_guard_skip {st : A64PhysSt} {sp0 frameBytes off sz : Nat}
    (hGuardMin : A64_GUARD_MIN ≤ st.guardLen)
    (hSmall : frameBytes ≤ A64_GUARD_MIN)
    (hSp0 : st.guardBase + st.guardLen ≤ sp0)
    (hSzPos : 0 < sz)
    (_hInFrame : off + sz ≤ frameBytes) :
    st.guardBase ≤ sp0 - frameBytes ∧
    (st.guardBase + st.guardLen ≤ (sp0 - frameBytes) + off ∨
     inStackGuard st ((sp0 - frameBytes) + off) sz = true) := by
  have hNoUnder : st.guardBase ≤ sp0 - frameBytes := by omega
  refine ⟨hNoUnder, ?_⟩
  cases Nat.lt_or_ge ((sp0 - frameBytes) + off) (st.guardBase + st.guardLen) with
  | inr hMapped => exact Or.inl hMapped
  | inl hLt =>
    right
    unfold inStackGuard
    simp only [Bool.and_eq_true, natBlt_eq_true]
    exact ⟨⟨⟨hSzPos, by unfold A64_GUARD_MIN at hGuardMin; omega⟩, hLt⟩, by omega⟩

end
end Machine
