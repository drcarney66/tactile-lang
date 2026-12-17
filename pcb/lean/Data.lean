/-
  pcb/lean/Data.lean

  Constant data layout table (`LayoutTable`), well-formedness checker (`wf_layout`),
  Core literal byte representation predicate (`CoreValRepr` / `Repr`), read-only
  constant checker (`data_check`), and soundness theorem (`data_sound`).

  Design references:
    - `data_check`, `data_sound`, the kernel data rules
    - `LayoutTable`, `wf_layout`, `Repr`
    - Image constants, PIC slide invariance, read-only segments

  All definitions obey the kernel data rules:
    - `Tree TyIx DataLayout` layout tables, `Tree Nat VariantLayout` enum variant maps,
      `Tree Nat (Nat × Nat)` read-only backing address maps, `Tree FunId (Nat × Nat)` `.RX` code pointer
      maps, and `Radix UInt8` segment byte maps; zero linear `List` lookups and zero trees
      built inside the kernel.
    - Direct structural recursion over topological type fuel `numTys`, struct field lists,
      and array indices; masked-`Nat` little-endian word reads; zero nested inductives (`numNested = 0`).
  Zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.Link

namespace Pcb

noncomputable section

/-! ## 1. Unnested `LayoutTable` & Constant Witness Data (`numNested = 0`) -/

/-- Exact byte width (`1`, `2`, `4`, or `8`) of a Core machine word width `W`. -/
@[inline] def W.byteSize : W → Nat
  | .W8  => 1
  | .W16 => 2
  | .W32 => 4
  | .W64 => 8

theorem W.byteSize_pos (w : W) : 0 < w.byteSize := by
  cases w <;> decide

/-- Read an unsigned little-endian word of width `w` from `ByteMap` at `off` as a masked `Nat`. -/
@[inline] def readWordBytes (m : ByteMap) (off : Nat) (w : W) : Option Nat :=
  match w with
  | .W8  => readByte m off
  | .W16 => readLe16 m off
  | .W32 => readLe32 m off
  | .W64 => readLe64 m off

private theorem readLe32_lt {m : ByteMap} {off : Nat} {n : Nat}
    (h : readLe32 m off = some n) : n < 4294967296 := by
  rw [readLe32_eq_bytes] at h
  cases hb0 : m.get off with
  | none => rw [hb0] at h; nomatch h
  | some b0 =>
  cases hb1 : m.get (off + 1) with
  | none => rw [hb0, hb1] at h; nomatch h
  | some b1 =>
  cases hb2 : m.get (off + 2) with
  | none => rw [hb0, hb1, hb2] at h; nomatch h
  | some b2 =>
  cases hb3 : m.get (off + 3) with
  | none => rw [hb0, hb1, hb2, hb3] at h; nomatch h
  | some b3 =>
    rw [hb0, hb1, hb2, hb3] at h; injection h with hn; subst hn
    have h0 : b0.toNat < 256 := UInt8.toNat_lt b0
    have h1 : b1.toNat < 256 := UInt8.toNat_lt b1
    have h2 : b2.toNat < 256 := UInt8.toNat_lt b2
    have h3 : b3.toNat < 256 := UInt8.toNat_lt b3
    rw [Nat.shiftLeft_eq b1.toNat 8, Nat.shiftLeft_eq b2.toNat 16, Nat.shiftLeft_eq b3.toNat 24]
    omega

theorem readWordBytes_lt_modulus {m : ByteMap} {off : Nat} {w : W} {n : Nat}
    (h : readWordBytes m off w = some n) : n < w.modulus := by
  cases w with
  | W8 =>
    unfold readWordBytes readByte at h
    cases hb : m.get off with
    | none => rw [hb] at h; nomatch h
    | some b =>
      rw [hb] at h; injection h with hn; subst hn
      exact UInt8.toNat_lt b
  | W16 =>
    unfold readWordBytes readLe16 at h
    cases hb0 : m.get off with
    | none => rw [hb0] at h; nomatch h
    | some b0 =>
    cases hb1 : m.get (off + 1) with
    | none => rw [hb0, hb1] at h; nomatch h
    | some b1 =>
      rw [hb0, hb1] at h; injection h with hn; subst hn
      have h0 : b0.toNat < 256 := UInt8.toNat_lt b0
      have h1 : b1.toNat < 256 := UInt8.toNat_lt b1
      have hsh : b1.toNat <<< 8 = b1.toNat * 256 := Nat.shiftLeft_eq b1.toNat 8
      rw [hsh]; dsimp [W.modulus]; omega
  | W32 =>
    unfold readWordBytes at h
    exact readLe32_lt h
  | W64 =>
    unfold readWordBytes readLe64 at h
    cases hlo : readLe32 m off with
    | none => rw [hlo] at h; nomatch h
    | some lo =>
    cases hhi : readLe32 m (off + 4) with
    | none => rw [hlo, hhi] at h; nomatch h
    | some hi =>
      rw [hlo, hhi] at h; injection h with hn; subst hn
      have hLoLt : lo < 4294967296 := readLe32_lt hlo
      have hHiLt : hi < 4294967296 := readLe32_lt hhi
      rw [Nat.shiftLeft_eq hi 32]
      dsimp [W.modulus]; omega

/-- Placement of logical field `fieldIx` inside a `Struct` layout. -/
structure FieldLayout where
  fieldIx : Nat
  offset  : Nat
  ty      : TyIx
  deriving DecidableEq, Repr

/-- Invalid bit-pattern window `[invalidLo, invalidHi]` of width `width` at `offset`
    used by niche-encoded enum variants. -/
structure NicheSpec where
  offset    : Nat
  width     : W
  invalidLo : Nat
  invalidHi : Nat
  deriving DecidableEq, Repr

/-- Placement of one enum variant inside an `Enum` layout. -/
structure VariantLayout where
  discr      : Nat
  payload    : Option TyIx
  payloadOff : Nat
  usesNiche  : Bool
  deriving DecidableEq, Repr

/-- Unnested representation kind of one `DataLayout` entry (`numNested = 0`:
    all child type references go through topological `TyIx` indices). -/
inductive DataKind : Type where
  | Unit   : DataKind
  | Bool   : DataKind
  | Char   : DataKind
  | Word   (w : W) : DataKind
  | Ptr    : DataKind
  | FnPtr  : DataKind
  | Array  (elem : TyIx) (count : Nat) (stride : Nat) : DataKind
  | Slice  (elem : TyIx) (stride : Nat) : DataKind
  | Struct (fields : List FieldLayout) : DataKind
  | Enum   (tagWidth : Option W) (tagOff : Nat) (niche : Option NicheSpec)
           (variants : Tree Nat VariantLayout) : DataKind
  deriving DecidableEq, Repr

/-- Byte size, alignment, and internal layout of one type in `LayoutTable`. -/
structure DataLayout where
  size  : Nat
  align : Nat
  kind  : DataKind
  deriving DecidableEq, Repr

/-- O(log N) balanced-tree `LayoutTable` emitted as a literal by the compiler. -/
abbrev LayoutTable := Tree TyIx DataLayout

/-- One constant literal entry in a linked `Image` checked by `data_check`. -/
structure ConstEntry where
  symId           : SymId
  segIdx          : Nat
  off             : Nat
  ty              : TyIx
  val             : Val
  /-- `true` for pure read-only constants (`.R` or `.RX`); `false` only on macOS when a constant
      lives in `.RW` `__DATA,__const` and carries a `Fixup.Rebase64` pointer fixup. -/
  requireReadOnly : Bool := true
  /-- Optional `fixupMap` index when a pointer/slice constant resides in macOS `.RW` `__DATA,__const`. -/
  ptrFixupIdx     : Option Nat := none

/-! ## 2. Kernel-Evaluated `wf_layout` -/

/-- Power-of-two test on `Nat` using bitwise `&`: `n > 0 && (n &&& (n - 1)) == 0`. -/
@[inline] def isPow2Nat (n : Nat) : Bool :=
  natBlt 0 n && Nat.beq (n &&& (n - 1)) 0

theorem isPow2Nat_pos {n : Nat} (h : isPow2Nat n = true) : 0 < n := by
  unfold isPow2Nat at h
  simp only [Bool.and_eq_true, natBlt_eq_true] at h
  exact h.1

/-- Byte-interval disjointness `[o1, o1 + s1) ∩ [o2, o2 + s2) = ∅`. -/
@[inline] def byteRangesDisjoint (o1 s1 o2 s2 : Nat) : Bool :=
  Nat.ble (o1 + s1) o2 || Nat.ble (o2 + s2) o1

/-- Check that `f` (with byte size `fSz`) has distinct `fieldIx` and non-overlapping bytes
    against every remaining field in `rest`. -/
def checkFieldDisjointRest (layouts : LayoutTable) (f : FieldLayout) (fSz : Nat) :
    List FieldLayout → Bool
  | [] => true
  | g :: rest =>
    !Nat.beq f.fieldIx g.fieldIx &&
    (match layouts.getNat g.ty with
     | none => false
     | some gl =>
       byteRangesDisjoint f.offset fSz g.offset gl.size &&
       checkFieldDisjointRest layouts f fSz rest)

/-- Check alignment, bounds, topological acyclicity (`f.ty < parentTy`), and pairwise
    non-overlap of struct fields. -/
def wfStructFields (layouts : LayoutTable) (parentTy : TyIx) (parentSz parentAl : Nat) :
    List FieldLayout → Bool
  | [] => true
  | f :: rest =>
    natBlt f.ty parentTy &&
    (match layouts.getNat f.ty with
     | none => false
     | some fl =>
       natBlt 0 fl.align &&
       Nat.ble fl.align parentAl &&
       Nat.beq (f.offset % fl.align) 0 &&
       Nat.ble (f.offset + fl.size) parentSz &&
       checkFieldDisjointRest layouts f fl.size rest &&
       wfStructFields layouts parentTy parentSz parentAl rest)

/-- Validate one enum variant against its parent `Enum` layout. -/
def wfEnumVariant (layouts : LayoutTable) (parentTy : TyIx) (parentSz parentAl : Nat)
    (tagWidth : Option W) (tagOff : Nat) (niche : Option NicheSpec)
    (_vtag : Nat) (vl : VariantLayout) : Bool :=
  let discrFits :=
    match tagWidth with
    | none => true
    | some tw => natBlt vl.discr tw.modulus
  let payOk :=
    match vl.payload with
    | none =>
      if vl.usesNiche then
        match niche with
        | some ns => Nat.ble ns.invalidLo vl.discr && Nat.ble vl.discr ns.invalidHi
        | none => false
      else true
    | some pTy =>
      !vl.usesNiche &&
      natBlt pTy parentTy &&
      match layouts.getNat pTy with
      | none => false
      | some pl =>
        natBlt 0 pl.align &&
        Nat.ble pl.align parentAl &&
        Nat.beq (vl.payloadOff % pl.align) 0 &&
        Nat.ble (vl.payloadOff + pl.size) parentSz &&
        match tagWidth with
        | none => true
        | some tw => byteRangesDisjoint tagOff tw.byteSize vl.payloadOff pl.size
  discrFits && payOk

/-- Validate one `(ty, dl)` entry of `LayoutTable`. -/
def wfLayoutEntry (layouts : LayoutTable) (numTys : Nat) (ty : TyIx) (dl : DataLayout) : Bool :=
  natBlt ty numTys &&
  isPow2Nat dl.align &&
  Nat.beq (dl.size % dl.align) 0 &&
  match dl.kind with
  | .Unit => Nat.beq dl.size 0
  | .Bool => Nat.beq dl.size 1
  | .Char => Nat.beq dl.size 4 && Nat.ble 4 dl.align
  | .Word w => Nat.beq dl.size w.byteSize && Nat.ble w.byteSize dl.align
  | .Ptr => Nat.beq dl.size 8 && Nat.ble 8 dl.align
  | .FnPtr => Nat.beq dl.size 8 && Nat.ble 8 dl.align
  | .Array elem count stride =>
    natBlt elem ty &&
    match layouts.getNat elem with
    | none => false
    | some el =>
      Nat.beq stride el.size &&
      Nat.ble el.align dl.align &&
      Nat.beq dl.size (count * stride)
  | .Slice elem stride =>
    natBlt elem ty &&
    Nat.beq dl.size 16 &&
    Nat.ble 8 dl.align &&
    match layouts.getNat elem with
    | none => false
    | some el => Nat.beq stride el.size
  | .Struct fields =>
    wfStructFields layouts ty dl.size dl.align fields
  | .Enum tagWidth tagOff niche variants =>
    let headerOk :=
      match tagWidth, niche with
      | some tw, none =>
        Nat.beq (tagOff % tw.byteSize) 0 &&
        Nat.ble (tagOff + tw.byteSize) dl.size
      | none, some ns =>
        Nat.ble ns.invalidLo ns.invalidHi &&
        natBlt ns.invalidHi ns.width.modulus &&
        Nat.ble (ns.offset + ns.width.byteSize) dl.size
      | none, none => true
      | some _, some _ => false
    headerOk && variants.all (wfEnumVariant layouts ty dl.size dl.align tagWidth tagOff niche)

/-- **`wf_layout`**:
    Kernel-evaluated well-formedness check over `LayoutTable` with topological bound `numTys`. -/
def wf_layout (layouts : LayoutTable) (numTys : Nat) : Bool :=
  layouts.all (wfLayoutEntry layouts numTys)

theorem wf_layout_get {layouts : LayoutTable} {numTys : Nat} {ty : TyIx} {dl : DataLayout}
    (hWf : wf_layout layouts numTys = true)
    (hGet : layouts.getNat ty = some dl) :
    wfLayoutEntry layouts numTys ty dl = true :=
  Tree.all_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hWf hGet

theorem wf_layout_align_pos {layouts : LayoutTable} {numTys : Nat} {ty : TyIx} {dl : DataLayout}
    (hWf : wf_layout layouts numTys = true)
    (hGet : layouts.getNat ty = some dl) :
    0 < dl.align ∧ dl.size % dl.align = 0 := by
  have hEntry := wf_layout_get hWf hGet
  unfold wfLayoutEntry at hEntry
  simp only [Bool.and_eq_true] at hEntry
  exact ⟨isPow2Nat_pos hEntry.1.1.2, Nat.eq_of_beq_eq_true hEntry.1.2⟩

/-! ## 3. Read-Only Backing Address Map & Function Address Map -/

/-- Check that every `(vaddr, (bSegIdx, bOff))` in `roAddrs` names an immutable read-only
    (`.R` or `.RX`) segment location in `img` with `bSeg.vaddr + bOff = vaddr`. -/
def wfRoAddrs (img : Image) (roAddrs : Tree Nat (Nat × Nat)) : Bool :=
  roAddrs.all (fun vaddr pair =>
    match img.segments.get pair.1 with
    | none => false
    | some bSeg =>
      !bSeg.perm.isWritable &&
      Nat.ble pair.2 bSeg.filesz &&
      Nat.ble bSeg.filesz bSeg.memsz &&
      Nat.beq (bSeg.vaddr + pair.2) vaddr)

/-- Check that every `(fid, (cSegIdx, cOff))` in `fnAddrs` names an in-bounds code address
    in an `.RX` segment of `img`. -/
def wfFnAddrs (img : Image) (fnAddrs : Tree FunId (Nat × Nat)) : Bool :=
  fnAddrs.all (fun _ pair =>
    match img.segments.get pair.1 with
    | none => false
    | some cSeg =>
      SegPerm.beq cSeg.perm .RX &&
      natBlt pair.2 cSeg.filesz &&
      Nat.ble cSeg.filesz cSeg.memsz &&
      natBlt (cSeg.vaddr + pair.2) W.W64.modulus)

/-- Check whether a 64-bit pointer slot at `(seg, segIdx, off)` resolves to `targetVaddr + slide`
    at runtime:
    - On Linux (`ET_EXEC`, `slide = 0`): `readLe64 seg.bytes off == some targetVaddr`;
    - On macOS in `.RW` `__DATA,__const` with `fixupIdx = some fxIdx`:
      `readLe64 seg.bytes off == some targetVaddr` and
      `checkIndexedFixupRebase img.fixups.length fixupMap fxIdx segIdx off targetVaddr`. -/
def checkRelocatedPtr64 (img : Image) (fixupMap : Radix Fixup)
    (seg : Segment) (segIdx off targetVaddr : Nat) (ptrFixupIdx : Option Nat) : Bool :=
  match readLe64 seg.bytes off with
  | none => false
  | some raw64 =>
    Nat.beq raw64 targetVaddr &&
    match img.os with
    | .Linux => true
    | .Macos =>
      match ptrFixupIdx with
      | some fxIdx =>
        SegPerm.beq seg.perm .RW &&
        Nat.beq (off % 8) 0 &&
        checkIndexedFixupRebase img.fixups.length fixupMap fxIdx segIdx off targetVaddr
      | none => false

/-- Semantic meaning of a 64-bit pointer slot at `(seg, segIdx, off)` at loader `slide`:
    either `slide = 0` and the raw 64-bit little-endian word equals `targetVaddr`
    (so `raw64 = targetVaddr + slide`), or `seg.perm = .RW` carries a `Fixup.Rebase64`
    present in `img.fixups` that dyld rebases to `targetVaddr + slide`. -/
def PtrSlotResolvesAtSlide (img : Image) (fixupMap : Radix Fixup)
    (seg : Segment) (segIdx off targetVaddr slide : Nat) : Prop :=
  readLe64 seg.bytes off = some targetVaddr ∧
  ((slide = 0 ∧ targetVaddr + slide = targetVaddr) ∨
   (seg.perm = .RW ∧ off % 8 = 0 ∧
    ∃ fxIdx, fixupMap.get fxIdx = some (.Rebase64 segIdx off targetVaddr) ∧
      Fixup.Rebase64 segIdx off targetVaddr ∈ img.fixups))

theorem checkRelocatedPtr64_sound {img : Image} {fixupMap : Radix Fixup}
    {seg : Segment} {segIdx off targetVaddr slide : Nat} {ptrFixupIdx : Option Nat}
    (hFixWf : checkFixupsWf img.segments fixupMap 0 img.fixups = true)
    (hLinuxSlide : img.os = .Linux → slide = 0)
    (hOk : checkRelocatedPtr64 img fixupMap seg segIdx off targetVaddr ptrFixupIdx = true) :
    PtrSlotResolvesAtSlide img fixupMap seg segIdx off targetVaddr slide := by
  unfold checkRelocatedPtr64 at hOk
  cases hR : readLe64 seg.bytes off with
  | none => rw [hR] at hOk; nomatch hOk
  | some raw64 =>
    rw [hR] at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hRawEq, hOsBody⟩
    have hEqTgt : raw64 = targetVaddr := Nat.eq_of_beq_eq_true hRawEq
    subst hEqTgt
    refine ⟨hR, ?_⟩
    cases hOs : img.os with
    | Linux =>
      have hs0 := hLinuxSlide hOs
      subst hs0
      exact Or.inl ⟨rfl, rfl⟩
    | Macos =>
      rw [hOs] at hOsBody
      cases ptrFixupIdx with
      | none => nomatch hOsBody
      | some fxIdx =>
        simp only [Bool.and_eq_true] at hOsBody
        rcases hOsBody with ⟨⟨hPerm, hAlign⟩, hFx⟩
        unfold checkIndexedFixupRebase at hFx
        simp only [Bool.and_eq_true, natBlt_eq_true] at hFx
        rcases hFx with ⟨hFxLt, hFxBody⟩
        cases hGetFx : fixupMap.get fxIdx with
        | none => rw [hGetFx] at hFxBody; nomatch hFxBody
        | some fx =>
          rw [hGetFx] at hFxBody
          cases fx with
          | Bind64 _ _ _ => nomatch hFxBody
          | Rebase64 s o tgt =>
            simp only [Bool.and_eq_true, Nat.beq_eq] at hFxBody
            rcases hFxBody with ⟨⟨hS, hO⟩, hT⟩
            subst hS; subst hO; subst hT
            have hInImg : Fixup.Rebase64 s o tgt ∈ img.fixups :=
              checkFixupsWf_mem_of_lt hFixWf (Nat.zero_le fxIdx) (by omega) hGetFx
            exact Or.inr ⟨SegPerm.eq_of_beq hPerm, Nat.eq_of_beq_eq_true hAlign, fxIdx, hGetFx, hInImg⟩

/-! ## 4. `CoreValRepr` (`Repr` of Core Literals) & `checkValBytes` -/

/-- Valid Unicode scalar test for `DataKind.Char` (`c ≤ 0x10FFFF` and not a UTF-16 surrogate). -/
@[inline] def isUnicodeScalarNat (c : Nat) : Bool :=
  Nat.ble c 0x10FFFF && (!Nat.ble 0xD800 c || !Nat.ble c 0xDFFF)

/-- **`CoreValRepr` (`Repr` for Core `Val` constants)**:
    Structural value-to-bytes representation relation over `LayoutTable` with topological fuel `fuel`,
    relating Core literal `v: Val` of type `ty: TyIx` to `[off, off + dl.size)` in `seg.bytes`
    at loader offset `slide` (including read-only slice backing arrays and relocated pointers). -/
def CoreValRepr (img : Image) (fixupMap : Radix Fixup)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (layouts : LayoutTable) (slide : Nat) :
    Nat → TyIx → Val → Segment → Nat → Nat → Prop
  | 0, _, _, _, _, _ => False
  | fuel + 1, ty, v, seg, segIdx, off =>
    ∃ dl : DataLayout,
      layouts.getNat ty = some dl ∧
      off + dl.size ≤ seg.filesz ∧
      match dl.kind, v with
      | .Unit, .Unit => dl.size = 0
      | .Bool, .Bool b =>
        dl.size = 1 ∧ readByte seg.bytes off = some (if b then 1 else 0)
      | .Char, .Word .W32 c =>
        dl.size = 4 ∧ isUnicodeScalarNat c = true ∧ readLe32 seg.bytes off = some c
      | .Word w, .Word w' n =>
        w' = w ∧ n < w.modulus ∧ dl.size = w.byteSize ∧ readWordBytes seg.bytes off w = some n
      | .Ptr, .Ptr addr =>
        dl.size = 8 ∧
        ((addr = 0 ∧ readLe64 seg.bytes off = some 0) ∨
         PtrSlotResolvesAtSlide img fixupMap seg segIdx off addr slide)
      | .FnPtr, .Fn fid =>
        dl.size = 8 ∧
        ∃ cSegIdx cOff cSeg,
          fnAddrs.get fid = some (cSegIdx, cOff) ∧
          img.segments.get cSegIdx = some cSeg ∧
          cSeg.perm = .RX ∧
          cOff < cSeg.filesz ∧
          PtrSlotResolvesAtSlide img fixupMap seg segIdx off (cSeg.vaddr + cOff) slide
      | .Array elemTy count stride, .Arr elems =>
        elems.size = count ∧
        dl.size = count * stride ∧
        ∀ i : Nat, i < count →
          ∃ ev : Val,
            elems.get i = some ev ∧
            CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
              fuel elemTy ev seg segIdx (off + i * stride)
      | .Slice elemTy stride, .Arr elems =>
        dl.size = 16 ∧
        readLe64 seg.bytes (off + 8) = some elems.size ∧
        ((elems.size = 0 ∧ ∃ rawPtr, readLe64 seg.bytes off = some rawPtr ∧ rawPtr > 0) ∨
         (∃ targetVaddr bSegIdx bOff bSeg,
            PtrSlotResolvesAtSlide img fixupMap seg segIdx off targetVaddr slide ∧
            roAddrs.getNat targetVaddr = some (bSegIdx, bOff) ∧
            img.segments.get bSegIdx = some bSeg ∧
            bSeg.perm.isWritable = false ∧
            bSeg.vaddr + bOff = targetVaddr ∧
            bOff + elems.size * stride ≤ bSeg.filesz ∧
            ∀ i : Nat, i < elems.size →
              ∃ ev : Val,
                elems.get i = some ev ∧
                CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
                  fuel elemTy ev bSeg bSegIdx (bOff + i * stride)))
      | .Struct fields, .Agg tag fieldVals =>
        tag = 0 ∧
        ∀ fl : FieldLayout, fl ∈ fields →
          ∃ fv : Val,
            fieldVals.get fl.fieldIx = some fv ∧
            CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
              fuel fl.ty fv seg segIdx (off + fl.offset)
      | .Enum tagWidth tagOff niche variants, .Agg tag fieldVals =>
        ∃ vl : VariantLayout,
          variants.getNat tag = some vl ∧
          (if vl.usesNiche then
            ∃ ns : NicheSpec,
              niche = some ns ∧
              ns.invalidLo ≤ vl.discr ∧ vl.discr ≤ ns.invalidHi ∧
              readWordBytes seg.bytes (off + ns.offset) ns.width = some vl.discr
           else
            match tagWidth with
            | none => True
            | some tw => readWordBytes seg.bytes (off + tagOff) tw = some vl.discr) ∧
          (match vl.payload with
           | none => fieldVals.size = 0
           | some pTy =>
             fieldVals.size = 1 ∧
             ∃ pv : Val,
               fieldVals.get 0 = some pv ∧
               CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
                 fuel pTy pv seg segIdx (off + vl.payloadOff))
      | _, _ => False

/-! ### Kernel-Evaluated `checkValBytes` (Structural Recursion on `fuel`) -/

mutual

/-- Kernel-evaluated byte comparison against `Val` literal under `LayoutTable`. -/
def checkValBytes (img : Image) (fixupMap : Radix Fixup)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (layouts : LayoutTable) :
    Nat → TyIx → Val → Segment → Nat → Nat → Option Nat → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, ty, v, seg, segIdx, off, ptrFixupIdx =>
    match layouts.getNat ty with
    | none => false
    | some dl =>
      Nat.ble (off + dl.size) seg.filesz &&
      match dl.kind, v with
      | .Unit, .Unit => Nat.beq dl.size 0
      | .Bool, .Bool b =>
        Nat.beq dl.size 1 &&
        match readByte seg.bytes off with
        | some raw => Nat.beq raw (if b then 1 else 0)
        | none => false
      | .Char, .Word .W32 c =>
        Nat.beq dl.size 4 &&
        isUnicodeScalarNat c &&
        match readLe32 seg.bytes off with
        | some raw => Nat.beq raw c
        | none => false
      | .Word w, .Word w' n =>
        W.beq w' w &&
        natBlt n w.modulus &&
        Nat.beq dl.size w.byteSize &&
        match readWordBytes seg.bytes off w with
        | some raw => Nat.beq raw n
        | none => false
      | .Ptr, .Ptr addr =>
        Nat.beq dl.size 8 &&
        match Nat.beq addr 0 && ptrFixupIdx.isNone with
        | true =>
          match readLe64 seg.bytes off with
          | some raw => Nat.beq raw 0
          | none => false
        | false =>
          checkRelocatedPtr64 img fixupMap seg segIdx off addr ptrFixupIdx
      | .FnPtr, .Fn fid =>
        Nat.beq dl.size 8 &&
        match fnAddrs.get fid with
        | none => false
        | some (cSegIdx, cOff) =>
          match img.segments.get cSegIdx with
          | none => false
          | some cSeg =>
            SegPerm.beq cSeg.perm .RX &&
            natBlt cOff cSeg.filesz &&
            checkRelocatedPtr64 img fixupMap seg segIdx off (cSeg.vaddr + cOff) ptrFixupIdx
      | .Array elemTy count stride, .Arr elems =>
        Nat.beq elems.size count &&
        Nat.beq dl.size (count * stride) &&
        checkArrayElemsBytes img fixupMap roAddrs fnAddrs layouts
          fuel elemTy elems seg segIdx off stride 0 count
      | .Slice elemTy stride, .Arr elems =>
        Nat.beq dl.size 16 &&
        (match readLe64 seg.bytes (off + 8) with
         | some rawLen => Nat.beq rawLen elems.size
         | none => false) &&
        match Nat.beq elems.size 0 && ptrFixupIdx.isNone with
        | true =>
          match readLe64 seg.bytes off with
          | some rawPtr => natBlt 0 rawPtr
          | none => false
        | false =>
          match readLe64 seg.bytes off with
          | none => false
          | some targetVaddr =>
            checkRelocatedPtr64 img fixupMap seg segIdx off targetVaddr ptrFixupIdx &&
            match roAddrs.getNat targetVaddr with
            | none => false
            | some (bSegIdx, bOff) =>
              match img.segments.get bSegIdx with
              | none => false
              | some bSeg =>
                !bSeg.perm.isWritable &&
                Nat.beq (bSeg.vaddr + bOff) targetVaddr &&
                Nat.ble (bOff + elems.size * stride) bSeg.filesz &&
                checkArrayElemsBytes img fixupMap roAddrs fnAddrs layouts
                  fuel elemTy elems bSeg bSegIdx bOff stride 0 elems.size
      | .Struct fields, .Agg tag fieldVals =>
        Nat.beq tag 0 &&
        checkStructFieldsBytes img fixupMap roAddrs fnAddrs layouts
          fuel fieldVals seg segIdx off fields
      | .Enum tagWidth tagOff niche variants, .Agg tag fieldVals =>
        match variants.getNat tag with
        | none => false
        | some vl =>
          let discrOk :=
            match vl.usesNiche with
            | true =>
              match niche with
              | none => false
              | some ns =>
                Nat.ble ns.invalidLo vl.discr &&
                Nat.ble vl.discr ns.invalidHi &&
                match readWordBytes seg.bytes (off + ns.offset) ns.width with
                | some raw => Nat.beq raw vl.discr
                | none => false
            | false =>
              match tagWidth with
              | none => true
              | some tw =>
                match readWordBytes seg.bytes (off + tagOff) tw with
                | some raw => Nat.beq raw vl.discr
                | none => false
          let payloadOk :=
            match vl.payload with
            | none => Nat.beq fieldVals.size 0
            | some pTy =>
              Nat.beq fieldVals.size 1 &&
              match fieldVals.get 0 with
              | none => false
              | some pv =>
                checkValBytes img fixupMap roAddrs fnAddrs layouts
                  fuel pTy pv seg segIdx (off + vl.payloadOff) none
          discrOk && payloadOk
      | _, _ => false

/-- Check `rem` contiguous array/slice elements starting at element index `idx`. -/
def checkArrayElemsBytes (img : Image) (fixupMap : Radix Fixup)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (layouts : LayoutTable)
    (fuel : Nat) (elemTy : TyIx) (elems : ValRadix)
    (seg : Segment) (segIdx baseOff stride : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | idx, rem + 1 =>
    (match elems.get idx with
     | none => false
     | some ev =>
       checkValBytes img fixupMap roAddrs fnAddrs layouts
         fuel elemTy ev seg segIdx (baseOff + idx * stride) none) &&
    checkArrayElemsBytes img fixupMap roAddrs fnAddrs layouts
      fuel elemTy elems seg segIdx baseOff stride (idx + 1) rem

/-- Check every field in a `Struct` layout sequentially. -/
def checkStructFieldsBytes (img : Image) (fixupMap : Radix Fixup)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (layouts : LayoutTable)
    (fuel : Nat) (fieldVals : ValRadix)
    (seg : Segment) (segIdx baseOff : Nat) : List FieldLayout → Bool
  | [] => true
  | fl :: rest =>
    (match fieldVals.get fl.fieldIx with
     | none => false
     | some fv =>
       checkValBytes img fixupMap roAddrs fnAddrs layouts
         fuel fl.ty fv seg segIdx (baseOff + fl.offset) none) &&
    checkStructFieldsBytes img fixupMap roAddrs fnAddrs layouts
      fuel fieldVals seg segIdx baseOff rest

end

/-! ## 5. Soundness of `checkValBytes` (`checkValBytes_sound`) -/

private theorem checkArrayElemsBytes_mem {img : Image} {fixupMap : Radix Fixup}
    {roAddrs : Tree Nat (Nat × Nat)} {fnAddrs : Tree FunId (Nat × Nat)}
    {layouts : LayoutTable} {fuel : Nat} {elemTy : TyIx} {elems : ValRadix}
    {seg : Segment} {segIdx baseOff stride : Nat}
    (ih : ∀ ty v seg' segIdx' off' fxOpt,
      checkValBytes img fixupMap roAddrs fnAddrs layouts fuel ty v seg' segIdx' off' fxOpt = true →
      ∀ slide, (img.os = .Linux → slide = 0) →
        CoreValRepr img fixupMap roAddrs fnAddrs layouts slide fuel ty v seg' segIdx' off')
    {slide : Nat} (hLinux : img.os = .Linux → slide = 0) :
    ∀ {idx rem : Nat},
      checkArrayElemsBytes img fixupMap roAddrs fnAddrs layouts
        fuel elemTy elems seg segIdx baseOff stride idx rem = true →
      ∀ k : Nat, idx ≤ k → k < idx + rem →
        ∃ ev : Val,
          elems.get k = some ev ∧
          CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
            fuel elemTy ev seg segIdx (baseOff + k * stride)
  | _, 0, _, _, hLo, hHi => False.elim (by omega)
  | idx, rem + 1, hOk, k, hLo, hHi => by
    unfold checkArrayElemsBytes at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hHead, hTail⟩
    by_cases hk : k = idx
    · subst hk
      cases hEl : elems.get k with
      | none => rw [hEl] at hHead; nomatch hHead
      | some ev =>
        rw [hEl] at hHead
        exact ⟨ev, rfl, ih elemTy ev seg segIdx (baseOff + k * stride) none hHead slide hLinux⟩
    · exact checkArrayElemsBytes_mem ih hLinux hTail k (by omega) (by omega)

private theorem checkStructFieldsBytes_mem {img : Image} {fixupMap : Radix Fixup}
    {roAddrs : Tree Nat (Nat × Nat)} {fnAddrs : Tree FunId (Nat × Nat)}
    {layouts : LayoutTable} {fuel : Nat} {fieldVals : ValRadix}
    {seg : Segment} {segIdx baseOff : Nat}
    (ih : ∀ ty v seg' segIdx' off' fxOpt,
      checkValBytes img fixupMap roAddrs fnAddrs layouts fuel ty v seg' segIdx' off' fxOpt = true →
      ∀ slide, (img.os = .Linux → slide = 0) →
        CoreValRepr img fixupMap roAddrs fnAddrs layouts slide fuel ty v seg' segIdx' off')
    {slide : Nat} (hLinux : img.os = .Linux → slide = 0) :
    ∀ {fields : List FieldLayout},
      checkStructFieldsBytes img fixupMap roAddrs fnAddrs layouts
        fuel fieldVals seg segIdx baseOff fields = true →
      ∀ fl : FieldLayout, fl ∈ fields →
        ∃ fv : Val,
          fieldVals.get fl.fieldIx = some fv ∧
          CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
            fuel fl.ty fv seg segIdx (baseOff + fl.offset)
  | [], _, _, hMem => nomatch hMem
  | f :: rest, hOk, fl, hMem => by
    unfold checkStructFieldsBytes at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hHead, hTail⟩
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      cases hFv : fieldVals.get fl.fieldIx with
      | none => rw [hFv] at hHead; nomatch hHead
      | some fv =>
        rw [hFv] at hHead
        exact ⟨fv, rfl, ih fl.ty fv seg segIdx (baseOff + fl.offset) none hHead slide hLinux⟩
    | inr hInRest =>
      exact checkStructFieldsBytes_mem ih hLinux hTail fl hInRest

theorem checkValBytes_sound {img : Image} {fixupMap : Radix Fixup}
    {roAddrs : Tree Nat (Nat × Nat)} {fnAddrs : Tree FunId (Nat × Nat)}
    {layouts : LayoutTable}
    (hFixWf : checkFixupsWf img.segments fixupMap 0 img.fixups = true) :
    ∀ (fuel : Nat) (ty : TyIx) (v : Val) (seg : Segment) (segIdx off : Nat)
      (ptrFixupIdx : Option Nat),
      checkValBytes img fixupMap roAddrs fnAddrs layouts fuel ty v seg segIdx off ptrFixupIdx = true →
      ∀ (slide : Nat),
        (img.os = .Linux → slide = 0) →
        CoreValRepr img fixupMap roAddrs fnAddrs layouts slide fuel ty v seg segIdx off
  | 0, _, _, _, _, _, _, hOk, _, _ => by
    unfold checkValBytes at hOk; nomatch hOk
  | fuel + 1, ty, v, seg, segIdx, off, ptrFixupIdx, hOk, slide, hLinux => by
    unfold checkValBytes at hOk
    cases hDl : layouts.getNat ty with
    | none => rw [hDl] at hOk; nomatch hOk
    | some dl =>
      rw [hDl] at hOk
      simp only [Bool.and_eq_true] at hOk
      rcases hOk with ⟨hBounds, hKindBody⟩
      unfold CoreValRepr
      refine ⟨dl, hDl, Nat.ble_eq.mp hBounds, ?_⟩
      cases hK : dl.kind <;> rw [hK] at hKindBody
      · -- Unit
        cases v <;> try (dsimp only at hKindBody; contradiction)
        dsimp only at hKindBody ⊢
        exact Nat.eq_of_beq_eq_true hKindBody
      · -- Bool
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i b
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨hSz, hRd⟩
        cases hB : readByte seg.bytes off with
        | none => rw [hB] at hRd; nomatch hRd
        | some raw =>
          rw [hB] at hRd; dsimp only at hRd
          exact ⟨Nat.eq_of_beq_eq_true hSz, by rw [Nat.eq_of_beq_eq_true hRd]⟩
      · -- Char
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i w c
        cases w <;> try (dsimp only at hKindBody; contradiction)
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨⟨hSz, hUni⟩, hRd⟩
        cases hR : readLe32 seg.bytes off with
        | none => rw [hR] at hRd; nomatch hRd
        | some raw =>
          rw [hR] at hRd; dsimp only at hRd
          exact ⟨Nat.eq_of_beq_eq_true hSz, hUni, by rw [Nat.eq_of_beq_eq_true hRd]⟩
      · -- Word w
        rename_i w
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i w' n
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨⟨⟨hW, hLt⟩, hSz⟩, hRd⟩
        have hwEq : w' = w := W.eq_of_beq hW
        cases hR : readWordBytes seg.bytes off w with
        | none => rw [hR] at hRd; nomatch hRd
        | some raw =>
          rw [hR] at hRd; dsimp only at hRd
          exact ⟨hwEq, natBlt_eq_true.mp hLt, Nat.eq_of_beq_eq_true hSz,
            by rw [Nat.eq_of_beq_eq_true hRd]⟩
      · -- Ptr
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i addr
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨hSz, hPtr⟩
        refine ⟨Nat.eq_of_beq_eq_true hSz, ?_⟩
        cases hCond : (Nat.beq addr 0 && ptrFixupIdx.isNone) with
        | true =>
          rw [hCond] at hPtr; dsimp only at hPtr
          simp only [Bool.and_eq_true] at hCond
          have hAddr0 : addr = 0 := Nat.eq_of_beq_eq_true hCond.1
          cases hR : readLe64 seg.bytes off with
          | none => rw [hR] at hPtr; nomatch hPtr
          | some raw =>
            rw [hR] at hPtr; dsimp only at hPtr
            exact Or.inl ⟨hAddr0, by rw [Nat.eq_of_beq_eq_true hPtr]⟩
        | false =>
          rw [hCond] at hPtr; dsimp only at hPtr
          exact Or.inr (checkRelocatedPtr64_sound hFixWf hLinux hPtr)
      · -- FnPtr
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i fid
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨hSz, hFnBody⟩
        refine ⟨Nat.eq_of_beq_eq_true hSz, ?_⟩
        cases hFa : fnAddrs.get fid with
        | none => rw [hFa] at hFnBody; nomatch hFnBody
        | some pair =>
          rcases pair with ⟨cSegIdx, cOff⟩
          rw [hFa] at hFnBody; dsimp only at hFnBody
          cases hCSeg : img.segments.get cSegIdx with
          | none => rw [hCSeg] at hFnBody; nomatch hFnBody
          | some cSeg =>
            rw [hCSeg] at hFnBody
            simp only [Bool.and_eq_true] at hFnBody
            rcases hFnBody with ⟨⟨hPermRX, hOffLt⟩, hPtrOk⟩
            exact ⟨cSegIdx, cOff, cSeg, rfl, hCSeg, SegPerm.eq_of_beq hPermRX,
              natBlt_eq_true.mp hOffLt, checkRelocatedPtr64_sound hFixWf hLinux hPtrOk⟩
      · -- Array elemTy count stride
        rename_i elemTy count stride
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i elems
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨⟨hCnt, hSz⟩, hArr⟩
        refine ⟨Nat.eq_of_beq_eq_true hCnt, Nat.eq_of_beq_eq_true hSz, ?_⟩
        intro i hi
        exact checkArrayElemsBytes_mem (checkValBytes_sound hFixWf fuel) hLinux hArr i (Nat.zero_le i) (by omega)
      · -- Slice elemTy stride
        rename_i elemTy stride
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i elems
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨⟨hSz, hLenBody⟩, hSliceBody⟩
        have hLenRead : readLe64 seg.bytes (off + 8) = some elems.size := by
          cases hRL : readLe64 seg.bytes (off + 8) with
          | none => rw [hRL] at hLenBody; nomatch hLenBody
          | some rawLen =>
            rw [hRL] at hLenBody; dsimp only at hLenBody
            rw [Nat.eq_of_beq_eq_true hLenBody]
        refine ⟨Nat.eq_of_beq_eq_true hSz, hLenRead, ?_⟩
        cases hEmptyCond : (Nat.beq elems.size 0 && ptrFixupIdx.isNone) with
        | true =>
          rw [hEmptyCond] at hSliceBody; dsimp only at hSliceBody
          simp only [Bool.and_eq_true] at hEmptyCond
          cases hRP : readLe64 seg.bytes off with
          | none => rw [hRP] at hSliceBody; nomatch hSliceBody
          | some rawPtr =>
            rw [hRP] at hSliceBody; dsimp only at hSliceBody
            exact Or.inl ⟨Nat.eq_of_beq_eq_true hEmptyCond.1, rawPtr, rfl, natBlt_eq_true.mp hSliceBody⟩
        | false =>
          rw [hEmptyCond] at hSliceBody; dsimp only at hSliceBody
          cases hRP : readLe64 seg.bytes off with
          | none => rw [hRP] at hSliceBody; nomatch hSliceBody
          | some targetVaddr =>
            rw [hRP] at hSliceBody; dsimp only at hSliceBody
            simp only [Bool.and_eq_true] at hSliceBody
            rcases hSliceBody with ⟨hRelPtr, hRoBody⟩
            cases hRo : roAddrs.getNat targetVaddr with
            | none => rw [hRo] at hRoBody; nomatch hRoBody
            | some pair =>
              cases pair with
              | mk bSegIdx bOff =>
              rw [hRo] at hRoBody; dsimp only at hRoBody
              cases hBSeg : img.segments.get bSegIdx with
              | none => rw [hBSeg] at hRoBody; nomatch hRoBody
              | some bSeg =>
                rw [hBSeg] at hRoBody; dsimp only at hRoBody
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRoBody
                rcases hRoBody with ⟨⟨⟨hNotWr, hVaddrEq⟩, hBFilesz⟩, hBElems⟩
                refine Or.inr ⟨targetVaddr, bSegIdx, bOff, bSeg,
                  checkRelocatedPtr64_sound hFixWf hLinux hRelPtr,
                  hRo, hBSeg, hNotWr, Nat.eq_of_beq_eq_true hVaddrEq,
                  Nat.ble_eq.mp hBFilesz, ?_⟩
                intro i hi
                exact checkArrayElemsBytes_mem (checkValBytes_sound hFixWf fuel) hLinux hBElems
                  i (Nat.zero_le i) (by omega)
      · -- Struct fields
        rename_i fields
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i tag fieldVals
        dsimp only at hKindBody ⊢
        simp only [Bool.and_eq_true] at hKindBody
        rcases hKindBody with ⟨hTag0, hFieldsOk⟩
        exact ⟨Nat.eq_of_beq_eq_true hTag0,
          checkStructFieldsBytes_mem (checkValBytes_sound hFixWf fuel) hLinux hFieldsOk⟩
      · -- Enum tagWidth tagOff niche variants
        rename_i tagWidth tagOff niche variants
        cases v <;> try (dsimp only at hKindBody; contradiction)
        rename_i tag fieldVals
        dsimp only at hKindBody ⊢
        cases hVar : variants.getNat tag with
        | none => rw [hVar] at hKindBody; nomatch hKindBody
        | some vl =>
          rw [hVar] at hKindBody; dsimp only at hKindBody
          simp only [Bool.and_eq_true] at hKindBody
          rcases hKindBody with ⟨hDiscrOk, hPayOk⟩
          refine ⟨vl, rfl, ?_, ?_⟩
          · cases hUN : vl.usesNiche with
            | true =>
              rw [hUN] at hDiscrOk; dsimp only at hDiscrOk; simp only [↓reduceIte]
              cases hN : niche with
              | none => rw [hN] at hDiscrOk; nomatch hDiscrOk
              | some ns =>
                rw [hN] at hDiscrOk; dsimp only at hDiscrOk
                simp only [Bool.and_eq_true] at hDiscrOk
                rcases hDiscrOk with ⟨⟨hLo, hHi⟩, hRd⟩
                cases hRW : readWordBytes seg.bytes (off + ns.offset) ns.width with
                | none => rw [hRW] at hRd; nomatch hRd
                | some raw =>
                  rw [hRW] at hRd; dsimp only at hRd
                  exact ⟨ns, rfl, Nat.ble_eq.mp hLo, Nat.ble_eq.mp hHi,
                    by rw [hRW, Nat.eq_of_beq_eq_true hRd]⟩
            | false =>
              rw [hUN] at hDiscrOk; dsimp only at hDiscrOk; simp only [Bool.false_eq_true, ↓reduceIte]
              cases hTW : tagWidth with
              | none => trivial
              | some tw =>
                rw [hTW] at hDiscrOk; dsimp only at hDiscrOk
                cases hRW : readWordBytes seg.bytes (off + tagOff) tw with
                | none => rw [hRW] at hDiscrOk; nomatch hDiscrOk
                | some raw =>
                  rw [hRW] at hDiscrOk; dsimp only at hDiscrOk
                  dsimp only; rw [hRW, Nat.eq_of_beq_eq_true hDiscrOk]
          · cases hP : vl.payload with
            | none =>
              rw [hP] at hPayOk; dsimp only at hPayOk ⊢
              exact Nat.eq_of_beq_eq_true hPayOk
            | some pTy =>
              rw [hP] at hPayOk; dsimp only at hPayOk ⊢
              simp only [Bool.and_eq_true] at hPayOk
              rcases hPayOk with ⟨hSz1, hPvBody⟩
              cases hPv : fieldVals.get 0 with
              | none => rw [hPv] at hPvBody; nomatch hPvBody
              | some pv =>
                rw [hPv] at hPvBody; dsimp only at hPvBody
                exact ⟨Nat.eq_of_beq_eq_true hSz1, pv, rfl,
                  checkValBytes_sound hFixWf fuel pTy pv seg segIdx (off + vl.payloadOff) none hPvBody slide hLinux⟩

/-! ## 6. Top-Level `data_check` & `data_sound` -/

/-- Check one `ConstEntry` against `img`, `fixupMap`, `layouts`, `roAddrs`, and `fnAddrs`. -/
def checkOneConst (img : Image) (fixupMap : Radix Fixup)
    (layouts : LayoutTable) (numTys : Nat)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (c : ConstEntry) : Bool :=
  match img.syms.get c.symId, img.segments.get c.segIdx, layouts.getNat c.ty with
  | some sym, some seg, some dl =>
    SymId.beq sym.id c.symId &&
    sym.defined &&
    !sym.isCode &&
    Nat.beq sym.segIdx c.segIdx &&
    Nat.beq sym.off c.off &&
    Nat.beq sym.size dl.size &&
    (if c.requireReadOnly then !seg.perm.isWritable
     else ObjOs.beq img.os .Macos && SegPerm.beq seg.perm .RW) &&
    natBlt 0 dl.align &&
    Nat.beq ((seg.vaddr + c.off) % dl.align) 0 &&
    Nat.ble (c.off + dl.size) seg.filesz &&
    Nat.ble seg.filesz seg.memsz &&
    checkValBytes img fixupMap roAddrs fnAddrs layouts
      numTys c.ty c.val seg c.segIdx c.off c.ptrFixupIdx
  | _, _, _ => false

/-- Check all constants in `consts` sequentially. -/
def checkAllConsts (img : Image) (fixupMap : Radix Fixup)
    (layouts : LayoutTable) (numTys : Nat)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat)) :
    List ConstEntry → Bool
  | [] => true
  | c :: rest =>
    checkOneConst img fixupMap layouts numTys roAddrs fnAddrs c &&
    checkAllConsts img fixupMap layouts numTys roAddrs fnAddrs rest

theorem checkAllConsts_mem {img : Image} {fixupMap : Radix Fixup}
    {layouts : LayoutTable} {numTys : Nat}
    {roAddrs : Tree Nat (Nat × Nat)} {fnAddrs : Tree FunId (Nat × Nat)} :
    ∀ {consts : List ConstEntry},
      checkAllConsts img fixupMap layouts numTys roAddrs fnAddrs consts = true →
      ∀ c, c ∈ consts → checkOneConst img fixupMap layouts numTys roAddrs fnAddrs c = true
  | [], _, _, hMem => nomatch hMem
  | c0 :: rest, hOk, c, hMem => by
    unfold checkAllConsts at hOk
    simp only [Bool.and_eq_true] at hOk
    cases List.mem_cons.mp hMem with
    | inl hEq => subst hEq; exact hOk.1
    | inr hIn => exact checkAllConsts_mem hOk.2 c hIn

/-- **`data_check`**:
    Kernel-evaluated constant data checker:
      1. validates `wf_layout layouts numTys`;
      2. validates `checkFixupsWf img.segments fixupMap 0 img.fixups` (binding `fixupMap` to `img.fixups`);
      3. validates read-only backing segment map `wfRoAddrs img roAddrs` and `.RX` code map `wfFnAddrs img fnAddrs`;
      4. verifies every constant's symbol metadata, read-only segment permissions, alignment,
         segment bounds, and byte-by-byte representation against `Repr` of its Core `Val` literal. -/
def data_check (img : Image) (fixupMap : Radix Fixup)
    (layouts : LayoutTable) (numTys : Nat)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (consts : List ConstEntry) : Bool :=
  wf_layout layouts numTys &&
  checkFixupsWf img.segments fixupMap 0 img.fixups &&
  wfRoAddrs img roAddrs &&
  wfFnAddrs img fnAddrs &&
  checkAllConsts img fixupMap layouts numTys roAddrs fnAddrs consts

/-- **`data_sound`**:
    When `data_check img fixupMap layouts numTys roAddrs fnAddrs consts = true`:
      1. `layouts` is well-formed (`wf_layout layouts numTys = true`), so every type in `layouts`
         has a positive power-of-two alignment and aligned size;
      2. Every entry in `roAddrs` resolves to an immutable read-only (`.R` or `.RX`) segment;
      3. Every constant `c ∈ consts` resolves to a defined data symbol `sym` in segment `seg`
         with layout `dl`, proper alignment `(seg.vaddr + c.off) % dl.align = 0` (preserved at
         every `dl.align`-divisible `slide`), in-bounds `[c.off, c.off + dl.size) ⊆ [0, seg.filesz)`,
         immutable permissions (`seg.perm.isWritable = false`) when `c.requireReadOnly = true`,
         and `CoreValRepr` holding for `c.val` at every valid loader `slide` (with every macOS
         relocated pointer backed by a genuine `Fixup.Rebase64 ∈ img.fixups`). -/
theorem data_sound (img : Image) (fixupMap : Radix Fixup)
    (layouts : LayoutTable) (numTys : Nat)
    (roAddrs : Tree Nat (Nat × Nat)) (fnAddrs : Tree FunId (Nat × Nat))
    (consts : List ConstEntry)
    (hData : data_check img fixupMap layouts numTys roAddrs fnAddrs consts = true) :
    wf_layout layouts numTys = true ∧
    (∀ vaddr pair, roAddrs.getNat vaddr = some pair →
      ∃ bSeg, img.segments.get pair.1 = some bSeg ∧
        bSeg.perm.isWritable = false ∧
        pair.2 ≤ bSeg.filesz ∧ bSeg.filesz ≤ bSeg.memsz ∧
        bSeg.vaddr + pair.2 = vaddr) ∧
    (∀ c slide,
      c ∈ consts →
      (img.os = .Linux → slide = 0) →
      ∃ sym seg dl,
        img.syms.get c.symId = some sym ∧
        sym.defined = true ∧
        sym.isCode = false ∧
        sym.segIdx = c.segIdx ∧
        sym.off = c.off ∧
        sym.size = dl.size ∧
        img.segments.get c.segIdx = some seg ∧
        layouts.getNat c.ty = some dl ∧
        (c.requireReadOnly = true → seg.perm.isWritable = false) ∧
        0 < dl.align ∧
        (seg.vaddr + c.off) % dl.align = 0 ∧
        (slide % dl.align = 0 → ((seg.vaddr + slide) + c.off) % dl.align = 0) ∧
        c.off + dl.size ≤ seg.filesz ∧
        seg.filesz ≤ seg.memsz ∧
        CoreValRepr img fixupMap roAddrs fnAddrs layouts slide
          numTys c.ty c.val seg c.segIdx c.off) := by
  unfold data_check at hData
  simp only [Bool.and_eq_true] at hData
  rcases hData with ⟨⟨⟨⟨hWfLayout, hFixWf⟩, hWfRo⟩, _hWfFn⟩, hConstsOk⟩
  refine ⟨hWfLayout, ?_, ?_⟩
  · intro vaddr pair hGetRo
    have hEntry := Tree.all_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hWfRo hGetRo
    cases hSeg : img.segments.get pair.1 with
    | none => rw [hSeg] at hEntry; nomatch hEntry
    | some bSeg =>
      rw [hSeg] at hEntry
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hEntry
      rcases hEntry with ⟨⟨⟨hNotWr, hFsz⟩, hMsz⟩, hVa⟩
      exact ⟨bSeg, rfl, hNotWr, Nat.ble_eq.mp hFsz, Nat.ble_eq.mp hMsz, Nat.eq_of_beq_eq_true hVa⟩
  · intro c slide hMem hLinux
    have hOne := checkAllConsts_mem hConstsOk c hMem
    unfold checkOneConst at hOne
    cases hSym : img.syms.get c.symId with
    | none => rw [hSym] at hOne; nomatch hOne
    | some sym =>
    cases hSeg : img.segments.get c.segIdx with
    | none => rw [hSym, hSeg] at hOne; nomatch hOne
    | some seg =>
    cases hDl : layouts.getNat c.ty with
    | none => rw [hSym, hSeg, hDl] at hOne; nomatch hOne
    | some dl =>
      rw [hSym, hSeg, hDl] at hOne
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOne
      rcases hOne with
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_hId, hDef⟩, hNotCode⟩, hSegIdx⟩, hOff⟩, hSz⟩, hPermCond⟩, hAlPos⟩, hAlMod⟩, hFilesz⟩, hMemsz⟩, hValBytes⟩
      have hAlign0 : (seg.vaddr + c.off) % dl.align = 0 := Nat.eq_of_beq_eq_true hAlMod
      refine ⟨sym, seg, dl, rfl, hDef, hNotCode,
        Nat.eq_of_beq_eq_true hSegIdx, Nat.eq_of_beq_eq_true hOff, Nat.eq_of_beq_eq_true hSz,
        rfl, rfl, ?_, natBlt_eq_true.mp hAlPos, hAlign0, ?_,
        Nat.ble_eq.mp hFilesz, Nat.ble_eq.mp hMemsz,
        checkValBytes_sound hFixWf numTys c.ty c.val seg c.segIdx c.off c.ptrFixupIdx hValBytes slide hLinux⟩
      · intro hReqRo
        rw [hReqRo] at hPermCond
        simp only [↓reduceIte, Bool.not_eq_true'] at hPermCond
        exact hPermCond
      · intro hSlideMod
        have hRearr : (seg.vaddr + slide) + c.off = (seg.vaddr + c.off) + slide := by omega
        rw [hRearr, Nat.add_mod, hAlign0, hSlideMod, Nat.zero_add, Nat.zero_mod]

end
end Pcb
