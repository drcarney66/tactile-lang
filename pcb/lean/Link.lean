/-
  pcb/lean/Link.lean

  Relocation, fixup, symbol-table, and code-placement checker (`link_check`)
  and soundness theorem (`link_sound`) for linked executable and shared-library
  images (`Image`).

  Covers every relocation and fixup kind:
    - `A64Call26`: AArch64 `bl` / `b` signed 26-bit word-offset (`[-2^25, 2^25)` words,
      catching `±128 MiB` range overflow by decoding the actual emitted word);
    - `A64AdrpAddLo12` / `A64AdrpLdrLo12 scale`: AArch64 4 KiB page-relative `adrp`
      (signed 21-bit page delta) paired with 12-bit unsigned `add` or scaled `ldr`,
      proved PIC slide-invariant for all 4 KiB page-aligned slides (`slide % 4096 = 0`);
    - `X64Pc32` / `X64Plt32`: x86-64 signed 32-bit PC-relative displacement (`pc + 4 + disp32`);
    - `Abs64`: 64-bit little-endian absolute pointers (exact at `slide = 0`, or backed
      by `Fixup.Rebase64` / `Fixup.Bind64` in an `RW` segment on macOS);
    - `wfImage`: segment bounds, 4 KiB page alignment, pairwise non-overlap, Linux static
      `ET_EXEC` zero-fixup enforcement, and `FunId` collision-freedom;
    - `code_run_add` code-slice placement: transports per-function `layout_check` from
      relocatable object slices into the linked `Image` via `layout_check_relocate`.

  All lookups use `Tree` / `Radix`, masked `Nat`/`Int` arithmetic,
  structural recursion, zero nested inductives (`numNested = 0`), zero `sorry`.
-/
import pcb.lean.Layout

namespace Pcb

noncomputable section

/-! ## 1. Relocation & Placement Witness Data (`numNested = 0`) -/

/-- Relocation kinds checked against the linked `Image` and symbol table. -/
inductive RelocKind : Type where
  | A64Call26                    : RelocKind
  | A64AdrpAddLo12 (loOff : Nat) : RelocKind
  | A64AdrpLdrLo12 (loOff : Nat) (scale : Nat) : RelocKind
  | X64Pc32                      : RelocKind
  | X64Plt32                     : RelocKind
  | Abs64                        : RelocKind
  deriving DecidableEq, Repr

/-- One relocation record in the linked image:
    `segIdx` and `off` locate the instruction/pointer in `img.segments`;
    `target` names the `Symbol` in `img.syms`, with byte `addend`. -/
structure LinkReloc where
  segIdx : Nat
  off    : Nat
  kind   : RelocKind
  target : SymId
  addend : Nat
  deriving DecidableEq, Repr

/-- Placement of one certified function's relocatable object slice inside the linked `Image`. -/
structure FunPlacement where
  fid     : FunId
  symId   : SymId
  segIdx  : Nat
  codeOff : Nat
  codeLen : Nat

/-! ## 2. Masked-`Nat` Decode Helpers for A64 / x86-64 Relocations -/

/-- Sign-extend a `bits`-wide unsigned `Nat` (`raw < 2^bits`) to `Int`. -/
@[inline] def signExtendNat (bits raw : Nat) : Int :=
  let half := 2 ^ (bits - 1)
  let full := 2 ^ bits
  if natBlt raw half then Int.ofNat raw
  else Int.ofNat raw - Int.ofNat full

/-- Resolve the static virtual address (`slide = 0`) of a defined `Symbol` plus `addend`. -/
def resolveDefinedSymVaddr (img : Image) (symId : SymId) (addend : Nat) : Option Nat :=
  match img.syms.get symId with
  | none => none
  | some sym =>
    if !sym.defined then none
    else
      match img.segments.get sym.segIdx with
      | none => none
      | some seg =>
        if Nat.ble (sym.off + addend) seg.memsz then
          some (seg.vaddr + sym.off + addend)
        else none

/-- Decode an AArch64 `bl` (`0b100101`) or `b` (`0b000101`) 32-bit instruction word and
    return its signed 26-bit byte displacement (`imm26 * 4`). -/
def decodeA64Branch26Disp (w32 : Nat) : Option Int :=
  let op6 := w32 >>> 26
  if Nat.beq op6 0x25 || Nat.beq op6 0x05 then
    let imm26 := w32 &&& 0x3FFFFFF
    some (signExtendNat 26 imm26 * 4)
  else none

/-- Decode an AArch64 `adrp` 32-bit instruction word:
    returns `(rd, pageDeltaBytes)` where `rd < 31` (`XZR` cannot feed a base register in `add`/`ldr`)
    and `pageDeltaBytes = signExtend21(immhi:immlo) * 4096`. -/
def decodeA64Adrp (w32 : Nat) : Option (Nat × Int) :=
  if Nat.beq (w32 &&& 0x9F000000) 0x90000000 then
    let rd := w32 &&& 0x1F
    if natBlt rd 31 then
      let immlo := (w32 >>> 29) &&& 0x3
      let immhi := (w32 >>> 5) &&& 0x7FFFF
      let imm21 := (immhi <<< 2) + immlo
      some (rd, signExtendNat 21 imm21 * 4096)
    else none
  else none

/-- Decode an AArch64 64-bit `add Xd, Xn, #imm12` (`sh = 0`) word: returns `(rn, imm12)`. -/
def decodeA64AddLo12 (w32 : Nat) : Option (Nat × Nat) :=
  if Nat.beq (w32 &&& 0xFFC00000) 0x91000000 then
    let rn := (w32 >>> 5) &&& 0x1F
    let imm12 := (w32 >>> 10) &&& 0xFFF
    some (rn, imm12)
  else none

/-- Decode an AArch64 unsigned-offset `ldr` word with log2 access size `scale ≤ 4`:
    - `scale ∈ {0, 1, 2, 3}`: general-purpose (`V=0`, `0x39`) or SIMD/FP (`V=1`, `0x3D`)
      load with `size == scale` and `opc == 0b01`;
    - `scale = 4`: 128-bit SIMD/FP `LDR Qt` (`size == 0b00`, `V=1` `0x3D`, `opc == 0b11`).
    Returns `(rn, imm12 * 2^scale)`. -/
def decodeA64LdrLo12 (scale : Nat) (w32 : Nat) : Option (Nat × Nat) :=
  let sizeField := (w32 >>> 30) &&& 0x3
  let op6       := (w32 >>> 24) &&& 0x3F
  let opc       := (w32 >>> 22) &&& 0x3
  let valid :=
    if Nat.ble scale 3 then
      Nat.beq sizeField scale &&
      (Nat.beq op6 0x39 || Nat.beq op6 0x3D) &&
      Nat.beq opc 0x1
    else if Nat.beq scale 4 then
      Nat.beq sizeField 0 &&
      Nat.beq op6 0x3D &&
      Nat.beq opc 0x3
    else false
  if valid then
    let rn := (w32 >>> 5) &&& 0x1F
    let imm12 := (w32 >>> 10) &&& 0xFFF
    some (rn, imm12 * (2 ^ scale))
  else none

/-- Check whether `fixupMap` at `fixupIdx < numFixups` holds the exact `Fixup.Rebase64` entry
    (O(depth) kernel check; paired with `checkFixupsWf`, this guarantees membership in `img.fixups`). -/
@[inline] def checkIndexedFixupRebase (numFixups : Nat) (fixupMap : Radix Fixup) (fixupIdx : Nat)
    (segIdx off targetVaddr : Nat) : Bool :=
  natBlt fixupIdx numFixups &&
  match fixupMap.get fixupIdx with
  | some (.Rebase64 s o tgt) =>
    Nat.beq s segIdx && Nat.beq o off && Nat.beq tgt targetVaddr
  | _ => false

/-- Check whether `fixupMap` at `fixupIdx < numFixups` holds the exact `Fixup.Bind64` entry. -/
@[inline] def checkIndexedFixupBind (numFixups : Nat) (fixupMap : Radix Fixup) (fixupIdx : Nat)
    (segIdx off : Nat) (ext : ExternId) : Bool :=
  natBlt fixupIdx numFixups &&
  match fixupMap.get fixupIdx with
  | some (.Bind64 s o e) =>
    Nat.beq s segIdx && Nat.beq o off && ExternId.beq e ext
  | _ => false

/-! ## 3. Image Well-Formedness (`wfImage`) & Per-Relocation Checker (`checkOneReloc`) -/

/-- Check one segment's internal bounds and 4 KiB page alignment. -/
def checkSegmentWf (os : ObjOs) (arch : ObjArch) (seg : Segment) : Bool :=
  let minPage :=
    match os, arch with
    | .Macos, .Aarch64 => 16384
    | _, _             => 4096
  Nat.ble seg.filesz seg.memsz &&
  Nat.beq (seg.vaddr % 4096) 0 &&
  Nat.ble minPage seg.align &&
  Nat.beq (seg.align % 4096) 0

/-- Check segments `0 ..< numSegs` are present, well-formed, and strictly increasing / non-overlapping
    in virtual address order (`prevEnd ≤ seg.vaddr`). -/
def checkSegmentsOrdered (os : ObjOs) (arch : ObjArch) (segs : Radix Segment) :
    Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | idx, rem + 1, prevEnd =>
    match segs.get idx with
    | none => false
    | some seg =>
      Nat.ble prevEnd seg.vaddr &&
      checkSegmentWf os arch seg &&
      checkSegmentsOrdered os arch segs (idx + 1) rem (seg.vaddr + seg.memsz)

/-- Check every `Fixup` targets an 8-byte-aligned slot inside a writable `.RW` segment,
    and agrees with `fixupMap` at sequential index `idx`. -/
def checkFixupsWf (segs : Radix Segment) (fixupMap : Radix Fixup) : Nat → List Fixup → Bool
  | _, [] => true
  | idx, fx :: rest =>
    let matchMap :=
      match fixupMap.get idx with
      | some fx' => decide (fx' = fx)
      | none => false
    let slotOk :=
      match fx with
      | .Rebase64 segIdx off _ =>
        match segs.get segIdx with
        | some seg =>
          SegPerm.beq seg.perm .RW &&
          Nat.beq (off % 8) 0 &&
          Nat.ble (off + 8) seg.filesz
        | none => false
      | .Bind64 segIdx off _ =>
        match segs.get segIdx with
        | some seg =>
          SegPerm.beq seg.perm .RW &&
          Nat.beq (off % 8) 0 &&
          Nat.ble (off + 8) seg.filesz
        | none => false
    matchMap && slotOk && checkFixupsWf segs fixupMap (idx + 1) rest

/-- **`wfImage`**:
    Verifies non-overlapping page-aligned segments, `.RX` entry point, writable-only fixups,
    and Linux static `ET_EXEC` zero-fixup requirement (`os == .Linux → fixups.isEmpty`). -/
def wfImage (img : Image) (fixupMap : Radix Fixup) : Bool :=
  natBlt 0 img.numSegments &&
  checkSegmentsOrdered img.os img.arch img.segments 0 img.numSegments 0 &&
  (match img.segments.get img.entrySeg with
   | some entryS =>
     SegPerm.beq entryS.perm .RX && natBlt img.entryOff entryS.filesz
   | none => false) &&
  (match img.os with
   | .Linux => img.fixups.isEmpty
   | .Macos => true) &&
  checkFixupsWf img.segments fixupMap 0 img.fixups

/-- Optional fixup-table index accompanying an `Abs64` relocation on macOS (`none` for static `slide = 0`). -/
structure TaggedReloc where
  reloc    : LinkReloc
  fixupIdx : Option Nat
  deriving DecidableEq, Repr

/-- Verify one relocation record against `img`. -/
def checkOneReloc (img : Image) (fixupMap : Radix Fixup) (tr : TaggedReloc) : Bool :=
  let r := tr.reloc
  match img.segments.get r.segIdx with
  | none => false
  | some seg =>
    let siteAddr := seg.vaddr + r.off
    match r.kind with
    | .A64Call26 =>
      SegPerm.beq seg.perm .RX &&
      Nat.beq (r.off % 4) 0 &&
      Nat.ble (r.off + 4) seg.filesz &&
      match readLe32 seg.bytes r.off, resolveDefinedSymVaddr img r.target r.addend with
      | some w32, some targetAddr =>
        match decodeA64Branch26Disp w32 with
        | some dispBytes =>
          decide (Int.ofNat siteAddr + dispBytes = Int.ofNat targetAddr)
        | none => false
      | _, _ => false
    | .A64AdrpAddLo12 loOff =>
      SegPerm.beq seg.perm .RX &&
      Nat.beq (r.off % 4) 0 &&
      Nat.beq (loOff % 4) 0 &&
      Nat.ble (r.off + 4) seg.filesz &&
      Nat.ble (loOff + 4) seg.filesz &&
      match readLe32 seg.bytes r.off, readLe32 seg.bytes loOff,
            resolveDefinedSymVaddr img r.target r.addend with
      | some wAdrp, some wAdd, some targetAddr =>
        match decodeA64Adrp wAdrp, decodeA64AddLo12 wAdd with
        | some (rd, pageDeltaBytes), some (rn, imm12) =>
          Nat.beq rd rn &&
          let pcPageBase := (siteAddr / 4096) * 4096
          let tgtPageBase := (targetAddr / 4096) * 4096
          decide (Int.ofNat pcPageBase + pageDeltaBytes = Int.ofNat tgtPageBase) &&
          Nat.beq imm12 (targetAddr % 4096)
        | _, _ => false
      | _, _, _ => false
    | .A64AdrpLdrLo12 loOff scale =>
      SegPerm.beq seg.perm .RX &&
      Nat.beq (r.off % 4) 0 &&
      Nat.beq (loOff % 4) 0 &&
      Nat.ble (r.off + 4) seg.filesz &&
      Nat.ble (loOff + 4) seg.filesz &&
      match readLe32 seg.bytes r.off, readLe32 seg.bytes loOff,
            resolveDefinedSymVaddr img r.target r.addend with
      | some wAdrp, some wLdr, some targetAddr =>
        match decodeA64Adrp wAdrp, decodeA64LdrLo12 scale wLdr with
        | some (rd, pageDeltaBytes), some (rn, scaledOff) =>
          Nat.beq rd rn &&
          let pcPageBase := (siteAddr / 4096) * 4096
          let tgtPageBase := (targetAddr / 4096) * 4096
          decide (Int.ofNat pcPageBase + pageDeltaBytes = Int.ofNat tgtPageBase) &&
          Nat.beq scaledOff (targetAddr % 4096)
        | _, _ => false
      | _, _, _ => false
    | .X64Pc32 | .X64Plt32 =>
      SegPerm.beq seg.perm .RX &&
      Nat.ble (r.off + 4) seg.filesz &&
      match readLe32 seg.bytes r.off, resolveDefinedSymVaddr img r.target r.addend with
      | some raw32, some targetAddr =>
        let disp := signExtendNat 32 raw32
        decide (Int.ofNat (siteAddr + 4) + disp = Int.ofNat targetAddr)
      | _, _ => false
    | .Abs64 =>
      Nat.beq (r.off % 8) 0 &&
      Nat.ble (r.off + 8) seg.filesz &&
      match tr.fixupIdx with
      | none =>
        -- Static `ET_EXEC` (`slide = 0`, Linux): raw 64-bit word must equal `targetAddr`
        ObjOs.beq img.os .Linux &&
        match readLe64 seg.bytes r.off, resolveDefinedSymVaddr img r.target r.addend with
        | some raw64, some targetAddr => Nat.beq raw64 targetAddr
        | _, _ => false
      | some fxIdx =>
        -- Dynamic (`Macos`): must reside in `.RW` and match a `Rebase64` or `Bind64` fixup
        SegPerm.beq seg.perm .RW &&
        match img.syms.get r.target with
        | none => false
        | some sym =>
          if sym.defined then
            match resolveDefinedSymVaddr img r.target r.addend with
            | some targetAddr =>
              checkIndexedFixupRebase img.fixups.length fixupMap fxIdx r.segIdx r.off targetAddr
            | none => false
          else
            Nat.beq r.addend 0 &&
            match sym.extId with
            | some ext => checkIndexedFixupBind img.fixups.length fixupMap fxIdx r.segIdx r.off ext
            | none => false

def checkAllRelocs (img : Image) (fixupMap : Radix Fixup) : List TaggedReloc → Bool
  | [] => true
  | tr :: rest => checkOneReloc img fixupMap tr && checkAllRelocs img fixupMap rest

theorem checkAllRelocs_mem {img : Image} {fixupMap : Radix Fixup} :
    ∀ {rs : List TaggedReloc} {tr : TaggedReloc},
      checkAllRelocs img fixupMap rs = true →
      tr ∈ rs →
      checkOneReloc img fixupMap tr = true
  | [], _, _, hMem => nomatch hMem
  | r0 :: rest, tr, hAll, hMem => by
    simp only [checkAllRelocs, Bool.and_eq_true] at hAll
    cases hMem with
    | head => exact hAll.1
    | tail _ hTail => exact checkAllRelocs_mem hAll.2 hTail

/-! ## 4. Function Placement, `FunId` Collision-Freedom, and `link_check` -/

/-- Verify one certified function placement against `img.syms`, `img.segments`, and its object slice bytes. -/
def checkOnePlacement (img : Image) (objSlices : Tree FunId ByteMap) (fp : FunPlacement) : Bool :=
  natBlt 0 fp.codeLen &&
  match img.syms.get fp.symId, img.segments.get fp.segIdx, objSlices.get fp.fid with
  | some sym, some seg, some sliceBytes =>
    sym.defined &&
    sym.isCode &&
    (match sym.funId with | some f => FunId.beq f fp.fid | none => false) &&
    Nat.beq sym.segIdx fp.segIdx &&
    Nat.beq sym.off fp.codeOff &&
    Nat.beq sym.size fp.codeLen &&
    SegPerm.beq seg.perm .RX &&
    Nat.ble (fp.codeOff + fp.codeLen) seg.filesz &&
    Nat.ble seg.filesz seg.memsz &&
    sliceBytesAgree seg.bytes fp.codeOff sliceBytes 0 fp.codeLen
  | _, _, _ => false

/-- Check placements are sorted strictly by `FunId` (guaranteeing O(N) `FunId` collision-freedom,!)
    and every placement passes `checkOnePlacement`. -/
def checkPlacementsSorted (img : Image) (objSlices : Tree FunId ByteMap) :
    Option FunId → List FunPlacement → Bool
  | _, [] => true
  | prevOpt, fp :: rest =>
    let orderOk :=
      match prevOpt with
      | none => true
      | some prev => FunId.lt prev fp.fid
    orderOk &&
    checkOnePlacement img objSlices fp &&
    checkPlacementsSorted img objSlices (some fp.fid) rest

/-- **`link_check`**:
    Linear kernel evaluation verifying `wfImage`, every relocation and fixup kind against
    the symbol table, `FunId` collision-freedom across all certified function placements,
    and byte-exact code-slice embedding (`code_run_add`). -/
def link_check (img : Image) (fixupMap : Radix Fixup)
    (relocs : List TaggedReloc) (objSlices : Tree FunId ByteMap)
    (placements : List FunPlacement) : Bool :=
  wfImage img fixupMap &&
  checkAllRelocs img fixupMap relocs &&
  checkPlacementsSorted img objSlices none placements

/-! ## 5. `link_sound`: PIC Page-Aligned Slide Invariance & `code_run_add` -/

/-- **A64 `adrp` + `add` / `ldr` PIC Slide-Invariance Lemma**:
    For every 4 KiB page-aligned loader slide (`slide % 4096 = 0`), adding `pageDeltaBytes`
    to the slid PC's 4 KiB page base and adding the 12-bit page offset reconstructs the
    exact slid target virtual address `targetAddr + slide`. -/
theorem a64_adrp_lo12_slide_sound {siteAddr targetAddr loOffVal slide : Nat} {pageDeltaBytes : Int}
    (hPageEq : Int.ofNat ((siteAddr / 4096) * 4096) + pageDeltaBytes =
               Int.ofNat ((targetAddr / 4096) * 4096))
    (hLoEq : loOffVal = targetAddr % 4096)
    (hSlideAligned : slide % 4096 = 0) :
    Int.ofNat (((siteAddr + slide) / 4096) * 4096) + pageDeltaBytes + Int.ofNat loOffVal =
      Int.ofNat (targetAddr + slide) := by
  have hSlideDiv := Nat.div_add_mod slide 4096
  rw [hSlideAligned, Nat.add_zero] at hSlideDiv
  have hSlideMul : slide = (slide / 4096) * 4096 := by
    rw [Nat.mul_comm]; exact hSlideDiv.symm
  have hSiteSlide : ((siteAddr + slide) / 4096) * 4096 = (siteAddr / 4096) * 4096 + slide := by
    conv => lhs; rw [hSlideMul]
    rw [Nat.add_mul_div_right siteAddr (slide / 4096) (by decide : 0 < 4096)]
    rw [Nat.add_mul, ← hSlideMul]
  have hTgtDecomp : (targetAddr / 4096) * 4096 + (targetAddr % 4096) = targetAddr := by
    have h := Nat.div_add_mod targetAddr 4096
    rw [Nat.mul_comm] at h; exact h
  rw [hSiteSlide, hLoEq]
  simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hPageEq ⊢
  have hTgtCast : ((targetAddr / 4096 * 4096 : Nat) : Int) + ((targetAddr % 4096 : Nat) : Int) =
      (targetAddr : Int) := by
    rw [← Int.natCast_add, hTgtDecomp]
  omega

/-- **PC-Relative (`A64Call26` `bl`, `X64Pc32`, `X64Plt32`) Slide-Invariance Lemma**:
    Any checked PC-relative branch or displacement resolves to `targetAddr + slide` at every `slide`. -/
theorem pcrel_slide_sound {anchorAddr targetAddr slide : Nat} {dispBytes : Int}
    (hDisp : Int.ofNat anchorAddr + dispBytes = Int.ofNat targetAddr) :
    Int.ofNat (anchorAddr + slide) + dispBytes = Int.ofNat (targetAddr + slide) := by
  simp only [Int.ofNat_eq_natCast, Int.natCast_add] at hDisp ⊢
  omega

theorem checkFixupsWf_mem_of_lt {segs : Radix Segment} {fixupMap : Radix Fixup} :
    ∀ {idx : Nat} {fxs : List Fixup},
      checkFixupsWf segs fixupMap idx fxs = true →
      ∀ {k : Nat} {fx : Fixup},
        idx ≤ k → k < idx + fxs.length →
        fixupMap.get k = some fx →
        fx ∈ fxs
  | _, [], _, _, _, hLo, hHi, _ => by simp at hHi; omega
  | idx, fx0 :: rest, hOk, k, fx, hLo, hHi, hGet => by
    unfold checkFixupsWf at hOk
    simp only [Bool.and_eq_true] at hOk
    by_cases hk : k = idx
    · subst hk
      have hMatch := hOk.1.1
      rw [hGet] at hMatch
      have hEq : fx = fx0 := of_decide_eq_true hMatch
      subst hEq
      exact .head rest
    · simp only [List.length_cons] at hHi
      exact .tail fx0 (checkFixupsWf_mem_of_lt hOk.2 (by omega) (by omega) hGet)

private theorem checkFixupsWf_get {segs : Radix Segment} {fixupMap : Radix Fixup} :
    ∀ {idx : Nat} {fxs : List Fixup},
      checkFixupsWf segs fixupMap idx fxs = true →
      ∀ fx, fx ∈ fxs →
        match fx with
        | .Rebase64 s o _ =>
          ∃ seg, segs.get s = some seg ∧ seg.perm = .RW ∧ o % 8 = 0 ∧ o + 8 ≤ seg.filesz
        | .Bind64 s o _ =>
          ∃ seg, segs.get s = some seg ∧ seg.perm = .RW ∧ o % 8 = 0 ∧ o + 8 ≤ seg.filesz
  | _, [], _, _, hMem => nomatch hMem
  | idx, fx0 :: rest, hOk, fx, hMem => by
    unfold checkFixupsWf at hOk
    simp only [Bool.and_eq_true] at hOk
    cases hMem with
    | head =>
      have hSlot := hOk.1.2
      cases fx0 with
      | Rebase64 s o tgt =>
        dsimp only at hSlot ⊢
        cases hS : segs.get s with
        | none => rw [hS] at hSlot; nomatch hSlot
        | some seg =>
          rw [hS] at hSlot; simp only [Bool.and_eq_true] at hSlot
          exact ⟨seg, rfl, SegPerm.eq_of_beq hSlot.1.1,
                 Nat.eq_of_beq_eq_true hSlot.1.2, Nat.ble_eq.mp hSlot.2⟩
      | Bind64 s o ext =>
        dsimp only at hSlot ⊢
        cases hS : segs.get s with
        | none => rw [hS] at hSlot; nomatch hSlot
        | some seg =>
          rw [hS] at hSlot; simp only [Bool.and_eq_true] at hSlot
          exact ⟨seg, rfl, SegPerm.eq_of_beq hSlot.1.1,
                 Nat.eq_of_beq_eq_true hSlot.1.2, Nat.ble_eq.mp hSlot.2⟩
    | tail _ hTail =>
      exact checkFixupsWf_get hOk.2 fx hTail

private theorem checkPlacementsSorted_gt {img : Image} {objSlices : Tree FunId ByteMap} :
    ∀ {bound : FunId} {ps : List FunPlacement},
      checkPlacementsSorted img objSlices (some bound) ps = true →
      ∀ fp, fp ∈ ps → bound.raw.toNat < fp.fid.raw.toNat ∧ checkOnePlacement img objSlices fp = true
  | _, [], _, _, hMem => nomatch hMem
  | bound, fp0 :: rest, hOk, fp, hMem => by
    unfold checkPlacementsSorted at hOk
    simp only [Bool.and_eq_true] at hOk
    have hLt0 : bound.raw.toNat < fp0.fid.raw.toNat := natBlt_eq_true.mp hOk.1.1
    cases hMem with
    | head => exact ⟨hLt0, hOk.1.2⟩
    | tail _ hTail =>
      rcases checkPlacementsSorted_gt hOk.2 fp hTail with ⟨hLtRest, hOne⟩
      exact ⟨Nat.lt_trans hLt0 hLtRest, hOne⟩

private theorem checkPlacementsSorted_nodup_and_ok {img : Image} {objSlices : Tree FunId ByteMap} :
    ∀ {ps : List FunPlacement},
      checkPlacementsSorted img objSlices none ps = true →
      (∀ fp, fp ∈ ps → checkOnePlacement img objSlices fp = true) ∧
      List.Pairwise (fun a b => a.fid ≠ b.fid) ps
  | [], _ => ⟨(fun _ h => nomatch h), List.Pairwise.nil⟩
  | fp0 :: rest, hOk => by
    unfold checkPlacementsSorted at hOk
    dsimp only at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨⟨_, hOne0⟩, hRest⟩
    have hGt := fun fp hMem => checkPlacementsSorted_gt hRest fp hMem
    have hTail_none : checkPlacementsSorted img objSlices none rest = true := by
      cases rest with
      | nil => rfl
      | cons fp1 tl =>
        unfold checkPlacementsSorted at hRest ⊢
        dsimp only at hRest ⊢
        simp only [Bool.and_eq_true] at hRest ⊢
        exact ⟨⟨trivial, hRest.1.2⟩, hRest.2⟩
    rcases checkPlacementsSorted_nodup_and_ok hTail_none with ⟨hAllTail, hPwTail⟩
    refine ⟨?_, List.Pairwise.cons ?_ hPwTail⟩
    · intro fp hMem
      cases hMem with
      | head => exact hOne0
      | tail _ hT => exact hAllTail fp hT
    · intro fp hMem hEq
      have hLt := (hGt fp hMem).1
      rw [hEq] at hLt
      exact Nat.lt_irrefl _ hLt

/-- Semantic meaning of a verified relocation in `img` at any loader `slide` (`slide % 4096 = 0`,
    and `slide = 0` on Linux static `ET_EXEC`). -/
def RelocHoldsAtSlide (img : Image) (fixupMap : Radix Fixup) (tr : TaggedReloc) (slide : Nat) : Prop :=
  let r := tr.reloc
  ∃ seg : Segment,
    img.segments.get r.segIdx = some seg ∧
    match r.kind with
    | .A64Call26 =>
      seg.perm = .RX ∧ r.off % 4 = 0 ∧ r.off + 4 ≤ seg.filesz ∧
      ∃ w32 dispBytes targetAddr,
        readLe32 seg.bytes r.off = some w32 ∧
        decodeA64Branch26Disp w32 = some dispBytes ∧
        resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
        Int.ofNat (seg.vaddr + r.off + slide) + dispBytes = Int.ofNat (targetAddr + slide)
    | .A64AdrpAddLo12 loOff =>
      seg.perm = .RX ∧ r.off % 4 = 0 ∧ loOff % 4 = 0 ∧
      r.off + 4 ≤ seg.filesz ∧ loOff + 4 ≤ seg.filesz ∧
      ∃ wAdrp wAdd rd pageDeltaBytes imm12 targetAddr,
        readLe32 seg.bytes r.off = some wAdrp ∧
        readLe32 seg.bytes loOff = some wAdd ∧
        decodeA64Adrp wAdrp = some (rd, pageDeltaBytes) ∧
        decodeA64AddLo12 wAdd = some (rd, imm12) ∧
        resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
        Int.ofNat (((seg.vaddr + r.off + slide) / 4096) * 4096) + pageDeltaBytes + Int.ofNat imm12 =
          Int.ofNat (targetAddr + slide)
    | .A64AdrpLdrLo12 loOff scale =>
      seg.perm = .RX ∧ r.off % 4 = 0 ∧ loOff % 4 = 0 ∧
      r.off + 4 ≤ seg.filesz ∧ loOff + 4 ≤ seg.filesz ∧
      ∃ wAdrp wLdr rd pageDeltaBytes scaledOff targetAddr,
        readLe32 seg.bytes r.off = some wAdrp ∧
        readLe32 seg.bytes loOff = some wLdr ∧
        decodeA64Adrp wAdrp = some (rd, pageDeltaBytes) ∧
        decodeA64LdrLo12 scale wLdr = some (rd, scaledOff) ∧
        resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
        Int.ofNat (((seg.vaddr + r.off + slide) / 4096) * 4096) + pageDeltaBytes + Int.ofNat scaledOff =
          Int.ofNat (targetAddr + slide)
    | .X64Pc32 | .X64Plt32 =>
      seg.perm = .RX ∧ r.off + 4 ≤ seg.filesz ∧
      ∃ raw32 targetAddr,
        readLe32 seg.bytes r.off = some raw32 ∧
        resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
        Int.ofNat (seg.vaddr + r.off + 4 + slide) + signExtendNat 32 raw32 =
          Int.ofNat (targetAddr + slide)
    | .Abs64 =>
      r.off % 8 = 0 ∧ r.off + 8 ≤ seg.filesz ∧
      ((img.os = .Linux ∧ slide = 0 ∧
        ∃ targetAddr,
          resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
          readLe64 seg.bytes r.off = some targetAddr) ∨
       (seg.perm = .RW ∧
        ∃ fxIdx, tr.fixupIdx = some fxIdx ∧
          ((∃ targetAddr,
              resolveDefinedSymVaddr img r.target r.addend = some targetAddr ∧
              fixupMap.get fxIdx = some (.Rebase64 r.segIdx r.off targetAddr) ∧
              Fixup.Rebase64 r.segIdx r.off targetAddr ∈ img.fixups) ∨
           (r.addend = 0 ∧
            ∃ sym ext,
              img.syms.get r.target = some sym ∧
              sym.defined = false ∧
              sym.extId = some ext ∧
              fixupMap.get fxIdx = some (.Bind64 r.segIdx r.off ext) ∧
              Fixup.Bind64 r.segIdx r.off ext ∈ img.fixups))))

private theorem checkOneReloc_sound {img : Image} {fixupMap : Radix Fixup}
    {tr : TaggedReloc} {slide : Nat}
    (hFixWf : checkFixupsWf img.segments fixupMap 0 img.fixups = true)
    (hSlidePage : slide % 4096 = 0)
    (hLinuxSlide0 : img.os = .Linux → slide = 0)
    (hChk : checkOneReloc img fixupMap tr = true) :
    RelocHoldsAtSlide img fixupMap tr slide := by
  unfold checkOneReloc at hChk
  unfold RelocHoldsAtSlide
  dsimp only at hChk ⊢
  cases hSeg : img.segments.get tr.reloc.segIdx with
  | none => rw [hSeg] at hChk; nomatch hChk
  | some seg =>
    rw [hSeg] at hChk
    refine ⟨seg, rfl, ?_⟩
    cases hKind : tr.reloc.kind with
    | A64Call26 =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨⟨hPerm, hAlign⟩, hFilesz⟩, hBody⟩
      cases hW : readLe32 seg.bytes tr.reloc.off with
      | none => rw [hW] at hBody; nomatch hBody
      | some w32 =>
      cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
      | none => rw [hW, hTgt] at hBody; nomatch hBody
      | some targetAddr =>
        rw [hW, hTgt] at hBody; dsimp only at hBody
        cases hDec : decodeA64Branch26Disp w32 with
        | none => rw [hDec] at hBody; nomatch hBody
        | some dispBytes =>
          rw [hDec] at hBody
          have hDispEq : Int.ofNat (seg.vaddr + tr.reloc.off) + dispBytes = Int.ofNat targetAddr :=
            of_decide_eq_true hBody
          exact ⟨SegPerm.eq_of_beq hPerm, Nat.eq_of_beq_eq_true hAlign, Nat.ble_eq.mp hFilesz,
                 w32, dispBytes, targetAddr, rfl, hDec, rfl, pcrel_slide_sound hDispEq⟩
    | A64AdrpAddLo12 loOff =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨hPerm, hAl1⟩, hAl2⟩, hFs1⟩, hFs2⟩, hBody⟩
      cases hWA : readLe32 seg.bytes tr.reloc.off with
      | none => rw [hWA] at hBody; nomatch hBody
      | some wAdrp =>
      cases hWL : readLe32 seg.bytes loOff with
      | none => rw [hWA, hWL] at hBody; nomatch hBody
      | some wAdd =>
      cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
      | none => rw [hWA, hWL, hTgt] at hBody; nomatch hBody
      | some targetAddr =>
        rw [hWA, hWL, hTgt] at hBody; dsimp only at hBody
        cases hDA : decodeA64Adrp wAdrp with
        | none => rw [hDA] at hBody; nomatch hBody
        | some pA =>
        cases hDL : decodeA64AddLo12 wAdd with
        | none => rw [hDA, hDL] at hBody; rcases pA with ⟨_, _⟩; nomatch hBody
        | some pL =>
          rcases pA with ⟨rd, pageDeltaBytes⟩
          rcases pL with ⟨rn, imm12⟩
          rw [hDA, hDL] at hBody
          dsimp only at hBody
          simp only [Bool.and_eq_true] at hBody
          have hRegEq : rd = rn := Nat.eq_of_beq_eq_true hBody.1
          subst hRegEq
          have hPageEq := of_decide_eq_true hBody.2.1
          have hImmEq := Nat.eq_of_beq_eq_true hBody.2.2
          exact ⟨SegPerm.eq_of_beq hPerm, Nat.eq_of_beq_eq_true hAl1, Nat.eq_of_beq_eq_true hAl2,
                 Nat.ble_eq.mp hFs1, Nat.ble_eq.mp hFs2,
                 wAdrp, wAdd, rd, pageDeltaBytes, imm12, targetAddr, rfl, rfl, hDA, hDL, rfl,
                 a64_adrp_lo12_slide_sound hPageEq hImmEq hSlidePage⟩
    | A64AdrpLdrLo12 loOff scale =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨⟨⟨⟨hPerm, hAl1⟩, hAl2⟩, hFs1⟩, hFs2⟩, hBody⟩
      cases hWA : readLe32 seg.bytes tr.reloc.off with
      | none => rw [hWA] at hBody; nomatch hBody
      | some wAdrp =>
      cases hWL : readLe32 seg.bytes loOff with
      | none => rw [hWA, hWL] at hBody; nomatch hBody
      | some wLdr =>
      cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
      | none => rw [hWA, hWL, hTgt] at hBody; nomatch hBody
      | some targetAddr =>
        rw [hWA, hWL, hTgt] at hBody; dsimp only at hBody
        cases hDA : decodeA64Adrp wAdrp with
        | none => rw [hDA] at hBody; nomatch hBody
        | some pA =>
        cases hDL : decodeA64LdrLo12 scale wLdr with
        | none => rw [hDA, hDL] at hBody; rcases pA with ⟨_, _⟩; nomatch hBody
        | some pL =>
          rcases pA with ⟨rd, pageDeltaBytes⟩
          rcases pL with ⟨rn, scaledOff⟩
          rw [hDA, hDL] at hBody
          dsimp only at hBody
          simp only [Bool.and_eq_true] at hBody
          have hRegEq : rd = rn := Nat.eq_of_beq_eq_true hBody.1
          subst hRegEq
          have hPageEq := of_decide_eq_true hBody.2.1
          have hScEq := Nat.eq_of_beq_eq_true hBody.2.2
          exact ⟨SegPerm.eq_of_beq hPerm, Nat.eq_of_beq_eq_true hAl1, Nat.eq_of_beq_eq_true hAl2,
                 Nat.ble_eq.mp hFs1, Nat.ble_eq.mp hFs2,
                 wAdrp, wLdr, rd, pageDeltaBytes, scaledOff, targetAddr, rfl, rfl, hDA, hDL, rfl,
                 a64_adrp_lo12_slide_sound hPageEq hScEq hSlidePage⟩
    | X64Pc32 =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨hPerm, hFs⟩, hBody⟩
      cases hW : readLe32 seg.bytes tr.reloc.off with
      | none => rw [hW] at hBody; nomatch hBody
      | some raw32 =>
      cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
      | none => rw [hW, hTgt] at hBody; nomatch hBody
      | some targetAddr =>
        rw [hW, hTgt] at hBody
        have hDisp := of_decide_eq_true hBody
        exact ⟨SegPerm.eq_of_beq hPerm, Nat.ble_eq.mp hFs, raw32, targetAddr, rfl, rfl,
               pcrel_slide_sound hDisp⟩
    | X64Plt32 =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨hPerm, hFs⟩, hBody⟩
      cases hW : readLe32 seg.bytes tr.reloc.off with
      | none => rw [hW] at hBody; nomatch hBody
      | some raw32 =>
      cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
      | none => rw [hW, hTgt] at hBody; nomatch hBody
      | some targetAddr =>
        rw [hW, hTgt] at hBody
        have hDisp := of_decide_eq_true hBody
        exact ⟨SegPerm.eq_of_beq hPerm, Nat.ble_eq.mp hFs, raw32, targetAddr, rfl, rfl,
               pcrel_slide_sound hDisp⟩
    | Abs64 =>
      rw [hKind] at hChk; dsimp only at hChk ⊢
      simp only [Bool.and_eq_true] at hChk
      rcases hChk with ⟨⟨hAlign, hFs⟩, hBody⟩
      refine ⟨Nat.eq_of_beq_eq_true hAlign, Nat.ble_eq.mp hFs, ?_⟩
      cases hFx : tr.fixupIdx with
      | none =>
        rw [hFx] at hBody; dsimp only at hBody
        simp only [Bool.and_eq_true] at hBody
        have hOs : img.os = .Linux := ObjOs.eq_of_beq hBody.1
        have hS0 : slide = 0 := hLinuxSlide0 hOs
        cases hW64 : readLe64 seg.bytes tr.reloc.off with
        | none => rw [hW64] at hBody; nomatch hBody.2
        | some raw64 =>
        cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
        | none => rw [hW64, hTgt] at hBody; nomatch hBody.2
        | some targetAddr =>
          rw [hW64, hTgt] at hBody
          have hRawEq : raw64 = targetAddr := Nat.eq_of_beq_eq_true hBody.2
          subst hRawEq
          exact Or.inl ⟨hOs, hS0, raw64, rfl, rfl⟩
      | some fxIdx =>
        rw [hFx] at hBody; dsimp only at hBody
        simp only [Bool.and_eq_true] at hBody
        rcases hBody with ⟨hPermRW, hSymBody⟩
        right
        refine ⟨SegPerm.eq_of_beq hPermRW, fxIdx, rfl, ?_⟩
        cases hSym : img.syms.get tr.reloc.target with
        | none => rw [hSym] at hSymBody; nomatch hSymBody
        | some sym =>
          rw [hSym] at hSymBody; dsimp only at hSymBody
          cases hDef : sym.defined with
          | true =>
            rw [hDef] at hSymBody; simp only [↓reduceIte] at hSymBody
            cases hTgt : resolveDefinedSymVaddr img tr.reloc.target tr.reloc.addend with
            | none => rw [hTgt] at hSymBody; nomatch hSymBody
            | some targetAddr =>
              rw [hTgt] at hSymBody
              unfold checkIndexedFixupRebase at hSymBody
              simp only [Bool.and_eq_true, natBlt_eq_true] at hSymBody
              rcases hSymBody with ⟨hFxLt, hFxBody⟩
              cases hFM : fixupMap.get fxIdx with
              | none => rw [hFM] at hFxBody; nomatch hFxBody
              | some fxEntry =>
                rw [hFM] at hFxBody
                cases fxEntry with
                | Bind64 _ _ _ => nomatch hFxBody
                | Rebase64 s o tgt =>
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hFxBody
                  rcases hFxBody with ⟨⟨hSEq, hOEq⟩, hTEq⟩
                  subst hSEq; subst hOEq; subst hTEq
                  have hInImg : Fixup.Rebase64 tr.reloc.segIdx tr.reloc.off tgt ∈ img.fixups :=
                    checkFixupsWf_mem_of_lt hFixWf (Nat.zero_le fxIdx) (by omega) hFM
                  exact Or.inl ⟨tgt, rfl, rfl, hInImg⟩
          | false =>
            rw [hDef] at hSymBody; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hSymBody
            have hAdd0 : tr.reloc.addend = 0 := Nat.eq_of_beq_eq_true hSymBody.1
            cases hExt : sym.extId with
            | none => rw [hExt] at hSymBody; nomatch hSymBody.2
            | some ext =>
              rw [hExt] at hSymBody
              unfold checkIndexedFixupBind at hSymBody
              have hB := hSymBody.2
              simp only [Bool.and_eq_true, natBlt_eq_true] at hB
              rcases hB with ⟨hFxLt, hFxBody⟩
              cases hFM : fixupMap.get fxIdx with
              | none => rw [hFM] at hFxBody; nomatch hFxBody
              | some fxEntry =>
                rw [hFM] at hFxBody
                cases fxEntry with
                | Rebase64 _ _ _ => nomatch hFxBody
                | Bind64 s o e =>
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hFxBody
                  rcases hFxBody with ⟨⟨hSEq, hOEq⟩, hEEq⟩
                  have he : e = ext := ExternId.eq_of_beq hEEq; subst he
                  subst hSEq; subst hOEq
                  have hInImg : Fixup.Bind64 tr.reloc.segIdx tr.reloc.off e ∈ img.fixups :=
                    checkFixupsWf_mem_of_lt hFixWf (Nat.zero_le fxIdx) (by omega) hFM
                  exact Or.inr ⟨hAdd0, sym, e, rfl, hDef, hExt, rfl, hInImg⟩

/-- **`link_sound`**:
    When `link_check img fixupMap relocs objSlices placements = true`:
      1. `img` is well-formed (`wfImage`), with zero fixups on Linux static `ET_EXEC` and
         `.RW`-only 8-byte-aligned fixups on macOS;
      2. Every relocation (`A64Call26` `bl`, `A64AdrpAddLo12`, `A64AdrpLdrLo12`,
         `X64Pc32`, `X64Plt32`, `Abs64`) resolves to the exact slid target address
         for every valid page-aligned loader `slide` (`slide % 4096 = 0`);
      3. All certified function placements have pairwise distinct `FunId`s;
      4. (`code_run_add`) Every certified function whose relocatable object slice passed
         `layout_check I fp objImg w callees = true` at offset `0` satisfies
         `layout_check I fp img (w.relocate fp_place.segIdx fp_place.codeOff) callees = true`
         in the linked `Image`, delivering `fun_refines_upto` via `layout_sound`. -/
theorem link_sound (img : Image) (fixupMap : Radix Fixup)
    (relocs : List TaggedReloc) (objSlices : Tree FunId ByteMap)
    (placements : List FunPlacement)
    (hLink : link_check img fixupMap relocs objSlices placements = true) :
    wfImage img fixupMap = true ∧
    (img.os = .Linux → img.fixups = []) ∧
    (∀ fx, fx ∈ img.fixups →
      match fx with
      | .Rebase64 s o _ | .Bind64 s o _ =>
        ∃ seg, img.segments.get s = some seg ∧ seg.perm = .RW ∧ o % 8 = 0 ∧ o + 8 ≤ seg.filesz) ∧
    (∀ tr slide,
      tr ∈ relocs →
      slide % 4096 = 0 →
      (img.os = .Linux → slide = 0) →
      RelocHoldsAtSlide img fixupMap tr slide) ∧
    List.Pairwise (fun a b => a.fid ≠ b.fid) placements ∧
    (∀ (I : Isa) (fp_place : FunPlacement) (physFun : Fun I.Phys)
       (objImg : Image) (w : LayoutWitness) (callees : Tree FunId MachIface),
      fp_place ∈ placements →
      w.codeOff = 0 →
      w.codeLen = fp_place.codeLen →
      (∀ objSeg, objImg.segments.get w.segIdx = some objSeg → objSlices.get fp_place.fid = some objSeg.bytes) →
      layout_check I physFun objImg w callees = true →
      layout_check I physFun img (w.relocate fp_place.segIdx fp_place.codeOff) callees = true) := by
  unfold link_check at hLink
  simp only [Bool.and_eq_true] at hLink
  rcases hLink with ⟨⟨hWf, hRelocsOk⟩, hPlaceOk⟩
  have hWfUnf := hWf
  unfold wfImage at hWfUnf
  simp only [Bool.and_eq_true] at hWfUnf
  rcases hWfUnf with ⟨⟨⟨_, _⟩, hOsFix⟩, hFixWf⟩
  rcases checkPlacementsSorted_nodup_and_ok hPlaceOk with ⟨hEachPlace, hPairwise⟩
  refine ⟨hWf, ?_, ?_, ?_, hPairwise, ?_⟩
  · intro hLinux
    rw [hLinux] at hOsFix
    exact List.isEmpty_iff.mp hOsFix
  · intro fx hMem
    have h := checkFixupsWf_get hFixWf fx hMem
    cases fx <;> exact h
  · intro tr slide hMem hSlidePage hLinuxS0
    exact checkOneReloc_sound hFixWf hSlidePage hLinuxS0 (checkAllRelocs_mem hRelocsOk hMem)
  · intro I fp_place physFun objImg w callees hMem hwOff0 hwLen hObjSlice hLayoutObj
    have hOne := hEachPlace fp_place hMem
    unfold checkOnePlacement at hOne
    simp only [Bool.and_eq_true] at hOne
    rcases hOne with ⟨_, hRest⟩
    cases hSym : img.syms.get fp_place.symId with
    | none => rw [hSym] at hRest; nomatch hRest
    | some sym =>
    cases hSeg : img.segments.get fp_place.segIdx with
    | none => rw [hSym, hSeg] at hRest; nomatch hRest
    | some linkedSeg =>
    cases hSl : objSlices.get fp_place.fid with
    | none => rw [hSym, hSeg, hSl] at hRest; nomatch hRest
    | some sliceBytes =>
      rw [hSym, hSeg, hSl] at hRest
      simp only [Bool.and_eq_true] at hRest
      have hPermRX : linkedSeg.perm = .RX := SegPerm.eq_of_beq hRest.1.1.1.2
      have hFileszBound : fp_place.codeOff + w.codeLen ≤ linkedSeg.filesz := by
        rw [hwLen]; exact Nat.ble_eq.mp hRest.1.1.2
      have hMemszBound : linkedSeg.filesz ≤ linkedSeg.memsz :=
        Nat.ble_eq.mp hRest.1.2
      have hAgreeSlice : sliceBytesAgree linkedSeg.bytes fp_place.codeOff sliceBytes 0 w.codeLen = true := by
        rw [hwLen]; exact hRest.2
      exact layout_check_relocate I physFun objImg img w callees fp_place.segIdx fp_place.codeOff linkedSeg
        hwOff0 hLayoutObj hSeg hPermRX ⟨hFileszBound, hMemszBound⟩
        (fun objSeg hGetObj => by
          have hEqSl := hObjSlice objSeg hGetObj
          rw [hSl] at hEqSl; injection hEqSl with hB; subst hB
          exact hAgreeSlice)

end
end Pcb
