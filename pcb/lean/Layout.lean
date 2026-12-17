/-
  pcb/lean/Layout.lean

  Machine/Image data model, `Isa` interface, `BytesD` decoded-byte dialect,
  `bytes_fun`, `layout_check` (decoding code words from executable segments
  and comparing against `Isa.Phys` operations, resolved block branch offsets,
  and the PC-to-`(fun, site, kind, imm16, abort_x0)` trap table), and `layout_sound`.

  Design references:
    - the kernel data rules, decode-and-compare
    - Machine spec, Calling conventions, Traps, Image
    - `Isa`, `layout_check`, `bytes_fun`, `layout_sound`, `Composes`

  All definitions obey the kernel data rules:
    - `Radix UInt8` byte maps, `Radix Nat` block-offset maps, and `Tree` symbol/trap maps;
      zero linear `List` lookups and zero trees built inside the kernel.
    - Structural recursion over block trees and instruction lists, masked-`Nat` word reads,
      zero nested inductives (`numNested = 0`).
    - Decode-and-compare (`Isa.decode` + `Isa.is`), never an encoder proof.
  Zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/
import pcb.lean.Inst

namespace Pcb

noncomputable section

/-! ## 1. Unnested Machine, Convention, and Object/Image Primitives -/

/-- Index into an object or image symbol table (`struct SymId(u32)`). -/
structure SymId where
  raw : UInt32
  deriving DecidableEq, Repr

@[inline] def SymId.beq (a b : SymId) : Bool :=
  Nat.beq a.raw.toNat b.raw.toNat

@[inline] def SymId.lt (a b : SymId) : Bool :=
  natBlt a.raw.toNat b.raw.toNat

instance : KeyOrd SymId where
  eq := SymId.beq
  lt := SymId.lt

theorem SymId.eq_of_beq {a b : SymId} (h : SymId.beq a b = true) : a = b := by
  cases a with | mk ra =>
  cases b with | mk rb =>
  have hn : ra.toNat = rb.toNat := Nat.eq_of_beq_eq_true h
  have hu : ra = rb := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn)
  subst hu; rfl

/-- Supported target architectures (`tcb/spec/obj/image.tl`). -/
inductive ObjArch : Type where
  | Aarch64 : ObjArch
  | X86_64  : ObjArch
  deriving DecidableEq, Repr

@[inline] def ObjArch.beq : ObjArch → ObjArch → Bool
  | .Aarch64, .Aarch64 => true
  | .X86_64,  .X86_64  => true
  | _, _ => false

theorem ObjArch.eq_of_beq {a b : ObjArch} (h : ObjArch.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Supported target operating systems (`tcb/spec/obj/image.tl`). -/
inductive ObjOs : Type where
  | Macos : ObjOs
  | Linux : ObjOs
  deriving DecidableEq, Repr

@[inline] def ObjOs.beq : ObjOs → ObjOs → Bool
  | .Macos, .Macos => true
  | .Linux, .Linux => true
  | _, _ => false

theorem ObjOs.eq_of_beq {a b : ObjOs} (h : ObjOs.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Loadable segment permissions (`W ⊕ X` enforced: `R`, `RX`, `RW`; never `RWX`). -/
inductive SegPerm : Type where
  | R  : SegPerm
  | RX : SegPerm
  | RW : SegPerm
  deriving DecidableEq, Repr

@[inline] def SegPerm.beq : SegPerm → SegPerm → Bool
  | .R,  .R  => true
  | .RX, .RX => true
  | .RW, .RW => true
  | _, _ => false

theorem SegPerm.eq_of_beq {a b : SegPerm} (h : SegPerm.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

@[inline] def SegPerm.isReadable : SegPerm → Bool
  | .R | .RX | .RW => true

@[inline] def SegPerm.isExecutable : SegPerm → Bool
  | .RX => true
  | .R | .RW => false

@[inline] def SegPerm.isWritable : SegPerm → Bool
  | .RW => true
  | .R | .RX => false

/-- O(depth) random-access byte map: supports per-byte `Radix UInt8`,
    32-bit little-endian word-packed `Radix Nat`, or 512-bit (16-word / 64-byte) chunk-packed `Radix Nat`. -/
inductive ByteMap : Type where
  | bytes    (m : Radix UInt8) : ByteMap
  | words    (ws : Radix Nat)  : ByteMap
  | chunks16 (cs : Radix Nat)  : ByteMap

/-- Read one raw `UInt8` at byte offset `off` from any `ByteMap` representation. -/
def ByteMap.get : ByteMap → Nat → Option UInt8
  | .bytes m, off => m.get off
  | .words ws, off =>
    match ws.get (Nat.div off 4) with
    | some w => some (UInt8.ofNat (Nat.land (Nat.shiftRight w (Nat.mul (Nat.mod off 4) 8)) 255))
    | none   => none
  | .chunks16 cs, off =>
    match cs.get (Nat.div off 64) with
    | some c => some (UInt8.ofNat (Nat.land (Nat.shiftRight c (Nat.mul (Nat.mod off 64) 8)) 255))
    | none   => none

/-- Read one byte as a masked `Nat` (`< 256`). -/
@[inline] def readByte (m : ByteMap) (off : Nat) : Option Nat :=
  match m.get off with
  | some b => some b.toNat
  | none   => none

/-- Read a 16-bit little-endian word from `ByteMap` as a masked `Nat`. -/
@[inline] def readLe16 (m : ByteMap) (off : Nat) : Option Nat :=
  match m.get off, m.get (off + 1) with
  | some b0, some b1 =>
    some (b0.toNat + (b1.toNat <<< 8))
  | _, _ => none

/-- Pack 4 bytes into a 32-bit little-endian masked `Nat` using direct GMP `Nat` ops. -/
@[inline] def packLe32 (b0 b1 b2 b3 : UInt8) : Nat :=
  Nat.add b0.toNat
    (Nat.add (Nat.shiftLeft b1.toNat 8)
      (Nat.add (Nat.shiftLeft b2.toNat 16) (Nat.shiftLeft b3.toNat 24)))

/-- Read 4 bytes at identical quotient `q` from 4 adjacent children of a `Radix UInt8` root node. -/
def readLe32Quad (a0 a1 a2 a3 : Radix UInt8) (q : Nat) : Option Nat :=
  match a0.get q with
  | none => none
  | some b0 =>
    match a1.get q with
    | none => none
    | some b1 =>
      match a2.get q with
      | none => none
      | some b2 =>
        match a3.get q with
        | none => none
        | some b3 => some (packLe32 b0 b1 b2 b3)

/-- Read a 32-bit little-endian word from `ByteMap` as a masked `Nat`.
    For 4-byte-aligned offsets on `.words ws`, performs ONE single `ws.get (off / 4)` lookup!
    For 4-byte-aligned offsets on `.bytes (.node ...)`, dispatches the root nibble once. -/
def readLe32 (m : ByteMap) (off : Nat) : Option Nat :=
  match m with
  | .chunks16 cs =>
    match Nat.beq (Nat.mod off 4) 0 with
    | true =>
      match cs.get (Nat.div off 64) with
      | some c => some (Nat.land (Nat.shiftRight c (Nat.mul (Nat.mod off 64) 8)) 4294967295)
      | none => none
    | false =>
      match (ByteMap.chunks16 cs).get off, (ByteMap.chunks16 cs).get (Nat.add off 1),
            (ByteMap.chunks16 cs).get (Nat.add off 2), (ByteMap.chunks16 cs).get (Nat.add off 3) with
      | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
      | _, _, _, _ => none
  | .words ws =>
    match Nat.beq (Nat.mod off 4) 0 with
    | true =>
      match ws.get (Nat.div off 4) with
      | some w => some (Nat.land w 4294967295)
      | none => none
    | false =>
      match (ByteMap.words ws).get off, (ByteMap.words ws).get (Nat.add off 1),
            (ByteMap.words ws).get (Nat.add off 2), (ByteMap.words ws).get (Nat.add off 3) with
      | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
      | _, _, _, _ => none
  | .bytes r =>
    match r with
    | .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      let rem := Nat.mod off 16
      match Nat.beq (Nat.mod rem 4) 0 with
      | true =>
        let q := Nat.div off 16
        match Nat.ble rem 7 with
        | true =>
          match Nat.beq rem 0 with
          | true => readLe32Quad c0 c1 c2 c3 q
          | false => readLe32Quad c4 c5 c6 c7 q
        | false =>
          match Nat.beq rem 8 with
          | true => readLe32Quad c8 c9 c10 c11 q
          | false => readLe32Quad c12 c13 c14 c15 q
      | false =>
        match r.get off, r.get (Nat.add off 1), r.get (Nat.add off 2), r.get (Nat.add off 3) with
        | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
        | _, _, _, _ => none
    | _ =>
      match r.get off, r.get (Nat.add off 1), r.get (Nat.add off 2), r.get (Nat.add off 3) with
      | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
      | _, _, _, _ => none

private theorem packLe32_eq (b0 b1 b2 b3 : UInt8) :
    packLe32 b0 b1 b2 b3 = b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24) := by
  change b0.toNat + ((b1.toNat <<< 8) + ((b2.toNat <<< 16) + (b3.toNat <<< 24))) =
    b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24)
  omega

private theorem readLe32Quad_eq (o0 o1 o2 o3 : Option UInt8) :
    (match o0 with
     | none => none
     | some b0 =>
       match o1 with
       | none => none
       | some b1 =>
         match o2 with
         | none => none
         | some b2 =>
           match o3 with
           | none => none
           | some b3 => some (packLe32 b0 b1 b2 b3)) =
    (match o0, o1, o2, o3 with
     | some b0, some b1, some b2, some b3 =>
       some (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))
     | _, _, _, _ => none) := by
  cases o0 with
  | none => rfl
  | some b0 =>
    cases o1 with
    | none => rfl
    | some b1 =>
      cases o2 with
      | none => rfl
      | some b2 =>
        cases o3 with
        | none => rfl
        | some b3 => exact congrArg some (packLe32_eq b0 b1 b2 b3)

private theorem readLe32Match_eq (o0 o1 o2 o3 : Option UInt8) :
    (match o0, o1, o2, o3 with
     | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
     | _, _, _, _ => none) =
    (match o0, o1, o2, o3 with
     | some b0, some b1, some b2, some b3 =>
       some (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))
     | _, _, _, _ => none) := by
  cases o0 with
  | none => rfl
  | some b0 =>
    cases o1 with
    | none => rfl
    | some b1 =>
      cases o2 with
      | none => rfl
      | some b2 =>
        cases o3 with
        | none => rfl
        | some b3 => exact congrArg some (packLe32_eq b0 b1 b2 b3)

private theorem word_le32_unpack (w : Nat) :
    Nat.land w 4294967295 =
      (UInt8.ofNat (Nat.land (Nat.shiftRight w 0) 255)).toNat +
      ((UInt8.ofNat (Nat.land (Nat.shiftRight w 8) 255)).toNat <<< 8) +
      ((UInt8.ofNat (Nat.land (Nat.shiftRight w 16) 255)).toNat <<< 16) +
      ((UInt8.ofNat (Nat.land (Nat.shiftRight w 24) 255)).toNat <<< 24) := by
  have hAnd255 : ∀ n, Nat.land n 255 = n % 256 := fun n => land_mod_two_pow 8 n
  have hAnd32 : Nat.land w 4294967295 = w % 4294967296 := land_mod_two_pow 32 w
  have hU8 : ∀ n, (UInt8.ofNat (n % 256)).toNat = n % 256 := fun n => by
    have h : (UInt8.ofNat (n % 256)).toNat = (n % 256) % 256 := rfl
    rw [h, Nat.mod_mod]
  have hShr0 : Nat.shiftRight w 0 = w := by change w >>> 0 = w; exact Nat.shiftRight_zero
  have hShr8 : Nat.shiftRight w 8 = w / 256 := by change w >>> 8 = w / 256; rw [Nat.shiftRight_eq_div_pow]
  have hShr16 : Nat.shiftRight w 16 = w / 65536 := by change w >>> 16 = w / 65536; rw [Nat.shiftRight_eq_div_pow]
  have hShr24 : Nat.shiftRight w 24 = w / 16777216 := by change w >>> 24 = w / 16777216; rw [Nat.shiftRight_eq_div_pow]
  have hShl : ∀ a k, a <<< k = a * 2 ^ k := Nat.shiftLeft_eq
  rw [hAnd32, hShr0, hShr8, hShr16, hShr24, hAnd255, hAnd255, hAnd255, hAnd255,
      hU8, hU8, hU8, hU8, hShl, hShl, hShl]
  omega

theorem readLe32_eq_bytes (m : ByteMap) (off : Nat) :
    readLe32 m off =
      match m.get off, m.get (off + 1), m.get (off + 2), m.get (off + 3) with
      | some b0, some b1, some b2, some b3 =>
        some (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24))
      | _, _, _, _ => none := by
  cases m with
  | chunks16 cs =>
    unfold readLe32
    dsimp only
    cases hAl : Nat.beq (Nat.mod off 4) 0 with
    | false => exact readLe32Match_eq _ _ _ _
    | true =>
      have hMod4 : off % 4 = 0 := Nat.eq_of_beq_eq_true hAl
      have hM64Lt : off % 64 ≤ 60 := by omega
      have hM1 : Nat.mod (off + 1) 64 = Nat.mod off 64 + 1 := by change (off + 1) % 64 = off % 64 + 1; omega
      have hM2 : Nat.mod (off + 2) 64 = Nat.mod off 64 + 2 := by change (off + 2) % 64 = off % 64 + 2; omega
      have hM3 : Nat.mod (off + 3) 64 = Nat.mod off 64 + 3 := by change (off + 3) % 64 = off % 64 + 3; omega
      have hD1 : Nat.div (off + 1) 64 = Nat.div off 64 := by change (off + 1) / 64 = off / 64; omega
      have hD2 : Nat.div (off + 2) 64 = Nat.div off 64 := by change (off + 2) / 64 = off / 64; omega
      have hD3 : Nat.div (off + 3) 64 = Nat.div off 64 := by change (off + 3) / 64 = off / 64; omega
      simp only [ByteMap.get, hM1, hM2, hM3, hD1, hD2, hD3]
      cases cs.get (Nat.div off 64) with
      | none => rfl
      | some c =>
        let s := Nat.mul (Nat.mod off 64) 8
        have hS0 : Nat.shiftRight c s = Nat.shiftRight (Nat.shiftRight c s) 0 := by
          change c >>> s = (c >>> s) >>> 0; rw [Nat.shiftRight_zero]
        have hS1 : Nat.shiftRight c (Nat.mul (Nat.mod off 64 + 1) 8) = Nat.shiftRight (Nat.shiftRight c s) 8 := by
          change c >>> ((off % 64 + 1) * 8) = (c >>> (off % 64 * 8)) >>> 8
          rw [← Nat.shiftRight_add]; congr 1; omega
        have hS2 : Nat.shiftRight c (Nat.mul (Nat.mod off 64 + 2) 8) = Nat.shiftRight (Nat.shiftRight c s) 16 := by
          change c >>> ((off % 64 + 2) * 8) = (c >>> (off % 64 * 8)) >>> 16
          rw [← Nat.shiftRight_add]; congr 1; omega
        have hS3 : Nat.shiftRight c (Nat.mul (Nat.mod off 64 + 3) 8) = Nat.shiftRight (Nat.shiftRight c s) 24 := by
          change c >>> ((off % 64 + 3) * 8) = (c >>> (off % 64 * 8)) >>> 24
          rw [← Nat.shiftRight_add]; congr 1; omega
        have hUnp := word_le32_unpack (Nat.shiftRight c s)
        dsimp only
        rw [hS1, hS2, hS3, hUnp, ← hS0]
  | words ws =>
    unfold readLe32
    dsimp only
    cases hAl : Nat.beq (Nat.mod off 4) 0 with
    | false => exact readLe32Match_eq _ _ _ _
    | true =>
      have hMod0 : Nat.mod off 4 = 0 := Nat.eq_of_beq_eq_true hAl
      have hM1 : Nat.mod (off + 1) 4 = 1 := by change (off + 1) % 4 = 1; have : off % 4 = 0 := hMod0; omega
      have hM2 : Nat.mod (off + 2) 4 = 2 := by change (off + 2) % 4 = 2; have : off % 4 = 0 := hMod0; omega
      have hM3 : Nat.mod (off + 3) 4 = 3 := by change (off + 3) % 4 = 3; have : off % 4 = 0 := hMod0; omega
      have hD1 : Nat.div (off + 1) 4 = Nat.div off 4 := by change (off + 1) / 4 = off / 4; have : off % 4 = 0 := hMod0; omega
      have hD2 : Nat.div (off + 2) 4 = Nat.div off 4 := by change (off + 2) / 4 = off / 4; have : off % 4 = 0 := hMod0; omega
      have hD3 : Nat.div (off + 3) 4 = Nat.div off 4 := by change (off + 3) / 4 = off / 4; have : off % 4 = 0 := hMod0; omega
      simp only [ByteMap.get, hMod0, hM1, hM2, hM3, hD1, hD2, hD3]
      cases ws.get (Nat.div off 4) with
      | none => rfl
      | some w => exact congrArg some (word_le32_unpack w)
  | bytes r =>
    cases r with
    | empty => rfl
    | leaf v => cases off <;> rfl
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      unfold readLe32
      change (match Nat.beq (Nat.mod (off % 16) 4) 0 with
        | true =>
          let q := off / 16
          match Nat.ble (off % 16) 7 with
          | true =>
            match Nat.beq (off % 16) 0 with
            | true => readLe32Quad c0 c1 c2 c3 q
            | false => readLe32Quad c4 c5 c6 c7 q
          | false =>
            match Nat.beq (off % 16) 8 with
            | true => readLe32Quad c8 c9 c10 c11 q
            | false => readLe32Quad c12 c13 c14 c15 q
        | false =>
          match (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get off,
                (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (off + 1),
                (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (off + 2),
                (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (off + 3) with
          | some b0, some b1, some b2, some b3 => some (packLe32 b0 b1 b2 b3)
          | _, _, _, _ => none) = _
      cases hAl : Nat.beq (Nat.mod (off % 16) 4) 0 with
      | false => exact readLe32Match_eq _ _ _ _
      | true =>
        dsimp only
        have hMod4 : (off % 16) % 4 = 0 := Nat.eq_of_beq_eq_true hAl
        have hLt16 : off % 16 < 16 := Nat.mod_lt off (by decide)
        have hAlCases : off % 16 = 0 ∨ off % 16 = 4 ∨ off % 16 = 8 ∨ off % 16 = 12 := by omega
        rcases hAlCases with h | h | h | h
        · have h1m : (off + 1) % 16 = 1 := by omega
          have h2m : (off + 2) % 16 = 2 := by omega
          have h3m : (off + 3) % 16 = 3 := by omega
          have h1d : (off + 1) / 16 = off / 16 := by omega
          have h2d : (off + 2) / 16 = off / 16 := by omega
          have h3d : (off + 3) / 16 = off / 16 := by omega
          simp only [ByteMap.get]
          rw [Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq,
              h1m, h2m, h3m, h1d, h2d, h3d, h]
          dsimp only [readLe32Quad, dispatch16, dispatch4]
          exact readLe32Quad_eq (c0.get (off / 16)) (c1.get (off / 16)) (c2.get (off / 16)) (c3.get (off / 16))
        · have h1m : (off + 1) % 16 = 5 := by omega
          have h2m : (off + 2) % 16 = 6 := by omega
          have h3m : (off + 3) % 16 = 7 := by omega
          have h1d : (off + 1) / 16 = off / 16 := by omega
          have h2d : (off + 2) / 16 = off / 16 := by omega
          have h3d : (off + 3) / 16 = off / 16 := by omega
          simp only [ByteMap.get]
          rw [Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq,
              h1m, h2m, h3m, h1d, h2d, h3d, h]
          dsimp only [readLe32Quad, dispatch16, dispatch4]
          exact readLe32Quad_eq (c4.get (off / 16)) (c5.get (off / 16)) (c6.get (off / 16)) (c7.get (off / 16))
        · have h1m : (off + 1) % 16 = 9 := by omega
          have h2m : (off + 2) % 16 = 10 := by omega
          have h3m : (off + 3) % 16 = 11 := by omega
          have h1d : (off + 1) / 16 = off / 16 := by omega
          have h2d : (off + 2) / 16 = off / 16 := by omega
          have h3d : (off + 3) / 16 = off / 16 := by omega
          simp only [ByteMap.get]
          rw [Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq,
              h1m, h2m, h3m, h1d, h2d, h3d, h]
          dsimp only [readLe32Quad, dispatch16, dispatch4]
          exact readLe32Quad_eq (c8.get (off / 16)) (c9.get (off / 16)) (c10.get (off / 16)) (c11.get (off / 16))
        · have h1m : (off + 1) % 16 = 13 := by omega
          have h2m : (off + 2) % 16 = 14 := by omega
          have h3m : (off + 3) % 16 = 15 := by omega
          have h1d : (off + 1) / 16 = off / 16 := by omega
          have h2d : (off + 2) / 16 = off / 16 := by omega
          have h3d : (off + 3) / 16 = off / 16 := by omega
          simp only [ByteMap.get]
          rw [Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq, Radix.get_node_eq,
              h1m, h2m, h3m, h1d, h2d, h3d, h]
          dsimp only [readLe32Quad, dispatch16, dispatch4]
          exact readLe32Quad_eq (c12.get (off / 16)) (c13.get (off / 16)) (c14.get (off / 16)) (c15.get (off / 16))

/-- Read a 64-bit little-endian word from `ByteMap` as a masked `Nat`. -/
@[inline] def readLe64 (m : ByteMap) (off : Nat) : Option Nat :=
  match readLe32 m off, readLe32 m (off + 4) with
  | some lo, some hi => some (lo + (hi <<< 32))
  | _, _ => none

/-- Structural check that `len` bytes of `slice` at `[0, len)` match `seg` at `[baseOff, baseOff + len)`. -/
def sliceBytesAgree (seg : ByteMap) (baseOff : Nat) (slice : ByteMap) : Nat → Nat → Bool
  | _, 0 => true
  | idx, rem + 1 =>
    (match seg.get (baseOff + idx), slice.get idx with
     | some bSeg, some bSl => Nat.beq bSeg.toNat bSl.toNat
     | _, _ => false) &&
    sliceBytesAgree seg baseOff slice (idx + 1) rem

theorem sliceBytesAgree_get {seg : ByteMap} {baseOff : Nat} {slice : ByteMap} :
    ∀ {idx rem : Nat},
      sliceBytesAgree seg baseOff slice idx rem = true →
      ∀ k, idx ≤ k → k < idx + rem →
        ∃ b : UInt8, seg.get (baseOff + k) = some b ∧ slice.get k = some b
  | _, 0, _, _, hLo, hHi => by omega
  | idx, rem + 1, hOk, k, hLo, hHi => by
    unfold sliceBytesAgree at hOk
    simp only [Bool.and_eq_true] at hOk
    rcases hOk with ⟨hHead, hTail⟩
    by_cases hk : k = idx
    · subst hk
      cases h1 : seg.get (baseOff + k) with
      | none => rw [h1] at hHead; nomatch hHead
      | some bSeg =>
        cases h2 : slice.get k with
        | none => rw [h1, h2] at hHead; nomatch hHead
        | some bSl =>
          rw [h1, h2] at hHead
          have hEqNat : bSeg.toNat = bSl.toNat := Nat.eq_of_beq_eq_true hHead
          have hEqU8 : bSeg = bSl := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEqNat)
          subst hEqU8
          exact ⟨bSeg, rfl, rfl⟩
    · exact sliceBytesAgree_get hTail k (by omega) (by omega)

/-- Loadable image segment (`tcb/spec/obj/image.tl`). -/
structure Segment where
  name   : Name
  vaddr  : Nat
  filesz : Nat
  memsz  : Nat
  align  : Nat
  perm   : SegPerm
  bytes  : ByteMap

/-- Loader fixup entry (macOS chained rebase/bind; empty on Linux static `ET_EXEC`). -/
inductive Fixup : Type where
  | Rebase64 (segIdx : Nat) (off : Nat) (targetVaddr : Nat) : Fixup
  | Bind64   (segIdx : Nat) (off : Nat) (ext : ExternId)    : Fixup
  deriving DecidableEq, Repr

/-- Symbol table entry (`Tree SymId Symbol`). -/
structure Symbol where
  id      : SymId
  name    : Name
  segIdx  : Nat
  off     : Nat
  size    : Nat
  defined : Bool
  isCode  : Bool
  funId   : Option FunId
  extId   : Option ExternId
  deriving DecidableEq, Repr

/-- Linked executable or shared-library image (`tcb/spec/obj/image.tl`). -/
structure Image where
  arch           : ObjArch
  os             : ObjOs
  segments       : Radix Segment
  numSegments    : Nat
  syms           : Tree SymId Symbol
  fixups         : List Fixup
  entrySeg       : Nat
  entryOff       : Nat
  requestedStack : Nat

/-- Calling and syscall register convention (`Conv`). -/
structure Conv where
  argRegs        : List Nat
  retRegs        : List Nat
  calleeSaved    : List Nat
  linkReg        : Option Nat
  spReg          : Nat
  frameReg       : Nat
  stackAlign     : Nat
  redZone        : Nat
  syscallNumReg  : Nat
  syscallArgRegs : List Nat
  syscallRetReg  : Nat
  deriving DecidableEq, Repr

/-- Unnested register-transfer micro-operation (`machine::Rtl`, `numNested = 0`). -/
inductive RtlOp : Type where
  | MovReg     (dst src : Nat)                           : RtlOp
  | MovImm     (dst : Nat) (w : W) (imm : Nat)           : RtlOp
  | BinOp      (op : Bin) (w : W) (dst lhs rhs : Nat)    : RtlOp
  | Load       (w : W) (dst addrReg : Nat) (off : Int)   : RtlOp
  | Store      (w : W) (addrReg src : Nat) (off : Int)   : RtlOp
  | CondBranch (condReg : Nat) (relOff : Int)            : RtlOp
  | Branch     (relOff : Int)                            : RtlOp
  | CallRel    (relOff : Int)                            : RtlOp
  | CallReg    (targetReg : Nat)                         : RtlOp
  | Ret                                                  : RtlOp
  | Svc        (imm16 : Nat)                             : RtlOp
  | Trap       (imm16 : Nat)                             : RtlOp
  deriving DecidableEq, Repr

/-- Sequence of lifted RTL micro-operations for one machine instruction. -/
abbrev Rtl := List RtlOp

/-! ## 2. Trap Table & Layout Witness -/

/-- Entry in the function/image PC-to-trap map:
    relates a trap instruction at relative byte offset `pcOff` (`brk #imm16` / `ud2`)
    to `(fun, site, kind)` and optional `abort_x0` payload. -/
structure TrapSiteEntry where
  «fun»   : FunId
  site    : Nat
  kind    : TrapKind
  imm16   : Nat
  abortX0 : Option Nat
  deriving DecidableEq, Repr

@[inline] def optAbortBeq : Option Nat → Option Nat → Bool
  | none, none => true
  | some a, some b => Nat.beq a b
  | _, _ => false

private theorem optAbort_eq_of_beq {a b : Option Nat} (h : optAbortBeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [optAbortBeq] at h
  · rfl
  · rw [h]

/-- Per-function layout witness:
    places function `fid` in `RX` segment `segIdx` at `[codeOff, codeOff + codeLen)`,
    with `Radix Nat` block offsets and `Tree Nat TrapSiteEntry` trap stubs. -/
structure LayoutWitness where
  fid        : FunId
  segIdx     : Nat
  codeOff    : Nat
  codeLen    : Nat
  blkOffsets : Radix Nat
  trapSites  : Tree Nat TrapSiteEntry

/-! ## 3. `Isa` Interface & `BytesD` Decoded-Byte Dialect -/

/-- Pure computational ISA data for `layout_check_data` (ZERO `Prop`, ZERO proofs,
    ZERO `DialectBoundary`, ZERO `Rtl` lifter — eliminates proof closure from NDJSON preambles). -/
structure IsaData : Type 1 where
  Insn             : Type
  Phys             : Dialect
  /-- Decoder: decodes one instruction and its byte size `sz` at byte offset `atOff`. -/
  decode           : ByteMap → Nat → Option (Insn × Nat)
  /-- Per-word physical op comparator (`layout_check`). -/
  is               : Phys.Op → Insn → Bool
  /-- Classifies in-block conditional trap ops (`trap_if`) carrying `(kind, abort_x0)`. -/
  isTrapIf         : Phys.Op → Option (TrapKind × Option Nat)
  /-- Extracts relative out-of-line trap-stub target `stubOff` from a `b.cond` instruction at `pcOff`. -/
  condTrapTarget   : Phys.Op → Nat → Insn → Option Nat
  /-- Verifies a decoded trap instruction (`brk #imm16` / `ud2`) against `(kind, imm16, abortX0)`. -/
  isTrapInsn       : TrapKind → Nat → Option Nat → Insn → Bool
  /-- Verifies direct/extern call instruction at `pcOff`. -/
  isCallInsn       : Callee → Nat → Insn → Bool
  /-- Verifies indirect call instruction (`blr`). -/
  isCallIndInsn    : Opnd Phys → Insn → Bool
  /-- Whether an unconditional jump `edge` may fall through cleanly to `nextOff` with 0 branch words. -/
  canFallthrough   : Edge Phys → Bool
  /-- Verifies unconditional branch instruction at `pcOff` targeting `tgtOff`. -/
  isJumpInsn       : Edge Phys → Nat → Nat → Insn → Bool
  /-- Verifies conditional branch instruction at `pcOff` targeting `trueOff` on `cond`. -/
  isCondBranchInsn : Opnd Phys → Edge Phys → Nat → Nat → Insn → Bool
  /-- Verifies switch dispatch sequence starting at `pcOff` with default target `dfltOff`. -/
  isSwitchInsn     : Opnd Phys → Nat → Nat → Insn → Bool
  /-- Verifies tail-call instruction at `pcOff`. -/
  isTailCallInsn   : Callee → Nat → Insn → Bool
  /-- Verifies return instruction (`ret`). -/
  isReturnInsn     : List (Opnd Phys) → Insn → Bool

/-- **`Isa` (`#[kernel("Pcb.Isa")]`)**:
    Decode-and-compare instruction-set interface connecting physical dialect `Phys`
    (`a64.phys`, `x64.phys`) to decoded segment bytes, `Rtl` lifting, `Conv`, and
    out-of-line trap stubs (`brk #imm16` + `abort_x0`). -/
structure Isa extends IsaData where
  physBoundary : DialectBoundary Phys
  symEnv       : SymEnv
  /-- Lifter into the register-transfer IR. -/
  lift         : Insn → Rtl
  /-- Calling, stack, and syscall register convention. -/
  conv         : Conv
  /-- Decoded normal-instruction step semantics. -/
  execInsn     : Phys.Op → Insn → List Phys.Val → Phys.St → Step Phys.Val Phys.St
  /-- Decoded conditional-trap (`b.cond` -> `brk #imm16`) step semantics. -/
  execCondTrap : Phys.Op → Insn → TrapSiteEntry → Insn → List Phys.Val → Phys.St → Step Phys.Val Phys.St
  /-- Locality of instruction decoding: `decode` at `off` reading `sz` bytes depends only on `[off, off + sz)`. -/
  decode_local :
    ∀ (m1 m2 : ByteMap) (shift off sz : Nat) (insn : Insn),
      decode m1 off = some (insn, sz) →
      (∀ k, k < sz → m2.get (shift + off + k) = m1.get (off + k)) →
      decode m2 (shift + off) = some (insn, sz)
  /-- Single-instruction decode-step agreement for ordinary `Phys` operations. -/
  is_sound :
    ∀ (op : Phys.Op) (insn : Insn) (args : List Phys.Val) (st : Phys.St),
      isTrapIf op = none →
      is op insn = true →
      execInsn op insn args st = Phys.op op args st
  /-- Decode-step agreement for in-block `trap_if` lowered to `b.cond stubOff` + out-of-line `brk #imm16`. -/
  condTrap_sound :
    ∀ (op : Phys.Op) (kind : TrapKind) (abortX0 : Option Nat)
      (pcOff stubOff : Nat) (brInsn trapInsn : Insn) (te : TrapSiteEntry)
      (args : List Phys.Val) (st : Phys.St),
      isTrapIf op = some (kind, abortX0) →
      condTrapTarget op pcOff brInsn = some stubOff →
      isTrapInsn te.kind te.imm16 te.abortX0 trapInsn = true →
      te.kind = kind →
      te.abortX0 = abortX0 →
      execCondTrap op brInsn te trapInsn args st = Phys.op op args st

attribute [instance] Isa.physBoundary

/-- Decoded byte-level operation in `BytesD I`: pairs the physical operation with the
    actual decoded machine word(s) extracted from the executable segment bytes. -/
inductive BytesOp (I : Isa) : Type where
  | Normal   (physOp : I.Phys.Op) (insn : I.Insn) : BytesOp I
  | CondTrap (physOp : I.Phys.Op) (brInsn : I.Insn) (te : TrapSiteEntry) (trapInsn : I.Insn) : BytesOp I
  | Invalid  : BytesOp I

/-- Decoded machine-byte dialect `BytesD I` (`bytes_fun` target dialect). -/
@[reducible] def BytesD (I : Isa) : Dialect where
  Val      := I.Phys.Val
  St       := I.Phys.St
  Op       := BytesOp I
  Ty       := I.Phys.Ty
  Spec     := I.Phys.Spec
  op       := fun bop args st =>
    match bop with
    | .Normal physOp insn => I.execInsn physOp insn args st
    | .CondTrap physOp brInsn te trapInsn => I.execCondTrap physOp brInsn te trapInsn args st
    | .Invalid => .Stuck
  test     := I.Phys.test
  key      := I.Phys.key
  fnTarget := I.Phys.fnTarget
  extCall  := I.Phys.extCall

/-- `BytesD I` shares the exact `DialectReq` and `DialectBoundary` of `I.Phys`. -/
instance bytesDialectReq (I : Isa) : DialectReq (BytesD I) where
  req := I.physBoundary.toDialectReq.req

instance bytesDialectBoundary (I : Isa) : DialectBoundary (BytesD I) where
  req              := I.physBoundary.toDialectReq.req
  entryRepr        := I.physBoundary.entryRepr
  retRepr          := I.physBoundary.retRepr
  mayExhaust       := I.physBoundary.mayExhaust
  specMatchesIface := fun fd fi =>
    I.physBoundary.specMatchesIface
      { arity := fd.arity, entry := fd.entry, blocks := .leaf, sites := fd.sites, spec := fd.spec } fi
  entry_implies_req := by
    intro fd fi f args s absArgs tr hMatch hEntry
    exact I.physBoundary.entry_implies_req
      { arity := fd.arity, entry := fd.entry, blocks := .leaf, sites := fd.sites, spec := fd.spec }
      fi f args s absArgs tr hMatch hEntry

/-- Helper translating an `Opnd I.Phys` to `Opnd (BytesD I)` (identical representation). -/
@[inline] def physOpndToBytes (I : Isa) : Opnd I.Phys → Opnd (BytesD I)
  | .Param k => .Param k
  | .Res k   => .Res k
  | .Lit v   => .Lit v

def physOpndsToBytes (I : Isa) : List (Opnd I.Phys) → List (Opnd (BytesD I))
  | [] => []
  | o :: os => physOpndToBytes I o :: physOpndsToBytes I os

@[inline] def physEdgeToBytes (I : Isa) (e : Edge I.Phys) : Edge (BytesD I) :=
  { to := e.to, args := physOpndsToBytes I e.args }

def physSwitchTreeToBytes (I : Isa) : Tree Nat (Edge I.Phys) → Tree Nat (Edge (BytesD I))
  | .leaf => .leaf
  | .node l k e r =>
    .node (physSwitchTreeToBytes I l) k (physEdgeToBytes I e) (physSwitchTreeToBytes I r)

def physTermToBytes (I : Isa) : Term I.Phys → Term (BytesD I)
  | .Jump e            => .Jump (physEdgeToBytes I e)
  | .Branch c t f      => .Branch (physOpndToBytes I c) (physEdgeToBytes I t) (physEdgeToBytes I f)
  | .Switch s cs d     => .Switch (physOpndToBytes I s) (physSwitchTreeToBytes I cs) (physEdgeToBytes I d)
  | .TailCall cal args => .TailCall cal (physOpndsToBytes I args)
  | .Return rets       => .Return (physOpndsToBytes I rets)
  | .Trap code         => .Trap code

theorem evalOpnd_physToBytes (I : Isa) (np nr : Nat) (env : Radix I.Phys.Val) (o : Opnd I.Phys) :
    evalOpnd (D := BytesD I) np nr env (physOpndToBytes I o) =
    evalOpnd (D := I.Phys) np nr env o := by
  cases o <;> rfl

theorem evalOpnds_physToBytes (I : Isa) (np nr : Nat) (env : Radix I.Phys.Val) :
    ∀ (os : List (Opnd I.Phys)),
      evalOpnds (D := BytesD I) np nr env (physOpndsToBytes I os) =
      evalOpnds (D := I.Phys) np nr env os
  | [] => rfl
  | o :: os => by
    unfold physOpndsToBytes evalOpnds
    rw [evalOpnd_physToBytes I np nr env o, evalOpnds_physToBytes I np nr env os]
    cases evalOpnd (D := I.Phys) np nr env o <;>
    cases evalOpnds (D := I.Phys) np nr env os <;> rfl

/-- Translate `Out (BytesD I)` to `Out I.Phys` (identical payload types). -/
@[inline] def bytesOutToPhys (I : Isa) : Out (BytesD I) → Out I.Phys
  | .Ret r s   => .Ret r s
  | .Trapped c => .Trapped c
  | .Exhausted => .Exhausted
  | .Stuck     => .Stuck

private theorem bindResults_physToBytes (I : Isa) (d start : Nat)
    (vals : List I.Phys.Val) (env : Radix I.Phys.Val) :
    bindResults (D := BytesD I) d start vals env =
    bindResults (D := I.Phys) d start vals env := by
  induction vals generalizing start env with
  | nil => rfl
  | cons v vs ih => exact ih (start + 1) (env.putDepth d start v)

private theorem tree_all_imp {K V : Type} {p q : K → V → Bool}
    (t : Tree K V) (hImp : ∀ k v, p k v = true → q k v = true) :
    t.all p = true → t.all q = true := by
  induction t with
  | leaf => intro _; rfl
  | node l k v r ihl ihr =>
    simp only [Tree.all_node]
    cases hp : p k v with
    | false => intro h; nomatch h
    | true =>
      cases hl : l.all p with
      | false => intro h; nomatch h
      | true =>
        intro hr
        rw [hImp k v hp, ihl hl]
        exact ihr hr

theorem getNat_physSwitchTreeToBytes (I : Isa) (k : Nat) :
    ∀ (t : Tree Nat (Edge I.Phys)),
      (physSwitchTreeToBytes I t).getNat k = (t.getNat k).map (physEdgeToBytes I)
  | .leaf => rfl
  | .node l key e r => by
    simp only [physSwitchTreeToBytes, Tree.getNat, Tree.getBy]
    cases Nat.beq k key with
    | true => rfl
    | false =>
      cases natBlt k key with
      | true => exact getNat_physSwitchTreeToBytes I k l
      | false => exact getNat_physSwitchTreeToBytes I k r

/-! ## 4. `bytes_fun` & `layout_check` -/

/-- Lift one instruction of `fp` by decoding machine bytes from `segBytes` at `codeOff + pcOff`. -/
def decodeBytesInsts (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) (pcOff : Nat) :
    List (Inst I.Phys × List I.Phys.Ty) → List (Inst (BytesD I) × List (BytesD I).Ty)
  | [] => []
  | (instP, resTys) :: rest =>
    match I.decode segBytes (w.codeOff + pcOff) with
    | none =>
      (.Op .Invalid [], resTys) :: decodeBytesInsts I segBytes w pcOff rest
    | some (insn, sz) =>
      let bInst : Inst (BytesD I) :=
        match instP with
        | .Op opP args =>
          match I.isTrapIf opP with
          | none =>
            if I.is opP insn then .Op (.Normal opP insn) (physOpndsToBytes I args)
            else .Op .Invalid []
          | some _ =>
            match I.condTrapTarget opP pcOff insn with
            | none => .Op .Invalid []
            | some stubOff =>
              match w.trapSites.getNat stubOff, I.decode segBytes (w.codeOff + stubOff) with
              | some te, some (trapInsn, _) =>
                .Op (.CondTrap opP insn te trapInsn) (physOpndsToBytes I args)
              | _, _ => .Op .Invalid []
        | .Call cal args =>
          if I.isCallInsn cal pcOff insn then .Call cal (physOpndsToBytes I args)
          else .Op .Invalid []
        | .CallInd fnOp args =>
          if I.isCallIndInsn fnOp insn then
            .CallInd (physOpndToBytes I fnOp) (physOpndsToBytes I args)
          else .Op .Invalid []
      (bInst, resTys) :: decodeBytesInsts I segBytes w (pcOff + sz) rest

/-- Lift one physical block `blkP` at block id `bId` by decoding its code bytes. -/
def decodeBytesBlock (I : Isa) (segBytes : ByteMap) (w : LayoutWitness)
    (bId : Nat) (blkP : Block I.Phys) : Block (BytesD I) :=
  let startOff :=
    match w.blkOffsets.get bId with
    | some off => off
    | none     => w.codeLen
  { params := blkP.params
    body   := decodeBytesInsts I segBytes w startOff blkP.body
    term   := physTermToBytes I blkP.term }

/-- Lift the entire `Tree Nat (Block I.Phys)` structurally without rebuilding the tree shape. -/
def decodeBytesBlockTree (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) :
    Tree Nat (Block I.Phys) → Tree Nat (Block (BytesD I))
  | .leaf => .leaf
  | .node l bId blkP r =>
    .node
      (decodeBytesBlockTree I segBytes w l)
      bId
      (decodeBytesBlock I segBytes w bId blkP)
      (decodeBytesBlockTree I segBytes w r)

theorem getNat_decodeBytesBlockTree (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) (b : Nat) :
    ∀ (t : Tree Nat (Block I.Phys)),
      (decodeBytesBlockTree I segBytes w t).getNat b =
      (t.getNat b).map (decodeBytesBlock I segBytes w b)
  | .leaf => rfl
  | .node l k v r => by
    simp only [decodeBytesBlockTree, Tree.getNat, Tree.getBy]
    cases hEq : Nat.beq b k with
    | true =>
      rw [Nat.eq_of_beq_eq_true hEq]; rfl
    | false =>
      cases natBlt b k with
      | true => exact getNat_decodeBytesBlockTree I segBytes w b l
      | false => exact getNat_decodeBytesBlockTree I segBytes w b r

theorem countBlockRes_decodeBytesInsts (I : Isa) (segBytes : ByteMap) (w : LayoutWitness) :
    ∀ (pcOff : Nat) (insts : List (Inst I.Phys × List I.Phys.Ty)),
      countBlockRes (decodeBytesInsts I segBytes w pcOff insts) = countBlockRes insts
  | _, [] => rfl
  | pcOff, (instP, resTys) :: rest => by
    unfold decodeBytesInsts
    cases I.decode segBytes (w.codeOff + pcOff) with
    | none =>
      simp only [countBlockRes, countBlockRes_decodeBytesInsts I segBytes w pcOff rest]
    | some pair =>
      rcases pair with ⟨insn, sz⟩
      simp only [countBlockRes, countBlockRes_decodeBytesInsts I segBytes w (pcOff + sz) rest]

/-- **`bytes_fun`**:
    Reads segment `w.segIdx` from `img` and decodes its code words into a `Fun (BytesD I)`. -/
def bytes_fun (I : Isa) (fp : Fun I.Phys) (img : Image) (w : LayoutWitness) : Fun (BytesD I) :=
  let segBytes : ByteMap :=
    match img.segments.get w.segIdx with
    | some seg => seg.bytes
    | none     => .bytes .empty
  { arity  := fp.arity
    entry  := fp.entry
    blocks := decodeBytesBlockTree I segBytes w fp.blocks
    sites  := fp.sites
    spec   := fp.spec }

/-- Verify every entry in `w.trapSites`:
    each `stubOff` lies inside `[0, w.codeLen)`, names `w.fid` and a valid site in `fp.sites`,
    has a 16-bit immediate (`imm16 < 65536`), and decodes at `w.codeOff + stubOff` to a valid
    trap instruction matching `(te.kind, te.imm16, te.abortX0)` (refusing swapped immediates). -/
def checkTrapSites (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys) (w : LayoutWitness) : Bool :=
  w.trapSites.all (fun stubOff te =>
    natBlt stubOff w.codeLen &&
    FunId.beq te.«fun» w.fid &&
    natBlt te.imm16 65536 &&
    (fp.sites.getNat te.site).isSome &&
    match I.decode segBytes (w.codeOff + stubOff) with
    | none => false
    | some (trapInsn, trapSz) =>
      natBlt 0 trapSz &&
      Nat.ble (stubOff + trapSz) w.codeLen &&
      I.isTrapInsn te.kind te.imm16 te.abortX0 trapInsn)

/-- Check that every switch target edge in `cases` resolves in `w.blkOffsets` within `w.codeLen`
    using direct `@Tree.rec` (zero `Tree.brecOn`). -/
def checkSwitchTargets (I : IsaData) (w : LayoutWitness) (cases : Tree Nat (Edge I.Phys)) : Bool :=
  @Tree.rec Nat (Edge I.Phys) (fun _ => Bool)
    true
    (fun _ _ edge _ ihl ihr =>
      ihl &&
      (match w.blkOffsets.get edge.to with
       | some tgtOff => natBlt tgtOff w.codeLen
       | none => false) &&
      ihr)
    cases

private theorem checkSwitchTargets_leaf (I : IsaData) (w : LayoutWitness) :
    checkSwitchTargets I w .leaf = true := rfl

private theorem checkSwitchTargets_node (I : IsaData) (w : LayoutWitness)
    (l : Tree Nat (Edge I.Phys)) (k : Nat) (edge : Edge I.Phys) (r : Tree Nat (Edge I.Phys)) :
    checkSwitchTargets I w (.node l k edge r) =
      (checkSwitchTargets I w l &&
       (match w.blkOffsets.get edge.to with
        | some tgtOff => natBlt tgtOff w.codeLen
        | none => false) &&
       checkSwitchTargets I w r) := rfl

/-- Check a block terminator decoded at relative byte offset `pcOff`. -/
def checkLayoutTerm (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys) (w : LayoutWitness)
    (callees : Tree FunId MachIface) (bId atIdx pcOff : Nat) (term : Term I.Phys) : Bool :=
  match term with
  | .Jump edge =>
    match w.blkOffsets.get edge.to with
    | none => false
    | some tgtOff =>
      natBlt tgtOff w.codeLen &&
      ((Nat.beq pcOff tgtOff && I.canFallthrough edge) ||
       match I.decode segBytes (w.codeOff + pcOff) with
       | none => false
       | some (insn, sz) =>
         natBlt 0 sz &&
         Nat.ble (pcOff + sz) w.codeLen &&
         I.isJumpInsn edge pcOff tgtOff insn)
  | .Branch cond tEdge fEdge =>
    match w.blkOffsets.get tEdge.to, w.blkOffsets.get fEdge.to,
          I.decode segBytes (w.codeOff + pcOff) with
    | some tOff, some fOff, some (brInsn, sz1) =>
      natBlt tOff w.codeLen &&
      natBlt fOff w.codeLen &&
      natBlt 0 sz1 &&
      Nat.ble (pcOff + sz1) w.codeLen &&
      I.isCondBranchInsn cond tEdge pcOff tOff brInsn &&
      ((Nat.beq (pcOff + sz1) fOff && I.canFallthrough fEdge) ||
       match I.decode segBytes (w.codeOff + pcOff + sz1) with
       | none => false
       | some (jmpInsn, sz2) =>
         natBlt 0 sz2 &&
         Nat.ble (pcOff + sz1 + sz2) w.codeLen &&
         I.isJumpInsn fEdge (pcOff + sz1) fOff jmpInsn)
    | _, _, _ => false
  | .Switch scrut cases dflt =>
    checkSwitchTargets I w cases &&
    match w.blkOffsets.get dflt.to, I.decode segBytes (w.codeOff + pcOff) with
    | some dfltOff, some (swInsn, sz) =>
      natBlt dfltOff w.codeLen &&
      natBlt 0 sz &&
      Nat.ble (pcOff + sz) w.codeLen &&
      I.isSwitchInsn scrut pcOff dfltOff swInsn
    | _, _ => false
  | .TailCall cal _ =>
    (match cal with
     | .Direct g => (callees.get g).isSome
     | .Extern _ => true) &&
    match I.decode segBytes (w.codeOff + pcOff) with
    | none => false
    | some (insn, sz) =>
      natBlt 0 sz &&
      Nat.ble (pcOff + sz) w.codeLen &&
      I.isTailCallInsn cal pcOff insn
  | .Return retOpnds =>
    match I.decode segBytes (w.codeOff + pcOff) with
    | none => false
    | some (insn, sz) =>
      natBlt 0 sz &&
      Nat.ble (pcOff + sz) w.codeLen &&
      I.isReturnInsn retOpnds insn
  | .Trap code =>
    FunId.beq code.«fun» w.fid &&
    (match fp.sites.getNat code.site with
     | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
     | none => false) &&
    match w.trapSites.getNat pcOff, I.decode segBytes (w.codeOff + pcOff) with
    | some te, some (trapInsn, sz) =>
      natBlt 0 sz &&
      Nat.ble (pcOff + sz) w.codeLen &&
      FunId.beq te.«fun» w.fid &&
      Nat.beq te.site code.site &&
      TrapKind.beq te.kind code.kind &&
      I.isTrapInsn te.kind te.imm16 te.abortX0 trapInsn
    | _, _ => false

/-- Factored single-instruction checker for `checkLayoutInsts` (keeps `@List.rec` minor premise tiny). -/
def checkLayoutOneInst (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys) (w : LayoutWitness)
    (callees : Tree FunId MachIface) (bId atIdx pcOff : Nat)
    (instP : Inst I.Phys) (ih : Nat → Nat → Bool) : Bool :=
  match I.decode segBytes (w.codeOff + pcOff) with
  | none => false
  | some (insn, sz) =>
    natBlt 0 sz &&
    Nat.ble (pcOff + sz) w.codeLen &&
    (match instP with
     | .Op opP _ =>
       match I.isTrapIf opP with
       | none => I.is opP insn
       | some (kind, abortX0) =>
         match I.condTrapTarget opP pcOff insn with
         | none => false
         | some stubOff =>
           match w.trapSites.getNat stubOff, I.decode segBytes (w.codeOff + stubOff) with
           | some te, some (trapInsn, trapSz) =>
             natBlt stubOff w.codeLen &&
             natBlt 0 trapSz &&
             Nat.ble (stubOff + trapSz) w.codeLen &&
             FunId.beq te.«fun» w.fid &&
             (match fp.sites.getNat te.site with
              | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
              | none => false) &&
             TrapKind.beq te.kind kind &&
             optAbortBeq te.abortX0 abortX0 &&
             I.isTrapInsn te.kind te.imm16 te.abortX0 trapInsn
           | _, _ => false
     | .Call cal _ =>
       (match cal with
        | .Direct g => (callees.get g).isSome
        | .Extern _ => true) &&
       I.isCallInsn cal pcOff insn
     | .CallInd fnOp _ => I.isCallIndInsn fnOp insn) &&
    ih (atIdx + 1) (pcOff + sz)

/-- Walk a block's instruction sequence via direct `@List.rec` (zero `List.brecOn`), decoding
    words at `w.codeOff + pcOff` and comparing against `I.Phys` ops and `w.trapSites` with O(log N)
    `fp.sites.getNat` site verification. -/
def checkLayoutInsts (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys) (w : LayoutWitness)
    (callees : Tree FunId MachIface) (bId atIdx pcOff : Nat) (term : Term I.Phys)
    (insts : List (Inst I.Phys × List I.Phys.Ty)) : Bool :=
  @List.rec (Inst I.Phys × List I.Phys.Ty) (fun _ => Nat → Nat → Bool)
    (fun atIdx pcOff => checkLayoutTerm I segBytes fp w callees bId atIdx pcOff term)
    (fun head _ ih atIdx pcOff =>
      match head with
      | (instP, _) => checkLayoutOneInst I segBytes fp w callees bId atIdx pcOff instP ih)
    insts atIdx pcOff

private theorem checkLayoutInsts_nil (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys)
    (w : LayoutWitness) (callees : Tree FunId MachIface) (bId atIdx pcOff : Nat) (term : Term I.Phys) :
    checkLayoutInsts I segBytes fp w callees bId atIdx pcOff term [] =
      checkLayoutTerm I segBytes fp w callees bId atIdx pcOff term := rfl

private theorem checkLayoutInsts_cons (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys)
    (w : LayoutWitness) (callees : Tree FunId MachIface) (bId atIdx pcOff : Nat) (term : Term I.Phys)
    (instP : Inst I.Phys) (resTys : List I.Phys.Ty) (rest : List (Inst I.Phys × List I.Phys.Ty)) :
    checkLayoutInsts I segBytes fp w callees bId atIdx pcOff term ((instP, resTys) :: rest) =
      (match I.decode segBytes (w.codeOff + pcOff) with
       | none => false
       | some (insn, sz) =>
         natBlt 0 sz &&
         Nat.ble (pcOff + sz) w.codeLen &&
         (match instP with
          | .Op opP _ =>
            match I.isTrapIf opP with
            | none => I.is opP insn
            | some (kind, abortX0) =>
              match I.condTrapTarget opP pcOff insn with
              | none => false
              | some stubOff =>
                match w.trapSites.getNat stubOff, I.decode segBytes (w.codeOff + stubOff) with
                | some te, some (trapInsn, trapSz) =>
                  natBlt stubOff w.codeLen &&
                  natBlt 0 trapSz &&
                  Nat.ble (stubOff + trapSz) w.codeLen &&
                  FunId.beq te.«fun» w.fid &&
                  (match fp.sites.getNat te.site with
                   | some pt => Pt.beq pt { blk := bId, «at» := atIdx }
                   | none => false) &&
                  TrapKind.beq te.kind kind &&
                  optAbortBeq te.abortX0 abortX0 &&
                  I.isTrapInsn te.kind te.imm16 te.abortX0 trapInsn
                | _, _ => false
          | .Call cal _ =>
            (match cal with
             | .Direct g => (callees.get g).isSome
             | .Extern _ => true) &&
            I.isCallInsn cal pcOff insn
          | .CallInd fnOp _ => I.isCallIndInsn fnOp insn) &&
         checkLayoutInsts I segBytes fp w callees bId (atIdx + 1) (pcOff + sz) term rest) := rfl

/-- Check one physical block `(bId, blkP)`. -/
def checkLayoutBlock (I : IsaData) (segBytes : ByteMap) (fp : Fun I.Phys) (w : LayoutWitness)
    (callees : Tree FunId MachIface) (bId : Nat) (blkP : Block I.Phys) : Bool :=
  match w.blkOffsets.get bId with
  | none => false
  | some blkOff =>
    natBlt blkOff w.codeLen &&
    checkLayoutInsts I segBytes fp w callees bId 0 blkOff blkP.term blkP.body

/-- Pure computational `layout_check_data` taking `IsaData` ONLY (ZERO proof closure in certificates). -/
def layout_check_data (I : IsaData) (fp : Fun I.Phys) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface := .leaf) : Bool :=
  match img.segments.get w.segIdx with
  | none => false
  | some seg =>
    SegPerm.beq seg.perm .RX &&
    natBlt 0 w.codeLen &&
    Nat.ble (w.codeOff + w.codeLen) seg.filesz &&
    Nat.ble seg.filesz seg.memsz &&
    (match w.blkOffsets.get fp.entry with
     | some entryOff => Nat.beq entryOff 0
     | none => false) &&
    checkTrapSites I seg.bytes fp w &&
    fp.blocks.all (fun bId blkP => checkLayoutBlock I seg.bytes fp w callees bId blkP)

/-- **`layout_check`**:
    Decodes code words from executable (`RX`) segment `w.segIdx` of `img` at `[w.codeOff, w.codeOff + w.codeLen)`,
    verifies every physical op (`I.is`), every resolved branch target (`w.blkOffsets`), every
    direct callee against `callees`, and every trap site (`w.trapSites` mapping
    `pcOff ↦ (fun, site, kind, imm16, abort_x0)`). -/
@[reducible] def layout_check (I : Isa) (fp : Fun I.Phys) (img : Image) (w : LayoutWitness)
    (callees : Tree FunId MachIface := .leaf) : Bool :=
  layout_check_data I.toIsaData fp img w callees

/-! ## 5. Relocation / Placement Invariance of `layout_check` (`code_run_add`) -/

/-- Relocated witness placing the same function code slice in segment `segIdx'` at `codeOff'`. -/
@[inline] def LayoutWitness.relocate (w : LayoutWitness) (segIdx' codeOff' : Nat) : LayoutWitness :=
  { w with segIdx := segIdx', codeOff := codeOff' }

private theorem decode_shift_of_agree (I : Isa) {sliceBytes segBytes : ByteMap}
    {baseOff relOff : Nat} {codeLen : Nat}
    (hAgree : sliceBytesAgree segBytes baseOff sliceBytes 0 codeLen = true)
    {insn : I.Insn} {sz : Nat}
    (hDec : I.decode sliceBytes relOff = some (insn, sz))
    (hEnd : relOff + sz ≤ codeLen) :
    I.decode segBytes (baseOff + relOff) = some (insn, sz) := by
  apply I.decode_local sliceBytes segBytes baseOff relOff sz insn hDec
  intro k hk
  rcases sliceBytesAgree_get hAgree (relOff + k) (Nat.zero_le _) (by omega) with ⟨b, hSeg, hSl⟩
  have hAssoc : baseOff + relOff + k = baseOff + (relOff + k) := by omega
  rw [hAssoc, hSeg, hSl]

/-- **`code_run_add` for `layout_check`**:
    A per-function `layout_check` verified at offset `0` against an object code slice `objImg`
    holds at `baseOff` in any linked `Image` `linkedImg` whose `RX` segment bytes agree on `[baseOff, baseOff + w.codeLen)`. -/
theorem layout_check_relocate (I : Isa) (fp : Fun I.Phys)
    (objImg linkedImg : Image) (w : LayoutWitness) (callees : Tree FunId MachIface)
    (segIdx' baseOff : Nat) (linkedSeg : Segment)
    (hwOff0 : w.codeOff = 0)
    (hCheckObj : layout_check I fp objImg w callees = true)
    (hGetLinked : linkedImg.segments.get segIdx' = some linkedSeg)
    (hPermRX : linkedSeg.perm = .RX)
    (hBounds : baseOff + w.codeLen ≤ linkedSeg.filesz ∧ linkedSeg.filesz ≤ linkedSeg.memsz)
    (hSlice : ∀ objSeg, objImg.segments.get w.segIdx = some objSeg →
      sliceBytesAgree linkedSeg.bytes baseOff objSeg.bytes 0 w.codeLen = true) :
    layout_check I fp linkedImg (w.relocate segIdx' baseOff) callees = true := by
  unfold layout_check layout_check_data at hCheckObj ⊢
  cases hObjSeg : objImg.segments.get w.segIdx with
  | none => rw [hObjSeg] at hCheckObj; nomatch hCheckObj
  | some objSeg =>
    rw [hObjSeg] at hCheckObj
    have hAgree := hSlice objSeg hObjSeg
    simp only [Bool.and_eq_true] at hCheckObj
    rcases hCheckObj with ⟨⟨⟨⟨⟨⟨_, hLenPos⟩, _⟩, _⟩, hEntry0⟩, hTrapsObj⟩, hBlksObj⟩
    dsimp only [LayoutWitness.relocate]
    rw [hGetLinked]; dsimp only; rw [hPermRX]
    simp only [SegPerm.beq, Bool.true_and, Bool.and_eq_true]
    have hBle1 : Nat.ble (baseOff + w.codeLen) linkedSeg.filesz = true := Nat.ble_eq.mpr hBounds.1
    have hBle2 : Nat.ble linkedSeg.filesz linkedSeg.memsz = true := Nat.ble_eq.mpr hBounds.2
    refine ⟨⟨⟨⟨⟨hLenPos, hBle1⟩, hBle2⟩, hEntry0⟩, ?_⟩, ?_⟩
    · -- Trap sites transport via `decode_shift_of_agree`
      unfold checkTrapSites at hTrapsObj ⊢
      dsimp only [LayoutWitness.relocate]
      refine tree_all_imp w.trapSites (fun stubOff te hNode => ?_) hTrapsObj
      rw [hwOff0, Nat.zero_add] at hNode
      cases hD : I.decode objSeg.bytes stubOff with
      | none => rw [hD] at hNode; simp at hNode
      | some pair =>
        rcases pair with ⟨tInsn, tSz⟩
        rw [hD] at hNode
        simp only [Bool.and_eq_true] at hNode ⊢
        have hEnd : stubOff + tSz ≤ w.codeLen := Nat.ble_eq.mp hNode.2.1.2
        rw [decode_shift_of_agree I hAgree hD hEnd]
        simp only [Bool.and_eq_true]
        exact hNode
    · -- Blocks transport via `decode_shift_of_agree`
      have termHelper :
          ∀ bId atIdx pcOff term,
            checkLayoutTerm I.toIsaData objSeg.bytes fp w callees bId atIdx pcOff term = true →
            checkLayoutTerm I.toIsaData linkedSeg.bytes fp (w.relocate segIdx' baseOff) callees bId atIdx pcOff term = true := by
        intro bId atIdx pcOff term hT
        unfold checkLayoutTerm at hT ⊢
        dsimp only [LayoutWitness.relocate]
        rw [hwOff0] at hT
        cases term with
        | Jump edge =>
          dsimp only at hT ⊢
          cases hOff : w.blkOffsets.get edge.to with
          | none => rw [hOff] at hT; nomatch hT
          | some tgtOff =>
            rw [hOff] at hT
            simp only [Nat.zero_add, Bool.and_eq_true, Bool.or_eq_true] at hT ⊢
            refine ⟨hT.1, ?_⟩
            cases hT.2 with
            | inl hFall => exact Or.inl hFall
            | inr hBr =>
              right
              cases hD : I.decode objSeg.bytes pcOff with
              | none => rw [hD] at hBr; nomatch hBr
              | some p =>
                rcases p with ⟨insn, sz⟩
                rw [hD] at hBr; simp only [Bool.and_eq_true] at hBr
                rw [decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hBr.1.2)]
                simp only [Bool.and_eq_true]; exact hBr
        | Branch cond tEdge fEdge =>
          dsimp only at hT ⊢
          cases hTOff : w.blkOffsets.get tEdge.to with
          | none => rw [hTOff] at hT; nomatch hT
          | some tOff =>
          cases hFOff : w.blkOffsets.get fEdge.to with
          | none => rw [hTOff, hFOff] at hT; nomatch hT
          | some fOff =>
          simp only [Nat.zero_add] at hT
          cases hD1 : I.decode objSeg.bytes pcOff with
          | none => rw [hTOff, hFOff, hD1] at hT; nomatch hT
          | some p1 =>
            rcases p1 with ⟨brInsn, sz1⟩
            rw [hTOff, hFOff, hD1] at hT
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hT
            have hEnd1 : pcOff + sz1 ≤ w.codeLen := Nat.ble_eq.mp hT.1.1.2
            have hD1' := decode_shift_of_agree I hAgree hD1 hEnd1
            rw [hD1']
            simp only [Bool.and_eq_true, Bool.or_eq_true]
            refine ⟨hT.1, ?_⟩
            cases hT.2 with
            | inl hFall => exact Or.inl hFall
            | inr hJmp =>
              right
              cases hD2 : I.decode objSeg.bytes (pcOff + sz1) with
              | none => rw [hD2] at hJmp; nomatch hJmp
              | some p2 =>
                rcases p2 with ⟨jmpInsn, sz2⟩
                rw [hD2] at hJmp; simp only [Bool.and_eq_true] at hJmp
                have hAssoc : baseOff + pcOff + sz1 = baseOff + (pcOff + sz1) := by omega
                have hEnd2 : (pcOff + sz1) + sz2 ≤ w.codeLen := Nat.ble_eq.mp hJmp.1.2
                rw [hAssoc, decode_shift_of_agree I hAgree hD2 hEnd2]
                simp only [Bool.and_eq_true]; exact hJmp
        | Switch scrut cases dflt =>
          dsimp only at hT ⊢
          simp only [Nat.zero_add, Bool.and_eq_true] at hT ⊢
          have hSwTargets :
              ∀ (tr : Tree Nat (Edge I.Phys)),
                checkSwitchTargets I.toIsaData w tr = true →
                checkSwitchTargets I.toIsaData (w.relocate segIdx' baseOff) tr = true := by
            intro tr hTr
            induction tr with
            | leaf => rfl
            | node l _ edge r ihl ihr =>
              simp only [checkSwitchTargets_node, LayoutWitness.relocate, Bool.and_eq_true] at hTr ⊢
              exact ⟨⟨ihl hTr.1.1, hTr.1.2⟩, ihr hTr.2⟩
          refine ⟨hSwTargets cases hT.1, ?_⟩
          have hSw := hT.2
          cases hDOff : w.blkOffsets.get dflt.to with
          | none => rw [hDOff] at hSw; nomatch hSw
          | some dfltOff =>
          cases hD : I.decode objSeg.bytes pcOff with
          | none => rw [hDOff, hD] at hSw; nomatch hSw
          | some p =>
            rcases p with ⟨swInsn, sz⟩
            rw [hDOff, hD] at hSw; simp only [Bool.and_eq_true] at hSw
            rw [decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hSw.1.2)]
            simp only [Bool.and_eq_true]; exact hSw
        | TailCall cal _ =>
          dsimp only at hT ⊢
          simp only [Nat.zero_add, Bool.and_eq_true] at hT ⊢
          refine ⟨hT.1, ?_⟩
          have hTc := hT.2
          cases hD : I.decode objSeg.bytes pcOff with
          | none => rw [hD] at hTc; nomatch hTc
          | some p =>
            rcases p with ⟨insn, sz⟩
            rw [hD] at hTc; simp only [Bool.and_eq_true] at hTc
            rw [decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hTc.1.2)]
            simp only [Bool.and_eq_true]; exact hTc
        | Return retOpnds =>
          dsimp only at hT ⊢
          simp only [Nat.zero_add] at hT
          cases hD : I.decode objSeg.bytes pcOff with
          | none => rw [hD] at hT; nomatch hT
          | some p =>
            rcases p with ⟨insn, sz⟩
            rw [hD] at hT; simp only [Bool.and_eq_true] at hT
            rw [decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hT.1.2)]
            simp only [Bool.and_eq_true]; exact hT
        | Trap code =>
          dsimp only at hT ⊢
          simp only [Nat.zero_add, Bool.and_eq_true] at hT ⊢
          refine ⟨hT.1, ?_⟩
          have hTr := hT.2
          cases hTS : w.trapSites.getNat pcOff with
          | none => rw [hTS] at hTr; nomatch hTr
          | some te =>
          cases hD : I.decode objSeg.bytes pcOff with
          | none => rw [hTS, hD] at hTr; nomatch hTr
          | some p =>
            rcases p with ⟨tInsn, sz⟩
            rw [hTS, hD] at hTr; simp only [Bool.and_eq_true] at hTr
            rw [decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hTr.1.1.1.1.2)]
            simp only [Bool.and_eq_true]; exact hTr
      have instsHelper :
          ∀ bId term insts atIdx pcOff,
            checkLayoutInsts I.toIsaData objSeg.bytes fp w callees bId atIdx pcOff term insts = true →
            checkLayoutInsts I.toIsaData linkedSeg.bytes fp (w.relocate segIdx' baseOff) callees bId atIdx pcOff term insts = true := by
        intro bId term insts
        induction insts with
        | nil => intro atIdx pcOff hI; exact termHelper bId atIdx pcOff term hI
        | cons hd rest ih =>
          rcases hd with ⟨instP, resTys⟩
          intro atIdx pcOff hI
          rw [checkLayoutInsts_cons] at hI ⊢
          have hOffEq : (w.relocate segIdx' baseOff).codeOff = baseOff := rfl
          have hLenEq : (w.relocate segIdx' baseOff).codeLen = w.codeLen := rfl
          rw [hwOff0, Nat.zero_add] at hI
          cases hD : I.decode objSeg.bytes pcOff with
          | none => rw [hD] at hI; nomatch hI
          | some p =>
            rcases p with ⟨insn, sz⟩
            rw [hD] at hI; simp only [Bool.and_eq_true] at hI
            have hD' := decode_shift_of_agree I hAgree hD (Nat.ble_eq.mp hI.1.1.2)
            rw [hOffEq, hLenEq, hD']
            simp only [Bool.and_eq_true]
            refine ⟨⟨hI.1.1, ?_⟩, ih (atIdx + 1) (pcOff + sz) hI.2⟩
            have hMid := hI.1.2
            cases instP with
            | Call _ _ | CallInd _ _ => exact hMid
            | Op opP args =>
              dsimp only at hMid ⊢
              cases hTI : I.isTrapIf opP with
              | none => rw [hTI] at hMid; exact hMid
              | some pair =>
                rcases pair with ⟨kind, abortX0⟩
                rw [hTI] at hMid; dsimp only at hMid
                cases hCT : I.condTrapTarget opP pcOff insn with
                | none => rw [hCT] at hMid; nomatch hMid
                | some stubOff =>
                rw [hCT] at hMid; dsimp only at hMid
                dsimp only [LayoutWitness.relocate]
                cases hTS : w.trapSites.getNat stubOff with
                | none => rw [hTS] at hMid; nomatch hMid
                | some te =>
                simp only [Nat.zero_add] at hMid
                cases hDT : I.decode objSeg.bytes stubOff with
                | none => rw [hTS, hDT] at hMid; nomatch hMid
                | some pt =>
                  rcases pt with ⟨tInsn, tSz⟩
                  rw [hTS, hDT] at hMid; simp only [Bool.and_eq_true] at hMid
                  rw [decode_shift_of_agree I hAgree hDT (Nat.ble_eq.mp hMid.1.1.1.1.1.2)]
                  simp only [Bool.and_eq_true]; exact hMid
      refine tree_all_imp fp.blocks (fun bId blkP hB => ?_) hBlksObj
      unfold checkLayoutBlock at hB ⊢
      dsimp only [LayoutWitness.relocate]
      cases hBO : w.blkOffsets.get bId with
      | none => rw [hBO] at hB; nomatch hB
      | some blkOff =>
        rw [hBO] at hB; simp only [Bool.and_eq_true] at hB ⊢
        exact ⟨hB.1, instsHelper bId blkP.term blkP.body 0 blkOff hB.2⟩

/-! ## 6. `layout_sound`: Exact Lockstep Refinement `I.Phys` → `BytesD I` -/

private theorem trapKind_eq_of_beq {a b : TrapKind} (h : TrapKind.beq a b = true) : a = b := by
  cases a <;> cases b <;> simp [TrapKind.beq] at h <;> try rfl
  exact congrArg TrapKind.Abort (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))

/-- Under `checkLayoutInsts`, one decoded instruction in `decodeBytesInsts` has identical
    operational semantics to `I.Phys` (`I.is_sound` / `I.condTrap_sound`). -/
private theorem decodeBytesInsts_head_step (I : Isa) (segBytes : ByteMap)
    (fp : Fun I.Phys) (w : LayoutWitness) (callees : Tree FunId MachIface)
    (bId atIdx pcOff : Nat) (term : Term I.Phys)
    (opP : I.Phys.Op) (args : List (Opnd I.Phys)) (resTys : List I.Phys.Ty)
    (rest : List (Inst I.Phys × List I.Phys.Ty))
    (hChk : checkLayoutInsts I.toIsaData segBytes fp w callees bId atIdx pcOff term ((.Op opP args, resTys) :: rest) = true) :
    ∃ (bop : BytesOp I) (sz : Nat),
      decodeBytesInsts I segBytes w pcOff ((.Op opP args, resTys) :: rest) =
        (.Op bop (physOpndsToBytes I args), resTys) :: decodeBytesInsts I segBytes w (pcOff + sz) rest ∧
      checkLayoutInsts I.toIsaData segBytes fp w callees bId (atIdx + 1) (pcOff + sz) term rest = true ∧
      ∀ (argVals : List I.Phys.Val) (st : I.Phys.St),
        (BytesD I).op bop argVals st = I.Phys.op opP argVals st := by
  rw [checkLayoutInsts_cons] at hChk
  cases hDec : I.decode segBytes (w.codeOff + pcOff) with
  | none => rw [hDec] at hChk; nomatch hChk
  | some pair =>
    rcases pair with ⟨insn, sz⟩
    rw [hDec] at hChk
    simp only [Bool.and_eq_true] at hChk
    rcases hChk with ⟨⟨_, hInstOk⟩, hRestOk⟩
    cases hTI : I.isTrapIf opP with
    | none =>
      rw [hTI] at hInstOk
      refine ⟨.Normal opP insn, sz, ?_, hRestOk, ?_⟩
      · simp only [decodeBytesInsts, hDec, hTI, hInstOk, ↓reduceIte]
      · intro argVals st
        exact I.is_sound opP insn argVals st hTI hInstOk
    | some tiPair =>
      rcases tiPair with ⟨kind, abortX0⟩
      rw [hTI] at hInstOk; dsimp only at hInstOk
      cases hCT : I.condTrapTarget opP pcOff insn with
      | none => rw [hCT] at hInstOk; nomatch hInstOk
      | some stubOff =>
      rw [hCT] at hInstOk; dsimp only at hInstOk
      cases hTS : w.trapSites.getNat stubOff with
      | none => rw [hTS] at hInstOk; nomatch hInstOk
      | some te =>
      cases hDT : I.decode segBytes (w.codeOff + stubOff) with
      | none => rw [hTS, hDT] at hInstOk; nomatch hInstOk
      | some tPair =>
        rcases tPair with ⟨trapInsn, trapSz⟩
        rw [hTS, hDT] at hInstOk
        simp only [Bool.and_eq_true] at hInstOk
        have hKindEq : te.kind = kind := trapKind_eq_of_beq hInstOk.1.1.2
        have hAbortEq : te.abortX0 = abortX0 := optAbort_eq_of_beq hInstOk.1.2
        refine ⟨.CondTrap opP insn te trapInsn, sz, ?_, hRestOk, ?_⟩
        · simp only [decodeBytesInsts, hDec, hTI, hCT, hTS, hDT]
        · intro argVals st
          exact I.condTrap_sound opP kind abortX0 pcOff stubOff insn trapInsn te argVals st
            hTI hCT hInstOk.2 hKindEq hAbortEq

/-- Boundary coherence condition on `I.Phys` for `layout_sound`:
    identical physical inputs/outputs match across `iface_rel` (satisfied by every physical
    machine dialect whose `entryRepr`/`retRepr` reads physical registers & memory deterministically). -/
structure PhysBoundaryCoherent (I : Isa) : Prop where
  no_exhaust : I.physBoundary.mayExhaust = false
  entry_eq :
    ∀ (fi : MachIface) (f : FunId) (a b : List I.Phys.Val) (s t : I.Phys.St)
      (absArgs : List Val) (tr : CoreTrace),
      I.physBoundary.entryRepr fi f a s absArgs tr →
      I.physBoundary.entryRepr fi f b t absArgs tr →
      a = b ∧ s = t
  ret_det :
    ∀ (fi : MachIface) (f : FunId) (a : List I.Phys.Val) (s : I.Phys.St)
      (absArgs : List Val) (tr : CoreTrace)
      (r1 r2 : List I.Phys.Val) (s1 s2 : I.Phys.St) (absRet : List Val) (tr' : CoreTrace),
      I.physBoundary.entryRepr fi f a s absArgs tr →
      I.physBoundary.retRepr fi f a s r1 s1 absRet tr' →
      I.physBoundary.retRepr fi f a s r2 s2 absRet tr' →
      r1 = r2 ∧ s1 = s2
  realize_entry :
    ∀ (fi : MachIface) (ga : Fun I.Phys) (f : FunId) (a : List I.Phys.Val) (s : I.Phys.St),
      I.physBoundary.specMatchesIface ga fi →
      Nat.beq a.length ga.arity = true →
      I.physBoundary.toDialectReq.req ga.spec a s →
      ∃ absArgs tr, absArgs.length = fi.arity ∧
        evalPreClauses fi.preClauses absArgs tr ∧
        I.physBoundary.entryRepr fi f a s absArgs tr
  realize_ret :
    ∀ (fi : MachIface) (f : FunId) (a : List I.Phys.Val) (s : I.Phys.St)
      (absArgs : List Val) (tr : CoreTrace) (r : List I.Phys.Val) (s' : I.Phys.St)
      (p : Prog I.Phys) (fp : Fun I.Phys) (m : Nat),
      p.funs.get f = some fp →
      I.physBoundary.specMatchesIface fp fi →
      I.physBoundary.entryRepr fi f a s absArgs tr →
      run_fun p m f a s = some (.Ret r s') →
      ∃ absRet tr', absRet.length = fi.retArity ∧ I.physBoundary.retRepr fi f a s r s' absRet tr'

/-- Helper bridging a subcall `g` between `Prog I.Phys` and `Prog (BytesD I)` across `calls_refine`. -/
private theorem layout_subcall_bridge (I : Isa) (hCoh : PhysBoundaryCoherent I)
    {p : Prog I.Phys} {q : Prog (BytesD I)} {callees : Tree FunId MachIface} {k : Nat}
    (hCalls : calls_refine p q callees (k + 1))
    {g : FunId} {gi : MachIface} {argVals : List I.Phys.Val} {sCur : I.Phys.St}
    (hGi : callees.get g = some gi)
    (hSafeG : safe_req p g argVals sCur) :
    progReq q g argVals sCur ∧
    subcallsReqCore q (progReq q) k (.fun_ g argVals sCur) ∧
    ∀ oB : Out (BytesD I),
      run_fun q k g argVals sCur = some oB →
      ∃ mG : Nat, run_fun p mG g argVals sCur = some (bytesOutToPhys I oB) := by
  rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argVals sCur).mp hSafeG) with
    ⟨ga, hGetGa, hBeqArGa, hFunReqGa, _⟩
  rcases hCalls g gi hGi with ⟨hMatchGaAll, hMatchGbAll, hRefG⟩
  have hMatchGa := hMatchGaAll ga hGetGa
  rcases hCoh.realize_entry gi ga g argVals sCur hMatchGa hBeqArGa hFunReqGa with
    ⟨absArgs, tr, hLenAbs, hPreAbs, hEntryGa⟩
  have hInitG : (iface_rel (A := I.Phys) (B := BytesD I) gi).init g argVals sCur argVals sCur :=
    ⟨absArgs, tr, hLenAbs, hPreAbs, hEntryGa, hEntryGa⟩
  have hProgReqQ : progReq q g argVals sCur := by
    unfold progReq
    cases hGb : q.funs.get g with
    | none => trivial
    | some gb =>
      exact (bytesDialectBoundary I).entry_implies_req gb gi g argVals sCur absArgs tr
        (hMatchGbAll gb hGb) hEntryGa
  have ⟨hSubG, hOutG⟩ := hRefG k (Nat.lt_succ_self k) argVals sCur argVals sCur hInitG hSafeG
  refine ⟨hProgReqQ, hSubG hProgReqQ, ?_⟩
  intro oB hRunQB
  rcases hOutG k (Nat.le_refl k) oB hRunQB with ⟨mG, oA, hRunPA, hRelOut⟩
  dsimp only [iface_rel] at hRelOut
  cases oB with
  | Ret rB sB' =>
    cases oA with
    | Ret rA sA' =>
      rcases hRelOut with ⟨absRet, tr', _, hRA, hRB⟩
      rcases hCoh.ret_det gi g argVals sCur absArgs tr rA rB sA' sB' absRet tr' hEntryGa hRA hRB with ⟨rfl, rfl⟩
      exact ⟨mG, hRunPA⟩
    | _ => exact False.elim hRelOut
  | Trapped cB =>
    cases oA with
    | Trapped cA =>
      have hc : cA = cB := hRelOut; subst hc
      exact ⟨mG, hRunPA⟩
    | _ => exact False.elim hRelOut
  | Exhausted =>
    cases oA with
    | Exhausted => exact ⟨mG, hRunPA⟩
    | Ret _ _ | Trapped _ =>
      have hEx : (bytesDialectBoundary I).mayExhaust = true := hRelOut.2
      change I.physBoundary.mayExhaust = true at hEx
      rw [hCoh.no_exhaust] at hEx; nomatch hEx
    | Stuck => exact False.elim (hRelOut.1 rfl)
  | Stuck =>
    cases oA with
    | Stuck => exact ⟨mG, hRunPA⟩
    | _ => exact False.elim hRelOut

/-- `BytesD I` implements `Composes` (`compose_canonical`) whenever `I.Phys` does. -/
instance bytesComposes (I : Isa) [hP : Composes I.Phys] : Composes (BytesD I) where
  compose_canonical := by
    intro A B bA bB i
    have hCan := hP.compose_canonical (A := A) (B := B) i
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro f a s c u hInitAC
      rcases hCan.2.1 f a s c u hInitAC with ⟨b, t, h1, h2⟩
      exact ⟨b, t, h1, h2⟩
    · intro f a s c u oA oC ⟨b, t, oD, hOut1, hOut2⟩
      refine hCan.2.2 f a s c u oA oC ⟨b, t, bytesOutToPhys I oD, ?_, ?_⟩
      · cases oA <;> cases oD <;> exact hOut1
      · cases oD with
        | Ret _ _ =>
          cases oC with
          | Exhausted => exact And.intro (fun h => by cases h) hOut2.2
          | _ => exact hOut2
        | Trapped _ =>
          cases oC with
          | Exhausted => exact And.intro (fun h => by cases h) hOut2.2
          | _ => exact hOut2
        | Exhausted =>
          cases oC <;> exact hOut2
        | Stuck =>
          cases oC with
          | Exhausted => exact False.elim (hOut2.1 rfl)
          | _ => exact hOut2

private theorem fb_has_callInd_of_insts (I : Isa) (segBytes : ByteMap)
    (fp : Fun I.Phys) (w : LayoutWitness) (bId pcOff : Nat) (blkP : Block I.Phys)
    (hGetBlk : fp.blocks.getNat bId = some blkP)
    {pre : List (Inst (BytesD I) × List (BytesD I).Ty)}
    {rem : List (Inst I.Phys × List I.Phys.Ty)}
    (hSplit : decodeBytesInsts I segBytes w (match w.blkOffsets.get bId with | some off => off | none => w.codeLen) blkP.body =
      pre ++ decodeBytesInsts I segBytes w pcOff rem)
    (hRemHas : instsHaveCallInd (decodeBytesInsts I segBytes w pcOff rem) = true) :
    (decodeBytesBlockTree I segBytes w fp.blocks).any (fun _ blk => instsHaveCallInd blk.body) = true := by
  have hBodyHas : instsHaveCallInd (decodeBytesBlock I segBytes w bId blkP).body = true := by
    unfold decodeBytesBlock; dsimp only
    rw [hSplit]; clear hSplit
    induction pre with
    | nil => exact hRemHas
    | cons hd tl ih =>
      rcases hd with ⟨instB, _⟩
      cases instB with
      | CallInd _ _ => rfl
      | Op _ _ | Call _ _ => exact ih
  have treeAnyNode : ∀ (l : Tree Nat (Block (BytesD I))) (k : Nat) (v : Block (BytesD I))
      (r : Tree Nat (Block (BytesD I))) (p : Nat → Block (BytesD I) → Bool),
      (Tree.node l k v r).any p =
        (match p k v with
         | true => true
         | false =>
           match l.any p with
           | true => true
           | false => r.any p) := fun _ _ _ _ _ => rfl
  have treeAny :
      ∀ (t : Tree Nat (Block I.Phys)),
        t.getNat bId = some blkP →
        (decodeBytesBlockTree I segBytes w t).any (fun _ blk => instsHaveCallInd blk.body) = true := by
    intro t ht
    induction t with
    | leaf => simp [Tree.getNat, Tree.getBy] at ht
    | node l k v r ihl ihr =>
      simp only [Tree.getNat, Tree.getBy_node] at ht
      simp only [decodeBytesBlockTree, treeAnyNode]
      cases hEq : Nat.beq bId k with
      | true =>
        have hkEq : bId = k := Nat.eq_of_beq_eq_true hEq
        rw [hEq] at ht; injection ht with hv
        subst hkEq; subst hv
        rw [hBodyHas]
      | false =>
        rw [hEq] at ht
        cases instsHaveCallInd (decodeBytesBlock I segBytes w k v).body with
        | true => rfl
        | false =>
          cases hLt : natBlt bId k with
          | true => rw [hLt] at ht; rw [ihl ht]
          | false =>
            rw [hLt] at ht
            cases (decodeBytesBlockTree I segBytes w l).any (fun _ blk => instsHaveCallInd blk.body) with
            | true => rfl
            | false => exact ihr ht
  exact treeAny fp.blocks hGetBlk

/-- **`layout_sound`**:
    Whenever `layout_check I fp img w callees = true`, the decoded machine-byte function
    `bytes_fun I fp img w` refines `fp` under `iface_rel fi` at every fuel bound `n`. -/
theorem layout_sound (I : Isa)
    (hCoh : PhysBoundaryCoherent I)
    (fp : Fun I.Phys) (img : Image) (w : LayoutWitness)
    (fi : MachIface) (callees : Tree FunId MachIface) (n : Nat)
    (hMatchP : I.physBoundary.specMatchesIface fp fi)
    (hCheck : layout_check I fp img w callees = true) :
    fun_refines_upto fp (bytes_fun I fp img w) callees
      (iface_rel (A := I.Phys) (B := BytesD I) fi) n := by
  intro p q fid hGetFp hGetFb hExtEq hCalls hIndCov
  dsimp only [iface_rel] at hGetFb ⊢
  unfold layout_check layout_check_data at hCheck
  cases hSeg : img.segments.get w.segIdx with
  | none => rw [hSeg] at hCheck; nomatch hCheck
  | some seg =>
  rw [hSeg] at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hBlksOk⟩
  have hFbEq : bytes_fun I fp img w =
      { arity := fp.arity, entry := fp.entry,
        blocks := decodeBytesBlockTree I seg.bytes w fp.blocks,
        sites := fp.sites, spec := fp.spec } := by
    unfold bytes_fun; simp [hSeg]
  -- Block-and-instruction lockstep simulation between `p` (at `fp`) and `q` (at `bytes_fun`):
  have blockSim :
      ∀ (k : Nat),
        calls_refine p q callees k →
        ∀ (bId : Nat) (ps : List I.Phys.Val) (st : I.Phys.St),
          SafeAllFuel p (.block fid bId ps st) →
          subcallsReqCore q (progReq q) k (.block fid bId ps st) ∧
          ∀ oB : Out (BytesD I),
            run_block q k fid bId ps st = some oB →
            ∃ mP : Nat, run_block p mP fid bId ps st = some (bytesOutToPhys I oB) := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _ _
      exact ⟨trivial, fun _ h => nomatch h⟩
    | succ k' ihBlk =>
      intro hCallsSucc bId ps st hSafeBlk
      have hCallsK : calls_refine p q callees k' := calls_refine_anti (Nat.le_succ k') hCallsSucc
      rcases SafeAllFuel.step_block hGetFp hSafeBlk with ⟨blkP, hGetBlkP, hBeqPs, hSafeInsts0⟩
      have hBlkChk : checkLayoutBlock I.toIsaData seg.bytes fp w callees bId blkP = true :=
        Tree.all_of_getNat hBlksOk hGetBlkP
      unfold checkLayoutBlock at hBlkChk
      cases hBO : w.blkOffsets.get bId with
      | none => rw [hBO] at hBlkChk; nomatch hBlkChk
      | some blkOff =>
      rw [hBO] at hBlkChk; simp only [Bool.and_eq_true] at hBlkChk
      have hGetBlkB : (bytes_fun I fp img w).blocks.getNat bId =
          some (decodeBytesBlock I seg.bytes w bId blkP) := by
        rw [hFbEq]; dsimp only
        rw [getNat_decodeBytesBlockTree, hGetBlkP]; rfl
      let blkB := decodeBytesBlock I seg.bytes w bId blkP
      have hParamsB : blkB.params = blkP.params := rfl
      have hBodyB : blkB.body = decodeBytesInsts I seg.bytes w blkOff blkP.body := by
        dsimp [blkB, decodeBytesBlock]; rw [hBO]
      have hTermB : blkB.term = physTermToBytes I blkP.term := rfl
      have hDepthEq :
          Radix.depthFor (ps.length + countBlockRes blkB.body) =
          Radix.depthFor (ps.length + countBlockRes blkP.body) := by
        rw [hBodyB, countBlockRes_decodeBytesInsts]
      let d := Radix.depthFor (ps.length + countBlockRes blkP.body)
      have instSim :
          ∀ (remP : List (Inst I.Phys × List I.Phys.Ty)) (atIdx pcOff nr : Nat)
            (env : Radix I.Phys.Val) (s1 : I.Phys.St),
            (∃ preB, decodeBytesInsts I seg.bytes w blkOff blkP.body =
              preB ++ decodeBytesInsts I seg.bytes w pcOff remP) →
            SafeAllFuel p (.insts fid fp bId blkP atIdx ps.length nr d env remP s1) →
            checkLayoutInsts I.toIsaData seg.bytes fp w callees bId atIdx pcOff blkP.term remP = true →
            subcallsInstsStep q (progReq q) (runCore q k') (subcallsReqCore q (progReq q) k')
              fid (bytes_fun I fp img w) bId blkB atIdx ps.length nr d env
              (decodeBytesInsts I seg.bytes w pcOff remP) s1 ∧
            ∀ oB : Out (BytesD I),
              run_insts q (k' + 1) fid (bytes_fun I fp img w) bId blkB atIdx ps.length nr d env
                (decodeBytesInsts I seg.bytes w pcOff remP) s1 = some oB →
              ∃ mI : Nat,
                run_insts p (mI + 1) fid fp bId blkP atIdx ps.length nr d env remP s1 =
                  some (bytesOutToPhys I oB) := by
        intro remP
        induction remP with
        | nil =>
          intro atIdx pcOff nr env s1 _ hSafeTerm hChkTerm
          dsimp only [decodeBytesInsts]
          rw [checkLayoutInsts_nil] at hChkTerm
          cases hTP : blkP.term with
          | Jump edge =>
            have hSafe0 := hSafeTerm 0
            simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
            cases hEvP : evalOpnds (D := I.Phys) ps.length nr env edge.args with
            | none => rw [hEvP] at hSafe0; exact False.elim hSafe0
            | some eVals =>
              have hSafeNext : SafeAllFuel p (.block fid edge.to eVals s1) := by
                intro m; have hm := hSafeTerm (m + 1)
                simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvP] at hm
                exact hm
              have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physEdgeToBytes I edge).args = some eVals := by
                dsimp [physEdgeToBytes]; rw [evalOpnds_physToBytes]; exact hEvP
              have ⟨hSubNext, hRunNext⟩ := ihBlk hCallsK edge.to eVals s1 hSafeNext
              refine ⟨?_, ?_⟩
              · simp only [subcallsInstsStep, hTermB, hTP, physTermToBytes, subcallsTermStep, hEvB]
                exact hSubNext
              · intro oB hRunB
                simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                           physTermToBytes, runTermStep, hEvB] at hRunB
                rcases hRunNext oB hRunB with ⟨mP, hRunP⟩
                exact ⟨mP, by simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvP]; exact hRunP⟩
          | Branch cond tE fE =>
            have hSafe0 := hSafeTerm 0
            simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
            cases hEvC : evalOpnd (D := I.Phys) ps.length nr env cond with
            | none => rw [hEvC] at hSafe0; exact False.elim hSafe0
            | some cv =>
              rw [hEvC] at hSafe0; dsimp only at hSafe0
              cases hBr : I.Phys.test cv with
              | none => rw [hBr] at hSafe0; exact False.elim hSafe0
              | some flag =>
                rw [hBr] at hSafe0
                have hEvCB : evalOpnd (D := BytesD I) ps.length nr env (physOpndToBytes I cond) = some cv := by
                  rw [evalOpnd_physToBytes]; exact hEvC
                cases flag with
                | true =>
                  cases hEvTP : evalOpnds (D := I.Phys) ps.length nr env tE.args with
                  | none => rw [hEvTP] at hSafe0; exact False.elim hSafe0
                  | some tVals =>
                    have hSafeT : SafeAllFuel p (.block fid tE.to tVals s1) := by
                      intro m; have hm := hSafeTerm (m + 1)
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvC, hBr, hEvTP] at hm
                      exact hm
                    have ⟨hSubNext, hRunNext⟩ := ihBlk hCallsK tE.to tVals s1 hSafeT
                    have hEvTB : evalOpnds (D := BytesD I) ps.length nr env (physEdgeToBytes I tE).args = some tVals := by
                      dsimp [physEdgeToBytes]; rw [evalOpnds_physToBytes]; exact hEvTP
                    refine ⟨?_, ?_⟩
                    · simp only [subcallsInstsStep, hTermB, hTP, physTermToBytes, subcallsTermStep, hEvCB]
                      change match I.Phys.test cv with | _ => _
                      rw [hBr]; dsimp only; rw [hEvTB]; exact hSubNext
                    · intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                                 physTermToBytes, runTermStep, hEvCB] at hRunB
                      change (match I.Phys.test cv with | _ => _) = some oB at hRunB
                      rw [hBr] at hRunB; dsimp only at hRunB; rw [hEvTB] at hRunB
                      rcases hRunNext oB hRunB with ⟨mP, hRunP⟩
                      refine ⟨mP, ?_⟩
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvC, hBr, hEvTP]
                      exact hRunP
                | false =>
                  cases hEvFP : evalOpnds (D := I.Phys) ps.length nr env fE.args with
                  | none => rw [hEvFP] at hSafe0; exact False.elim hSafe0
                  | some fVals =>
                    have hSafeF : SafeAllFuel p (.block fid fE.to fVals s1) := by
                      intro m; have hm := hSafeTerm (m + 1)
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvC, hBr, hEvFP] at hm
                      exact hm
                    have ⟨hSubNext, hRunNext⟩ := ihBlk hCallsK fE.to fVals s1 hSafeF
                    have hEvFB : evalOpnds (D := BytesD I) ps.length nr env (physEdgeToBytes I fE).args = some fVals := by
                      dsimp [physEdgeToBytes]; rw [evalOpnds_physToBytes]; exact hEvFP
                    refine ⟨?_, ?_⟩
                    · simp only [subcallsInstsStep, hTermB, hTP, physTermToBytes, subcallsTermStep, hEvCB]
                      change match I.Phys.test cv with | _ => _
                      rw [hBr]; dsimp only; rw [hEvFB]; exact hSubNext
                    · intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                                 physTermToBytes, runTermStep, hEvCB] at hRunB
                      change (match I.Phys.test cv with | _ => _) = some oB at hRunB
                      rw [hBr] at hRunB; dsimp only at hRunB; rw [hEvFB] at hRunB
                      rcases hRunNext oB hRunB with ⟨mP, hRunP⟩
                      refine ⟨mP, ?_⟩
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvC, hBr, hEvFP]
                      exact hRunP
          | Switch scrut cases dflt =>
            have hSafe0 := hSafeTerm 0
            simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
            cases hEvS : evalOpnd (D := I.Phys) ps.length nr env scrut with
            | none => rw [hEvS] at hSafe0; exact False.elim hSafe0
            | some sv =>
              rw [hEvS] at hSafe0; dsimp only at hSafe0
              cases hSw : I.Phys.key sv with
              | none => rw [hSw] at hSafe0; exact False.elim hSafe0
              | some idx =>
                rw [hSw] at hSafe0; dsimp only at hSafe0
                have hEvSB : evalOpnd (D := BytesD I) ps.length nr env (physOpndToBytes I scrut) = some sv := by
                  rw [evalOpnd_physToBytes]; exact hEvS
                have hTreeMap := getNat_physSwitchTreeToBytes I idx cases
                cases hCN : cases.getNat idx with
                | none =>
                  rw [hCN] at hSafe0 hTreeMap; dsimp only [Option.map] at hSafe0 hTreeMap
                  cases hEvE : evalOpnds (D := I.Phys) ps.length nr env dflt.args with
                  | none => rw [hEvE] at hSafe0; exact False.elim hSafe0
                  | some eVals =>
                    have hSafeNext : SafeAllFuel p (.block fid dflt.to eVals s1) := by
                      intro m; have hm := hSafeTerm (m + 1)
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvS, hSw, hCN, hEvE] at hm
                      exact hm
                    have hEvEB : evalOpnds (D := BytesD I) ps.length nr env (physEdgeToBytes I dflt).args = some eVals := by
                      dsimp [physEdgeToBytes]; rw [evalOpnds_physToBytes]; exact hEvE
                    have ⟨hSubNext, hRunNext⟩ := ihBlk hCallsK dflt.to eVals s1 hSafeNext
                    refine ⟨?_, ?_⟩
                    · unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep
                      dsimp only; rw [hEvSB]; dsimp only
                      change match I.Phys.key sv with | _ => _
                      rw [hSw]; dsimp only; rw [hTreeMap]; dsimp only; rw [hEvEB]; exact hSubNext
                    · intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                                 physTermToBytes, runTermStep, hEvSB] at hRunB
                      change (match I.Phys.key sv with | _ => _) = some oB at hRunB
                      rw [hSw] at hRunB; dsimp only at hRunB; rw [hTreeMap] at hRunB; dsimp only at hRunB
                      rw [hEvEB] at hRunB
                      rcases hRunNext oB hRunB with ⟨mP, hRunP⟩
                      refine ⟨mP, ?_⟩
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvS, hSw, hCN, hEvE]
                      exact hRunP
                | some e =>
                  rw [hCN] at hSafe0 hTreeMap; dsimp only [Option.map] at hSafe0 hTreeMap
                  cases hEvE : evalOpnds (D := I.Phys) ps.length nr env e.args with
                  | none => rw [hEvE] at hSafe0; exact False.elim hSafe0
                  | some eVals =>
                    have hSafeNext : SafeAllFuel p (.block fid e.to eVals s1) := by
                      intro m; have hm := hSafeTerm (m + 1)
                      simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvS, hSw, hCN, hEvE] at hm
                      exact hm
                    have hEvEB : evalOpnds (D := BytesD I) ps.length nr env (physEdgeToBytes I e).args = some eVals := by
                      dsimp [physEdgeToBytes]; rw [evalOpnds_physToBytes]; exact hEvE
                    have ⟨hSubNext, hRunNext⟩ := ihBlk hCallsK e.to eVals s1 hSafeNext
                    refine ⟨?_, ?_⟩
                    · unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep
                      dsimp only; rw [hEvSB]; dsimp only
                      change match I.Phys.key sv with | _ => _
                      rw [hSw]; dsimp only; rw [hTreeMap]; dsimp only; rw [hEvEB]; exact hSubNext
                    · intro oB hRunB
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                                 physTermToBytes, runTermStep, hEvSB] at hRunB
                      change (match I.Phys.key sv with | _ => _) = some oB at hRunB
                      rw [hSw] at hRunB; dsimp only at hRunB; rw [hTreeMap] at hRunB; dsimp only at hRunB
                      rw [hEvEB] at hRunB
                      rcases hRunNext oB hRunB with ⟨mP, hRunP⟩
                      refine ⟨mP, ?_⟩
                      simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvS, hSw, hCN, hEvE]
                      exact hRunP
          | TailCall cal args =>
            rw [hTP] at hChkTerm
            unfold checkLayoutTerm at hChkTerm
            cases cal with
            | Direct g =>
              simp only [Bool.and_eq_true] at hChkTerm
              cases hGi : callees.get g with
              | none => rw [hGi] at hChkTerm; nomatch hChkTerm.1
              | some gi =>
                have hSafe0 := hSafeTerm 1
                simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
                cases hEvP : evalOpnds (D := I.Phys) ps.length nr env args with
                | none => rw [hEvP] at hSafe0; exact False.elim hSafe0
                | some callVals =>
                  have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some callVals := by
                    rw [evalOpnds_physToBytes]; exact hEvP
                  have hSafeG : safe_req p g callVals s1 := by
                    rw [safe_req_iff_safeAllFuel]
                    intro m; have hm := hSafeTerm (m + 1)
                    simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep, hEvP] at hm
                    exact hm.2
                  rcases layout_subcall_bridge I hCoh hCallsSucc hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                  refine ⟨?_, ?_⟩
                  · unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep
                    dsimp only; rw [hEvB]; dsimp only
                    exact ⟨hReqQG, hSubQG⟩
                  · intro oB hRunB
                    simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                               physTermToBytes, runTermStep, hEvB] at hRunB
                    rcases hOutQG oB hRunB with ⟨mG, hRunPG⟩
                    exact ⟨mG, by simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvP]; exact hRunPG⟩
            | Extern eid =>
              have hSafe0 := hSafeTerm 0
              simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
              cases hEvP : evalOpnds (D := I.Phys) ps.length nr env args with
              | none => rw [hEvP] at hSafe0; exact False.elim hSafe0
              | some callVals =>
                rw [hEvP] at hSafe0; dsimp only at hSafe0
                cases hExtP : p.externs.get eid with
                | none => rw [hExtP] at hSafe0; exact False.elim hSafe0
                | some sig =>
                  rw [hExtP] at hSafe0; dsimp only at hSafe0
                  have hArOk : Nat.beq callVals.length sig.arity = true := hSafe0.1
                  have hExtQ : q.externs.get eid = some sig := by rw [← hExtEq]; exact hExtP
                  have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some callVals := by
                    rw [evalOpnds_physToBytes]; exact hEvP
                  refine ⟨by unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep; dsimp only; rw [hEvB]; trivial, ?_⟩
                  intro oB hRunB
                  refine ⟨0, ?_⟩
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                             physTermToBytes, runTermStep] at hRunB
                  rw [hEvB] at hRunB; dsimp only at hRunB
                  rw [hExtQ] at hRunB; dsimp only at hRunB
                  rw [hArOk] at hRunB; dsimp only at hRunB
                  simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep]
                  rw [hEvP]; dsimp only; rw [hExtP]; dsimp only; rw [hArOk]; dsimp only
                  have hSitesEq : (bytes_fun I fp img w).sites = fp.sites := rfl
                  rw [hSitesEq] at hRunB
                  change (match I.Phys.extCall eid callVals s1 with | _ => _) = some oB at hRunB
                  cases hES : I.Phys.extCall eid callVals s1 with
                  | Next rv s' =>
                    rw [hES] at hRunB; injection hRunB with hEq; subst hEq; rfl
                  | Trap tk =>
                    rw [hES] at hRunB; dsimp only at hRunB
                    cases hFS : findSite fp.sites { blk := bId, «at» := atIdx } with
                    | some sid => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
                    | none => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
                  | Exhausted =>
                    rw [hES] at hRunB; injection hRunB with hEq; subst hEq; rfl
                  | Stuck =>
                    rw [hES] at hRunB; injection hRunB with hEq; subst hEq; rfl
          | Return retOpnds =>
            have hSafe0 := hSafeTerm 0
            simp only [safeReqCore_succ, safeStep, safeInstsStep, hTP, safeTermStep] at hSafe0
            cases hEvR : evalOpnds (D := I.Phys) ps.length nr env retOpnds with
            | none => rw [hEvR] at hSafe0; exact False.elim hSafe0
            | some rVals =>
              have hEvRB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I retOpnds) = some rVals := by
                rw [evalOpnds_physToBytes]; exact hEvR
              refine ⟨by unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep; trivial, ?_⟩
              intro oB hRunB
              simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                         physTermToBytes, runTermStep, hEvRB] at hRunB
              injection hRunB with hEq; subst hEq
              exact ⟨0, by simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep, hEvR]; rfl⟩
          | Trap code =>
            refine ⟨by unfold subcallsInstsStep; rw [hTermB, hTP]; unfold physTermToBytes subcallsTermStep; trivial, ?_⟩
            intro oB hRunB
            simp only [run_insts, runCore_succ, runStep, runInstsStep, hTermB, hTP,
                       physTermToBytes, runTermStep] at hRunB
            injection hRunB with hEq; subst hEq
            exact ⟨0, by simp only [run_insts, runCore_succ, runStep, runInstsStep, hTP, runTermStep]; rfl⟩
        | cons hd rest ih =>
          rcases hd with ⟨instP, resTys⟩
          intro atIdx pcOff nr env s1 hSufB hSafeI hChkI
          cases instP with
          | Op opP args =>
            rcases decodeBytesInsts_head_step I seg.bytes fp w callees bId atIdx pcOff blkP.term opP args resTys rest hChkI with
              ⟨bop, sz, hDecCons, hChkRest, hStepEq⟩
            rw [hDecCons]
            rcases SafeAllFuel.step_op hSafeI with ⟨argVals, hEvP, hNotStuck, _, hNextSafe⟩
            have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some argVals := by
              rw [evalOpnds_physToBytes]; exact hEvP
            have hSufRest : ∃ preB', decodeBytesInsts I seg.bytes w blkOff blkP.body =
                preB' ++ decodeBytesInsts I seg.bytes w (pcOff + sz) rest := by
              rcases hSufB with ⟨preB, hEq⟩
              rw [hDecCons] at hEq
              exact ⟨preB ++ [(.Op bop (physOpndsToBytes I args), resTys)], by simp [hEq]⟩
            cases hStepP : I.Phys.op opP argVals s1 with
            | Stuck => exact absurd hStepP hNotStuck
            | Exhausted =>
              have hStepB : (BytesD I).op bop argVals s1 = .Exhausted := by
                rw [hStepEq]; exact hStepP
              have hStepB' : (match bop with
                  | .Normal po ins => I.execInsn po ins argVals s1
                  | .CondTrap po bi te ti => I.execCondTrap po bi te ti argVals s1
                  | .Invalid => .Stuck) = .Exhausted := hStepB
              refine ⟨?_, ?_⟩
              · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only; rw [hStepB']; trivial
              · intro oB hRunB
                rw [run_insts_cons_op, hEvB] at hRunB
                change (match (BytesD I).op bop argVals s1 with | _ => _) = some oB at hRunB
                rw [hStepB] at hRunB; injection hRunB with hEq; subst hEq
                exact ⟨0, by rw [run_insts_cons_op, hEvP]; dsimp only; rw [hStepP]; rfl⟩
            | Trap kind =>
              have hStepB : (BytesD I).op bop argVals s1 = .Trap kind := by
                rw [hStepEq]; exact hStepP
              have hStepB' : (match bop with
                  | .Normal po ins => I.execInsn po ins argVals s1
                  | .CondTrap po bi te ti => I.execCondTrap po bi te ti argVals s1
                  | .Invalid => .Stuck) = .Trap kind := hStepB
              refine ⟨?_, ?_⟩
              · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only; rw [hStepB']; trivial
              · intro oB hRunB
                rw [run_insts_cons_op, hEvB] at hRunB
                change (match (BytesD I).op bop argVals s1 with | _ => _) = some oB at hRunB
                rw [hStepB] at hRunB; dsimp only at hRunB
                have hSitesEq : (bytes_fun I fp img w).sites = fp.sites := rfl
                rw [hSitesEq] at hRunB
                refine ⟨0, ?_⟩
                rw [run_insts_cons_op, hEvP]; dsimp only; rw [hStepP]; dsimp only
                cases hFS : findSite fp.sites { blk := bId, «at» := atIdx } with
                | some sid => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
                | none => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
            | Next resVals s2 =>
              have hStepB : (BytesD I).op bop argVals s1 = .Next resVals s2 := by
                rw [hStepEq]; exact hStepP
              have hStepB' : (match bop with
                  | .Normal po ins => I.execInsn po ins argVals s1
                  | .CondTrap po bi te ti => I.execCondTrap po bi te ti argVals s1
                  | .Invalid => .Stuck) = .Next resVals s2 := hStepB
              have ⟨hBeqRes, hSafeAfter⟩ := hNextSafe resVals s2 hStepP
              have ⟨hSubR, hRunR⟩ := ih (atIdx + 1) (pcOff + sz) (nr + resVals.length)
                (bindResults (D := I.Phys) d (ps.length + nr) resVals env) s2
                hSufRest hSafeAfter hChkRest
              refine ⟨?_, ?_⟩
              · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                rw [hStepB']; dsimp only; rw [hBeqRes]; dsimp only
                rw [bindResults_physToBytes]; exact hSubR
              · intro oB hRunB
                rw [run_insts_cons_op, hEvB] at hRunB
                change (match (BytesD I).op bop argVals s1 with | _ => _) = some oB at hRunB
                rw [hStepB] at hRunB; dsimp only at hRunB
                rw [hBeqRes] at hRunB; dsimp only at hRunB
                rw [bindResults_physToBytes] at hRunB
                rcases hRunR oB hRunB with ⟨mI, hRunPI⟩
                refine ⟨mI, ?_⟩
                rw [run_insts_cons_op, hEvP]; dsimp only
                rw [hStepP]; dsimp only; rw [hBeqRes]; exact hRunPI
          | Call cal args =>
            rw [checkLayoutInsts_cons] at hChkI
            unfold decodeBytesInsts
            cases hDec : I.decode seg.bytes (w.codeOff + pcOff) with
            | none => rw [hDec] at hChkI; nomatch hChkI
            | some pr =>
              rcases pr with ⟨insn, sz⟩
              rw [hDec] at hChkI; simp only [Bool.and_eq_true] at hChkI
              rcases hChkI with ⟨⟨_, hCallOk⟩, hChkRest⟩
              cases cal with
              | Direct g =>
                rcases hCallOk with ⟨hGiSome, hIsCall⟩
                dsimp only at hGiSome
                simp only [hIsCall, ↓reduceIte]
                cases hGi : callees.get g with
                | none => rw [hGi] at hGiSome; nomatch hGiSome
                | some gi =>
                  rcases SafeAllFuel.step_call_direct hSafeI with ⟨argVals, hEvP, hSafeG, hAfterCall⟩
                  have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some argVals := by
                    rw [evalOpnds_physToBytes]; exact hEvP
                  rcases layout_subcall_bridge I hCoh hCallsSucc hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
                  have hSufRest : ∃ preB', decodeBytesInsts I seg.bytes w blkOff blkP.body =
                      preB' ++ decodeBytesInsts I seg.bytes w (pcOff + sz) rest := by
                    rcases hSufB with ⟨preB, hEq⟩
                    rw [decodeBytesInsts, hDec] at hEq
                    simp only [hIsCall, ↓reduceIte] at hEq
                    exact ⟨preB ++ [(.Call (.Direct g) (physOpndsToBytes I args), resTys)], by simp [hEq]⟩
                  have afterRet :
                      ∀ (resVals : List I.Phys.Val) (s2 : I.Phys.St),
                        run_fun q k' g argVals s1 = some (.Ret resVals s2) →
                        Nat.beq resVals.length resTys.length = true ∧
                        subcallsInstsStep q (progReq q) (runCore q k') (subcallsReqCore q (progReq q) k')
                          fid (bytes_fun I fp img w) bId blkB (atIdx + 1) ps.length (nr + resVals.length) d
                          (bindResults (D := BytesD I) d (ps.length + nr) resVals env)
                          (decodeBytesInsts I seg.bytes w (pcOff + sz) rest) s2 ∧
                        ∀ oB : Out (BytesD I),
                          run_insts q (k' + 1) fid (bytes_fun I fp img w) bId blkB (atIdx + 1) ps.length
                            (nr + resVals.length) d (bindResults (D := BytesD I) d (ps.length + nr) resVals env)
                            (decodeBytesInsts I seg.bytes w (pcOff + sz) rest) s2 = some oB →
                          ∃ mI : Nat,
                            run_insts p (mI + 1) fid fp bId blkP atIdx ps.length nr d env
                              ((.Call (.Direct g) args, resTys) :: rest) s1 = some (bytesOutToPhys I oB) := by
                    intro resVals s2 hRunQG
                    rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                    have ⟨hBeqRes, hSafeAfter⟩ := hAfterCall mG resVals s2 hRunPG
                    have ⟨hSubR, hRunR⟩ := ih (atIdx + 1) (pcOff + sz) (nr + resVals.length)
                      (bindResults (D := I.Phys) d (ps.length + nr) resVals env) s2
                      hSufRest hSafeAfter hChkRest
                    rw [← bindResults_physToBytes] at hSubR hRunR
                    refine ⟨hBeqRes, hSubR, ?_⟩
                    intro oB hRunRestB
                    rcases hRunR oB hRunRestB with ⟨mI, hRunRestP⟩
                    refine ⟨max mG mI, ?_⟩
                    have hRunPG' : run_fun p (max mG mI) g argVals s1 = some (.Ret resVals s2) :=
                      runCore_mono (D := I.Phys) (p := p) (Nat.le_max_left mG mI) _ hRunPG
                    have hRunRestP' := runCore_mono (D := I.Phys) (p := p) (Nat.succ_le_succ (Nat.le_max_right mG mI)) _ hRunRestP
                    rw [run_insts_cons_call_direct, hEvP]; dsimp only
                    rw [hRunPG']; dsimp only; rw [hBeqRes]; dsimp only
                    rw [bindResults_physToBytes] at hRunRestP'
                    unfold run_insts; exact hRunRestP'
                  refine ⟨?_, ?_⟩
                  · simp only [subcallsInstsStep, hEvB]
                    refine ⟨hReqQG, hSubQG, ?_⟩
                    cases hCallQ : runCore q k' (.fun_ g argVals s1) with
                    | none => trivial
                    | some cOut =>
                      cases cOut with
                      | Ret resVals s2 =>
                        have ⟨hBeqRes, hSubR, _⟩ := afterRet resVals s2 hCallQ
                        dsimp only; rw [hBeqRes]; exact hSubR
                      | _ => trivial
                  · intro oB hRunB
                    rw [run_insts_cons_call_direct, hEvB] at hRunB; dsimp only at hRunB
                    cases hCallQ : run_fun q k' g argVals s1 with
                    | none => rw [hCallQ] at hRunB; nomatch hRunB
                    | some cOut =>
                      rw [hCallQ] at hRunB
                      cases cOut with
                      | Ret resVals s2 =>
                        have ⟨hBeqRes, _, hRunR⟩ := afterRet resVals s2 hCallQ
                        dsimp only at hRunB; rw [hBeqRes] at hRunB
                        exact hRunR oB hRunB
                      | Trapped code =>
                        injection hRunB with hEq; subst hEq
                        rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                        exact ⟨mG, by rw [run_insts_cons_call_direct, hEvP]; dsimp only; rw [hRunPG]; rfl⟩
                      | Exhausted =>
                        injection hRunB with hEq; subst hEq
                        rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                        exact ⟨mG, by rw [run_insts_cons_call_direct, hEvP]; dsimp only; rw [hRunPG]; rfl⟩
                      | Stuck =>
                        rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                        exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
              | Extern eid =>
                rcases hCallOk with ⟨_, hCallOk⟩
                simp only [hCallOk, ↓reduceIte]
                have hSafe0 := hSafeI 0
                simp only [safeReqCore_succ, safeStep, safeInstsStep] at hSafe0
                cases hEvP : evalOpnds (D := I.Phys) ps.length nr env args with
                | none => rw [hEvP] at hSafe0; exact False.elim hSafe0
                | some argVals =>
                  rw [hEvP] at hSafe0; dsimp only at hSafe0
                  cases hExtP : p.externs.get eid with
                  | none => rw [hExtP] at hSafe0; exact False.elim hSafe0
                  | some sig =>
                    rw [hExtP] at hSafe0; dsimp only at hSafe0
                    have hExtQ : q.externs.get eid = some sig := by rw [← hExtEq]; exact hExtP
                    have hArOk : Nat.beq argVals.length sig.arity = true := hSafe0.1
                    have hNotStuckExt := hSafe0.2
                    have hEvB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some argVals := by
                      rw [evalOpnds_physToBytes]; exact hEvP
                    have hSufRest : ∃ preB', decodeBytesInsts I seg.bytes w blkOff blkP.body =
                        preB' ++ decodeBytesInsts I seg.bytes w (pcOff + sz) rest := by
                      rcases hSufB with ⟨preB, hEq⟩
                      rw [decodeBytesInsts, hDec] at hEq
                      simp only [hCallOk, ↓reduceIte] at hEq
                      exact ⟨preB ++ [(.Call (.Extern eid) (physOpndsToBytes I args), resTys)], by simp [hEq]⟩
                    cases hExtStep : I.Phys.extCall eid argVals s1 with
                    | Stuck =>
                      rw [hExtStep] at hNotStuckExt; exact False.elim hNotStuckExt
                    | Exhausted =>
                      refine ⟨?_, ?_⟩
                      · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                        rw [hExtQ]; dsimp only; rw [hArOk]; dsimp only
                        change match I.Phys.extCall eid argVals s1 with | _ => _
                        rw [hExtStep]; trivial
                      · intro oB hRunB
                        rw [run_insts_cons_call_extern, hEvB] at hRunB; dsimp only at hRunB
                        rw [hExtQ] at hRunB; dsimp only at hRunB; rw [hArOk] at hRunB; dsimp only at hRunB
                        change (match I.Phys.extCall eid argVals s1 with | _ => _) = some oB at hRunB
                        rw [hExtStep] at hRunB; injection hRunB with hEq; subst hEq
                        refine ⟨0, ?_⟩
                        rw [run_insts_cons_call_extern, hEvP]; dsimp only
                        rw [hExtP]; dsimp only; rw [hArOk]; dsimp only; rw [hExtStep]; rfl
                    | Trap kind =>
                      refine ⟨?_, ?_⟩
                      · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                        rw [hExtQ]; dsimp only; rw [hArOk]; dsimp only
                        change match I.Phys.extCall eid argVals s1 with | _ => _
                        rw [hExtStep]; trivial
                      · intro oB hRunB
                        rw [run_insts_cons_call_extern, hEvB] at hRunB; dsimp only at hRunB
                        rw [hExtQ] at hRunB; dsimp only at hRunB; rw [hArOk] at hRunB; dsimp only at hRunB
                        change (match I.Phys.extCall eid argVals s1 with | _ => _) = some oB at hRunB
                        rw [hExtStep] at hRunB; dsimp only at hRunB
                        have hSitesEq : (bytes_fun I fp img w).sites = fp.sites := rfl
                        rw [hSitesEq] at hRunB
                        refine ⟨0, ?_⟩
                        rw [run_insts_cons_call_extern, hEvP]; dsimp only
                        rw [hExtP]; dsimp only; rw [hArOk]; dsimp only; rw [hExtStep]; dsimp only
                        cases hFS : findSite fp.sites { blk := bId, «at» := atIdx } with
                        | some sid => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
                        | none => rw [hFS] at hRunB; injection hRunB with hEq; subst hEq; rfl
                    | Next resVals s2 =>
                      rw [hExtStep] at hNotStuckExt
                      have hBeqRes : Nat.beq resVals.length resTys.length = true := hNotStuckExt.1
                      have hSafeAfter : SafeAllFuel p (.insts fid fp bId blkP (atIdx + 1) ps.length
                          (nr + resVals.length) d (bindResults (D := I.Phys) d (ps.length + nr) resVals env) rest s2) := by
                        intro m; have hm := hSafeI m
                        simp only [safeReqCore_succ, safeStep, safeInstsStep, hEvP, hExtP, hArOk, hExtStep] at hm
                        exact hm.2.2
                      have ⟨hSubR, hRunR⟩ := ih (atIdx + 1) (pcOff + sz) (nr + resVals.length)
                        (bindResults (D := I.Phys) d (ps.length + nr) resVals env) s2
                        hSufRest hSafeAfter hChkRest
                      refine ⟨?_, ?_⟩
                      · unfold subcallsInstsStep; dsimp only; rw [hEvB]; dsimp only
                        rw [hExtQ]; dsimp only; rw [hArOk]; dsimp only
                        change match I.Phys.extCall eid argVals s1 with | _ => _
                        rw [hExtStep]; dsimp only; rw [hBeqRes]; dsimp only
                        rw [bindResults_physToBytes]; exact hSubR
                      · intro oB hRunB
                        rw [run_insts_cons_call_extern, hEvB] at hRunB; dsimp only at hRunB
                        rw [hExtQ] at hRunB; dsimp only at hRunB; rw [hArOk] at hRunB; dsimp only at hRunB
                        change (match I.Phys.extCall eid argVals s1 with | _ => _) = some oB at hRunB
                        rw [hExtStep] at hRunB; dsimp only at hRunB; rw [hBeqRes] at hRunB; dsimp only at hRunB
                        rw [bindResults_physToBytes] at hRunB
                        rcases hRunR oB hRunB with ⟨mI, hRunRestP⟩
                        refine ⟨mI, ?_⟩
                        rw [run_insts_cons_call_extern, hEvP]; dsimp only
                        rw [hExtP]; dsimp only; rw [hArOk]; dsimp only; rw [hExtStep]; dsimp only; rw [hBeqRes]
                        exact hRunRestP
          | CallInd fnOp args =>
            rw [checkLayoutInsts_cons] at hChkI
            unfold decodeBytesInsts
            cases hDec : I.decode seg.bytes (w.codeOff + pcOff) with
            | none => rw [hDec] at hChkI; nomatch hChkI
            | some pr =>
              rcases pr with ⟨insn, sz⟩
              rw [hDec] at hChkI; simp only [Bool.and_eq_true] at hChkI
              rcases hChkI with ⟨⟨_, hIndOk⟩, hChkRest⟩
              simp only [hIndOk, ↓reduceIte]
              have hHasIndB : funHasCallInd (bytes_fun I fp img w) = true := by
                unfold funHasCallInd; rw [hFbEq]; dsimp only
                have hRemHas : instsHaveCallInd (decodeBytesInsts I seg.bytes w pcOff ((.CallInd fnOp args, resTys) :: rest)) = true := by
                  unfold decodeBytesInsts; rw [hDec]; simp [hIndOk, instsHaveCallInd]
                rcases hSufB with ⟨preB, hEqSuf⟩
                have hSplit' : decodeBytesInsts I seg.bytes w (match w.blkOffsets.get bId with | some off => off | none => w.codeLen) blkP.body =
                    preB ++ decodeBytesInsts I seg.bytes w pcOff ((.CallInd fnOp args, resTys) :: rest) := by
                  rw [hBO]; exact hEqSuf
                exact fb_has_callInd_of_insts I seg.bytes fp w bId pcOff blkP hGetBlkP hSplit' hRemHas
              rcases SafeAllFuel.step_call_ind hSafeI with
                ⟨fnVal, argVals, g, hEvFnP, hEvArgsP, hFnTgt, hSafeG, hAfterCall⟩
              rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p g argVals s1).mp hSafeG) with
                ⟨ga, hGetGa, _, _, _⟩
              rcases hIndCov hHasIndB g ga hGetGa with ⟨gi, hGi⟩
              have hEvFnB : evalOpnd (D := BytesD I) ps.length nr env (physOpndToBytes I fnOp) = some fnVal := by
                rw [evalOpnd_physToBytes]; exact hEvFnP
              have hEvArgsB : evalOpnds (D := BytesD I) ps.length nr env (physOpndsToBytes I args) = some argVals := by
                rw [evalOpnds_physToBytes]; exact hEvArgsP
              rcases layout_subcall_bridge I hCoh hCallsSucc hGi hSafeG with ⟨hReqQG, hSubQG, hOutQG⟩
              have hSufRest : ∃ preB', decodeBytesInsts I seg.bytes w blkOff blkP.body =
                  preB' ++ decodeBytesInsts I seg.bytes w (pcOff + sz) rest := by
                rcases hSufB with ⟨preB, hEq⟩
                rw [decodeBytesInsts, hDec] at hEq
                simp only [hIndOk, ↓reduceIte] at hEq
                exact ⟨preB ++ [(.CallInd (physOpndToBytes I fnOp) (physOpndsToBytes I args), resTys)], by simp [hEq]⟩
              have afterRet :
                  ∀ (resVals : List I.Phys.Val) (s2 : I.Phys.St),
                    run_fun q k' g argVals s1 = some (.Ret resVals s2) →
                    Nat.beq resVals.length resTys.length = true ∧
                    subcallsInstsStep q (progReq q) (runCore q k') (subcallsReqCore q (progReq q) k')
                      fid (bytes_fun I fp img w) bId blkB (atIdx + 1) ps.length (nr + resVals.length) d
                      (bindResults (D := BytesD I) d (ps.length + nr) resVals env)
                      (decodeBytesInsts I seg.bytes w (pcOff + sz) rest) s2 ∧
                    ∀ oB : Out (BytesD I),
                      run_insts q (k' + 1) fid (bytes_fun I fp img w) bId blkB (atIdx + 1) ps.length
                        (nr + resVals.length) d (bindResults (D := BytesD I) d (ps.length + nr) resVals env)
                        (decodeBytesInsts I seg.bytes w (pcOff + sz) rest) s2 = some oB →
                      ∃ mI : Nat,
                        run_insts p (mI + 1) fid fp bId blkP atIdx ps.length nr d env
                          ((.CallInd fnOp args, resTys) :: rest) s1 = some (bytesOutToPhys I oB) := by
                intro resVals s2 hRunQG
                rcases hOutQG (.Ret resVals s2) hRunQG with ⟨mG, hRunPG⟩
                have ⟨hBeqRes, hSafeAfter⟩ := hAfterCall mG resVals s2 hRunPG
                have ⟨hSubR, hRunR⟩ := ih (atIdx + 1) (pcOff + sz) (nr + resVals.length)
                  (bindResults (D := I.Phys) d (ps.length + nr) resVals env) s2
                  hSufRest hSafeAfter hChkRest
                rw [← bindResults_physToBytes] at hSubR hRunR
                refine ⟨hBeqRes, hSubR, ?_⟩
                intro oB hRunRestB
                rcases hRunR oB hRunRestB with ⟨mI, hRunRestP⟩
                refine ⟨max mG mI, ?_⟩
                have hRunPG' : run_fun p (max mG mI) g argVals s1 = some (.Ret resVals s2) :=
                  runCore_mono (D := I.Phys) (p := p) (Nat.le_max_left mG mI) _ hRunPG
                have hRunRestP' := runCore_mono (D := I.Phys) (p := p) (Nat.succ_le_succ (Nat.le_max_right mG mI)) _ hRunRestP
                rw [run_insts_cons_call_ind, hEvFnP, hEvArgsP]; dsimp only
                rw [hFnTgt]; dsimp only; rw [hRunPG']; dsimp only; rw [hBeqRes]; dsimp only
                rw [bindResults_physToBytes] at hRunRestP'
                unfold run_insts; exact hRunRestP'
              refine ⟨?_, ?_⟩
              · simp only [subcallsInstsStep, hEvFnB, hEvArgsB]
                change match I.Phys.fnTarget fnVal with | _ => _
                rw [hFnTgt]; dsimp only
                refine ⟨hReqQG, hSubQG, ?_⟩
                cases hCallQ : runCore q k' (.fun_ g argVals s1) with
                | none => trivial
                | some cOut =>
                  cases cOut with
                  | Ret resVals s2 =>
                    have ⟨hBeqRes, hSubR, _⟩ := afterRet resVals s2 hCallQ
                    dsimp only; rw [hBeqRes]; exact hSubR
                  | _ => trivial
              · intro oB hRunB
                rw [run_insts_cons_call_ind, hEvFnB, hEvArgsB] at hRunB
                change (match I.Phys.fnTarget fnVal with | _ => _) = some oB at hRunB
                rw [hFnTgt] at hRunB; dsimp only at hRunB
                cases hCallQ : run_fun q k' g argVals s1 with
                | none => rw [hCallQ] at hRunB; nomatch hRunB
                | some cOut =>
                  rw [hCallQ] at hRunB
                  cases cOut with
                  | Ret resVals s2 =>
                    have ⟨hBeqRes, _, hRunR⟩ := afterRet resVals s2 hCallQ
                    dsimp only at hRunB; rw [hBeqRes] at hRunB
                    exact hRunR oB hRunB
                  | Trapped code =>
                    injection hRunB with hEq; subst hEq
                    rcases hOutQG (.Trapped code) hCallQ with ⟨mG, hRunPG⟩
                    exact ⟨mG, by rw [run_insts_cons_call_ind, hEvFnP, hEvArgsP]; dsimp only; rw [hFnTgt]; dsimp only; rw [hRunPG]; rfl⟩
                  | Exhausted =>
                    injection hRunB with hEq; subst hEq
                    rcases hOutQG .Exhausted hCallQ with ⟨mG, hRunPG⟩
                    exact ⟨mG, by rw [run_insts_cons_call_ind, hEvFnP, hEvArgsP]; dsimp only; rw [hFnTgt]; dsimp only; rw [hRunPG]; rfl⟩
                  | Stuck =>
                    rcases hOutQG .Stuck hCallQ with ⟨mG, hRunPG⟩
                    exact False.elim (safe_req_not_stuck hSafeG mG hRunPG)
      have ⟨hSub0, hRun0⟩ := instSim blkP.body 0 blkOff 0 (Radix.ofListDepth d ps) st
        ⟨[], rfl⟩ hSafeInsts0 hBlkChk.2
      have hBeqPsB : Nat.beq ps.length blkB.params.length = true := by rw [hParamsB]; exact hBeqPs
      refine ⟨?_, ?_⟩
      · rw [subcallsReqCore_succ]; unfold subcallsStep; dsimp only; rw [hGetFb]; dsimp only
        unfold enterBlockSubcallsStep; rw [hGetBlkB]; dsimp only
        rw [hBeqPsB]; dsimp only
        rw [hDepthEq, hBodyB]
        exact hSub0
      · intro oB hRunBlkB
        rw [run_block_succ, hGetFb] at hRunBlkB; dsimp only at hRunBlkB
        rw [hGetBlkB] at hRunBlkB; dsimp only at hRunBlkB
        rw [hBeqPsB] at hRunBlkB; dsimp only at hRunBlkB
        rw [hDepthEq, hBodyB] at hRunBlkB
        rcases hRun0 oB hRunBlkB with ⟨mI, hRunInstsP⟩
        refine ⟨mI + 1, ?_⟩
        rw [run_block_succ, hGetFp]; dsimp only
        rw [hGetBlkP]; dsimp only; rw [hBeqPs]; exact hRunInstsP
  -- Wrap `blockSim` at `fp.entry` to deliver `refines_at_upto p q (iface_rel fi) fid n`:
  intro a s b t hInit hSafeA
  rcases hInit with ⟨absArgs, tr, _, _, hEntryA, hEntryB⟩
  rcases hCoh.entry_eq fi fid a b s t absArgs tr hEntryA hEntryB with ⟨hAB, hST⟩
  subst hAB; subst hST
  rcases SafeAllFuel.step_fun ((safe_req_iff_safeAllFuel p fid a s).mp hSafeA) with
    ⟨fp2, hGetFp2, hBeqAr, _, hSafeEntry⟩
  rw [hGetFp] at hGetFp2; injection hGetFp2 with hEqFp; subst hEqFp
  have hArB : (bytes_fun I fp img w).arity = fp.arity := rfl
  have hEntryB_id : (bytes_fun I fp img w).entry = fp.entry := rfl
  refine ⟨?_, ?_⟩
  · intro _
    unfold subcalls_req_upto
    cases n with
    | zero => trivial
    | succ n' =>
      have ⟨hSubBlk, _⟩ := blockSim (n' + 1) hCalls fp.entry a s hSafeEntry
      rw [subcallsReqCore_succ]; unfold subcallsStep; dsimp only [iface_rel]; rw [hGetFb]; dsimp only
      rw [hArB, hBeqAr]; dsimp only
      rw [subcallsReqCore_succ] at hSubBlk; unfold subcallsStep at hSubBlk; dsimp only at hSubBlk
      rw [hGetFb] at hSubBlk; dsimp only at hSubBlk
      rw [hEntryB_id]; exact hSubBlk
  · intro k hkn oB hRunFunB
    cases k with
    | zero => nomatch hRunFunB
    | succ k' =>
      have hCallsK := calls_refine_anti hkn hCalls
      have ⟨_, hRunBlk⟩ := blockSim (k' + 1) hCallsK fp.entry a s hSafeEntry
      change run_fun q (k' + 1) fid a s = some oB at hRunFunB
      rw [run_fun_succ, hGetFb] at hRunFunB; dsimp only at hRunFunB
      rw [hArB, hBeqAr] at hRunFunB; dsimp only at hRunFunB
      rw [hEntryB_id] at hRunFunB
      rcases hRunBlk oB hRunFunB with ⟨mP, hRunBlkP⟩
      have hRunFunP : run_fun p mP fid a s = some (bytesOutToPhys I oB) := by
        cases mP with
        | zero => nomatch hRunBlkP
        | succ m' =>
          rw [run_fun_succ, hGetFp]; dsimp only; rw [hBeqAr]; exact hRunBlkP
      refine ⟨mP, bytesOutToPhys I oB, hRunFunP, ?_⟩
      dsimp only [iface_rel, bytesOutToPhys]
      cases oB with
      | Ret rB s' =>
        rcases hCoh.realize_ret fi fid a s absArgs tr rB s' p fp mP hGetFp hMatchP hEntryA hRunFunP with
          ⟨absRet, tr', hLenRet, hRetRepr⟩
        exact ⟨absRet, tr', hLenRet, hRetRepr, hRetRepr⟩
      | Trapped _ => rfl
      | Exhausted => trivial
      | Stuck =>
        exact False.elim (safe_req_not_stuck hSafeA mP hRunFunP)

/-- Package a verified `layout_check` directly into a `FunCert I.Phys (BytesD I)`
    (`certify_bytes<I>`), ready for `refines_link`. -/
def layoutToFunCert (I : Isa) (hCoh : PhysBoundaryCoherent I)
    (fp : Fun I.Phys) (img : Image) (w : LayoutWitness)
    (fi : MachIface) (callees : Tree FunId MachIface)
    (hMatchP : I.physBoundary.specMatchesIface fp fi)
    (hMatchB : (bytesDialectBoundary I).specMatchesIface (bytes_fun I fp img w) fi)
    (hCheck : layout_check I fp img w callees = true) :
    FunCert I.Phys (BytesD I) where
  fa          := fp
  fb          := bytes_fun I fp img w
  iface       := fi
  callees     := callees
  src_matches := hMatchP
  tgt_matches := hMatchB
  sound       := fun n => layout_sound I hCoh fp img w fi callees n hMatchP hCheck

/-- Lift an entire `Prog I.Phys` to `Prog (BytesD I)` by decoding every function's layout witness from `img`. -/
def decodeBytesFunTree (I : Isa) (img : Image) (witnesses : Tree FunId LayoutWitness) :
    Tree FunId (Fun I.Phys) → Tree FunId (Fun (BytesD I))
  | .leaf => .leaf
  | .node l fid fp r =>
    let fb :=
      match witnesses.get fid with
      | some w => bytes_fun I fp img w
      | none   => { arity := fp.arity, entry := fp.entry, blocks := .leaf, sites := fp.sites, spec := fp.spec }
    .node (decodeBytesFunTree I img witnesses l) fid fb (decodeBytesFunTree I img witnesses r)

def bytes_prog (I : Isa) (p : Prog I.Phys) (img : Image) (witnesses : Tree FunId LayoutWitness) :
    Prog (BytesD I) :=
  { funs    := decodeBytesFunTree I img witnesses p.funs
    externs := p.externs }

theorem get_decodeBytesFunTree (I : Isa) (img : Image) (witnesses : Tree FunId LayoutWitness) (fid : FunId) :
    ∀ (t : Tree FunId (Fun I.Phys)),
      (decodeBytesFunTree I img witnesses t).get fid =
      match t.get fid with
      | none => none
      | some fp =>
        some (match witnesses.get fid with
              | some w => bytes_fun I fp img w
              | none   => { arity := fp.arity, entry := fp.entry, blocks := .leaf, sites := fp.sites, spec := fp.spec })
  | .leaf => rfl
  | .node l k fp r => by
    simp only [decodeBytesFunTree, Tree.get, Tree.getBy]
    cases hEq : KeyOrd.eq fid k with
    | true =>
      have hk : fid = k := FunId.eq_of_beq hEq
      subst hk; rfl
    | false =>
      cases KeyOrd.lt fid k with
      | true => exact get_decodeBytesFunTree I img witnesses fid l
      | false => exact get_decodeBytesFunTree I img witnesses fid r

/-- Whole-program `layout_check` over all functions in `p : Prog I.Phys`. -/
def layout_check_prog (I : Isa) (p : Prog I.Phys) (img : Image)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness) : Bool :=
  ifaces.all (fun f _ => (p.funs.get f).isSome) &&
  p.funs.all (fun f fp =>
    match ifaces.get f, witnesses.get f with
    | some _, some w => FunId.beq w.fid f && layout_check I fp img w ifaces
    | _, _ => false)

/-- Whole-program `layout_prog_sound`: per-function `layout_check` certificates link via
    `refines_link` into `refines_bwd p (bytes_prog I p img witnesses) (iface_rel_prog ifaces)`. -/
theorem layout_prog_sound (I : Isa) (hCoh : PhysBoundaryCoherent I)
    (p : Prog I.Phys) (img : Image)
    (ifaces : Tree FunId MachIface) (witnesses : Tree FunId LayoutWitness)
    (hCheck : layout_check_prog I p img ifaces witnesses = true)
    (hMatch : ∀ f fp fi, p.funs.get f = some fp → ifaces.get f = some fi →
      I.physBoundary.specMatchesIface fp fi ∧
      (bytesDialectBoundary I).specMatchesIface
        { arity := fp.arity, entry := fp.entry, blocks := .leaf, sites := fp.sites, spec := fp.spec } fi) :
    refines_bwd p (bytes_prog I p img witnesses)
      (iface_rel_prog (A := I.Phys) (B := BytesD I) ifaces) := by
  unfold layout_check_prog at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨hIfSome, hFunsOk⟩
  rw [refines_bwd_iff_forall_upto]
  have hAt :
      ∀ (bound n : Nat), n ≤ bound →
        ∀ (f : FunId) (fi : MachIface),
          ifaces.get f = some fi →
          refines_at_upto p (bytes_prog I p img witnesses)
            (iface_rel (A := I.Phys) (B := BytesD I) fi) f n := by
    intro bound
    induction bound with
    | zero =>
      intro n hle f fi hIf
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle; subst hn0
      have hIsSome := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hIfSome hIf
      cases hFp : p.funs.get f with
      | none => rw [hFp] at hIsSome; nomatch hIsSome
      | some fp =>
        have hFOk := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hFunsOk hFp
        rw [hIf] at hFOk
        cases hW : witnesses.get f with
        | none => rw [hW] at hFOk; nomatch hFOk
        | some w =>
          rw [hW] at hFOk; simp only [Bool.and_eq_true] at hFOk
          have hGetB : (bytes_prog I p img witnesses).funs.get f = some (bytes_fun I fp img w) := by
            unfold bytes_prog; dsimp only; rw [get_decodeBytesFunTree, hFp, hW]
          have hCalls0 : calls_refine p (bytes_prog I p img witnesses) ifaces 0 := by
            intro g gi hGi
            refine ⟨fun ga hGa => (hMatch g ga gi hGa hGi).1, ?_, fun _ hk => nomatch hk⟩
            intro gb hGb
            unfold bytes_prog at hGb; dsimp only at hGb
            rw [get_decodeBytesFunTree] at hGb
            cases hGa : p.funs.get g with
            | none => rw [hGa] at hGb; nomatch hGb
            | some ga =>
              rw [hGa] at hGb; injection hGb with hEqGb; subst hEqGb
              cases witnesses.get g <;> exact (hMatch g ga gi hGa hGi).2
          have hInd : funHasCallInd (bytes_fun I fp img w) = true →
              ∀ g ga, p.funs.get g = some ga → ∃ gi, ifaces.get g = some gi := by
            intro _ g ga hGa
            have hGOk := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hFunsOk hGa
            cases hGi : ifaces.get g with
            | none => rw [hGi] at hGOk; nomatch hGOk
            | some gi => exact ⟨gi, rfl⟩
          exact layout_sound I hCoh fp img w fi ifaces 0 (hMatch f fp fi hFp hIf).1 hFOk.2
            p (bytes_prog I p img witnesses) f hFp hGetB rfl hCalls0 hInd
    | succ bound ih =>
      intro n hle f fi hIf
      cases Nat.eq_or_lt_of_le hle with
      | inr hlt => exact ih n (Nat.le_of_lt_succ hlt) f fi hIf
      | inl hEq =>
        subst hEq
        have hIsSome := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hIfSome hIf
        cases hFp : p.funs.get f with
        | none => rw [hFp] at hIsSome; nomatch hIsSome
        | some fp =>
          have hFOk := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hFunsOk hFp
          rw [hIf] at hFOk
          cases hW : witnesses.get f with
          | none => rw [hW] at hFOk; nomatch hFOk
          | some w =>
            rw [hW] at hFOk; simp only [Bool.and_eq_true] at hFOk
            have hGetB : (bytes_prog I p img witnesses).funs.get f = some (bytes_fun I fp img w) := by
              unfold bytes_prog; dsimp only; rw [get_decodeBytesFunTree, hFp, hW]
            have hCalls : calls_refine p (bytes_prog I p img witnesses) ifaces (bound + 1) := by
              intro g gi hGi
              refine ⟨fun ga hGa => (hMatch g ga gi hGa hGi).1, ?_, ?_⟩
              · intro gb hGb
                unfold bytes_prog at hGb; dsimp only at hGb
                rw [get_decodeBytesFunTree] at hGb
                cases hGa : p.funs.get g with
                | none => rw [hGa] at hGb; nomatch hGb
                | some ga =>
                  rw [hGa] at hGb; injection hGb with hEqGb; subst hEqGb
                  cases witnesses.get g <;> exact (hMatch g ga gi hGa hGi).2
              · intro k hk
                exact ih k (Nat.le_of_lt_succ hk) g gi hGi
            have hInd : funHasCallInd (bytes_fun I fp img w) = true →
                ∀ g ga, p.funs.get g = some ga → ∃ gi, ifaces.get g = some gi := by
              intro _ g ga hGa
              have hGOk := Tree.all_of_getBy (fun _ _ h => FunId.eq_of_beq h) hFunsOk hGa
              cases hGi : ifaces.get g with
              | none => rw [hGi] at hGOk; nomatch hGOk
              | some gi => exact ⟨gi, rfl⟩
            exact layout_sound I hCoh fp img w fi ifaces (bound + 1) (hMatch f fp fi hFp hIf).1 hFOk.2
              p (bytes_prog I p img witnesses) f hFp hGetB rfl hCalls hInd
  intro n f a s b t ⟨fi, hIf, hInit⟩ hSafe
  have hRes := hAt n n (Nat.le_refl n) f fi hIf a s b t hInit hSafe
  refine ⟨hRes.1, ?_⟩
  intro k hkn oB hRun
  rcases hRes.2 k hkn oB hRun with ⟨m, oA, hRunP, hOut⟩
  refine ⟨m, oA, hRunP, ?_⟩
  dsimp only [iface_rel_prog]; rw [hIf]; exact hOut

end
end Pcb
