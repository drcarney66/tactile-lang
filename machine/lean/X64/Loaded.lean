/- The hypotheses of `check_sound` hold of a loaded image: it is not vacuous.

   `memInv_load_at` discharges the memory invariant from a decidable check on the image, for a
   function anywhere in the code segment. `add3_runs` and `sum_runs` instantiate the whole
   theorem for two accepted certificates, and `add3_mid_runs` for a function that other code
   follows in its segment. `sum_returns` reads the machine's answer off the Core0 run on
   `[10, 20, 30, 40]`. -/
import machine.lean.X64.Load
import machine.lean.X64.Sound
import machine.lean.X64.Examples

namespace X64
open X64.Chk (MemInv RegionOK Region)

/-- Code segment first, and nothing else in `[sp - F, sp + 8)`. -/
def Image.ok (img : Image) (F : Nat) : Bool :=
  match img.segs with
  | code :: _ =>
    code.perm == Perm.rx && Nat.beq code.memsz code.bytes.length &&
    code.bytes.all (fun b => Nat.blt b 256) &&
    Nat.ble F img.sp && Nat.ble F img.stack && Nat.blt (img.sp + 8) two64 &&
    Nat.blt (code.vaddr + code.memsz) two64 &&
    img.segs.all (fun g => Nat.ble (g.vaddr + g.memsz) (img.sp - F) || Nat.ble (img.sp + 8) g.vaddr)
  | [] => false

/-- Byte `k` of the little-endian 32-bit words `ws`. -/
def wordByte (ws : List Nat) (k : Nat) : Nat := ws.getD (k / 4) 0 / 256 ^ (k % 4) % 256

/-- The words of `g` are in readable segments, outside the code.  With `Image.ok`, which keeps
    segments off the stack, this is what a data region has to satisfy. -/
def Image.regionOk (img : Image) (code : Segment) (g : Region) : Bool :=
  Nat.ble (g.ptr + 4 * g.words.length) two64 && g.words.all (fun w => Nat.blt w two32) &&
  (List.range (4 * g.words.length)).all (fun k =>
    !code.has (g.ptr + k) && (segAt img.segs (g.ptr + k)).isSome &&
    (img.permAt (g.ptr + k)).readable &&
    Nat.beq (img.valAt (g.ptr + k) % 256) (wordByte g.words k))

theorem segAt_none_of_disjoint {lo hi a : Nat} (ha : lo ≤ a) (ha' : a < hi) :
    ∀ {gs : List Segment},
      gs.all (fun g => Nat.ble (g.vaddr + g.memsz) lo || Nat.ble hi g.vaddr) = true →
      segAt gs a = none := by
  intro gs
  induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    have hno : g.has a = false := by
      cases hh : g.has a with
      | false => rfl
      | true =>
        simp only [Segment.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hh
        rcases h.1 with d | d <;> omega
    simp only [segAt, hno, Bool.cond_false]
    exact ih h.2

theorem loadLE_zero (m : Mem) (a n : Nat) (h : ∀ x, a ≤ x → x < a + n → m.val x = 0) :
    loadLE m a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h a (Nat.le_refl a) (by omega)
    have h1 := ih (a + 1) (fun x hx hx' => h x (by omega) (by omega))
    simp only [loadLE, h0, h1]

theorem getD_lt_of_all {l : List Nat} (h : l.all (fun b => Nat.blt b 256) = true) (i : Nat) :
    l.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact (by decide : 0 < 256)
  | some b =>
    have := List.all_eq_true.mp h b (List.mem_of_getElem? hi)
    simpa only [Nat.blt_eq, Option.getD_some] using this

/-- What `Image.ok` says about an image with code segment `code`. -/
structure Loadable (img : Image) (code : Segment) (F : Nat) : Prop where
  rx : code.perm = Perm.rx
  memsz : code.memsz = code.bytes.length
  bytes : code.bytes.all (fun b => Nat.blt b 256) = true
  fits : F ≤ img.sp
  stack : F ≤ img.stack
  top : img.sp + 8 < two64
  end64 : code.vaddr + code.memsz < two64
  noSeg : ∀ x, img.sp - F ≤ x → x < img.sp + 8 → segAt img.segs x = none
  apart : code.vaddr + code.memsz ≤ img.sp - F ∨ img.sp + 8 ≤ code.vaddr

theorem Image.ok_spec {img : Image} {code : Segment} {rest : List Segment} {F : Nat}
    (hs : img.segs = code :: rest) (h : img.ok F = true) : Loadable img code F := by
  unfold Image.ok at h
  rw [hs] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hperm, hlen⟩, hbytes⟩, hF⟩, hFs⟩, htop⟩, hend⟩, hdis⟩ := h
  have hlen := Nat.eq_of_beq_eq_true hlen
  have hperm : code.perm = Perm.rx := by
    revert hperm; cases code.perm <;> first | (intro _; rfl) | (intro c; cases c)
  rw [← hs] at hdis
  refine ⟨hperm, hlen, hbytes, hF, hFs, htop, hend,
    fun x a b => segAt_none_of_disjoint a b hdis, ?_⟩
  rw [hs] at hdis
  simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hdis
  exact hdis.1

theorem regionOk_sound {img : Image} {code : Segment} {F : Nat} {data : List Region}
    {g : Region} (h : Loadable img code F) (hg : img.regionOk code g = true) (off n : Nat)
    (hn : off + n ≤ code.bytes.length) :
    RegionOK ⟨code.vaddr + off, (code.bytes.drop off).take n, F, data, 0⟩ img.sp img.mem g := by
  simp only [Image.regionOk, Bool.and_eq_true] at hg
  obtain ⟨⟨hfit, hw⟩, hb⟩ := hg
  have hfit : g.ptr + 4 * g.words.length ≤ two64 := Nat.le_of_ble_eq_true hfit
  have hw : ∀ w ∈ g.words, w < two32 := fun w hm => by
    simpa only [Nat.blt_eq] using List.all_eq_true.mp hw w hm
  have byte : ∀ x, g.ptr ≤ x → x < g.ptr + 4 * g.words.length →
      code.has x = false ∧ (segAt img.segs x).isSome = true ∧ (img.permAt x).readable = true ∧
      img.valAt x % 256 = wordByte g.words (x - g.ptr) := by
    intro x hx hx'
    have := List.all_eq_true.mp hb (x - g.ptr) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel' hx] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    exact ⟨h1, h2, h3, Nat.eq_of_beq_eq_true h4⟩
  refine ⟨⟨hfit, hw⟩, fun x hx hx' => (byte x hx hx').2.2.1, fun i hi => ?_,
    fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · have b : ∀ j, j < 4 →
        img.valAt (g.ptr + 4 * i + j) % 256 = g.words.getD i 0 / 256 ^ j % 256 := by
      intro j hj
      rw [(byte (g.ptr + 4 * i + j) (by omega) (by omega)).2.2.2, wordByte,
        show g.ptr + 4 * i + j - g.ptr = 4 * i + j by omega,
        show (4 * i + j) / 4 = i by omega, show (4 * i + j) % 4 = j by omega]
    have hv : g.words.getD i 0 < two32 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact hw _ (List.getElem_mem hi)
    show img.valAt (g.ptr + 4 * i) % 256 + 256 * (img.valAt (g.ptr + 4 * i + 1) % 256 +
        256 * (img.valAt (g.ptr + 4 * i + 2) % 256 +
        256 * (img.valAt (g.ptr + 4 * i + 3) % 256 + 256 * 0))) = g.words.getD i 0
    have b0 : img.valAt (g.ptr + 4 * i) % 256 = g.words.getD i 0 / 256 ^ 0 % 256 := b 0 (by omega)
    rw [b0, b 1 (by omega), b 2 (by omega), b 3 (by omega)]
    simp only [two32] at hv
    omega
  · have hs := (byte x hx hx').2.1
    by_cases c1 : img.sp - F ≤ x
    · by_cases c2 : x < img.sp + 8
      · rw [h.noSeg x c1 c2] at hs; cases hs
      · exact Or.inr (Nat.le_of_not_lt c2)
    · exact Or.inl (Nat.lt_of_not_le c1)
  · have hc := (byte x hx hx').1
    have hlen : ((code.bytes.drop off).take n).length = n := by
      rw [List.length_take, List.length_drop]; omega
    show x < code.vaddr + off ∨ code.vaddr + off + ((code.bytes.drop off).take n).length ≤ x
    rw [hlen]
    by_cases c1 : code.vaddr ≤ x
    · by_cases c2 : x < code.vaddr + code.bytes.length
      · have : code.has x = true := by
          simp only [Segment.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, h.memsz]
          exact ⟨c1, c2⟩
        rw [this] at hc; cases hc
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)

/-- The memory invariant for a function of `n` bytes at offset `off` of the code segment,
    whatever else the segment holds. The stack starts zeroed, so the return address is 0. -/
theorem memInv_load_at {img : Image} {code : Segment} {rest : List Segment} {F : Nat}
    {data : List Region} (hs : img.segs = code :: rest) (h : img.ok F = true)
    (hd : data.all (img.regionOk code) = true) (off n : Nat) (hn : off + n ≤ code.bytes.length) :
    MemInv ⟨code.vaddr + off, (code.bytes.drop off).take n, F, data, 0⟩ img.sp img.mem := by
  have hl := Image.ok_spec hs h
  have inCode : ∀ i, i < code.bytes.length → segAt img.segs (code.vaddr + i) = some code := by
    intro i hi
    have : code.has (code.vaddr + i) = true := by
      simp only [Segment.has, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, hl.memsz]
      exact ⟨by omega, by omega⟩
    simp only [hs, segAt, this, Bool.cond_true]
  have hlen : ((code.bytes.drop off).take n).length = n := by
    rw [List.length_take, List.length_drop]; omega
  have hend := hl.end64
  have hapart := hl.apart
  rw [hl.memsz] at hend hapart
  constructor
  · intro g hg
    exact regionOk_sound hl (List.all_eq_true.mp hd g hg) off n hn
  · intro i hi
    rw [hlen] at hi
    have hg := inCode (off + i) (by omega)
    show img.permAt (code.vaddr + off + i) = .rx ∧
      img.valAt (code.vaddr + off + i) % 256 = ((code.bytes.drop off).take n).getD i 0
    rw [Nat.add_assoc]
    refine ⟨by simp only [Image.permAt, hg, hl.rx], ?_⟩
    simp only [Image.valAt, hg, Nat.add_sub_cancel_left]
    rw [Nat.mod_eq_of_lt (getD_lt_of_all hl.bytes _), List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
  · intro x hx hx'
    have hx : img.sp - F ≤ x := hx
    show img.permAt x = .rw
    have h1 : (Nat.ble (img.sp - img.stack) x && Nat.blt x (img.sp + 8)) = true := by
      have := hl.stack
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; exact ⟨by omega, by omega⟩
    simp only [Image.permAt, hl.noSeg x hx hx', h1, Bool.cond_true]
  · apply loadLE_zero
    intro x hx hx'
    have := hl.fits
    show img.valAt x = 0
    simp only [Image.valAt, hl.noSeg x (by omega) (by omega)]
  · exact hl.fits
  · exact hl.top
  · show code.vaddr + off + ((code.bytes.drop off).take n).length < two64
    rw [hlen]; omega
  · show code.vaddr + off + ((code.bytes.drop off).take n).length ≤ img.sp - F ∨
      img.sp + 8 ≤ code.vaddr + off
    rw [hlen]; omega

/-- `memInv_load_at` for a function that is its whole segment. -/
theorem memInv_load {img : Image} {code : Segment} {rest : List Segment} {F : Nat}
    {data : List Region} (hs : img.segs = code :: rest) (h : img.ok F = true)
    (hd : data.all (img.regionOk code) = true) :
    MemInv ⟨code.vaddr, code.bytes, F, data, 0⟩ img.sp img.mem := by
  have h' := memInv_load_at hs h hd 0 code.bytes.length (by omega)
  simpa only [Nat.add_zero, List.drop_zero, List.take_length] using h'

end X64

namespace X64.Examples
open Pcb X64 X64.Chk

def add3Image : Image :=
  { segs := [{ vaddr := 0x401000, memsz := 54, bytes := add3Code, perm := .rx }],
    entry := 0x401000, sp := 0x7ffffffde008, stack := 65536, guard := 4096 }

/-- The call `checked_add3(a, b, c)` in `img`; every other register holds whatever `junk`
    says. -/
def add3Call (img : Image) (junk : List Nat) (a b c : Nat) : State :=
  img.start (((junk.set 7 a).set 6 b).set 2 c)

def add3Start (junk : List Nat) (a b c : Nat) : State := add3Call add3Image junk a b c

/-- `add3` reads no memory beyond its code. -/
def noArr : Nat → ValRadix := fun _ => .empty

theorem noArr_rep (r : Nat) : Rep (noArr r) (([] : List Region).getD r Region.none).words :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem reg_bound_set (l : List Nat) (i v : Nat) (hv : v < two64) (hl : ∀ r, l.getD r 0 < two64) :
    ∀ r, (l.set i v).getD r 0 < two64 := by
  intro r
  rw [getD_set]
  split
  · exact hv
  · exact hl r

theorem add3_entry (Wo : Pcb.Oracle) (X : Exts) (img : Image)
    (hm : MemInv ⟨img.entry, add3Code, 24, [], 0⟩ img.sp img.mem) (junk : List Nat)
    (hl : junk.length = 16) (hj : ∀ r, junk.getD r 0 < two64) (a b c : Nat) (ha : a < 4294967296)
    (hb : b < 4294967296) (hc : c < 4294967296) :
    EntryOK (coreView Wo X) ⟨img.entry, add3Code, 24, [], 0⟩ (add3 Wo X)
      [(.w32, a), (.w32, b), (.w32, c)] (add3Call img junk a b c) := by
  have hreg : (add3Call img junk a b c).regs
      = (((junk.set 7 a).set 6 b).set 2 c).set 4 img.sp := rfl
  have get : ∀ r, (add3Call img junk a b c).reg r
      = ((((junk.set 7 a).set 6 b).set 2 c).set 4 img.sp).getD r 0 := fun _ => rfl
  have h32 : ∀ v : Nat, v < 4294967296 → v < two64 := fun v h => Nat.lt_trans h (by decide)
  have hsp : (add3Call img junk a b c).reg 4 = img.sp := by
    rw [get, getD_set, ite_eq_left ⟨rfl, by simp [hl]⟩]
  have htop : img.sp < two64 := by have := hm.top; omega
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, hsp.symm, rfl, ?_, ?_, ?_⟩
  · rw [hreg]; simp [hl]
  · intro r
    rw [get]
    exact reg_bound_set _ _ _ htop (reg_bound_set _ _ _ (h32 c hc)
      (reg_bound_set _ _ _ (h32 b hb) (reg_bound_set _ _ _ (h32 a ha) hj))) r
  · rw [hsp]; exact hm
  · intro blk h
    cases (show some _ = some blk from h)
    kernel_rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · intro k r v h hv
    match k, h, hv with
    | 0, h, hv =>
      have h : some 7 = some r := h
      have hv : some a = some v := hv
      injection h with h; injection hv with hv; subst h hv
      rw [get]; simp [hl]
    | 1, h, hv =>
      have h : some 6 = some r := h
      have hv : some b = some v := hv
      injection h with h; injection hv with hv; subst h hv
      rw [get]; simp [hl]
    | 2, h, hv =>
      have h : some 2 = some r := h
      have hv : some c = some v := hv
      injection h with h; injection hv with hv; subst h hv
      rw [get]; simp [hl]
    | n + 3, _, hv =>
      have hv : (none : Option Nat) = some v := hv
      cases hv

theorem add3_memInv : MemInv ⟨add3Image.entry, add3Code, 24, [], 0⟩ add3Image.sp add3Image.mem :=
  memInv_load (img := add3Image) (rest := []) (data := []) rfl (by decide) rfl

/-- Whatever the other registers hold, running the loaded image agrees with Core0. -/
theorem add3_runs (Wo : Pcb.Oracle) (X : Exts) (o : X64.Oracle) (junk : List Nat)
    (hl : junk.length = 16) (hj : ∀ r, junk.getD r 0 < two64) (a b c : Nat) (ha : a < 4294967296)
    (hb : b < 4294967296) (hc : c < 4294967296) (st : CoreTrace) :
    let s := add3Start junk a b c
    let vals := [coreVal noArr .w32 a, coreVal noArr .w32 b, coreVal noArr .w32 c]
    (∀ k, Inside ⟨0x401000, add3Code, 24, [], 0⟩ (run o k s) ∨
      ∃ m out, run_fun (add3Prog Wo X) m ⟨0⟩ vals st = some out ∧
        Final (coreViewOK Wo X [] noArr noArr_rep) ⟨0x401000, add3Code, 24, [], 0⟩ add3Ctx
          (s.reg 4) s.regs st out (run o k s)) ∧
    (∀ m out, run_fun (add3Prog Wo X) m ⟨0⟩ vals st = some out →
      ∃ k, Final (coreViewOK Wo X [] noArr noArr_rep) ⟨0x401000, add3Code, 24, [], 0⟩ add3Ctx
        (s.reg 4) s.regs st out (run o k s)) :=
  check_sound_core Wo X (add3Prog Wo X) ⟨0⟩ (add3 Wo X) ⟨0x401000, add3Code, 24, [], 0⟩ add3Ctx
    noArr noArr_rep rfl rfl rfl (add3_checked Wo X) o (add3Start junk a b c)
    [(.w32, a), (.w32, b), (.w32, c)] st
    (add3_entry Wo X add3Image add3_memInv junk hl hj a b c ha hb hc)

/-- And the machine does run: the kernel evaluates these two. -/
theorem add3_sum (o : X64.Oracle) :
    (run o 20 (add3Start (List.replicate 16 0) 1 2 3)).status = .returned ∧
    (run o 20 (add3Start (List.replicate 16 0) 1 2 3)).reg 0 = 6 := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

theorem add3_overflow (o : X64.Oracle) :
    (run o 20 (add3Start (List.replicate 16 0) 4294967295 1 0)).status = .trapped := by kernel_rfl

/-! ## The same function with other code after it -/

/-- `add3` between two other functions' bytes (each a `ret`) in one executable segment. -/
def midImage : Image :=
  { segs := [{ vaddr := 0x401000, memsz := 56, bytes := 0xC3 :: add3Code ++ [0xC3], perm := .rx }],
    entry := 0x401001, sp := 0x7ffffffde008, stack := 65536, guard := 4096 }

/-- The byte after the function is executable. -/
theorem mid_next_rx : midImage.mem.perm (midImage.entry + add3Code.length) = .rx := by decide

theorem mid_memInv : MemInv ⟨midImage.entry, add3Code, 24, [], 0⟩ midImage.sp midImage.mem :=
  memInv_load_at (img := midImage) (rest := []) (data := []) rfl (by decide) rfl 1 54 (by decide)

theorem add3_mid_runs (Wo : Pcb.Oracle) (X : Exts) (o : X64.Oracle) (junk : List Nat)
    (hl : junk.length = 16) (hj : ∀ r, junk.getD r 0 < two64) (a b c : Nat) (ha : a < 4294967296)
    (hb : b < 4294967296) (hc : c < 4294967296) (st : CoreTrace) :
    let s := add3Call midImage junk a b c
    let vals := [coreVal noArr .w32 a, coreVal noArr .w32 b, coreVal noArr .w32 c]
    (∀ k, Inside ⟨0x401001, add3Code, 24, [], 0⟩ (run o k s) ∨
      ∃ m out, run_fun (add3Prog Wo X) m ⟨0⟩ vals st = some out ∧
        Final (coreViewOK Wo X [] noArr noArr_rep) ⟨0x401001, add3Code, 24, [], 0⟩ add3Ctx
          (s.reg 4) s.regs st out (run o k s)) ∧
    (∀ m out, run_fun (add3Prog Wo X) m ⟨0⟩ vals st = some out →
      ∃ k, Final (coreViewOK Wo X [] noArr noArr_rep) ⟨0x401001, add3Code, 24, [], 0⟩ add3Ctx
        (s.reg 4) s.regs st out (run o k s)) :=
  check_sound_core Wo X (add3Prog Wo X) ⟨0⟩ (add3 Wo X) ⟨0x401001, add3Code, 24, [], 0⟩ add3Ctx
    noArr noArr_rep rfl rfl rfl (add3_checked Wo X) o (add3Call midImage junk a b c)
    [(.w32, a), (.w32, b), (.w32, c)] st
    (add3_entry Wo X midImage mid_memInv junk hl hj a b c ha hb hc)

theorem add3_mid_sum (o : X64.Oracle) :
    (run o 20 (add3Call midImage (List.replicate 16 0) 1 2 3)).status = .returned ∧
    (run o 20 (add3Call midImage (List.replicate 16 0) 1 2 3)).reg 0 = 6 := by
  exact ⟨by kernel_rfl, by kernel_rfl⟩

/-! ## The sum over a slice in read-only memory -/

def sumData : Region := ⟨0x402000, [10, 20, 30, 40]⟩

def sumImage : Image :=
  { segs := [{ vaddr := 0x401000, memsz := 371, bytes := sumCode, perm := .rx },
      { vaddr := 0x402000, memsz := 16,
        bytes := [10, 0, 0, 0, 20, 0, 0, 0, 30, 0, 0, 0, 40, 0, 0, 0], perm := .r }],
    entry := 0x401000, sp := 0x7ffffffde008, stack := 65536, guard := 4096 }

/-- The call `sum(&[10, 20, 30, 40])`: pointer in `rdi`, length in `rsi`. -/
def sumStart (junk : List Nat) : State := sumImage.start ((junk.set 7 0x402000).set 6 4)

def sumLayout : Layout := ⟨0x401000, sumCode, 200, [sumData], 0⟩

/-- Region 0 as the Core array `[10, 20, 30, 40]`. -/
def sumArr : Nat → ValRadix
  | 0 => .node 4 (.leaf (.Word .W32 10)) (.leaf (.Word .W32 20)) (.leaf (.Word .W32 30))
      (.leaf (.Word .W32 40)) .empty .empty .empty .empty .empty .empty .empty .empty .empty
      .empty .empty .empty
  | _ + 1 => .empty

theorem sumArr_rep : ∀ r, Rep (sumArr r) (([sumData] : List Region).getD r Region.none).words
  | 0 => ⟨rfl, fun i hi => match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | n + 4, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 n))⟩
  | _ + 1 => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem sum_entry (Wo : Pcb.Oracle) (X : Exts) (junk : List Nat) (hl : junk.length = 16)
    (hj : ∀ r, junk.getD r 0 < two64) :
    EntryOK (coreView Wo X) sumLayout (sum Wo X) [(.slice, 0)] (sumStart junk) := by
  have hreg : (sumStart junk).regs = ((junk.set 7 0x402000).set 6 4).set 4 0x7ffffffde008 := rfl
  have get : ∀ r, (sumStart junk).reg r
      = (((junk.set 7 0x402000).set 6 4).set 4 0x7ffffffde008).getD r 0 := fun _ => rfl
  have hsp : (sumStart junk).reg 4 = 0x7ffffffde008 := by
    rw [get, getD_set, ite_eq_left ⟨rfl, by simp [hl]⟩]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, hsp.symm, rfl, ?_, ?_, ?_⟩
  · rw [hreg]; simp [hl]
  · intro r
    rw [get]
    exact reg_bound_set _ _ _ (by decide) (reg_bound_set _ _ _ (by decide)
      (reg_bound_set _ _ _ (by decide) hj)) r
  · rw [hsp]
    exact memInv_load (img := sumImage) (data := [sumData]) rfl (by kernel_rfl) (by kernel_rfl)
  · intro blk h
    cases (show some _ = some blk from h)
    kernel_rfl
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show 0 < two64
    decide
  · intro k r v h hv
    match k, h, hv with
    | 0, h, hv =>
      have h : some 7 = some r := h
      have hv : some 0x402000 = some v := hv
      injection h with h; injection hv with hv; subst h hv
      rw [get]; simp [hl]
    | 1, h, hv =>
      have h : some 6 = some r := h
      have hv : some 4 = some v := hv
      injection h with h; injection hv with hv; subst h hv
      rw [get]; simp [hl]
    | n + 2, _, hv =>
      have hv : (none : Option Nat) = some v := hv
      cases hv

/-- The loaded sum agrees with Core0 on the slice, whatever the other registers hold. -/
theorem sum_runs (Wo : Pcb.Oracle) (X : Exts) (o : X64.Oracle) (junk : List Nat)
    (hl : junk.length = 16) (hj : ∀ r, junk.getD r 0 < two64) (st : CoreTrace) :
    let s := sumStart junk
    let vals := [coreVal sumArr .slice 0]
    (∀ k, Inside sumLayout (run o k s) ∨
      ∃ m out, run_fun (sumProg Wo X) m ⟨0⟩ vals st = some out ∧
        Final (coreViewOK Wo X [sumData] sumArr sumArr_rep) sumLayout sumCtx (s.reg 4) s.regs st
          out (run o k s)) ∧
    (∀ m out, run_fun (sumProg Wo X) m ⟨0⟩ vals st = some out →
      ∃ k, Final (coreViewOK Wo X [sumData] sumArr sumArr_rep) sumLayout sumCtx (s.reg 4) s.regs
        st out (run o k s)) :=
  check_sound_core Wo X (sumProg Wo X) ⟨0⟩ (sum Wo X) sumLayout sumCtx sumArr sumArr_rep rfl rfl
    rfl (sum_checked Wo X) o (sumStart junk) [(.slice, 0)] st (sum_entry Wo X junk hl hj)

/-- The call returns 100, to the address it was to return to (0 in this image).  The kernel
    evaluates only the Core0 side. -/
theorem sum_returns (Wo : Pcb.Oracle) (X : Exts) (o : X64.Oracle) (junk : List Nat)
    (hl : junk.length = 16) (hj : ∀ r, junk.getD r 0 < two64) :
    ∃ k, (run o k (sumStart junk)).status = .returned ∧ (run o k (sumStart junk)).rip = 0 ∧
      (run o k (sumStart junk)).reg 0 = 100 := by
  have hr : run_fun (sumProg Wo X) 100 ⟨0⟩ [coreVal sumArr .slice 0] []
      = some (.Ret [.Word .W64 100] []) := by kernel_rfl
  obtain ⟨k, hk⟩ := (sum_runs Wo X o junk hl hj []).2 _ _ hr
  obtain ⟨_, hs, hra, _, ⟨v, _, hv, h0⟩, _⟩ := hk
  have hv : [Pcb.Val.Word .W64 100] = [Pcb.Val.Word .W64 v] := hv
  injection hv with hv _
  injection hv with _ hv
  exact ⟨k, hs, hra, by rw [h0, ← hv]⟩

end X64.Examples
