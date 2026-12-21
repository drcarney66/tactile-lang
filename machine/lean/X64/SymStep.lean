/- Symbolic execution of the accepted instructions, and its soundness against `exec`.

   Anything not listed in `symOp` rejects the certificate. Stack addresses are
   tracked as offsets below the entry `rsp` (`sp0`); only aligned 8-byte slots in
   `[sp0 - F, sp0)` may be written. `symStep` further keeps `rsp` a stack address and
   forgets the slots below it (`signalSafe`). -/
import machine.lean.X64.Sym

namespace X64.Chk
open X64.Exec

structure SymSt where
  regs : List Sym
  flags : FlagSym
  slots : List (Nat × Sym)
  /-- terms known to be 0: the trap conditions of the checks passed so far -/
  facts : List Sym

@[inline] def SymSt.reg (σ : SymSt) (r : Nat) : Sym := σ.regs.getD r (.lit 0)
@[inline] def SymSt.set (σ : SymSt) (r : Nat) (v : Sym) : SymSt := { σ with regs := σ.regs.set r v }
def SymSt.assume (σ : SymSt) (c : Sym) : SymSt := { σ with facts := c :: σ.facts }
def SymSt.known (σ : SymSt) (c : Sym) : Bool := σ.facts.any (fun f => f.beq c)

theorem SymSt.known_mem {σ : SymSt} {c : Sym} (h : σ.known c = true) : c ∈ σ.facts := by
  obtain ⟨f, hf, he⟩ := List.any_eq_true.mp h
  rw [Sym.eq_of_beq he] at hf; exact hf

/-! ## Element addresses -/

def isLit4 : Sym → Bool
  | .lit n => Nat.beq n 4
  | _ => false

/-- `x` in `x * 4` or `4 * x` (64-bit). -/
def mul4? : Sym → Option Sym
  | .bin .mul true x y => bif isLit4 y then some x else bif isLit4 x then some y else none
  | _ => none

def sptr? : Sym → Option Sym
  | .sptr a => some a
  | _ => none

/-- `(a, i)` when `x` is the pointer of region `a` and `y` is `4 * i`. -/
def elemPair? (x y : Sym) : Option (Sym × Sym) :=
  match sptr? x, mul4? y with
  | some a, some i => some (a, i)
  | _, _ => none

/-- `(a, i)` when `t` is the address of element `i` of region `a`, in either order. -/
def elemAddr? : Sym → Option (Sym × Sym)
  | .bin .add true x y =>
    match elemPair? x y with
    | some p => some p
    | none => elemPair? y x
  | _ => none

/-- `[base + disp]` is element `i` of region `a` and the bounds check `i < len a` has passed. -/
def elemAt (K : Names) (σ : SymSt) (base disp : Nat) : Option (Sym × Sym) :=
  bif Nat.beq disp 0 then
    match elemAddr? (σ.reg base) with
    | some (a, i) =>
      bif σ.known (mkNot K (mkBin K .ult true i (.slen a))) then some (a, i) else none
    | none => none
  else none

def slotGet : List (Nat × Sym) → Nat → Option Sym
  | [], _ => none
  | (k, v) :: rest, d => bif Nat.beq k d then some v else slotGet rest d

def slotOK (F d : Nat) : Bool := Nat.beq (d % 8) 0 && Nat.ble 8 d && Nat.ble d F

abbrev half64 : Nat := 9223372036854775808

/-- The slot (offset below the entry `rsp`) addressed by `[base + disp]`, base = `sp k`. -/
def slotAt (F k disp : Nat) : Option Nat :=
  bif !Nat.ble k F then none
  else bif Nat.blt disp half64 then
    (bif Nat.ble disp k && slotOK F (k - disp) then some (k - disp) else none)
  else bif Nat.blt disp two64 && slotOK F (k + (two64 - disp)) then some (k + (two64 - disp))
  else none

def wOf : Sz → Option Bool
  | .s64 => some true
  | .s32 => some false
  | _ => none

/-- Value written (if any) and the new flag source. -/
def symAlu (K : Names) (op : AluOp) (w : Bool) (a b : Sym) : Option Sym × FlagSym :=
  match op with
  | .add => (some (mkBin K .add w a b), .add w a b)
  | .sub => (some (mkBin K .sub w a b), .sub w a b)
  | .cmp => (none, .sub w a b)
  | .and_ => let r := mkBin K .and_ w a b; (some r, .logic w r)
  | .or_ => let r := mkBin K .or_ w a b; (some r, .logic w r)
  | .xor => let r := mkBin K .xor w a b; (some r, .logic w r)
  | .test_ => (none, .logic w (mkBin K .and_ w a b))

def symApply (σ : SymSt) (d : Nat) (r : Option Sym × FlagSym) : SymSt :=
  match r.1 with
  | some t => { σ.set d t with flags := r.2 }
  | none => { σ with flags := r.2 }

/-- `add rsp, imm` / `sub rsp, imm`. -/
def symAdjust (F : Nat) (op : AluOp) (w : Bool) (imm : Nat) (σ : SymSt) : Option SymSt :=
  match w, σ.reg 4 with
  | true, .sp d =>
    match op with
    | .sub => bif Nat.ble (d + imm) F then some { σ.set 4 (.sp (d + imm)) with flags := .none } else none
    | .add => bif Nat.ble imm d && Nat.ble d F then some { σ.set 4 (.sp (d - imm)) with flags := .none } else none
    | _ => none
  | _, _ => none

def symPush (F : Nat) (v : Sym) (σ : SymSt) : Option SymSt :=
  match σ.reg 4 with
  | .sp d => bif slotOK F (d + 8) then
      some { σ.set 4 (.sp (d + 8)) with slots := (d + 8, v) :: σ.slots }
    else none
  | _ => none

def symPop (F r : Nat) (σ : SymSt) : Option SymSt :=
  match σ.reg 4 with
  | .sp d => bif slotOK F d then
      match slotGet σ.slots d with
      | some v => some ((σ.set 4 (.sp (d - 8))).set r v)
      | none => none
    else none
  | _ => none

def symSlotAddr (F : Nat) (σ : SymSt) (base disp : Nat) : Option Nat :=
  match σ.reg base with
  | .sp k => slotAt F k disp
  | _ => none

def symOp (K : Names) (F : Nat) (i : Instr) (σ : SymSt) : Option SymSt :=
  match i with
  | .movRR .s64 d s => some (σ.set d (σ.reg s))
  | .movRR .s32 d s => some (σ.set d (mkTrunc32 K (σ.reg s)))
  | .movRI .s64 d imm => some (σ.set d (.lit (imm % two64)))
  | .movRI .s32 d imm => some (σ.set d (.lit (imm % two32)))
  | .aluRR op w d s =>
    match wOf w with
    | some wb => bif Nat.beq d 4 then none
      else some (symApply σ d (symAlu K op wb (σ.reg d) (σ.reg s)))
    | none => none
  | .aluRI op w d imm =>
    match wOf w with
    | some wb => bif Nat.beq d 4 then symAdjust F op wb imm σ
      else some (symApply σ d (symAlu K op wb (σ.reg d) (.lit (imm % (szW wb).mod))))
    | none => none
  | .push r => symPush F (σ.reg r) σ
  | .pop r => symPop F r σ
  | .load .s64 dst base disp =>
    match symSlotAddr F σ base disp with
    | some d =>
      match slotGet σ.slots d with
      | some v => some (σ.set dst v)
      | none => none
    | none => none
  | .load .s32 dst base disp =>
    match elemAt K σ base disp with
    | some (a, i) => some (σ.set dst (norm K (.elem a i)))
    | none => none
  | .imul w d s =>
    match wOf w with
    | some wb => bif Nat.beq d 4 then none
      else some { σ.set d (mkBin K .mul wb (σ.reg d) (σ.reg s)) with flags := .none }
    | none => none
  | .store .s64 base disp src =>
    match symSlotAddr F σ base disp with
    | some d => some { σ with slots := (d, σ.reg src) :: σ.slots }
    | none => none
  | .setcc cc dst =>
    match condRaw σ.flags cc with
    | some c => some (σ.set dst (.ins8 (σ.reg dst) (simpC K c)))
    | none => none
  | .movzxB dst src => some (σ.set dst (mkLow8 K (σ.reg src)))
  | .nop => some σ
  | _ => none

/-- A signal, which the model does not have, may write below `rsp` between any two
    instructions. So `rsp` must hold a stack address, and the slots below it are forgotten. -/
def signalSafe (σ : SymSt) : Option SymSt :=
  match σ.reg 4 with
  | .sp d => some { σ with slots := σ.slots.filter fun p => Nat.ble p.1 d }
  | _ => none

def symStep (K : Names) (F : Nat) (i : Instr) (σ : SymSt) : Option SymSt :=
  match symOp K F i σ with
  | some σ' => signalSafe σ'
  | none => none

/-! ## Memory -/

theorem storeLE_perm (m : Mem) (a v n : Nat) : (storeLE m a v n).perm = m.perm := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih => rw [storeLE, ih]; rfl

theorem set_val (m : Mem) (a v x : Nat) : (m.set a v).val x = if x = a then v else m.val x := by
  show (bif Nat.beq x a then v else m.val x) = _
  cases h : Nat.beq x a
  · have : x ≠ a := fun e => by rw [e, Nat.beq_refl] at h; cases h
    rw [Bool.cond_false, ite_eq_right this]
  · rw [Bool.cond_true, ite_eq_left (Nat.eq_of_beq_eq_true h)]

theorem storeLE_val_outside (m : Mem) (a v n x : Nat) (h : x < a ∨ a + n ≤ x) :
    (storeLE m a v n).val x = m.val x := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [storeLE, ih _ _ _ (by omega), set_val, ite_eq_right (by omega)]

theorem loadLE_congr (m m' : Mem) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → m.val x % 256 = m'.val x % 256) : loadLE m a n = loadLE m' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [loadLE]
    rw [h a (by omega) (by omega), ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))]

theorem loadLE_storeLE_disjoint (m : Mem) (a v n b k : Nat) (h : b + k ≤ a ∨ a + n ≤ b) :
    loadLE (storeLE m a v n) b k = loadLE m b k :=
  loadLE_congr _ _ _ _ (fun x h1 h2 => by rw [storeLE_val_outside _ _ _ _ _ (by omega)])

/-- `Nat.mod_mul` without `Classical.choice`. -/
theorem mod_mul_nc (x a b : Nat) : x % (a * b) = x % a + a * (x / a % b) := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha; simp
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp [Nat.mod_add_div]
  have h1 := Nat.div_add_mod x a
  have h2 := Nat.div_add_mod (x / a) b
  have h3 : x % a < a := Nat.mod_lt _ ha
  have h4 : x / a % b < b := Nat.mod_lt _ hb
  have h5 : a * (x / a % b) + x % a < a * b := by
    have : a * (x / a % b + 1) ≤ a * b := Nat.mul_le_mul_left a h4
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have e : x = (x % a + a * (x / a % b)) + a * b * (x / a / b) := by
    have h6 : a * (b * (x / a / b) + x / a % b) + x % a = x := by rw [h2]; exact h1
    rw [Nat.mul_add, ← Nat.mul_assoc] at h6
    omega
  have h7 : x % (a * b) = ((x % a + a * (x / a % b)) + a * b * (x / a / b)) % (a * b) := by
    rw [← e]
  rw [h7, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem loadLE_storeLE_same (m : Mem) (a v n : Nat) : loadLE (storeLE m a v n) a n = v % 256 ^ n := by
  induction n generalizing m a v with
  | zero => simp [loadLE, Nat.mod_one]
  | succ n ih =>
    simp only [storeLE, loadLE]
    rw [ih, storeLE_val_outside _ _ _ _ _ (Or.inl (Nat.lt_succ_self a)), set_val, ite_eq_left rfl,
      Nat.mod_mod, Nat.pow_succ, Nat.mul_comm (256 ^ n) 256, mod_mul_nc]

theorem loadLE_lt (m : Mem) (a n : Nat) : loadLE m a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [loadLE]
  | succ n ih =>
    simp only [loadLE, Nat.pow_succ]
    have := ih (a + 1)
    have := Nat.mod_lt (m.val a) (by decide : 0 < 256)
    omega

theorem accessFail_none (m : Mem) (ok : Perm → Bool) (a n : Nat)
    (h : ∀ x, a ≤ x → x < a + n → ok (m.perm x) = true) : accessFail m ok a n = none := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [accessFail]
    rw [h a (by omega) (by omega), Bool.cond_true]
    exact ih (a + 1) (fun x h1 h2 => h x (by omega) (by omega))

theorem checkAccess_none (m : Mem) (ok : Perm → Bool) (a n : Nat) (hn : a + n ≤ two64)
    (h : ∀ x, a ≤ x → x < a + n → ok (m.perm x) = true) : checkAccess m ok a n = none := by
  show (bif Nat.ble (a + n) two64 then accessFail m ok a n else some .fault) = none
  rw [Nat.ble_eq.mpr hn, Bool.cond_true]
  exact accessFail_none m ok a n h

/-! ## Layout invariant -/

structure Layout where
  /-- load address of the code -/
  base : Nat
  /-- the bytes of the function; whatever follows them in memory is arbitrary -/
  code : List Nat
  /-- frame bound: `[sp0 - F, sp0 + 8)` is stack -/
  F : Nat
  /-- readable data regions; a `slice` value is an index into this list -/
  data : List Region
  /-- the return address the caller pushed, held in `[sp0, sp0 + 8)` -/
  ra : Nat

/-- Region `g` is in memory: readable, holding its words, and disjoint from stack and code. -/
structure RegionOK (L : Layout) (sp0 : Nat) (m : Mem) (g : Region) : Prop where
  fits : g.ok
  readable : ∀ x, g.ptr ≤ x → x < g.ptr + 4 * g.words.length → (m.perm x).readable = true
  words : ∀ i, i < g.words.length → loadLE m (g.ptr + 4 * i) 4 = g.words.getD i 0
  offStack : ∀ x, g.ptr ≤ x → x < g.ptr + 4 * g.words.length → x < sp0 - L.F ∨ sp0 + 8 ≤ x
  offCode : ∀ x, g.ptr ≤ x → x < g.ptr + 4 * g.words.length → x < L.base ∨ L.base + L.code.length ≤ x

/-- What a run keeps true of memory. Nothing is assumed about the bytes after the function's
    code: it may sit inside a larger executable segment. -/
structure MemInv (L : Layout) (sp0 : Nat) (m : Mem) : Prop where
  data : ∀ g ∈ L.data, RegionOK L sp0 m g
  text : ∀ i, i < L.code.length → m.perm (L.base + i) = .rx ∧ m.val (L.base + i) % 256 = L.code.getD i 0
  stack : ∀ x, sp0 - L.F ≤ x → x < sp0 + 8 → m.perm x = .rw
  retAddr : loadLE m sp0 8 = L.ra
  fits : L.F ≤ sp0
  top : sp0 + 8 < two64
  end64 : L.base + L.code.length < two64
  apart : L.base + L.code.length ≤ sp0 - L.F ∨ sp0 + 8 ≤ L.base

theorem slotOK_spec {F d : Nat} (h : slotOK F d = true) : d % 8 = 0 ∧ 8 ≤ d ∧ d ≤ F := by
  simp only [slotOK, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1, h.1.2, h.2⟩

theorem MemInv.store {L sp0 m} (h : MemInv L sp0 m) {d v : Nat} (hd : slotOK L.F d = true) :
    MemInv L sp0 (storeLE m (sp0 - d) v 8) := by
  obtain ⟨_, h8, hF⟩ := slotOK_spec hd
  have hfit := h.fits
  have hp := storeLE_perm m (sp0 - d) v 8
  constructor
  · intro g hg
    have r := h.data g hg
    refine ⟨r.fits, ?_, fun i hi => ?_, r.offStack, r.offCode⟩
    · rw [hp]; exact r.readable
    · rw [← r.words i hi]
      refine loadLE_congr _ _ _ _ (fun x h1 h2 => ?_)
      have := r.offStack x (by omega) (by omega)
      rw [storeLE_val_outside _ _ _ _ _ (by omega)]
  · intro i hi
    rw [hp, storeLE_val_outside _ _ _ _ _ (by have := h.apart; omega)]
    exact h.text i hi
  · rw [hp]; exact h.stack
  · rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (Or.inr (by omega))]; exact h.retAddr
  · exact h.fits
  · exact h.top
  · exact h.end64
  · exact h.apart

/-- A fetch from inside the code starts with the code from there; past its end comes
    whatever memory holds. -/
theorem MemInv.fetch {L sp0 m} (h : MemInv L sp0 m) (n off : Nat) (ho : off ≤ L.code.length) :
    ∃ ext, fetchBytes m (L.base + off) n = (L.code.drop off).take n ++ ext := by
  induction n generalizing off with
  | zero => exact ⟨[], by simp [fetchBytes]⟩
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le ho with hlt | heq
    · obtain ⟨hp, hv⟩ := h.text off hlt
      obtain ⟨ext, he⟩ := ih (off + 1) hlt
      refine ⟨ext, ?_⟩
      simp only [fetchBytes, hp]
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, hv, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some, Nat.add_assoc, he]
      rfl
    · exact ⟨fetchBytes m (L.base + off) (n + 1), by rw [heq, List.drop_length]; rfl⟩

/-! ## The simulation relation -/

structure Sim (L : Layout) (ρ : Rho) (σ : SymSt) (s : State) : Prop where
  running : s.status = .running
  len : s.regs.length = σ.regs.length
  reg : ∀ r, s.reg r = eval ρ (σ.reg r)
  bound : ∀ r, s.reg r < two64
  flags : FlagsOK ρ σ.flags s.flags
  slots : ∀ d t, slotGet σ.slots d = some t → slotOK L.F d = true ∧ loadLE s.mem (ρ.sp0 - d) 8 = eval ρ t
  mem : MemInv L ρ.sp0 s.mem
  quiet : s.trace = []
  data : ρ.data = L.data
  facts : ∀ c ∈ σ.facts, eval ρ c = 0
  /-- `ret` from the entry frame's slot leaves the function -/
  slot : s.retSlot = ρ.sp0

theorem getD_set {α} (l : List α) (i j : Nat) (a d : α) :
    (l.set i a).getD j d = if i = j ∧ i < l.length then a else l.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hl : i < l.length
    · simp [hl]
    · simp [hl]
  · simp [h]

theorem Sim.write {L ρ σ s} (hs : Sim L ρ σ s) {r v : Nat} {t : Sym} (hv : v = eval ρ t)
    (hb : v < two64) : Sim L ρ (σ.set r t) (s.setReg r v) where
  running := hs.running
  len := by simp [State.setReg, SymSt.set, hs.len]
  reg r' := by
    show (s.regs.set r v).getD r' 0 = eval ρ ((σ.regs.set r t).getD r' (.lit 0))
    rw [getD_set, getD_set, hs.len]
    split
    · exact hv
    · exact hs.reg r'
  bound r' := by
    show (s.regs.set r v).getD r' 0 < two64
    rw [getD_set]
    split
    · exact hb
    · exact hs.bound r'
  flags := hs.flags
  slots := hs.slots
  mem := hs.mem
  quiet := hs.quiet
  data := hs.data
  facts := hs.facts
  slot := hs.slot

theorem Sim.setFlags {L ρ σ s} (hs : Sim L ρ σ s) {fs : FlagSym} {f : Flags} (h : FlagsOK ρ fs f) :
    Sim L ρ { σ with flags := fs } { s with flags := f } :=
  ⟨hs.running, hs.len, hs.reg, hs.bound, h, hs.slots, hs.mem, hs.quiet, hs.data, hs.facts, hs.slot⟩

theorem Sim.setRip {L ρ σ s} (hs : Sim L ρ σ s) (a : Nat) : Sim L ρ σ { s with rip := a } :=
  ⟨hs.running, hs.len, hs.reg, hs.bound, hs.flags, hs.slots, hs.mem, hs.quiet, hs.data, hs.facts,
    hs.slot⟩

theorem Sim.assume {L ρ σ s} (hs : Sim L ρ σ s) {c : Sym} (hc : eval ρ c = 0) :
    Sim L ρ (σ.assume c) s :=
  ⟨hs.running, hs.len, hs.reg, hs.bound, hs.flags, hs.slots, hs.mem, hs.quiet, hs.data,
    (fun c' h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact hc
      · exact hs.facts _ h), hs.slot⟩

theorem Sim.store {L ρ σ s} (hs : Sim L ρ σ s) {d v : Nat} {t : Sym} (hd : slotOK L.F d = true)
    (hv : v = eval ρ t) (hb : v < two64) :
    Sim L ρ { σ with slots := (d, t) :: σ.slots } { s with mem := storeLE s.mem (ρ.sp0 - d) v 8 } where
  running := hs.running
  len := hs.len
  reg := hs.reg
  bound := hs.bound
  flags := hs.flags
  mem := hs.mem.store hd
  quiet := hs.quiet
  data := hs.data
  facts := hs.facts
  slot := hs.slot
  slots d' t' h := by
    simp only [slotGet] at h
    cases hk : Nat.beq d d' with
    | true =>
      rw [hk, Bool.cond_true] at h
      injection h with h
      rw [← Nat.eq_of_beq_eq_true hk, ← h]
      refine ⟨hd, ?_⟩
      show loadLE (storeLE s.mem (ρ.sp0 - d) v 8) (ρ.sp0 - d) 8 = eval ρ t
      rw [loadLE_storeLE_same, ← hv, Nat.mod_eq_of_lt]
      exact hb
    | false =>
      rw [hk, Bool.cond_false] at h
      obtain ⟨hd', hl⟩ := hs.slots d' t' h
      refine ⟨hd', ?_⟩
      obtain ⟨a1, a2, a3⟩ := slotOK_spec hd
      obtain ⟨b1, b2, b3⟩ := slotOK_spec hd'
      have hne : d ≠ d' := fun e => by rw [e, Nat.beq_refl] at hk; cases hk
      have := hs.mem.fits
      show loadLE (storeLE s.mem (ρ.sp0 - d) v 8) (ρ.sp0 - d') 8 = eval ρ t'
      rw [loadLE_storeLE_disjoint _ _ _ _ _ _ (by omega)]
      exact hl

/-! ## Soundness -/

theorem stackAccess {L ρ σ s} (hs : Sim L ρ σ s) {d : Nat} (hd : slotOK L.F d = true)
    (ok : Perm → Bool) (hok : ok .rw = true) : checkAccess s.mem ok (ρ.sp0 - d) 8 = none := by
  obtain ⟨_, h8, hF⟩ := slotOK_spec hd
  have := hs.mem.fits
  have := hs.mem.top
  refine checkAccess_none _ _ _ _ (by omega) (fun x h1 h2 => ?_)
  rw [hs.mem.stack x (by omega) (by omega), hok]

theorem slotAt_sound {F k disp d sp0 : Nat} (h : slotAt F k disp = some d) (hF : F ≤ sp0)
    (h64 : sp0 + 8 < two64) : slotOK F d = true ∧ (disp + (sp0 - k)) % two64 = sp0 - d := by
  unfold slotAt at h
  cases hk : Nat.ble k F with
  | false => rw [hk] at h; cases h
  | true =>
    rw [hk] at h
    simp only [Bool.not_true, Bool.cond_false] at h
    rw [Nat.ble_eq] at hk
    cases hh : Nat.blt disp half64 with
    | true =>
      rw [hh, Bool.cond_true] at h
      cases hc : Nat.ble disp k && slotOK F (k - disp) with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc, Bool.cond_true] at h
        injection h with h
        rw [Bool.and_eq_true, Nat.ble_eq] at hc
        obtain ⟨_, _, _⟩ := slotOK_spec hc.2
        subst h
        refine ⟨hc.2, ?_⟩
        rw [Nat.mod_eq_of_lt (by omega)]; omega
    | false =>
      rw [hh, Bool.cond_false] at h
      cases hc : Nat.blt disp two64 && slotOK F (k + (two64 - disp)) with
      | false => rw [hc] at h; cases h
      | true =>
        rw [hc, Bool.cond_true] at h
        injection h with h
        rw [Bool.and_eq_true, Nat.blt_eq] at hc
        obtain ⟨_, _, _⟩ := slotOK_spec hc.2
        subst h
        refine ⟨hc.2, ?_⟩
        have e : disp + (sp0 - k) = sp0 - (k + (two64 - disp)) + two64 := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem symSlotAddr_sound {L ρ σ s base disp d} (hs : Sim L ρ σ s)
    (h : symSlotAddr L.F σ base disp = some d) :
    slotOK L.F d = true ∧ (disp + s.reg base) % two64 = ρ.sp0 - d := by
  unfold symSlotAddr at h
  split at h
  · next k hk =>
    rw [hs.reg base, hk]
    exact slotAt_sound h hs.mem.fits hs.mem.top
  · cases h

theorem wOf_spec {w : Sz} {wb : Bool} (h : wOf w = some wb) : w = szW wb := by
  cases w <;> simp [wOf] at h <;> subst h <;> rfl

theorem szW_le (wb : Bool) : (szW wb).mod ≤ two64 := by cases wb <;> decide

theorem mergeW_szW (wb : Bool) (old v : Nat) (h : v < (szW wb).mod) : mergeW (szW wb) old v = v := by
  cases wb <;> exact Nat.mod_eq_of_lt h

theorem symAlu_sound {K ρ} (hK : NamesOK K ρ) (op : AluOp) (w : Bool) (a b : Sym) (x y : Nat)
    (hx : x = eval ρ a) (hy : y = eval ρ b) :
    (aluRes op (szW w) x y).2.2 = (symAlu K op w a b).1.isSome ∧
    (∀ t, (symAlu K op w a b).1 = some t →
      (aluRes op (szW w) x y).1 = eval ρ t ∧ (aluRes op (szW w) x y).1 < (szW w).mod) ∧
    FlagsOK ρ (symAlu K op w a b).2 (aluRes op (szW w) x y).2.1 := by
  subst hx hy
  have hm := Sz.mod_pos (szW w)
  have hval : ∀ (o : BinOp) (v : Nat), v = o.eval w (eval ρ a) (eval ρ b) →
      ∀ t, some (mkBin K o w a b) = some t → v = eval ρ t ∧ v < (szW w).mod := by
    intro o v hv t ht
    injection ht with ht
    rw [← ht, mkBin_eval hK]
    exact ⟨hv, hv ▸ BinOp.eval_lt _ _ _ _⟩
  have hlog : ∀ (o : BinOp) (v : Nat), v = o.eval w (eval ρ a) (eval ρ b) →
      FlagsOK ρ (.logic w (mkBin K o w a b)) (logicF (szW w) v).2 := by
    intro o v hv
    refine flagsOK_logic ρ w _ _ ?_
    rw [mkBin_eval hK, ← hv]
  cases op <;> simp only [symAlu, aluRes, Option.isSome_some, Option.isSome_none, true_and]
  · exact ⟨hval .add _ rfl, flagsOK_add ρ w a b⟩
  · refine ⟨hval .or_ _ (Nat.mod_eq_of_lt (BinOp.eval_lt .or_ w _ _)), ?_⟩
    exact hlog .or_ _ rfl
  · refine ⟨hval .and_ _ (Nat.mod_eq_of_lt (BinOp.eval_lt .and_ w _ _)), ?_⟩
    exact hlog .and_ _ rfl
  · exact ⟨hval .sub _ rfl, flagsOK_sub ρ w a b⟩
  · refine ⟨hval .xor _ (Nat.mod_eq_of_lt (BinOp.eval_lt .xor w _ _)), ?_⟩
    exact hlog .xor _ rfl
  · exact ⟨(fun t h => by cases h), flagsOK_sub ρ w a b⟩
  · exact ⟨(fun t h => by cases h), hlog .and_ _ rfl⟩

theorem alu_sim {K L ρ σ s} (hK : NamesOK K ρ) (hs : Sim L ρ σ s) (op : AluOp) (wb : Bool)
    (d : Nat) (b : Sym) (y next : Nat) (hy : y = eval ρ b) :
    Sim L ρ (symApply σ d (symAlu K op wb (σ.reg d) b)) (alu op (szW wb) d y next s) ∧
      (alu op (szW wb) d y next s).rip = next := by
  obtain ⟨hw, hv, hf⟩ := symAlu_sound hK op wb (σ.reg d) b (s.reg d) y (hs.reg d) hy
  unfold alu symApply
  refine ⟨?_, rfl⟩
  cases h : (symAlu K op wb (σ.reg d) b).1 with
  | none =>
    rw [h] at hw
    simp only [hw, Option.isSome_none, Bool.cond_false]
    exact (hs.setFlags hf).setRip next
  | some t =>
    rw [h] at hw
    simp only [hw, Option.isSome_some, Bool.cond_true]
    obtain ⟨h1, h2⟩ := hv t h
    have hm : mergeW (szW wb) (s.reg d) (aluRes op (szW wb) (s.reg d) y).1
        = (aluRes op (szW wb) (s.reg d) y).1 := mergeW_szW _ _ _ h2
    unfold State.setW
    rw [hm]
    exact ((hs.write (r := d) h1 (Nat.lt_of_lt_of_le h2 (szW_le wb))).setFlags hf).setRip next


theorem aluRes_mod (op : AluOp) (w : Sz) (a b : Nat) : aluRes op w a (b % w.mod) = aluRes op w a b := by
  cases op <;> simp only [aluRes, addF, subF, Nat.mod_mod]

theorem adjust_sim {L ρ σ σ' s} (hs : Sim L ρ σ s) {op : AluOp} {wb : Bool} {imm : Nat}
    (h : symAdjust L.F op wb imm σ = some σ') (next : Nat) :
    Sim L ρ σ' (alu op (szW wb) 4 imm next s) ∧ (alu op (szW wb) 4 imm next s).rip = next := by
  cases wb with
  | false => simp [symAdjust] at h
  | true =>
    cases hr : σ.reg 4 <;> simp only [symAdjust, hr, reduceCtorEq] at h
    next d =>
      have h4 : s.reg 4 = ρ.sp0 - d := by rw [hs.reg 4, hr]; rfl
      have hfit := hs.mem.fits
      have htop := hs.mem.top
      cases op <;> simp only [reduceCtorEq] at h
      · cases hc : Nat.ble imm d && Nat.ble d L.F with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc, Bool.cond_true] at h
          injection h with h; subst h
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
          have hv : (s.reg 4 % two64 + imm % two64) % two64 = ρ.sp0 - (d - imm) := by
            rw [h4, Nat.mod_eq_of_lt (a := ρ.sp0 - d) (by omega), Nat.mod_eq_of_lt (a := imm) (by omega),
              Nat.mod_eq_of_lt (by omega)]
            omega
          have hm : mergeW .s64 (s.reg 4) ((s.reg 4 % two64 + imm % two64) % two64) = ρ.sp0 - (d - imm) := by
            show ((s.reg 4 % two64 + imm % two64) % two64) % two64 = _
            rw [Nat.mod_mod, hv]
          refine ⟨?_, rfl⟩
          show Sim L ρ { σ.set 4 (.sp (d - imm)) with flags := .none }
            (adv next { s.setReg 4 (mergeW .s64 (s.reg 4) ((s.reg 4 % two64 + imm % two64) % two64)) with
              flags := (addF .s64 (s.reg 4) imm).2 })
          rw [hm]
          exact ((hs.write (r := 4) (t := .sp (d - imm)) rfl (by show ρ.sp0 - _ < two64; omega)).setFlags (flagsOK_none _ _)).setRip next
      · cases hc : Nat.ble (d + imm) L.F with
        | false => rw [hc] at h; cases h
        | true =>
          rw [hc, Bool.cond_true] at h
          injection h with h; subst h
          rw [Nat.ble_eq] at hc
          have hv : (s.reg 4 % two64 + two64 - imm % two64) % two64 = ρ.sp0 - (d + imm) := by
            rw [h4, Nat.mod_eq_of_lt (a := ρ.sp0 - d) (by omega), Nat.mod_eq_of_lt (a := imm) (by omega)]
            have e : ρ.sp0 - d + two64 - imm = ρ.sp0 - (d + imm) + two64 := by omega
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hm : mergeW .s64 (s.reg 4) ((s.reg 4 % two64 + two64 - imm % two64) % two64) = ρ.sp0 - (d + imm) := by
            show ((s.reg 4 % two64 + two64 - imm % two64) % two64) % two64 = _
            rw [Nat.mod_mod, hv]
          refine ⟨?_, rfl⟩
          show Sim L ρ { σ.set 4 (.sp (d + imm)) with flags := .none }
            (adv next { s.setReg 4 (mergeW .s64 (s.reg 4) ((s.reg 4 % two64 + two64 - imm % two64) % two64)) with
              flags := (subF .s64 (s.reg 4) imm).2 })
          rw [hm]
          exact ((hs.write (r := 4) (t := .sp (d + imm)) rfl (by show ρ.sp0 - _ < two64; omega)).setFlags (flagsOK_none _ _)).setRip next

/-- `push` when the slot below `rsp` is writable. -/
theorem pushVal_ok (v rip' : Nat) (s : State) (a : Nat) (ha : ((two64 - 8) + s.reg 4) % two64 = a)
    (hk : checkAccess s.mem Perm.writable a 8 = none) :
    pushVal v rip' s = { s.setReg 4 a with mem := storeLE s.mem a v 8, rip := rip' } := by
  unfold pushVal
  subst ha
  simp only [hk]

theorem pop_ok (r next : Nat) (s : State) (a : Nat) (ha : s.reg 4 = a)
    (hk : checkAccess s.mem Perm.readable a 8 = none) :
    Exec.pop r next s = adv next ((s.setReg 4 ((a + 8) % two64)).setReg r (loadLE s.mem a 8)) := by
  unfold Exec.pop
  subst ha
  simp only [hk]

theorem push_sim {L ρ σ σ' s} (hs : Sim L ρ σ s) {t : Sym} (h : symPush L.F t σ = some σ') {v : Nat}
    (hv : v = eval ρ t) (hb : v < two64) (next : Nat) :
    Sim L ρ σ' (pushVal v next s) ∧ (pushVal v next s).rip = next := by
  unfold symPush at h
  cases hr : σ.reg 4 <;> rw [hr] at h <;> try (cases h; done)
  next d =>
    cases hc : slotOK L.F (d + 8) with
    | false => simp only [hc, Bool.cond_false, reduceCtorEq] at h
    | true =>
      simp only [hc, Bool.cond_true, Option.some.injEq] at h
      subst h
      have h4 : s.reg 4 = ρ.sp0 - d := by rw [hs.reg 4, hr]; rfl
      obtain ⟨_, _, hF⟩ := slotOK_spec hc
      have hfit := hs.mem.fits
      have htop := hs.mem.top
      have ha : ((two64 - 8) + s.reg 4) % two64 = ρ.sp0 - (d + 8) := by
        have e : (two64 - 8) + (ρ.sp0 - d) = ρ.sp0 - (d + 8) + two64 := by omega
        rw [h4, e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hk : checkAccess s.mem Perm.writable (ρ.sp0 - (d + 8)) 8 = none :=
        stackAccess hs hc Perm.writable rfl
      rw [pushVal_ok v next s _ ha hk]
      exact ⟨((hs.store hc hv hb).write (r := 4) (t := .sp (d + 8)) rfl (by show ρ.sp0 - _ < two64; omega)).setRip next, rfl⟩

theorem pop_sim {L ρ σ σ' s} (hs : Sim L ρ σ s) {r : Nat} (h : symPop L.F r σ = some σ') (next : Nat) :
    Sim L ρ σ' (Exec.pop r next s) ∧ (Exec.pop r next s).rip = next := by
  unfold symPop at h
  cases hr : σ.reg 4 <;> rw [hr] at h <;> try (cases h; done)
  next d =>
    cases hc : slotOK L.F d with
    | false => simp only [hc, Bool.cond_false, reduceCtorEq] at h
    | true =>
      simp only [hc, Bool.cond_true] at h
      cases ht : slotGet σ.slots d with
      | none => rw [ht] at h; cases h
      | some t =>
        rw [ht] at h
        injection h with h; subst h
        have h4 : s.reg 4 = ρ.sp0 - d := by rw [hs.reg 4, hr]; rfl
        obtain ⟨_, h8, hF⟩ := slotOK_spec hc
        have hfit := hs.mem.fits
        have htop := hs.mem.top
        have hk : checkAccess s.mem Perm.readable (ρ.sp0 - d) 8 = none :=
          stackAccess hs hc Perm.readable rfl
        have ha : (ρ.sp0 - d + 8) % two64 = ρ.sp0 - (d - 8) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hl := (hs.slots _ _ ht).2
        have hb : loadLE s.mem (ρ.sp0 - d) 8 < two64 :=
          Nat.lt_of_lt_of_le (loadLE_lt _ _ _) (by decide)
        rw [pop_ok r next s _ h4 hk, ha]
        exact ⟨(((hs.write (r := 4) (t := .sp (d - 8)) rfl (by show ρ.sp0 - _ < two64; omega)).write (r := r) hl hb)).setRip next, rfl⟩

/-! ## Multiplication and element addresses -/

/-- `(M - q % M) % M` is `t % M` when `q + t` is a multiple of `M`. -/
theorem neg_mod {M q t k : Nat} (hM : 0 < M) (h : q + t = M * k) : (M - q % M) % M = t % M := by
  have h1 : (q % M + t % M) % M = 0 := by rw [← Nat.add_mod, h, Nat.mul_mod_right]
  have h2 := Nat.mod_lt q hM
  have h3 := Nat.mod_lt t hM
  have h4 : q % M + t % M = 0 ∨ q % M + t % M = M := by
    rcases Nat.lt_or_ge (q % M + t % M) M with h | h
    · rw [Nat.mod_eq_of_lt h] at h1; exact Or.inl h1
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at h1; exact Or.inr (by omega)
  rcases h4 with h4 | h4
  · rw [show q % M = 0 by omega, show t % M = 0 by omega, Nat.sub_zero, Nat.mod_self]
  · rw [show M - q % M = t % M by omega, Nat.mod_mod]

/-- The truncated signed product has the bits of the unsigned one. -/
theorem imulF_val (s : Sz) (x y : Nat) : (imulF s x y).1 = (x % s.mod * (y % s.mod)) % s.mod := by
  have hM := Sz.mod_pos s
  have habs : ∀ z, msb s z = true → absS s z = s.mod - z % s.mod := by
    intro z hz
    have h0 : 0 < z % s.mod := by
      have h1 : s.half ≤ z % s.mod := Nat.le_of_ble_eq_true hz
      have h2 : 0 < s.half := by cases s <;> decide
      omega
    show (bif msb s z then negS s z else z % s.mod) = _
    rw [hz, Bool.cond_true]
    exact Nat.mod_eq_of_lt (by omega)
  have hpos : ∀ z, msb s z = false → absS s z = z % s.mod := by
    intro z hz
    show (bif msb s z then negS s z else z % s.mod) = _
    rw [hz, Bool.cond_false]
  show (bif (msb s x != msb s y) then negS s (absS s x * absS s y % s.mod) else absS s x * absS s y % s.mod)
    = _
  have hxm : x % s.mod < s.mod := Nat.mod_lt _ hM
  have hym : y % s.mod < s.mod := Nat.mod_lt _ hM
  have neg : ∀ v, negS s (v % s.mod) = (s.mod - v % s.mod) % s.mod := fun v => by
    show (s.mod - v % s.mod % s.mod) % s.mod = _
    rw [Nat.mod_mod]
  cases hx : msb s x <;> cases hy : msb s y
  · rw [hpos x hx, hpos y hy]; rfl
  · rw [hpos x hx, habs y hy]
    show negS s (x % s.mod * (s.mod - y % s.mod) % s.mod) = _
    rw [neg]
    refine neg_mod hM (k := x % s.mod) ?_
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hym), Nat.mul_comm]
  · rw [habs x hx, hpos y hy]
    show negS s ((s.mod - x % s.mod) * (y % s.mod) % s.mod) = _
    rw [neg]
    refine neg_mod hM (k := y % s.mod) ?_
    rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hxm)]
  · rw [habs x hx, habs y hy]
    show (s.mod - x % s.mod) * (s.mod - y % s.mod) % s.mod = _
    generalize hq : (s.mod - x % s.mod) * (s.mod - y % s.mod) = q
    have h1 : (s.mod - q % s.mod) % s.mod = (x % s.mod * (s.mod - y % s.mod)) % s.mod := by
      refine neg_mod hM (k := s.mod - y % s.mod) ?_
      rw [← hq, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hxm)]
    have h2 : (s.mod - (x % s.mod * (s.mod - y % s.mod)) % s.mod) % s.mod
        = (x % s.mod * (y % s.mod)) % s.mod := by
      refine neg_mod hM (k := x % s.mod) ?_
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hym), Nat.mul_comm]
    have inv : ∀ v, v < s.mod → (s.mod - (s.mod - v) % s.mod) % s.mod = v := by
      intro v hv
      rcases Nat.eq_zero_or_pos v with h | h
      · subst h; rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (show s.mod - v < s.mod by omega), Nat.sub_sub_self (Nat.le_of_lt hv),
          Nat.mod_eq_of_lt hv]
    rw [← inv (q % s.mod) (Nat.mod_lt _ hM), h1, h2]

theorem isLit4_spec {t : Sym} (h : isLit4 t = true) : t = .lit 4 := by
  cases t <;> simp only [isLit4, Bool.false_eq_true] at h
  rw [Nat.eq_of_beq_eq_true h]

theorem mul4_eval {ρ : Rho} {t i : Sym} (h : mul4? t = some i) :
    eval ρ t = (eval ρ i % two64 * 4) % two64 := by
  cases t with
  | bin op w x y =>
    cases op <;> cases w <;> simp only [mul4?, reduceCtorEq] at h
    cases hy : isLit4 y with
    | true =>
      rw [hy, Bool.cond_true] at h; injection h with h; subst h
      rw [isLit4_spec hy]; rfl
    | false =>
      rw [hy, Bool.cond_false] at h
      cases hx : isLit4 x with
      | false => rw [hx] at h; cases h
      | true =>
        rw [hx, Bool.cond_true] at h; injection h with h; subst h
        rw [isLit4_spec hx]
        show (4 % two64 * (eval ρ y % two64)) % two64 = _
        rw [Nat.mul_comm]; rfl
  | _ => cases h

theorem elemPair_eval {ρ : Rho} {x y a i : Sym} (h : elemPair? x y = some (a, i)) :
    eval ρ x = (ρ.region (eval ρ a)).ptr ∧ eval ρ y = (eval ρ i % two64 * 4) % two64 := by
  unfold elemPair? at h
  split at h
  · next a' i' hx hy =>
    injection h with h; injection h with h1 h2; subst h1; subst h2
    refine ⟨?_, mul4_eval hy⟩
    cases x <;> simp only [sptr?, reduceCtorEq, Option.some.injEq] at hx
    subst hx; rfl
  · cases h

theorem elemAddr_eval {ρ : Rho} {t a i : Sym} (h : elemAddr? t = some (a, i)) :
    eval ρ t = ((ρ.region (eval ρ a)).ptr % two64 + (eval ρ i % two64 * 4) % two64 % two64) % two64 := by
  cases t with
  | bin op w x y =>
    cases op <;> cases w <;> simp only [elemAddr?, reduceCtorEq] at h
    show (eval ρ x % two64 + eval ρ y % two64) % two64 = _
    split at h
    · next p hp =>
      injection h with h; subst h
      obtain ⟨h1, h2⟩ := elemPair_eval (ρ := ρ) hp
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := elemPair_eval (ρ := ρ) h
      rw [h1, h2, Nat.add_comm]
  | _ => cases h

/-- A checked element load reads element `j` of one of the regions. -/
theorem elemAt_sound {K L ρ σ s base disp a i} (hK : NamesOK K ρ) (hs : Sim L ρ σ s)
    (h : elemAt K σ base disp = some (a, i)) :
    ∃ g ∈ L.data, ∃ j, j < g.words.length ∧ (disp + s.reg base) % two64 = g.ptr + 4 * j ∧
      eval ρ (.elem a i) = g.words.getD j 0 := by
  unfold elemAt at h
  cases hd : Nat.beq disp 0 with
  | false => rw [hd] at h; cases h
  | true =>
  rw [hd, Bool.cond_true] at h
  split at h
  · next a' i' he =>
    cases hk : σ.known (mkNot K (mkBin K .ult true i' (.slen a'))) with
    | false => rw [hk] at h; cases h
    | true =>
    rw [hk, Bool.cond_true] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    have hd0 := Nat.eq_of_beq_eq_true hd
    have hf := hs.facts _ (SymSt.known_mem hk)
    rw [mkNot_eval hK, mkBin_eval hK] at hf
    have hlt : eval ρ i' % two64 < eval ρ (.slen a') % two64 := by
      cases hb : Nat.blt (eval ρ i' % two64) (eval ρ (.slen a') % two64) with
      | true => exact Nat.le_of_ble_eq_true hb
      | false =>
        have e : BinOp.eval .ult true (eval ρ i') (eval ρ (.slen a')) = 0 := by
          show b2n (Nat.blt (eval ρ i' % two64) (eval ρ (.slen a') % two64)) = 0
          rw [hb]; rfl
        rw [e] at hf; cases hf
    have hlen := slen_le hK a'
    have hlen2 : eval ρ (.slen a') % two64 = eval ρ (.slen a') :=
      Nat.mod_eq_of_lt (by simp only [two64] at hlen ⊢; omega)
    rw [hlen2] at hlt
    have hok := region_ok hK (eval ρ a')
    have hmem : ρ.region (eval ρ a') ∈ L.data := by
      have hj : eval ρ i' % two64 < (ρ.region (eval ρ a')).words.length := hlt
      rw [← hs.data]
      unfold Rho.region at hj ⊢
      rw [List.getD_eq_getElem?_getD] at hj ⊢
      cases hr : ρ.data[eval ρ a']? with
      | none => rw [hr] at hj; cases hj
      | some g => exact List.mem_of_getElem? hr
    have hj : eval ρ i' % two64 < (ρ.region (eval ρ a')).words.length := hlt
    refine ⟨_, hmem, eval ρ i' % two64, hj, ?_, rfl⟩
    have hfit := hok.1
    have hr : s.reg base = (ρ.region (eval ρ a')).ptr + 4 * (eval ρ i' % two64) := by
      rw [hs.reg base, elemAddr_eval he]
      generalize (ρ.region (eval ρ a')).ptr = p at hfit ⊢
      generalize (ρ.region (eval ρ a')).words.length = n at hfit hj
      generalize eval ρ i' % two64 = j at hj ⊢
      simp only [two64] at hfit ⊢
      omega
    rw [hd0, hr, Nat.zero_add, Nat.mod_eq_of_lt]
    simp only [two64] at hfit hj ⊢
    omega
  · cases h

theorem symOp_sound {K L ρ σ σ' s} (hK : NamesOK K ρ) (o : Oracle) (i : Instr) (next : Nat)
    (h : symOp K L.F i σ = some σ') (hs : Sim L ρ σ s) :
    Sim L ρ σ' (exec o i next s) ∧ (exec o i next s).rip = next := by
  have hm : ∀ (d v : Nat) (t : Sym), v = eval ρ t → v < two64 →
      Sim L ρ (σ.set d t) (adv next (s.setReg d v)) := fun _ _ _ a b => (hs.write a b).setRip next
  cases i with
  | movRR w d src =>
    cases w <;> simp only [symOp, reduceCtorEq] at h
    · injection h with h; subst h
      exact ⟨hm d (s.reg src % two32) _ (by rw [mkTrunc32_eval hK, hs.reg src])
        (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), rfl⟩
    · injection h with h; subst h
      exact ⟨hm d (s.reg src % two64) _ (by rw [Nat.mod_eq_of_lt (hs.bound src), hs.reg src])
        (Nat.mod_lt _ (by decide)), rfl⟩
  | movRI w d imm =>
    cases w <;> simp only [symOp, reduceCtorEq] at h
    · injection h with h; subst h
      exact ⟨hm d (imm % two32) _ rfl (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)), rfl⟩
    · injection h with h; subst h
      exact ⟨hm d (imm % two64) _ rfl (Nat.mod_lt _ (by decide)), rfl⟩
  | aluRR op w d src =>
    simp only [symOp] at h
    split at h
    · next wb hw =>
      have := wOf_spec hw; subst this
      cases h4 : Nat.beq d 4 with
      | true => rw [h4] at h; cases h
      | false =>
        rw [h4, Bool.cond_false] at h
        injection h with h; subst h
        exact alu_sim hK hs op wb d (σ.reg src) (s.reg src) next (hs.reg src)
    · cases h
  | aluRI op w d imm =>
    simp only [symOp] at h
    split at h
    · next wb hw =>
      have := wOf_spec hw; subst this
      cases h4 : Nat.beq d 4 with
      | true =>
        rw [h4, Bool.cond_true] at h
        have := Nat.eq_of_beq_eq_true h4; subst this
        exact adjust_sim hs h next
      | false =>
        rw [h4, Bool.cond_false] at h
        injection h with h; subst h
        have e : alu op (szW wb) d imm next s = alu op (szW wb) d (imm % (szW wb).mod) next s := by
          unfold alu; rw [aluRes_mod]
        show Sim L ρ _ (alu op (szW wb) d imm next s) ∧ (alu op (szW wb) d imm next s).rip = next
        rw [e]
        exact alu_sim hK hs op wb d (.lit (imm % (szW wb).mod)) _ next rfl
    · cases h
  | push r =>
    simp only [symOp] at h
    exact push_sim hs h (hs.reg r) (hs.bound r) next
  | pop r =>
    simp only [symOp] at h
    exact pop_sim hs h next
  | load w d base disp =>
    cases w with
    | s8 => simp [symOp] at h
    | s16 => simp [symOp] at h
    | s32 =>
      simp only [symOp] at h
      split at h
      · next a i he =>
        injection h with h; subst h
        obtain ⟨g, hg, j, hj, haddr, hval⟩ := elemAt_sound hK hs he
        have r := hs.mem.data g hg
        have hk : checkAccess s.mem Perm.readable (g.ptr + 4 * j) Sz.s32.bytes = none := by
          have := r.fits.1
          refine checkAccess_none _ _ _ _ (by show g.ptr + 4 * j + 4 ≤ two64; omega)
            (fun x h1 h2 => r.readable x (by omega) ?_)
          simp only [Sz.bytes] at h2; omega
        have hw : loadLE s.mem (g.ptr + 4 * j) 4 = g.words.getD j 0 := r.words j hj
        have hlt : g.words.getD j 0 < two32 := by rw [← hval]; exact elem_lt hK a i
        have e : exec o (.load .s32 d base disp) next s = adv next (s.setReg d (g.words.getD j 0)) := by
          show loadOp .s32 d ((disp + s.reg base) % two64) next s = _
          unfold loadOp
          rw [haddr]
          simp only [hk]
          show adv next (s.setReg d (loadLE s.mem (g.ptr + 4 * j) 4 % two32)) = _
          rw [hw, Nat.mod_eq_of_lt hlt]
        rw [e]
        exact ⟨hm d _ _ (by rw [norm_eval hK, hval]) (Nat.lt_trans hlt (by decide)), rfl⟩
      · cases h
    | s64 =>
    simp only [symOp] at h
    split at h
    · next d0 hd =>
      split at h
      · next t ht =>
        injection h with h; subst h
        obtain ⟨hok, haddr⟩ := symSlotAddr_sound hs hd
        have hl := (hs.slots _ _ ht).2
        have hb : loadLE s.mem (ρ.sp0 - d0) 8 < two64 :=
          Nat.lt_of_lt_of_le (loadLE_lt _ _ _) (by decide)
        have hk : checkAccess s.mem Perm.readable (ρ.sp0 - d0) Sz.s64.bytes = none :=
          stackAccess hs hok Perm.readable rfl
        have e : exec o (.load .s64 d base disp) next s
            = adv next (s.setReg d (loadLE s.mem (ρ.sp0 - d0) 8)) := by
          show loadOp .s64 d ((disp + s.reg base) % two64) next s = _
          unfold loadOp
          rw [haddr]
          simp only [hk]
          show adv next (s.setReg d (loadLE s.mem (ρ.sp0 - d0) 8 % two64)) = _
          rw [Nat.mod_eq_of_lt hb]
        rw [e]
        exact ⟨hm d _ _ hl hb, rfl⟩
      · cases h
    · cases h
  | imul w d src =>
    simp only [symOp] at h
    split at h
    · next wb hw =>
      have := wOf_spec hw; subst this
      cases h4 : Nat.beq d 4 with
      | true => rw [h4] at h; cases h
      | false =>
        rw [h4, Bool.cond_false] at h
        injection h with h; subst h
        have hv : (imulF (szW wb) (s.reg d) (s.reg src)).1
            = eval ρ (mkBin K .mul wb (σ.reg d) (σ.reg src)) := by
          rw [mkBin_eval hK, imulF_val, hs.reg d, hs.reg src]; rfl
        have hlt : (imulF (szW wb) (s.reg d) (s.reg src)).1 < (szW wb).mod := by
          rw [imulF_val]; exact Nat.mod_lt _ (Sz.mod_pos _)
        have e : exec o (.imul (szW wb) d src) next s
            = adv next { s.setReg d (imulF (szW wb) (s.reg d) (s.reg src)).1 with
                flags := (imulF (szW wb) (s.reg d) (s.reg src)).2 } := by
          show adv next { s.setW (szW wb) d _ with flags := _ } = _
          unfold State.setW
          rw [mergeW_szW _ _ _ hlt]
        rw [e]
        exact ⟨((hs.write hv (Nat.lt_of_lt_of_le hlt (szW_le wb))).setFlags (flagsOK_none _ _)).setRip next, rfl⟩
    · cases h
  | store w base disp src =>
    cases w <;> simp only [symOp, reduceCtorEq] at h
    split at h
    · next d0 hd =>
      injection h with h; subst h
      obtain ⟨hok, haddr⟩ := symSlotAddr_sound hs hd
      have hk : checkAccess s.mem Perm.writable (ρ.sp0 - d0) Sz.s64.bytes = none :=
        stackAccess hs hok Perm.writable rfl
      have e : exec o (.store .s64 base disp src) next s
          = adv next { s with mem := storeLE s.mem (ρ.sp0 - d0) (s.reg src) 8 } := by
        show storeOp .s64 ((disp + s.reg base) % two64) (s.reg src) next s = _
        unfold storeOp
        rw [haddr]
        simp only [hk]
        rfl
      rw [e]
      exact ⟨(hs.store hok (hs.reg src) (hs.bound src)).setRip next, rfl⟩
    · cases h
  | setcc cc dst =>
    simp only [symOp] at h
    split at h
    · next c hc =>
      injection h with h; subst h
      have hf := hs.flags cc c hc
      have hc1 := condRaw_bool ρ _ _ _ hc
      have hv : (bif truth (eval ρ c) then 1 else 0) = eval ρ c := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h | h <;> rw [h] <;> rfl
      have e : exec o (.setcc cc dst) next s
          = adv next (s.setReg dst (s.reg dst - s.reg dst % 256 + eval ρ c % 256)) := by
        simp only [exec, hf]
        show adv next (s.setReg dst (s.reg dst - s.reg dst % 256
          + (bif truth (eval ρ c) then 1 else 0) % 256)) = _
        rw [hv]
      rw [e]
      refine ⟨hm dst _ _ ?_ ?_, rfl⟩
      · rw [hs.reg dst]; simp only [eval]; rw [simpC_eval hK]
      · have h1 := hs.bound dst
        have h2 : s.reg dst / 256 < 72057594037927936 := by simp only [two64] at h1; omega
        have h3 := Nat.div_add_mod (s.reg dst) 256
        have h4 := Nat.mod_lt (eval ρ c) (by decide : 0 < 256)
        show _ < 18446744073709551616
        omega
    · cases h
  | movzxB dst src =>
    simp only [symOp] at h
    injection h with h; subst h
    have e : exec o (.movzxB dst src) next s = adv next (s.setReg dst (s.reg src % 256)) := by
      show adv next (s.setReg dst (s.reg src % 256 % two32)) = _
      rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide))]
    rw [e]
    refine ⟨hm dst _ _ (by rw [mkLow8_eval hK, hs.reg src])
      (Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)), rfl⟩
  | nop =>
    simp only [symOp] at h
    injection h with h; subst h
    exact ⟨hs.setRip next, rfl⟩
  | _ => simp [symOp] at h

/-- Dropping slots by offset keeps what `slotGet` finds. -/
theorem slotGet_filter {r d : Nat} {t : Sym} {l : List (Nat × Sym)}
    (h : slotGet (l.filter fun p => Nat.ble p.1 r) d = some t) : slotGet l d = some t := by
  have hd : Nat.ble d r = true := by
    induction l with
    | nil => cases h
    | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      rw [List.filter_cons] at h
      split at h
      · next hk =>
        simp only [slotGet] at h
        cases hkd : Nat.beq k d with
        | true => rw [← Nat.eq_of_beq_eq_true hkd]; exact hk
        | false => rw [hkd, Bool.cond_false] at h; exact ih h
      · exact ih h
  induction l with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨k, v⟩ := p
    rw [List.filter_cons] at h
    simp only [slotGet]
    cases hkd : Nat.beq k d with
    | true =>
      rw [Nat.eq_of_beq_eq_true hkd, ite_eq_left hd] at h
      simpa only [slotGet, Nat.beq_refl, Bool.cond_true] using h
    | false =>
      rw [Bool.cond_false]
      refine ih ?_
      split at h
      · simpa only [slotGet, hkd, Bool.cond_false] using h
      · exact h

theorem symStep_sound {K L ρ σ σ' s} (hK : NamesOK K ρ) (o : Oracle) (i : Instr) (next : Nat)
    (h : symStep K L.F i σ = some σ') (hs : Sim L ρ σ s) :
    Sim L ρ σ' (exec o i next s) ∧ (exec o i next s).rip = next := by
  unfold symStep at h
  split at h
  · next σ'' ho =>
    obtain ⟨hs', hrip⟩ := symOp_sound hK o i next ho hs
    unfold signalSafe at h
    split at h
    · injection h with h; subst h
      exact ⟨⟨hs'.running, hs'.len, hs'.reg, hs'.bound, hs'.flags,
        fun d t ht => hs'.slots d t (slotGet_filter ht), hs'.mem, hs'.quiet, hs'.data, hs'.facts,
        hs'.slot⟩,
        hrip⟩
    · cases h
  · cases h

end X64.Chk
