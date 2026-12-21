/- Symbolic values for the certificate checker.

   Leaves name things the checker does not need to know: block parameters, source
   results, entry register values, stack addresses, unknowns. A compound term that the
   source block computes is replaced by the name of that result, so terms stay shallow
   and comparing them is cheap for the kernel. -/
import machine.lean.X64.Machine

namespace X64.Chk

/-- `omega` negates an `↔` or `∧` goal classically, so split those first. The project allows
    `propext` and `Quot.sound` only. -/
macro "omega_nc" : tactic =>
  `(tactic| ((repeat' (first | apply Iff.intro | apply And.intro | intro _)) <;> omega))

inductive BinOp where
  | add | sub | mul | and_ | or_ | xor | eq | ult | slt | carry | ovfAdd | ovfSub
  deriving DecidableEq, Repr, Inhabited

inductive UnOp where
  | trunc32 | lnot | eqz | low8
  deriving DecidableEq, Repr, Inhabited

/-- `w = true` means 64-bit, `false` 32-bit. -/
inductive Sym where
  | lit (n : Nat)
  | var (k : Nat)
  | res (i : Nat)
  | ent (r : Nat)
  | sp (d : Nat)
  | opq (i : Nat)
  | bin (op : BinOp) (w : Bool) (a b : Sym)
  | un (op : UnOp) (w : Bool) (a : Sym)
  | ins8 (old v : Sym)
  /-- Address, length and element `i` of the data region named by `a`. -/
  | sptr (a : Sym)
  | slen (a : Sym)
  | elem (a i : Sym)
  deriving Repr, Inhabited

/-- A readable data region: the 32-bit words `words` starting at `ptr`. A value of shape
    `slice` is the index of a region. -/
structure Region where
  ptr : Nat
  words : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The region lies inside the address space and holds 32-bit words. -/
def Region.ok (g : Region) : Prop := g.ptr + 4 * g.words.length ≤ two64 ∧ ∀ w ∈ g.words, w < two32

def Region.none : Region := ⟨0, []⟩

def BinOp.code : BinOp → Nat
  | .add => 0 | .sub => 1 | .and_ => 2 | .or_ => 3 | .xor => 4 | .eq => 5 | .ult => 6
  | .slt => 7 | .carry => 8 | .ovfAdd => 9 | .ovfSub => 10 | .mul => 11

def UnOp.code : UnOp → Nat
  | .trunc32 => 0 | .lnot => 1 | .eqz => 2 | .low8 => 3

def Sym.beq : Sym → Sym → Bool
  | .lit a, s => match s with | .lit b => Nat.beq a b | _ => false
  | .var a, s => match s with | .var b => Nat.beq a b | _ => false
  | .res a, s => match s with | .res b => Nat.beq a b | _ => false
  | .ent a, s => match s with | .ent b => Nat.beq a b | _ => false
  | .sp a, s => match s with | .sp b => Nat.beq a b | _ => false
  | .opq a, s => match s with | .opq b => Nat.beq a b | _ => false
  | .bin o w a b, s =>
    match s with
    | .bin o' w' a' b' => Nat.beq o.code o'.code && beqB w w' && Sym.beq a a' && Sym.beq b b'
    | _ => false
  | .un o w a, s =>
    match s with
    | .un o' w' a' => Nat.beq o.code o'.code && beqB w w' && Sym.beq a a'
    | _ => false
  | .ins8 a b, s => match s with | .ins8 a' b' => Sym.beq a a' && Sym.beq b b' | _ => false
  | .sptr a, s => match s with | .sptr a' => Sym.beq a a' | _ => false
  | .slen a, s => match s with | .slen a' => Sym.beq a a' | _ => false
  | .elem a i, s => match s with | .elem a' i' => Sym.beq a a' && Sym.beq i i' | _ => false

theorem eq_of_beqB {a b : Bool} (h : beqB a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem BinOp.eq_of_code {a b : BinOp} (h : Nat.beq a.code b.code = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem UnOp.eq_of_code {a b : UnOp} (h : Nat.beq a.code b.code = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem Sym.eq_of_beq : ∀ {a b : Sym}, a.beq b = true → a = b := by
  intro a
  induction a with
  | lit n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | var n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | res n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | ent n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | sp n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | opq n => intro b h; cases b <;> simp [Sym.beq] at h; rw [h]
  | bin o w x y ihx ihy =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨⟨ho, hw⟩, hx⟩, hy⟩ := h
    rw [BinOp.eq_of_code ho, eq_of_beqB hw, ihx hx, ihy hy]
  | un o w x ihx =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨ho, hw⟩, hx⟩ := h
    rw [UnOp.eq_of_code ho, eq_of_beqB hw, ihx hx]
  | ins8 x y ihx ihy =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨hx, hy⟩ := h
    rw [ihx hx, ihy hy]
  | sptr x ihx =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.false_eq_true] at h
    rw [ihx h]
  | slen x ihx =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.false_eq_true] at h
    rw [ihx h]
  | elem x y ihx ihy =>
    intro b h
    cases b <;> simp only [Sym.beq, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨hx, hy⟩ := h
    rw [ihx hx, ihy hy]

/-! ## Meaning -/

@[inline] def szW (w : Bool) : Sz := bif w then .s64 else .s32
@[inline] def b2n (b : Bool) : Nat := bif b then 1 else 0

def ovfAddB (s : Sz) (x y : Nat) : Bool :=
  let a := x % s.mod
  let b := y % s.mod
  let r := (a + b) % s.mod
  (msb s a == msb s b) && (msb s r != msb s a)

def ovfSubB (s : Sz) (x y : Nat) : Bool :=
  let a := x % s.mod
  let b := y % s.mod
  let r := (a + s.mod - b) % s.mod
  (msb s a != msb s b) && (msb s r != msb s a)

def BinOp.eval (op : BinOp) (w : Bool) (x y : Nat) : Nat :=
  let s := szW w
  let a := x % s.mod
  let b := y % s.mod
  match op with
  | .add => (a + b) % s.mod
  | .sub => (a + s.mod - b) % s.mod
  | .mul => (a * b) % s.mod
  | .and_ => Nat.land a b
  | .or_ => Nat.lor a b
  | .xor => Nat.xor a b
  | .eq => b2n (Nat.beq a b)
  | .ult => b2n (Nat.blt a b)
  | .slt => b2n (Nat.blt ((a + s.half) % s.mod) ((b + s.half) % s.mod))
  | .carry => b2n (Nat.ble s.mod (a + b))
  | .ovfAdd => b2n (ovfAddB s x y)
  | .ovfSub => b2n (ovfSubB s x y)

def UnOp.eval (op : UnOp) (w : Bool) (x : Nat) : Nat :=
  match op with
  | .trunc32 => x % two32
  | .lnot => b2n (Nat.beq x 0)
  | .eqz => b2n (Nat.beq (x % (szW w).mod) 0)
  | .low8 => x % 256

structure Rho where
  var : List Nat
  res : List Nat
  ent : List Nat
  sp0 : Nat
  opq : List Nat
  data : List Region

@[inline] def Rho.region (ρ : Rho) (i : Nat) : Region := ρ.data.getD i Region.none

def eval (ρ : Rho) : Sym → Nat
  | .lit n => n
  | .var k => ρ.var.getD k 0
  | .res i => ρ.res.getD i 0
  | .ent r => ρ.ent.getD r 0
  | .sp d => ρ.sp0 - d
  | .opq i => ρ.opq.getD i 0
  | .bin op w a b => op.eval w (eval ρ a) (eval ρ b)
  | .un op w a => op.eval w (eval ρ a)
  | .ins8 old v => eval ρ old - eval ρ old % 256 + eval ρ v % 256
  | .sptr a => (ρ.region (eval ρ a)).ptr
  | .slen a => (ρ.region (eval ρ a)).words.length
  | .elem a i => (ρ.region (eval ρ a)).words.getD (eval ρ i % two64) 0

@[inline] def truth (n : Nat) : Bool := !Nat.beq n 0

theorem truth_b2n (x : Bool) : truth (b2n x) = x := by cases x <;> rfl
theorem b2n_le_one (x : Bool) : b2n x ≤ 1 := by cases x <;> decide

/-! ## Shapes and names -/

/-- `slice` values name a data region and travel as two machine words (pointer, length);
    `unit` has one value and no machine word. -/
inductive Shape where
  | w32 | w64 | bool | slice | unit
  deriving DecidableEq, Repr, Inhabited

def Shape.bound : Shape → Nat
  | .w32 => two32 | .w64 => two64 | .bool => 2 | .slice => two64 | .unit => 1

def Shape.beq : Shape → Shape → Bool
  | .w32, .w32 => true
  | .w64, .w64 => true
  | .bool, .bool => true
  | .slice, .slice => true
  | .unit, .unit => true
  | _, _ => false

/-- Values of this shape fit in 32 bits. -/
def Shape.is32 : Shape → Bool
  | .w32 => true | .bool => true | .unit => true | .w64 => false | .slice => false

theorem Shape.eq_of_beq {a b : Shape} (h : a.beq b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

theorem Shape.bound_le (sh : Shape) : sh.bound ≤ two64 := by cases sh <;> decide
theorem Shape.bound_pos (sh : Shape) : 0 < sh.bound := by cases sh <;> decide
theorem Shape.is32_bound {sh : Shape} (h : sh.is32 = true) : sh.bound ≤ two32 := by
  cases sh <;> first | decide | cases h

structure Names where
  vars : List Shape
  ress : List Shape
  /-- source result `i` is the compound term `t` -/
  defs : List (Sym × Nat)

structure NamesOK (K : Names) (ρ : Rho) : Prop where
  var : ∀ k, ρ.var.getD k 0 < (K.vars.getD k .w64).bound
  res : ∀ i, ρ.res.getD i 0 < (K.ress.getD i .w64).bound
  defs : ∀ t i, (t, i) ∈ K.defs → eval ρ t = ρ.res.getD i 0
  data : ∀ g ∈ ρ.data, g.ok

def BinOp.isPred : BinOp → Bool
  | .eq => true | .ult => true | .slt => true | .carry => true
  | .ovfAdd => true | .ovfSub => true | _ => false

/-- Syntactically known to be 0 or 1. -/
def isBool (K : Names) : Sym → Bool
  | .lit n => Nat.ble n 1
  | .var k => Shape.beq (K.vars.getD k .w64) .bool
  | .res i => Shape.beq (K.ress.getD i .w64) .bool
  | .bin op _ _ _ => op.isPred
  | .un op _ _ => (match op with | .lnot => true | .eqz => true | _ => false)
  | _ => false

/-- Syntactically known to be below `2^32`. -/
def is32 (K : Names) : Sym → Bool
  | .lit n => Nat.blt n two32
  | .var k => (K.vars.getD k .w64).is32
  | .res i => (K.ress.getD i .w64).is32
  | .bin op w _ _ => !w || op.isPred
  | .un _ _ _ => true
  | .elem _ _ => true
  | _ => false

theorem BinOp.eval_pred {op : BinOp} (h : op.isPred = true) (w : Bool) (x y : Nat) :
    op.eval w x y ≤ 1 := by
  cases op <;> simp [BinOp.isPred] at h <;> exact b2n_le_one _

theorem land_lt_mod (s : Sz) (a b : Nat) (hb : b < s.mod) : Nat.land a b < s.mod := by
  have h : s.mod = 2 ^ s.bits := by cases s <;> rfl
  rw [h] at hb ⊢; exact Nat.and_lt_two_pow a hb

theorem lor_lt_mod (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) : Nat.lor a b < s.mod := by
  have h : s.mod = 2 ^ s.bits := by cases s <;> rfl
  rw [h] at ha hb ⊢; exact Nat.or_lt_two_pow ha hb

theorem xor_lt_mod (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) : Nat.xor a b < s.mod := by
  have h : s.mod = 2 ^ s.bits := by cases s <;> rfl
  rw [h] at ha hb ⊢; exact Nat.xor_lt_two_pow ha hb

theorem Sz.mod_pos (s : Sz) : 0 < s.mod := by cases s <;> decide

theorem BinOp.eval_lt (op : BinOp) (w : Bool) (x y : Nat) : op.eval w x y < (szW w).mod := by
  have hm : 0 < (szW w).mod := Sz.mod_pos _
  have ha : x % (szW w).mod < (szW w).mod := Nat.mod_lt _ hm
  have hb : y % (szW w).mod < (szW w).mod := Nat.mod_lt _ hm
  have h2 : 1 < (szW w).mod := by cases w <;> decide
  have hp : ∀ c, b2n c < (szW w).mod := fun c => Nat.lt_of_le_of_lt (b2n_le_one c) h2
  cases op <;> simp only [BinOp.eval]
  · exact Nat.mod_lt _ hm
  · exact Nat.mod_lt _ hm
  · exact Nat.mod_lt _ hm
  · exact land_lt_mod _ _ _ hb
  · exact lor_lt_mod _ _ _ ha hb
  · exact xor_lt_mod _ _ _ ha hb
  all_goals exact hp _

theorem isBool_sound {K ρ} (hK : NamesOK K ρ) : ∀ {t : Sym}, isBool K t = true → eval ρ t ≤ 1 := by
  intro t h
  cases t with
  | lit n => simp [isBool, Nat.ble_eq] at h; exact h
  | var k =>
    have := hK.var k; rw [Shape.eq_of_beq h] at this; simp [Shape.bound] at this; simp [eval]; omega
  | res i =>
    have := hK.res i; rw [Shape.eq_of_beq h] at this; simp [Shape.bound] at this; simp [eval]; omega
  | bin op w a b => exact BinOp.eval_pred h _ _ _
  | un op w a =>
    cases op <;> simp [isBool] at h <;> exact b2n_le_one _
  | ent r => cases h
  | sp d => cases h
  | opq i => cases h
  | ins8 a b => cases h
  | sptr a => cases h
  | slen a => cases h
  | elem a i => cases h

/-- Region lookup, in or out of range, satisfies `Region.ok`. -/
theorem region_ok {K ρ} (hK : NamesOK K ρ) (i : Nat) : (ρ.region i).ok := by
  unfold Rho.region
  rw [List.getD_eq_getElem?_getD]
  cases h : ρ.data[i]? with
  | none => exact ⟨by decide, fun w hw => by cases hw⟩
  | some g => exact hK.data g (List.mem_of_getElem? h)

theorem elem_lt {K ρ} (hK : NamesOK K ρ) (a i : Sym) : eval ρ (.elem a i) < two32 := by
  show (ρ.region (eval ρ a)).words.getD (eval ρ i % two64) 0 < two32
  rw [List.getD_eq_getElem?_getD]
  cases h : (ρ.region (eval ρ a)).words[eval ρ i % two64]? with
  | none => decide
  | some w => exact (region_ok hK _).2 w (List.mem_of_getElem? h)

theorem slen_le {K ρ} (hK : NamesOK K ρ) (a : Sym) : 4 * eval ρ (.slen a) ≤ two64 := by
  have := (region_ok hK (eval ρ a)).1
  show 4 * (ρ.region (eval ρ a)).words.length ≤ two64
  omega

theorem is32_sound {K ρ} (hK : NamesOK K ρ) : ∀ {t : Sym}, is32 K t = true → eval ρ t < two32 := by
  intro t h
  cases t with
  | lit n => simp [is32, Nat.blt_eq] at h; exact h
  | var k =>
    simp only [is32] at h
    exact Nat.lt_of_lt_of_le (hK.var k) (Shape.is32_bound h)
  | res i =>
    simp only [is32] at h
    exact Nat.lt_of_lt_of_le (hK.res i) (Shape.is32_bound h)
  | bin op w a b =>
    simp only [is32, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · subst h; exact BinOp.eval_lt op false _ _
    · exact Nat.lt_of_le_of_lt (BinOp.eval_pred h _ _ _) (by decide)
  | un op w a =>
    cases op <;> simp only [eval, UnOp.eval]
    · exact Nat.mod_lt _ (by decide)
    · exact Nat.lt_of_le_of_lt (b2n_le_one _) (by decide)
    · exact Nat.lt_of_le_of_lt (b2n_le_one _) (by decide)
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 256)) (by decide)
  | ent r => cases h
  | sp d => cases h
  | opq i => cases h
  | ins8 a b => cases h
  | sptr a => cases h
  | slen a => cases h
  | elem a i => exact elem_lt hK a i

/-! ## Value numbering and simplification -/

def lookup : List (Sym × Nat) → Sym → Option Nat
  | [], _ => none
  | (t', i) :: rest, t => bif t'.beq t then some i else lookup rest t

def norm (K : Names) (t : Sym) : Sym :=
  match t with
  | .bin _ _ _ _ => (match lookup K.defs t with | some i => .res i | none => t)
  | .un _ _ _ => (match lookup K.defs t with | some i => .res i | none => t)
  | .elem _ _ => (match lookup K.defs t with | some i => .res i | none => t)
  | _ => t

def mkNot (K : Names) (c : Sym) : Sym :=
  match c with
  | .un .lnot _ c' => bif isBool K c' then c' else norm K (.un .lnot true c)
  | _ => norm K (.un .lnot true c)

def mkEqz (K : Names) (w : Bool) (a : Sym) : Sym :=
  bif isBool K a then mkNot K a else norm K (.un .eqz w a)

/-- A name whose value fits the operand width. -/
def isName (K : Names) (w : Bool) : Sym → Bool
  | .var k => w || is32 K (.var k)
  | .res i => w || is32 K (.res i)
  | _ => false

def mkBin (K : Names) (op : BinOp) (w : Bool) (a b : Sym) : Sym :=
  match op with
  | .xor => bif a.beq b then .lit 0 else norm K (.bin .xor w a b)
  | .and_ => bif a.beq b && isName K w a then a else norm K (.bin .and_ w a b)
  | _ => norm K (.bin op w a b)

def mkLow8 (K : Names) (x : Sym) : Sym :=
  match x with
  | .ins8 _ v => bif isBool K v then v else norm K (.un .low8 true x)
  | _ => bif isBool K x then x else norm K (.un .low8 true x)

def mkTrunc32 (K : Names) (a : Sym) : Sym :=
  bif is32 K a then a else norm K (.un .trunc32 false a)

def simpC (K : Names) : Sym → Sym
  | .un .lnot _ (.un .eqz w a) =>
    let a' := simpC K a
    bif isBool K a' then a' else mkNot K (mkEqz K w a')
  | .un .lnot _ a => mkNot K (simpC K a)
  | .un .eqz w a => mkEqz K w (simpC K a)
  | .bin op w a b => mkBin K op w (simpC K a) (simpC K b)
  | t => t

theorem lookup_mem : ∀ {defs : List (Sym × Nat)} {t i}, lookup defs t = some i → (t, i) ∈ defs := by
  intro defs
  induction defs with
  | nil => intro t i h; cases h
  | cons p rest ih =>
    obtain ⟨t', j⟩ := p
    intro t i h
    simp only [lookup] at h
    cases hb : t'.beq t with
    | true =>
      rw [hb] at h; simp at h
      rw [Sym.eq_of_beq hb, h]; exact List.mem_cons_self
    | false =>
      rw [hb] at h; simp at h
      exact List.mem_cons_of_mem _ (ih h)

theorem norm_eval {K ρ} (hK : NamesOK K ρ) (t : Sym) : eval ρ (norm K t) = eval ρ t := by
  unfold norm
  split
  all_goals first
    | rfl
    | (split
       next i h => exact (hK.defs _ _ (lookup_mem h)).symm
       next => rfl)

theorem lnot_eval (ρ : Rho) (w : Bool) (c : Sym) :
    eval ρ (.un .lnot w c) = b2n (Nat.beq (eval ρ c) 0) := rfl

theorem mkNot_eval {K ρ} (hK : NamesOK K ρ) (c : Sym) :
    eval ρ (mkNot K c) = b2n (Nat.beq (eval ρ c) 0) := by
  unfold mkNot
  split
  · next w c' =>
    cases hb : isBool K c' with
    | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
    | true =>
      simp only [Bool.cond_true]
      have := isBool_sound hK hb
      show eval ρ c' = b2n (Nat.beq (b2n (Nat.beq (eval ρ c') 0)) 0)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> rw [h] <;> rfl
  · rw [norm_eval hK]; rfl

theorem mkEqz_eval {K ρ} (hK : NamesOK K ρ) (w : Bool) (a : Sym) :
    eval ρ (mkEqz K w a) = b2n (Nat.beq (eval ρ a % (szW w).mod) 0) := by
  unfold mkEqz
  cases hb : isBool K a with
  | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
  | true =>
    simp only [Bool.cond_true]
    rw [mkNot_eval hK]
    have h1 := isBool_sound hK hb
    have h2 : eval ρ a < (szW w).mod := Nat.lt_of_le_of_lt h1 (by cases w <;> decide)
    rw [Nat.mod_eq_of_lt h2]

theorem isName_fits {K ρ} (hK : NamesOK K ρ) {w : Bool} {a : Sym} (h : isName K w a = true) :
    eval ρ a < (szW w).mod := by
  cases a <;> simp only [isName, Bool.false_eq_true] at h
  case var k =>
    cases w with
    | true => exact Nat.lt_of_lt_of_le (hK.var k) (Shape.bound_le _)
    | false => exact is32_sound hK (t := .var k) (by simpa using h)
  case res i =>
    cases w with
    | true => exact Nat.lt_of_lt_of_le (hK.res i) (Shape.bound_le _)
    | false => exact is32_sound hK (t := .res i) (by simpa using h)

theorem mkBin_eval {K ρ} (hK : NamesOK K ρ) (op : BinOp) (w : Bool) (a b : Sym) :
    eval ρ (mkBin K op w a b) = op.eval w (eval ρ a) (eval ρ b) := by
  unfold mkBin
  split
  · cases hb : a.beq b with
    | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
    | true =>
      rw [Sym.eq_of_beq hb]
      simp only [Bool.cond_true]
      exact (Nat.xor_self (eval ρ b % (szW w).mod)).symm
  · cases hb : (a.beq b && isName K w a) with
    | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
    | true =>
      rw [Bool.and_eq_true] at hb
      rw [← Sym.eq_of_beq hb.1]
      simp only [Bool.cond_true]
      have h := isName_fits hK hb.2
      show eval ρ a = Nat.land (eval ρ a % (szW w).mod) (eval ρ a % (szW w).mod)
      rw [Nat.mod_eq_of_lt h]
      exact (Nat.and_self _).symm
  · rw [norm_eval hK]; rfl

theorem mkLow8_eval {K ρ} (hK : NamesOK K ρ) (x : Sym) : eval ρ (mkLow8 K x) = eval ρ x % 256 := by
  have small : ∀ v : Sym, isBool K v = true → eval ρ v % 256 = eval ρ v := by
    intro v hv
    have := isBool_sound hK hv
    exact Nat.mod_eq_of_lt (by omega)
  unfold mkLow8
  split
  · next old v =>
    cases hb : isBool K v with
    | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
    | true =>
      simp only [Bool.cond_true]
      show eval ρ v = (eval ρ old - eval ρ old % 256 + eval ρ v % 256) % 256
      rw [small v hb]
      have := isBool_sound hK hb
      omega
  · cases hb : isBool K x with
    | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
    | true => simp only [Bool.cond_true]; rw [small x hb]

theorem mkTrunc32_eval {K ρ} (hK : NamesOK K ρ) (a : Sym) :
    eval ρ (mkTrunc32 K a) = eval ρ a % two32 := by
  unfold mkTrunc32
  cases hb : is32 K a with
  | false => simp only [Bool.cond_false]; rw [norm_eval hK]; rfl
  | true => simp only [Bool.cond_true]; rw [Nat.mod_eq_of_lt (is32_sound hK hb)]

theorem simpC_eval {K ρ} (hK : NamesOK K ρ) (t : Sym) : eval ρ (simpC K t) = eval ρ t := by
  match t with
  | .lit _ => simp only [simpC]
  | .var _ => simp only [simpC]
  | .res _ => simp only [simpC]
  | .ent _ => simp only [simpC]
  | .sp _ => simp only [simpC]
  | .opq _ => simp only [simpC]
  | .ins8 _ _ => simp only [simpC]
  | .sptr _ => simp only [simpC]
  | .slen _ => simp only [simpC]
  | .elem _ _ => simp only [simpC]
  | .bin op w a b =>
    simp only [simpC]; rw [mkBin_eval hK, simpC_eval hK a, simpC_eval hK b]; rfl
  | .un .trunc32 _ _ => simp only [simpC]
  | .un .low8 _ _ => simp only [simpC]
  | .un .eqz w a => simp only [simpC]; rw [mkEqz_eval hK, simpC_eval hK a]; rfl
  | .un .lnot w1 x =>
    have other : simpC K (.un .lnot w1 x) = mkNot K (simpC K x) →
        eval ρ (simpC K (.un .lnot w1 x)) = eval ρ (.un .lnot w1 x) := by
      intro h; rw [h, mkNot_eval hK, simpC_eval hK x]; rfl
    match x with
    | .lit _ => exact other (by simp only [simpC])
    | .var _ => exact other (by simp only [simpC])
    | .res _ => exact other (by simp only [simpC])
    | .ent _ => exact other (by simp only [simpC])
    | .sp _ => exact other (by simp only [simpC])
    | .opq _ => exact other (by simp only [simpC])
    | .ins8 _ _ => exact other (by simp only [simpC])
    | .sptr _ => exact other (by simp only [simpC])
    | .slen _ => exact other (by simp only [simpC])
    | .elem _ _ => exact other (by simp only [simpC])
    | .bin _ _ _ _ => exact other (by simp only [simpC])
    | .un .trunc32 _ _ => exact other (by simp only [simpC])
    | .un .low8 _ _ => exact other (by simp only [simpC])
    | .un .lnot _ _ => exact other (by simp only [simpC])
    | .un .eqz w a =>
      have ih := simpC_eval hK a
      simp only [simpC]
      cases hb : isBool K (simpC K a) with
      | true =>
        simp only [Bool.cond_true]
        have h1 := isBool_sound hK hb
        rw [ih] at h1 ⊢
        have h2 : eval ρ a < (szW w).mod := Nat.lt_of_le_of_lt h1 (by cases w <;> decide)
        show eval ρ a = b2n (Nat.beq (b2n (Nat.beq (eval ρ a % (szW w).mod) 0)) 0)
        rw [Nat.mod_eq_of_lt h2]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h <;> rw [h] <;> rfl
      | false =>
        simp only [Bool.cond_false]
        rw [mkNot_eval hK, mkEqz_eval hK, ih]; rfl

/-! ## Flags -/

inductive FlagSym where
  | none
  | add (w : Bool) (a b : Sym)
  | sub (w : Bool) (a b : Sym)
  | logic (w : Bool) (r : Sym)

/-- The condition code `cc` as a 0/1 term, before simplification. -/
def condRaw : FlagSym → Nat → Option Sym
  | .none, _ => Option.none
  | .add w a b, cc =>
    match cc with
    | 0 => some (.bin .ovfAdd w a b)
    | 1 => some (.un .lnot true (.bin .ovfAdd w a b))
    | 2 => some (.bin .carry w a b)
    | 3 => some (.un .lnot true (.bin .carry w a b))
    | 4 => some (.un .eqz w (.bin .add w a b))
    | 5 => some (.un .lnot true (.un .eqz w (.bin .add w a b)))
    | _ => Option.none
  | .sub w a b, cc =>
    match cc with
    | 0 => some (.bin .ovfSub w a b)
    | 1 => some (.un .lnot true (.bin .ovfSub w a b))
    | 2 => some (.bin .ult w a b)
    | 3 => some (.un .lnot true (.bin .ult w a b))
    | 4 => some (.bin .eq w a b)
    | 5 => some (.un .lnot true (.bin .eq w a b))
    | 6 => some (.un .lnot true (.bin .ult w b a))
    | 7 => some (.bin .ult w b a)
    | 12 => some (.bin .slt w a b)
    | 13 => some (.un .lnot true (.bin .slt w a b))
    | 14 => some (.un .lnot true (.bin .slt w b a))
    | 15 => some (.bin .slt w b a)
    | _ => Option.none
  | .logic w r, cc =>
    match cc with
    | 0 => some (.lit 0)
    | 1 => some (.lit 1)
    | 2 => some (.lit 0)
    | 3 => some (.lit 1)
    | 4 => some (.un .eqz w r)
    | 5 => some (.un .lnot true (.un .eqz w r))
    | 6 => some (.un .eqz w r)
    | 7 => some (.un .lnot true (.un .eqz w r))
    | _ => Option.none

def FlagsOK (ρ : Rho) (fs : FlagSym) (f : Flags) : Prop :=
  ∀ cc c, condRaw fs cc = some c → f.test cc = some (truth (eval ρ c))

theorem condRaw_bool (ρ : Rho) (fs : FlagSym) (cc : Nat) (c : Sym) (h : condRaw fs cc = some c) :
    eval ρ c ≤ 1 := by
  unfold condRaw at h
  split at h
  · cases h
  all_goals
    split at h <;> first
      | (cases h; done)
      | (injection h with h; subst h
         first
           | exact b2n_le_one _
           | exact BinOp.eval_pred (by rfl) _ _ _
           | simp [eval])

theorem flagsOK_none (ρ : Rho) (f : Flags) : FlagsOK ρ .none f := by
  intro cc c h; cases h

/-! Arithmetic facts relating the machine's flag definitions to the comparisons. -/

theorem sub_zero_eq (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) :
    Nat.beq ((a + s.mod - b) % s.mod) 0 = Nat.beq a b := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
  cases s <;> simp only [Sz.mod] at ha hb ⊢ <;> omega_nc

theorem sub_be (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) :
    (Nat.blt a b || Nat.beq ((a + s.mod - b) % s.mod) 0) = !Nat.blt b a := by
  rw [sub_zero_eq s a b ha hb, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  omega_nc

theorem sub_slt (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) :
    (msb s ((a + s.mod - b) % s.mod) != ovfSubB s a b)
      = Nat.blt ((a + s.half) % s.mod) ((b + s.half) % s.mod) := by
  simp only [ovfSubB, msb, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_mod]
  have hr : (a + s.mod - b) % s.mod < s.mod := Nat.mod_lt _ (Sz.mod_pos s)
  generalize hR : (a + s.mod - b) % s.mod = r at hr ⊢
  cases h1 : Nat.ble s.half r <;> cases h2 : Nat.ble s.half a <;> cases h3 : Nat.ble s.half b <;>
    cases h4 : Nat.blt ((a + s.half) % s.mod) ((b + s.half) % s.mod) <;>
    first
      | rfl
      | (exfalso
         simp only [← Bool.not_eq_true, Nat.blt_eq, Nat.ble_eq] at h1 h2 h3 h4
         cases s <;> simp only [Sz.mod, Sz.half] at ha hb hr hR h1 h2 h3 h4 <;> omega)

theorem sub_sle (s : Sz) (a b : Nat) (ha : a < s.mod) (hb : b < s.mod) :
    (Nat.beq ((a + s.mod - b) % s.mod) 0 || (msb s ((a + s.mod - b) % s.mod) != ovfSubB s a b))
      = !Nat.blt ((b + s.half) % s.mod) ((a + s.half) % s.mod) := by
  rw [sub_zero_eq s a b ha hb, sub_slt s a b ha hb, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  cases s <;> simp only [Sz.mod, Sz.half] at ha hb ⊢ <;> omega_nc

theorem test_odd (f : Flags) {cc : Nat} {v : Bool} (he : cc % 2 = 0) (h : f.test cc = some v) :
    f.test (cc + 1) = some (!v) := by
  have h1 : (cc + 1) / 2 = cc / 2 := by omega
  have h2 : (cc + 1) % 2 = 1 := by omega
  unfold Flags.test at h ⊢
  rw [he] at h
  simp only [Nat.beq_refl, Bool.cond_true] at h
  rw [h1, h2]
  simp only [show Nat.beq 1 0 = false from rfl, Bool.cond_false]
  rw [h]

theorem truth_lnot (ρ : Rho) (c : Sym) (w : Bool) (h : eval ρ c ≤ 1) :
    truth (eval ρ (.un .lnot w c)) = !truth (eval ρ c) := by
  show truth (b2n (Nat.beq (eval ρ c) 0)) = !truth (eval ρ c)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h <;> rw [h] <;> rfl

/-- Flags of the machine's `add` satisfy the symbolic `add` flag source. -/
theorem flagsOK_add (ρ : Rho) (w : Bool) (a b : Sym) :
    FlagsOK ρ (.add w a b) (addF (szW w) (eval ρ a) (eval ρ b)).2 := by
  have hof : truth (eval ρ (.bin .ovfAdd w a b)) = ovfAddB (szW w) (eval ρ a) (eval ρ b) :=
    truth_b2n _
  have hcf : truth (eval ρ (.bin .carry w a b))
      = Nat.ble (szW w).mod (eval ρ a % (szW w).mod + eval ρ b % (szW w).mod) := truth_b2n _
  have hzf : truth (eval ρ (.un .eqz w (.bin .add w a b)))
      = Nat.beq ((eval ρ a % (szW w).mod + eval ρ b % (szW w).mod) % (szW w).mod) 0 := by
    show truth (b2n (Nat.beq (((eval ρ a % (szW w).mod + eval ρ b % (szW w).mod) % (szW w).mod)
      % (szW w).mod) 0)) = _
    rw [truth_b2n, Nat.mod_mod]
  intro cc c h
  simp only [condRaw] at h
  split at h <;> first | (cases h; done) | (injection h with h; subst h)
  · rw [hof]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hof]; rfl
  · rw [hcf]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hcf]; rfl
  · rw [hzf]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hzf]; rfl

theorem flagsOK_sub (ρ : Rho) (w : Bool) (a b : Sym) :
    FlagsOK ρ (.sub w a b) (subF (szW w) (eval ρ a) (eval ρ b)).2 := by
  have hm := Sz.mod_pos (szW w)
  have ha : eval ρ a % (szW w).mod < (szW w).mod := Nat.mod_lt _ hm
  have hb : eval ρ b % (szW w).mod < (szW w).mod := Nat.mod_lt _ hm
  have hovf : ovfSubB (szW w) (eval ρ a % (szW w).mod) (eval ρ b % (szW w).mod)
      = ovfSubB (szW w) (eval ρ a) (eval ρ b) := by
    simp only [ovfSubB, Nat.mod_mod]
  have hof : truth (eval ρ (.bin .ovfSub w a b)) = ovfSubB (szW w) (eval ρ a) (eval ρ b) :=
    truth_b2n _
  have hult : truth (eval ρ (.bin .ult w a b))
      = Nat.blt (eval ρ a % (szW w).mod) (eval ρ b % (szW w).mod) := truth_b2n _
  have hult' : truth (eval ρ (.bin .ult w b a))
      = Nat.blt (eval ρ b % (szW w).mod) (eval ρ a % (szW w).mod) := truth_b2n _
  have heq : truth (eval ρ (.bin .eq w a b))
      = Nat.beq (((eval ρ a % (szW w).mod + (szW w).mod - eval ρ b % (szW w).mod)) % (szW w).mod) 0 := by
    rw [sub_zero_eq _ _ _ ha hb]; exact truth_b2n _
  have hslt : truth (eval ρ (.bin .slt w a b))
      = (msb (szW w) ((eval ρ a % (szW w).mod + (szW w).mod - eval ρ b % (szW w).mod) % (szW w).mod)
          != ovfSubB (szW w) (eval ρ a) (eval ρ b)) := by
    rw [← hovf, sub_slt _ _ _ ha hb]; exact truth_b2n _
  have hslt' : (!truth (eval ρ (.bin .slt w b a)))
      = (Nat.beq (((eval ρ a % (szW w).mod + (szW w).mod - eval ρ b % (szW w).mod)) % (szW w).mod) 0
          || (msb (szW w) ((eval ρ a % (szW w).mod + (szW w).mod - eval ρ b % (szW w).mod) % (szW w).mod)
            != ovfSubB (szW w) (eval ρ a) (eval ρ b))) := by
    rw [← hovf, sub_sle _ _ _ ha hb]; exact congrArg _ (truth_b2n _)
  have hbe : (!truth (eval ρ (.bin .ult w b a)))
      = (Nat.blt (eval ρ a % (szW w).mod) (eval ρ b % (szW w).mod)
        || Nat.beq (((eval ρ a % (szW w).mod + (szW w).mod - eval ρ b % (szW w).mod)) % (szW w).mod) 0) := by
    rw [hult', sub_be _ _ _ ha hb]
  intro cc c h
  simp only [condRaw] at h
  split at h <;> first | (cases h; done) | (injection h with h; subst h)
  · rw [hof]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hof]; rfl
  · rw [hult]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hult]; rfl
  · rw [heq]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), heq]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hbe]; rfl
  · have : (!(!truth (eval ρ (.bin .ult w b a)))) = truth (eval ρ (.bin .ult w b a)) := Bool.not_not _
    rw [← this, hbe]; rfl
  · rw [hslt]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hslt]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hslt']; rfl
  · have : (!(!truth (eval ρ (.bin .slt w b a)))) = truth (eval ρ (.bin .slt w b a)) := Bool.not_not _
    rw [← this, hslt']; rfl

theorem flagsOK_logic (ρ : Rho) (w : Bool) (r : Sym) (v : Nat)
    (hv : eval ρ r % (szW w).mod = v % (szW w).mod) :
    FlagsOK ρ (.logic w r) (logicF (szW w) v).2 := by
  have hzf : truth (eval ρ (.un .eqz w r)) = Nat.beq (v % (szW w).mod) 0 := by
    show truth (b2n (Nat.beq (eval ρ r % (szW w).mod) 0)) = _
    rw [truth_b2n, hv]
  intro cc c h
  simp only [condRaw] at h
  split at h <;> first | (cases h; done) | (injection h with h; subst h)
  · rfl
  · rfl
  · rfl
  · rfl
  · rw [hzf]; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hzf]; rfl
  · rw [hzf]; show some (false || Nat.beq (v % (szW w).mod) 0) = _; rfl
  · rw [truth_lnot _ _ _ (by exact b2n_le_one _), hzf]; rfl

end X64.Chk
