/- Strict application for the checker.

   The Tactile kernel caches a reduced value only for the term it was asked to reduce, not
   for the terms it passes through on the way, and does not share equal terms. A value
   stored unevaluated and later reached through a projection is recomputed at every use,
   which made the checker exponential in the length of a block. So each value is brought
   to constructor form before it is stored: `f x k` is `k x`, after reducing `x`. -/
import machine.lean.X64.SymStep

namespace X64.Chk
universe u v

def fNat {β : Sort u} (n : Nat) (k : Nat → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem fNat_eq {β : Sort u} (n : Nat) (k : Nat → β) : fNat n k = k n := by cases n <;> rfl

def fList {α : Type} {β : Sort u} (f : α → (α → β) → β) : List α → (List α → β) → β
  | [], k => k []
  | x :: xs, k => f x fun x => fList f xs fun xs => k (x :: xs)

theorem fList_eq {α : Type} {β : Sort u} {f : α → (α → β) → β} (h : ∀ x k, f x k = k x)
    (l : List α) (k : List α → β) : fList f l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih => simp only [fList, h, ih]

/-- `bytes.drop n`, evaluated. -/
def fDrop {β : Sort u} : Nat → List Nat → (List Nat → β) → β
  | 0, l, k => k l
  | _ + 1, [], k => k []
  | n + 1, _ :: l, k => fDrop n l k

theorem fDrop_eq {β : Sort u} (n : Nat) (l : List Nat) (k : List Nat → β) :
    fDrop n l k = k (l.drop n) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons _ l => exact ih l

def fShape {β : Sort u} (s : Shape) (k : Shape → β) : β :=
  match s with
  | .w32 => k .w32
  | .w64 => k .w64
  | .bool => k .bool
  | .slice => k .slice
  | .unit => k .unit

theorem fShape_eq {β : Sort u} (s : Shape) (k : Shape → β) : fShape s k = k s := by
  cases s <;> rfl

def fSym {β : Sort u} : Sym → (Sym → β) → β
  | .lit n, k => fNat n fun n => k (.lit n)
  | .var n, k => fNat n fun n => k (.var n)
  | .res n, k => fNat n fun n => k (.res n)
  | .ent n, k => fNat n fun n => k (.ent n)
  | .sp n, k => fNat n fun n => k (.sp n)
  | .opq n, k => fNat n fun n => k (.opq n)
  | .bin o w a b, k => fSym a fun a => fSym b fun b => k (.bin o w a b)
  | .un o w a, k => fSym a fun a => k (.un o w a)
  | .ins8 a b, k => fSym a fun a => fSym b fun b => k (.ins8 a b)
  | .sptr a, k => fSym a fun a => k (.sptr a)
  | .slen a, k => fSym a fun a => k (.slen a)
  | .elem a i, k => fSym a fun a => fSym i fun i => k (.elem a i)

theorem fSym_eq {β : Sort u} (t : Sym) (k : Sym → β) : fSym t k = k t := by
  induction t generalizing k <;> simp only [fSym, fNat_eq, *]

def fFlags {β : Sort u} (f : FlagSym) (k : FlagSym → β) : β :=
  match f with
  | .none => k .none
  | .add w a b => fSym a fun a => fSym b fun b => k (.add w a b)
  | .sub w a b => fSym a fun a => fSym b fun b => k (.sub w a b)
  | .logic w r => fSym r fun r => k (.logic w r)

theorem fFlags_eq {β : Sort u} (f : FlagSym) (k : FlagSym → β) : fFlags f k = k f := by
  cases f <;> simp only [fFlags, fSym_eq]

/-- A register or stack slot. -/
def fSlot {β : Sort u} (p : Nat × Sym) (k : Nat × Sym → β) : β :=
  fNat p.1 fun d => fSym p.2 fun v => k (d, v)

theorem fSlot_eq {β : Sort u} (p : Nat × Sym) (k : Nat × Sym → β) : fSlot p k = k p := by
  simp only [fSlot, fNat_eq, fSym_eq]

def fSymSt {β : Sort u} (σ : SymSt) (k : SymSt → β) : β :=
  fList fSym σ.regs fun regs => fFlags σ.flags fun flags => fList fSlot σ.slots fun slots =>
    fList fSym σ.facts fun facts => k ⟨regs, flags, slots, facts⟩

theorem fSymSt_eq {β : Sort u} (σ : SymSt) (k : SymSt → β) : fSymSt σ k = k σ := by
  simp only [fSymSt, fList_eq fSym_eq, fFlags_eq, fList_eq fSlot_eq]

end X64.Chk
namespace X64.Chk
universe u

/-- Evaluate the spine of a list whose elements are already evaluated. -/
def fSpine {α : Type} {β : Sort u} (l : List α) (k : List α → β) : β :=
  fList (fun x k => k x) l k

theorem fSpine_eq {α : Type} {β : Sort u} (l : List α) (k : List α → β) : fSpine l k = k l :=
  fList_eq (f := fun x k => k x) (fun _ _ => rfl) l k

/-- The same for the two lists a new result extends. -/
def fNames {β : Sort u} (K : Names) (k : Names → β) : β :=
  fSpine K.ress fun ress => fSpine K.defs fun defs => k ⟨K.vars, ress, defs⟩

theorem fNames_eq {β : Sort u} (K : Names) (k : Names → β) : fNames K k = k K := by
  simp only [fNames, fSpine_eq]

end X64.Chk
namespace X64.Chk
universe u

/-- `take`, evaluated: the decoder looks at its input many times. -/
def fTake {β : Sort u} : Nat → List Nat → (List Nat → β) → β
  | 0, _, k => k []
  | _ + 1, [], k => k []
  | n + 1, x :: l, k => fTake n l fun t => k (x :: t)

theorem fTake_eq {β : Sort u} (n : Nat) (l : List Nat) (k : List Nat → β) :
    fTake n l k = k (l.take n) := by
  induction n generalizing l k with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons x l => exact ih l fun t => k (x :: t)

end X64.Chk
