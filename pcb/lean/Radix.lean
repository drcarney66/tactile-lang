/-
  pcb/lean/Radix.lean
  Tactile Core Calculus (L2 `pcb`): Kernel Containers.

  1. `Tree K V`: literal balanced binary search tree with structural lookup
     returning `Option V` by value.
  2. `Radix V`: 16-way fixed-depth radix tree over `Nat` indices with O(1)
     cached size, O(log_16 N) structural lookup, and path-copying update.

  3. Packed `Nat` bitsets and fixed-width slot maps.

  100% computable (for `pcb/native` C compilation and kernel reduction),
  zero nested inductives, zero `sorry`, zero `axiom`, zero `partial`/`unsafe`.
-/

namespace Pcb
noncomputable section

/-! ## Key Ordering for `Tree` -/

/-- Boolean strict-less-than and equality for literal `Tree` lookups. -/
class KeyOrd (K : Type u) where
  lt : K → K → Bool
  eq : K → K → Bool

/-- Fast kernel-accelerated `Nat` strict less-than (`a + 1 <= b`). -/
@[inline] def natBlt (a b : Nat) : Bool :=
  Nat.ble (Nat.succ a) b

theorem natBlt_eq_true {a b : Nat} : natBlt a b = true ↔ a < b :=
  Nat.ble_eq ▸ Iff.rfl

theorem natBlt_eq_false {a b : Nat} : natBlt a b = false ↔ ¬ (a < b) := by
  rw [Bool.eq_false_iff, Ne, natBlt_eq_true]

instance : KeyOrd Nat where
  lt := natBlt
  eq := Nat.beq

/-! ## Literal Balanced Binary Search Tree (`Tree K V`) -/

/-- Literal balanced binary search tree emitted by producers. -/
inductive Tree (K : Type u) (V : Type v) : Type (max u v) where
  | leaf : Tree K V
  | node : Tree K V → K → V → Tree K V → Tree K V
  deriving DecidableEq, Repr

/-- Structural lookup on `Tree K V`, returning `Option V` by value via direct `@Tree.rec`. -/
def Tree.getBy {K : Type u} {V : Type v} (lt eq : K → K → Bool)
    (t : Tree K V) (key : K) : Option V :=
  @Tree.rec K V (fun _ => Option V)
    none
    (fun _ k v _ ihL ihR =>
      match eq key k with
      | true => some v
      | false =>
        match lt key k with
        | true => ihL
        | false => ihR)
    t

/-- Polymorphic `Tree` lookup via `KeyOrd`. -/
@[inline] def Tree.get {K : Type u} {V : Type v} [ord : KeyOrd K]
    (t : Tree K V) (key : K) : Option V :=
  Tree.getBy ord.lt ord.eq t key

/-- Specialized `Nat`-keyed `Tree` lookup using GMP-accelerated comparisons. -/
@[inline] def Tree.getNat {V : Type v} (t : Tree Nat V) (key : Nat) : Option V :=
  Tree.getBy natBlt Nat.beq t key

/-- Number of entries in a `Tree` via direct `@Tree.rec`. -/
def Tree.count {K : Type u} {V : Type v} (t : Tree K V) : Nat :=
  @Tree.rec K V (fun _ => Nat) 0 (fun _ _ _ _ ihL ihR => ihL + 1 + ihR) t

/-- In-order fold over `Tree K V` via direct `@Tree.rec`. -/
def Tree.fold {K : Type u} {V : Type v} {Acc : Type w}
    (t : Tree K V) (init : Acc) (f : Acc → K → V → Acc) : Acc :=
  @Tree.rec K V (fun _ => Acc → Acc)
    (fun acc => acc)
    (fun _ k v _ ihL ihR acc => ihR (f (ihL acc) k v))
    t init

/-- Short-circuiting universal check over all `(k, v)` entries in `Tree K V` via direct `@Tree.rec`. -/
def Tree.all {K : Type u} {V : Type v} (t : Tree K V) (p : K → V → Bool) : Bool :=
  @Tree.rec K V (fun _ => Bool)
    true
    (fun _ k v _ ihL ihR =>
      match p k v with
      | false => false
      | true =>
        match ihL with
        | false => false
        | true => ihR)
    t

/-- Short-circuiting existential check over all `(k, v)` entries in `Tree K V` via direct `@Tree.rec`. -/
def Tree.any {K : Type u} {V : Type v} (t : Tree K V) (p : K → V → Bool) : Bool :=
  @Tree.rec K V (fun _ => Bool)
    false
    (fun _ k v _ ihL ihR =>
      match p k v with
      | true => true
      | false =>
        match ihL with
        | true => true
        | false => ihR)
    t

/-- Convert `Tree K V` to an in-order association list via direct `@Tree.rec`. -/
def Tree.toListAux {K : Type u} {V : Type v} (t : Tree K V) (acc : List (K × V)) : List (K × V) :=
  @Tree.rec K V (fun _ => List (K × V) → List (K × V))
    (fun a => a)
    (fun _ k v _ ihL ihR a => ihL ((k, v) :: ihR a))
    t acc

def Tree.toList {K : Type u} {V : Type v} (t : Tree K V) : List (K × V) :=
  Tree.toListAux t []

@[simp] theorem Tree.getBy_leaf {K : Type u} {V : Type v}
    (lt eq : K → K → Bool) (key : K) :
    Tree.getBy lt eq (.leaf : Tree K V) key = none := rfl

@[simp] theorem Tree.getBy_node {K : Type u} {V : Type v}
    (lt eq : K → K → Bool) (l : Tree K V) (k : K) (v : V) (r : Tree K V) (key : K) :
    Tree.getBy lt eq (.node l k v r) key =
      (match eq key k with
       | true => some v
       | false =>
         match lt key k with
         | true => Tree.getBy lt eq l key
         | false => Tree.getBy lt eq r key) := rfl

@[simp] theorem Tree.all_leaf {K : Type u} {V : Type v} (p : K → V → Bool) :
    Tree.all (.leaf : Tree K V) p = true := rfl

@[simp] theorem Tree.all_node {K : Type u} {V : Type v}
    (l : Tree K V) (k : K) (v : V) (r : Tree K V) (p : K → V → Bool) :
    Tree.all (.node l k v r) p =
      (match p k v with
       | false => false
       | true => match l.all p with | false => false | true => r.all p) := rfl

theorem Tree.all_node_iff {K : Type u} {V : Type v}
    (l : Tree K V) (k : K) (v : V) (r : Tree K V) (p : K → V → Bool) :
    Tree.all (.node l k v r) p = true ↔
      (p k v = true ∧ l.all p = true ∧ r.all p = true) := by
  rw [Tree.all_node]
  cases p k v <;> cases l.all p <;> simp

/-- Every entry retrieved by `Tree.getBy` from a `Tree.all`-validated tree satisfies `p`. -/
theorem Tree.all_of_getBy {K : Type u} {V : Type v}
    {lt eq : K → K → Bool} {t : Tree K V} {p : K → V → Bool} {key : K} {val : V}
    (hEq : ∀ a b, eq a b = true → a = b)
    (hAll : t.all p = true)
    (hGet : t.getBy lt eq key = some val) :
    p key val = true := by
  induction t with
  | leaf =>
    simp [Tree.getBy] at hGet
  | node l k v r ihl ihr =>
    rw [Tree.all_node_iff] at hAll
    rcases hAll with ⟨hpkv, hAllL, hAllR⟩
    rw [Tree.getBy_node] at hGet
    cases hEqK : eq key k with
    | true =>
      rw [hEqK] at hGet
      simp at hGet
      subst hGet
      have hk := hEq key k hEqK
      subst hk
      exact hpkv
    | false =>
      rw [hEqK] at hGet
      cases hLtK : lt key k with
      | true =>
        rw [hLtK] at hGet
        exact ihl hAllL hGet
      | false =>
        rw [hLtK] at hGet
        exact ihr hAllR hGet

theorem Tree.all_of_getNat {V : Type v}
    {t : Tree Nat V} {p : Nat → V → Bool} {key : Nat} {val : V}
    (hAll : t.all p = true)
    (hGet : t.getNat key = some val) :
    p key val = true :=
  Tree.all_of_getBy (fun _ _ h => Nat.eq_of_beq_eq_true h) hAll hGet

/-! ## 16-Way Fixed-Depth `Radix V` over `Nat` Indices -/

/-- 16-way radix tree over `Nat` indices with O(1) cached size at internal nodes.
    Unnested inductive. -/
inductive Radix (V : Type u) : Type u where
  | empty : Radix V
  | leaf  : V → Radix V
  | node  : Nat →
      Radix V → Radix V → Radix V → Radix V →
      Radix V → Radix V → Radix V → Radix V →
      Radix V → Radix V → Radix V → Radix V →
      Radix V → Radix V → Radix V → Radix V →
      Radix V
  deriving DecidableEq, Repr

/-- O(1) populated leaf count of a `Radix` tree. -/
@[inline] def Radix.size {V : Type u} (t : Radix V) : Nat :=
  match t with
  | .empty => 0
  | .leaf _ => 1
  | .node sz _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sz

/-- Construct a 16-way `Radix.node` maintaining the cached leaf count. -/
@[inline] def Radix.mkNode {V : Type u}
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) : Radix V :=
  let sz :=
    ((c0.size + c1.size) + (c2.size + c3.size)) +
    ((c4.size + c5.size) + (c6.size + c7.size)) +
    (((c8.size + c9.size) + (c10.size + c11.size)) +
     ((c12.size + c13.size) + (c14.size + c15.size)))
  .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Binary-factored 4-way dispatch (small body for fast kernel β-reduction). -/
def dispatch4 {α : Type u} (r : Nat) (v0 v1 v2 v3 : α) : α :=
  match Nat.ble r 1 with
  | true => match Nat.beq r 0 with | true => v0 | false => v1
  | false => match Nat.beq r 2 with | true => v2 | false => v3

/-- Binary-factored 16-way dispatch over `r ∈ 0..15` using GMP-accelerated `Nat.ble`/`Nat.beq`. -/
def dispatch16 {α : Type u} (r : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α) : α :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true => dispatch4 r v0 v1 v2 v3
    | false => dispatch4 (Nat.sub r 4) v4 v5 v6 v7
  | false =>
    match Nat.ble r 11 with
    | true => dispatch4 (Nat.sub r 8) v8 v9 v10 v11
    | false => dispatch4 (Nat.sub r 12) v12 v13 v14 v15

/-- Binary-factored 4-child replacement helper (avoids 16x `mkNode` instantiation in kernel). -/
def replaceSet4 {V : Type u} (r : Nat) (c' : Radix V) (a0 a1 a2 a3 : Radix V)
    (mk : Radix V → Radix V → Radix V → Radix V → Radix V) : Radix V :=
  match Nat.ble r 1 with
  | true => match Nat.beq r 0 with | true => mk c' a1 a2 a3 | false => mk a0 c' a2 a3
  | false => match Nat.beq r 2 with | true => mk a0 a1 c' a3 | false => mk a0 a1 a2 c'

/-- Replace child `r` (`0..15`) of a 16-child `Radix` node with explicit cached size `sz` (O(1) size). -/
def replaceChild16Sz {V : Type u} (r sz : Nat) (newChild : Radix V)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) : Radix V :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true => replaceSet4 r newChild c0 c1 c2 c3
        (fun a0 a1 a2 a3 => .node sz a0 a1 a2 a3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)
    | false => replaceSet4 (Nat.sub r 4) newChild c4 c5 c6 c7
        (fun a4 a5 a6 a7 => .node sz c0 c1 c2 c3 a4 a5 a6 a7 c8 c9 c10 c11 c12 c13 c14 c15)
  | false =>
    match Nat.ble r 11 with
    | true => replaceSet4 (Nat.sub r 8) newChild c8 c9 c10 c11
        (fun a8 a9 a10 a11 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 a8 a9 a10 a11 c12 c13 c14 c15)
    | false => replaceSet4 (Nat.sub r 12) newChild c12 c13 c14 c15
        (fun a12 a13 a14 a15 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a12 a13 a14 a15)

/-- Replace child `r` (`0..15`) of a 16-child `Radix` node, rebuilding cached size in O(1) delta. -/
def replaceChild16 {V : Type u} (r : Nat) (newChild : Radix V)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) : Radix V :=
  let oldChild := dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  let baseSz :=
    Nat.add
      (Nat.add (Nat.add c0.size c1.size) (Nat.add c2.size c3.size))
      (Nat.add
        (Nat.add (Nat.add c4.size c5.size) (Nat.add c6.size c7.size))
        (Nat.add
          (Nat.add (Nat.add c8.size c9.size) (Nat.add c10.size c11.size))
          (Nat.add (Nat.add c12.size c13.size) (Nat.add c14.size c15.size))))
  replaceChild16Sz r (Nat.add (Nat.sub baseSz oldChild.size) newChild.size) newChild
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15

/-- Factored 4-way lookup application helper (small body for fast kernel β-reduction). -/
def getApply4 {α : Type u} (r q : Nat) (f0 f1 f2 f3 : Nat → α) : α :=
  match Nat.ble r 1 with
  | true => match Nat.beq r 0 with | true => f0 q | false => f1 q
  | false => match Nat.beq r 2 with | true => f2 q | false => f3 q

/-- Factored 16-way lookup application helper. -/
def getApply16 {α : Type u} (r q : Nat)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 : Nat → α) : α :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true => getApply4 r q f0 f1 f2 f3
    | false => getApply4 (Nat.sub r 4) q f4 f5 f6 f7
  | false =>
    match Nat.ble r 11 with
    | true => getApply4 (Nat.sub r 8) q f8 f9 f10 f11
    | false => getApply4 (Nat.sub r 12) q f12 f13 f14 f15

/-- O(log_16 N) structural by-value lookup on `Radix V` via direct `@Radix.rec` and
    binary-factored dispatch (direct `Nat.mod`/`Nat.div`, zero typeclasses). -/
def Radix.get {V : Type u} (t : Radix V) (idx : Nat) : Option V :=
  @Radix.rec V (fun _ => Nat → Option V)
    (fun _ => none)
    (fun v i => match i with | 0 => some v | _ + 1 => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      getApply16 (Nat.mod i 16) (Nat.div i 16)
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    t idx

/-- Fused 4-way path-copying update helper (single dispatch on `r`, zero double-branching). -/
def updSet4 {V : Type u} (r q : Nat)
    (a0 a1 a2 a3 : Radix V)
    (f0 f1 f2 f3 : Nat → Option (Radix V))
    (mk : Radix V → Radix V → Radix V → Radix V → Radix V) : Option (Radix V) :=
  match Nat.ble r 1 with
  | true =>
    match Nat.beq r 0 with
    | true => match f0 q with | none => none | some c' => some (mk c' a1 a2 a3)
    | false => match f1 q with | none => none | some c' => some (mk a0 c' a2 a3)
  | false =>
    match Nat.beq r 2 with
    | true => match f2 q with | none => none | some c' => some (mk a0 a1 c' a3)
    | false => match f3 q with | none => none | some c' => some (mk a0 a1 a2 c')

/-- Factored 16-way path-copying update helper preserving `sz` in O(1) (zero `mkNode`, single dispatch). -/
def updNode16 {V : Type u} (r q sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V)
    (ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 : Nat → Option (Radix V)) :
    Option (Radix V) :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true =>
      updSet4 r q c0 c1 c2 c3 ih0 ih1 ih2 ih3
        (fun a0 a1 a2 a3 => .node sz a0 a1 a2 a3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)
    | false =>
      updSet4 (Nat.sub r 4) q c4 c5 c6 c7 ih4 ih5 ih6 ih7
        (fun a4 a5 a6 a7 => .node sz c0 c1 c2 c3 a4 a5 a6 a7 c8 c9 c10 c11 c12 c13 c14 c15)
  | false =>
    match Nat.ble r 11 with
    | true =>
      updSet4 (Nat.sub r 8) q c8 c9 c10 c11 ih8 ih9 ih10 ih11
        (fun a8 a9 a10 a11 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 a8 a9 a10 a11 c12 c13 c14 c15)
    | false =>
      updSet4 (Nat.sub r 12) q c12 c13 c14 c15 ih12 ih13 ih14 ih15
        (fun a12 a13 a14 a15 => .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a12 a13 a14 a15)

/-- O(log_16 N) path-copying update of an existing entry in `Radix V` via direct `@Radix.rec`.
    Preserves `sz` directly without rebuilding 16 child sizes. Returns `none` if `idx` is absent. -/
def Radix.upd {V : Type u} (t : Radix V) (idx : Nat) (val : V) : Option (Radix V) :=
  @Radix.rec V (fun _ => Nat → Option (Radix V))
    (fun _ => none)
    (fun _ i => match i with | 0 => some (.leaf val) | _ + 1 => none)
    (fun sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 i =>
      updNode16 (Nat.mod i 16) (Nat.div i 16) sz
        c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
        ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15)
    t idx

/-- Fused 4-way path-copying insert/overwrite helper with O(1) delta size update (single dispatch). -/
def putSet4 {V : Type u} (ih : Radix V → Nat → Radix V) (r q sz : Nat)
    (a0 a1 a2 a3 : Radix V)
    (mk : Nat → Radix V → Radix V → Radix V → Radix V → Radix V) : Radix V :=
  match Nat.ble r 1 with
  | true =>
    match Nat.beq r 0 with
    | true => let nc := ih a0 q; mk (Nat.add (Nat.sub sz a0.size) nc.size) nc a1 a2 a3
    | false => let nc := ih a1 q; mk (Nat.add (Nat.sub sz a1.size) nc.size) a0 nc a2 a3
  | false =>
    match Nat.beq r 2 with
    | true => let nc := ih a2 q; mk (Nat.add (Nat.sub sz a2.size) nc.size) a0 a1 nc a3
    | false => let nc := ih a3 q; mk (Nat.add (Nat.sub sz a3.size) nc.size) a0 a1 a2 nc

/-- Factored 16-way path-copying insert/overwrite step on a node with O(1) delta size update. -/
def putNode16 {V : Type u} (ih : Radix V → Nat → Radix V) (r q sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) : Radix V :=
  match Nat.ble r 7 with
  | true =>
    match Nat.ble r 3 with
    | true =>
      putSet4 ih r q sz c0 c1 c2 c3
        (fun s a0 a1 a2 a3 => .node s a0 a1 a2 a3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)
    | false =>
      putSet4 ih (Nat.sub r 4) q sz c4 c5 c6 c7
        (fun s a4 a5 a6 a7 => .node s c0 c1 c2 c3 a4 a5 a6 a7 c8 c9 c10 c11 c12 c13 c14 c15)
  | false =>
    match Nat.ble r 11 with
    | true =>
      putSet4 ih (Nat.sub r 8) q sz c8 c9 c10 c11
        (fun s a8 a9 a10 a11 => .node s c0 c1 c2 c3 c4 c5 c6 c7 a8 a9 a10 a11 c12 c13 c14 c15)
    | false =>
      putSet4 ih (Nat.sub r 12) q sz c12 c13 c14 c15
        (fun s a12 a13 a14 a15 => .node s c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a12 a13 a14 a15)

/-- Path-copying insert/overwrite at fixed depth `d` (`idx < 16^d`) via direct `@Nat.rec`. -/
def Radix.putDepth {V : Type u} (d : Nat) (cur : Radix V) (idx : Nat) (val : V) : Radix V :=
  @Nat.rec (fun _ => Radix V → Nat → Radix V)
    (fun c i =>
      match i with
      | 0 => .leaf val
      | _ + 1 => c)
    (fun _ ih c i =>
      let r := Nat.mod i 16
      let q := Nat.div i 16
      match c with
      | .empty =>
        let newC := ih .empty q
        replaceChild16Sz r newC.size newC
          .empty .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty
      | .leaf v0 =>
        let is0 := Nat.beq r 0
        let child := match is0 with | true => .leaf v0 | false => .empty
        let newC := ih child q
        let sz' := match is0 with | true => newC.size | false => Nat.add 1 newC.size
        replaceChild16Sz r sz' newC
          (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
          .empty .empty .empty .empty .empty .empty .empty .empty
      | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
        putNode16 ih r q sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)
    d cur idx

theorem Radix.putDepth_zero {V : Type u} (cur : Radix V) (idx : Nat) (val : V) :
    Radix.putDepth 0 cur idx val = (match idx with | 0 => .leaf val | _ + 1 => cur) := rfl

theorem Radix.putDepth_succ {V : Type u} (d : Nat) (cur : Radix V) (idx : Nat) (val : V) :
    Radix.putDepth (d + 1) cur idx val =
      (let r := idx % 16
       let q := idx / 16
       match cur with
       | .empty =>
         let newC := Radix.putDepth d .empty q val
         replaceChild16Sz r newC.size newC
           .empty .empty .empty .empty .empty .empty .empty .empty
           .empty .empty .empty .empty .empty .empty .empty .empty
       | .leaf v0 =>
         let is0 := Nat.beq r 0
         let child := match is0 with | true => .leaf v0 | false => .empty
         let newC := Radix.putDepth d child q val
         let sz' := match is0 with | true => newC.size | false => Nat.add 1 newC.size
         replaceChild16Sz r sz' newC
           (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
           .empty .empty .empty .empty .empty .empty .empty .empty
       | .node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
         putNode16 (fun c q' => Radix.putDepth d c q' val) r q sz
           c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := rfl

/-- Minimal fixed 16-way depth `d` covering `cap` dense indices (`cap <= 16^d`),
    using O(1) thresholds up to `16^8 = 2^32` and a total fallback above. -/
def Radix.depthFor (cap : Nat) : Nat :=
  match Nat.ble cap 1 with
  | true => 0
  | false =>
    match Nat.ble cap 16 with
    | true => 1
    | false =>
      match Nat.ble cap 256 with
      | true => 2
      | false =>
        match Nat.ble cap 4096 with
        | true => 3
        | false =>
          match Nat.ble cap 65536 with
          | true => 4
          | false =>
            match Nat.ble cap 1048576 with
            | true => 5
            | false =>
              match Nat.ble cap 16777216 with
              | true => 6
              | false =>
                match Nat.ble cap 268435456 with
                | true => 7
                | false =>
                  match Nat.ble cap 4294967296 with
                  | true => 8
                  | false => cap

theorem Radix.le_pow_depthFor (cap : Nat) : cap ≤ 16 ^ Radix.depthFor cap := by
  have hPowSelf : ∀ n : Nat, n ≤ 16 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      have hPos : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by decide)
      rw [Nat.pow_succ]
      omega
  unfold Radix.depthFor
  cases h0 : Nat.ble cap 1 <;> dsimp only
  · cases h1 : Nat.ble cap 16 <;> dsimp only
    · cases h2 : Nat.ble cap 256 <;> dsimp only
      · cases h3 : Nat.ble cap 4096 <;> dsimp only
        · cases h4 : Nat.ble cap 65536 <;> dsimp only
          · cases h5 : Nat.ble cap 1048576 <;> dsimp only
            · cases h6 : Nat.ble cap 16777216 <;> dsimp only
              · cases h7 : Nat.ble cap 268435456 <;> dsimp only
                · cases h8 : Nat.ble cap 4294967296 <;> dsimp only
                  · exact hPowSelf cap
                  · simp [Nat.ble_eq] at h8; omega
                · simp [Nat.ble_eq] at h7; omega
              · simp [Nat.ble_eq] at h6; omega
            · simp [Nat.ble_eq] at h5; omega
          · simp [Nat.ble_eq] at h4; omega
        · simp [Nat.ble_eq] at h3; omega
      · simp [Nat.ble_eq] at h2; omega
    · simp [Nat.ble_eq] at h1; omega
  · simp [Nat.ble_eq] at h0; omega

/-- Build a fixed-depth `Radix V` from a list of elements starting at index `i` via direct `@List.rec`. -/
def Radix.ofListDepthAux {V : Type u} (d : Nat) (xs : List V) (i : Nat) (acc : Radix V) : Radix V :=
  @List.rec V (fun _ => Nat → Radix V → Radix V)
    (fun _ a => a)
    (fun x _ ih idx a => ih (idx + 1) (Radix.putDepth d a idx x))
    xs i acc

def Radix.ofListDepth {V : Type u} (d : Nat) (xs : List V) : Radix V :=
  Radix.ofListDepthAux d xs 0 .empty

/-- Build a fixed-depth `Radix V` choosing the minimal depth for `xs.length`. -/
@[inline] def Radix.ofList {V : Type u} (xs : List V) : Radix V :=
  Radix.ofListDepth (Radix.depthFor xs.length) xs

/-- Build a fixed-depth `Radix V` of `n` copies of `v` at `0 .. n - 1` via direct `@Nat.rec`. -/
def Radix.splatAux {V : Type u} (d : Nat) (v : V) (n : Nat) (acc : Radix V) : Radix V :=
  @Nat.rec (fun _ => Radix V → Radix V)
    (fun a => a)
    (fun k ih a => ih (Radix.putDepth d a k v))
    n acc

def Radix.splat {V : Type u} (n : Nat) (v : V) : Radix V :=
  Radix.splatAux (Radix.depthFor n) v n .empty

/-! ## `Radix` Correctness Theorems -/

@[simp] theorem Radix.get_empty {V : Type u} (idx : Nat) :
    Radix.get (.empty : Radix V) idx = none := rfl

@[simp] theorem Radix.get_leaf_zero {V : Type u} (v : V) :
    Radix.get (.leaf v) 0 = some v := rfl

@[simp] theorem Radix.get_leaf_succ {V : Type u} (v : V) (n : Nat) :
    Radix.get (.leaf v) (n + 1) = none := rfl

/-- All leaves of `t` sit at depth at most `d`. -/
def Radix.BoundedDepth {V : Type u} : Nat → Radix V → Prop
  | 0, .empty => True
  | 0, .leaf _ => True
  | 0, .node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => False
  | _ + 1, .empty => True
  | _ + 1, .leaf _ => True
  | d + 1, .node _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      BoundedDepth d c0 ∧ BoundedDepth d c1 ∧ BoundedDepth d c2 ∧ BoundedDepth d c3 ∧
      BoundedDepth d c4 ∧ BoundedDepth d c5 ∧ BoundedDepth d c6 ∧ BoundedDepth d c7 ∧
      BoundedDepth d c8 ∧ BoundedDepth d c9 ∧ BoundedDepth d c10 ∧ BoundedDepth d c11 ∧
      BoundedDepth d c12 ∧ BoundedDepth d c13 ∧ BoundedDepth d c14 ∧ BoundedDepth d c15

theorem Radix.boundedDepth_empty {V : Type u} (d : Nat) :
    Radix.BoundedDepth d (.empty : Radix V) := by
  cases d <;> trivial

private theorem nibble_cases (r : Nat) (hr : r < 16) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
    r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  omega

theorem Radix.get_node_eq {V : Type u} (sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) (idx : Nat) :
    (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get idx =
      (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (idx / 16) := by
  have hi : idx % 16 < 16 := Nat.mod_lt idx (by decide)
  rcases nibble_cases (idx % 16) hi with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · simp only [Radix.get, getApply16, getApply4, dispatch16, dispatch4]
    change getApply16 (idx % 16) (idx / 16) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _
    rw [h]; rfl

theorem Radix.upd_node_eq {V : Type u} (sz : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) (idx : Nat) (val : V) :
    (Radix.node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).upd idx val =
      match (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).upd (idx / 16) val with
      | none => none
      | some c' => some (replaceChild16Sz (idx % 16) sz c' c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
  have hi : idx % 16 < 16 := Nat.mod_lt idx (by decide)
  change updNode16 (idx % 16) (idx / 16) sz
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    (fun q => c0.upd q val) (fun q => c1.upd q val) (fun q => c2.upd q val) (fun q => c3.upd q val)
    (fun q => c4.upd q val) (fun q => c5.upd q val) (fun q => c6.upd q val) (fun q => c7.upd q val)
    (fun q => c8.upd q val) (fun q => c9.upd q val) (fun q => c10.upd q val) (fun q => c11.upd q val)
    (fun q => c12.upd q val) (fun q => c13.upd q val) (fun q => c14.upd q val) (fun q => c15.upd q val) = _
  rcases nibble_cases (idx % 16) hi with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · rw [h]
    rfl

theorem Radix.putNode16_eq {V : Type u} (ih : Radix V → Nat → Radix V) (r q sz : Nat) (hr : r < 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) :
    putNode16 ih r q sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =
      (let oldC := dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
       let newC := ih oldC q
       replaceChild16Sz r (Nat.add (Nat.sub sz oldC.size) newC.size) newC
         c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
  rcases nibble_cases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

/-- Key lookup lemma for `replaceChild16Sz`: selects `newChild` when `idx % 16 = r`,
    and the original child otherwise. -/
theorem Radix.get_replaceChild16Sz {V : Type u}
    (r sz : Nat) (hr : r < 16) (newChild : Radix V)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) (idx : Nat) :
    (replaceChild16Sz r sz newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get idx =
      if idx % 16 = r then newChild.get (idx / 16)
      else (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (idx / 16) := by
  have hi : idx % 16 < 16 := Nat.mod_lt idx (by decide)
  rcases nibble_cases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases nibble_cases (idx % 16) hi with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  · dsimp only [replaceChild16Sz, replaceSet4]
    rw [Radix.get_node_eq, h]
    simp [dispatch16, dispatch4]

/-- Key lookup lemma for `replaceChild16`: selects `newChild` when `idx % 16 = r`,
    and the original child otherwise. -/
theorem Radix.get_replaceChild16 {V : Type u}
    (r : Nat) (hr : r < 16) (newChild : Radix V)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V) (idx : Nat) :
    (replaceChild16 r newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get idx =
      if idx % 16 = r then newChild.get (idx / 16)
      else (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).get (idx / 16) :=
  Radix.get_replaceChild16Sz r _ hr newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 idx

theorem Radix.boundedDepth_dispatch16 {V : Type u} (d r : Nat) (hr : r < 16)
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V}
    (h : Radix.BoundedDepth (d + 1) (.node 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) :
    Radix.BoundedDepth d (dispatch16 r c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
  rcases h with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  rcases nibble_cases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [dispatch16, dispatch4, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

theorem Radix.get_upd_self {V : Type u} {t t' : Radix V} {idx : Nat} {v : V}
    (h : t.upd idx v = some t') :
    t'.get idx = some v := by
  induction t generalizing idx t' with
  | empty => simp [Radix.upd] at h
  | leaf v0 =>
    cases idx with
    | zero => simp [Radix.upd] at h; subst h; rfl
    | succ k => simp [Radix.upd] at h
  | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    rw [Radix.upd_node_eq] at h
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    cases hSub : (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).upd (idx / 16) v with
    | none => simp [hSub] at h
    | some c' =>
      simp [hSub] at h
      subst h
      rw [Radix.get_replaceChild16Sz (idx % 16) sz hr]
      simp only [↓reduceIte]
      rcases nibble_cases (idx % 16) hr with
        hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      · rw [hm] at hSub; simp [dispatch16, dispatch4] at hSub
        first | exact ih0 hSub | exact ih1 hSub | exact ih2 hSub | exact ih3 hSub
              | exact ih4 hSub | exact ih5 hSub | exact ih6 hSub | exact ih7 hSub
              | exact ih8 hSub | exact ih9 hSub | exact ih10 hSub | exact ih11 hSub
              | exact ih12 hSub | exact ih13 hSub | exact ih14 hSub | exact ih15 hSub

theorem Radix.get_upd_ne {V : Type u} {t t' : Radix V} {idx j : Nat} {v : V}
    (h : t.upd idx v = some t') (hne : j ≠ idx) :
    t'.get j = t.get j := by
  induction t generalizing idx j t' with
  | empty => simp [Radix.upd] at h
  | leaf v0 =>
    cases idx with
    | zero =>
      simp [Radix.upd] at h; subst h
      cases j with
      | zero => exact absurd rfl hne
      | succ k => rfl
    | succ k => simp [Radix.upd] at h
  | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
         ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    rw [Radix.upd_node_eq] at h
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    cases hSub : (dispatch16 (idx % 16) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15).upd (idx / 16) v with
    | none => simp [hSub] at h
    | some c' =>
      simp [hSub] at h
      subst h
      rw [Radix.get_replaceChild16Sz (idx % 16) sz hr, Radix.get_node_eq]
      split
      · next hjm =>
        have hq : j / 16 ≠ idx / 16 := by
          intro hDiv; apply hne
          have h1 := Nat.div_add_mod j 16
          have h2 := Nat.div_add_mod idx 16
          omega
        rw [hjm]
        rcases nibble_cases (idx % 16) hr with
          hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
        · rw [hm] at hSub ⊢; simp [dispatch16, dispatch4] at hSub ⊢
          first | exact ih0 hSub hq | exact ih1 hSub hq | exact ih2 hSub hq | exact ih3 hSub hq
                | exact ih4 hSub hq | exact ih5 hSub hq | exact ih6 hSub hq | exact ih7 hSub hq
                | exact ih8 hSub hq | exact ih9 hSub hq | exact ih10 hSub hq | exact ih11 hSub hq
                | exact ih12 hSub hq | exact ih13 hSub hq | exact ih14 hSub hq | exact ih15 hSub hq
      · rfl

theorem Radix.get_putDepth_self {V : Type u} (d : Nat) (t : Radix V) (idx : Nat) (v : V)
    (hIdx : idx < 16 ^ d) :
    (t.putDepth d idx v).get idx = some v := by
  induction d generalizing t idx with
  | zero =>
    have h0 : idx = 0 := by simp [Nat.pow_zero] at hIdx; omega
    subst h0; rfl
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hq : idx / 16 < 16 ^ d := by rw [Nat.pow_succ] at hIdx; omega
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      simp [ih _ (idx / 16) hq]
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      simp [ih _ (idx / 16) hq]
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      simp [ih _ (idx / 16) hq]

theorem Radix.get_putDepth_ne {V : Type u} (d : Nat) (t : Radix V) (idx j : Nat) (v : V)
    (hBd : Radix.BoundedDepth d t) (hIdx : idx < 16 ^ d) (hne : j ≠ idx) :
    (t.putDepth d idx v).get j = t.get j := by
  induction d generalizing t idx j with
  | zero =>
    have h0 : idx = 0 := by simp [Nat.pow_zero] at hIdx; omega
    subst h0
    cases j with
    | zero => exact absurd rfl hne
    | succ k =>
      cases t with
      | empty => rfl
      | leaf _ => rfl
      | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact False.elim hBd
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hq : idx / 16 < 16 ^ d := by rw [Nat.pow_succ] at hIdx; omega
    have hQuotNe (hMod : j % 16 = idx % 16) : j / 16 ≠ idx / 16 := by
      intro hDiv; apply hne
      have h1 := Nat.div_add_mod j 16
      have h2 := Nat.div_add_mod idx 16
      omega
    have hj : j % 16 < 16 := Nat.mod_lt j (by decide)
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      split
      · next hjm =>
        rw [ih .empty (idx / 16) (j / 16) (Radix.boundedDepth_empty d) hq (hQuotNe hjm)]
        rfl
      · rcases nibble_cases (j % 16) hj with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; rfl
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr]
      have hLeafExpand :
          (Radix.leaf v0).get j =
            (@dispatch16 (Radix V) (j % 16) (.leaf v0) .empty .empty .empty .empty .empty .empty .empty
              .empty .empty .empty .empty .empty .empty .empty .empty).get (j / 16) := by
        cases j with
        | zero => rfl
        | succ k =>
          have hjk : (k + 1) % 16 < 16 := Nat.mod_lt (k + 1) (by decide)
          rcases nibble_cases ((k + 1) % 16) hjk with
            h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
          · rw [h]; simp only [dispatch16, dispatch4]
            have hqPos : (k + 1) / 16 > 0 := by omega
            cases hqq : (k + 1) / 16 with
            | zero => exfalso; omega
            | succ m => rfl
          all_goals rw [h]; rfl
      rw [hLeafExpand]
      split
      · next hjm =>
        have hChildBd : Radix.BoundedDepth d (match Nat.beq (idx % 16) 0 with | true => .leaf v0 | false => .empty) := by
          cases Nat.beq (idx % 16) 0 <;> cases d <;> trivial
        rw [ih _ (idx / 16) (j / 16) hChildBd hq (hQuotNe hjm), hjm]
        rcases nibble_cases (idx % 16) hr with
          h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        · rw [h]; rfl
      · rfl
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      rw [Radix.get_replaceChild16Sz (idx % 16) _ hr, Radix.get_node_eq]
      split
      · next hjm =>
        have hChildBd := Radix.boundedDepth_dispatch16 d (idx % 16) hr hBd
        rw [ih _ (idx / 16) (j / 16) hChildBd hq (hQuotNe hjm), hjm]
      · rfl

theorem Radix.boundedDepth_replaceChild16Sz {V : Type u} (d r sz : Nat) (hr : r < 16)
    {newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V}
    (hNew : Radix.BoundedDepth d newChild)
    (hOld : Radix.BoundedDepth (d + 1) (.node 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) :
    Radix.BoundedDepth (d + 1) (replaceChild16Sz r sz newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) := by
  rcases hOld with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  rcases nibble_cases r hr with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [replaceChild16Sz, replaceSet4, Radix.BoundedDepth,
          hNew, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

theorem Radix.boundedDepth_replaceChild16 {V : Type u} (d r : Nat) (hr : r < 16)
    {newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Radix V}
    (hNew : Radix.BoundedDepth d newChild)
    (hOld : Radix.BoundedDepth (d + 1) (.node 0 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)) :
    Radix.BoundedDepth (d + 1) (replaceChild16 r newChild c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15) :=
  Radix.boundedDepth_replaceChild16Sz d r _ hr hNew hOld

theorem Radix.boundedDepth_putDepth {V : Type u} (d : Nat) (t : Radix V) (idx : Nat) (v : V)
    (hBd : Radix.BoundedDepth d t) :
    Radix.BoundedDepth d (t.putDepth d idx v) := by
  induction d generalizing t idx with
  | zero =>
    cases idx with
    | zero => trivial
    | succ k => exact hBd
  | succ d ih =>
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    have hEmp : Radix.BoundedDepth d (.empty : Radix V) := Radix.boundedDepth_empty d
    cases t with
    | empty =>
      rw [Radix.putDepth_succ]; dsimp only
      apply Radix.boundedDepth_replaceChild16Sz d (idx % 16) _ hr (ih .empty (idx / 16) hEmp)
      exact ⟨hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp⟩
    | leaf v0 =>
      rw [Radix.putDepth_succ]; dsimp only
      have hLeaf : Radix.BoundedDepth d (.leaf v0) := by cases d <;> trivial
      have hChildBd : Radix.BoundedDepth d (match Nat.beq (idx % 16) 0 with | true => .leaf v0 | false => .empty) := by
        cases Nat.beq (idx % 16) 0 <;> cases d <;> trivial
      apply Radix.boundedDepth_replaceChild16Sz d (idx % 16) _ hr (ih _ (idx / 16) hChildBd)
      exact ⟨hLeaf, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp, hEmp⟩
    | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 =>
      rw [Radix.putDepth_succ]; dsimp only
      rw [Radix.putNode16_eq _ (idx % 16) (idx / 16) sz hr]; dsimp only
      have hChildBd := Radix.boundedDepth_dispatch16 d (idx % 16) hr hBd
      exact Radix.boundedDepth_replaceChild16Sz d (idx % 16) _ hr (ih _ (idx / 16) hChildBd) hBd

/-- Short-circuiting universal check over all leaf values in `Radix V` via direct `@Radix.rec`. -/
def Radix.all {V : Type u} (t : Radix V) (p : V → Bool) : Bool :=
  @Radix.rec V (fun _ => Bool)
    true
    (fun v => p v)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      h0 && h1 && h2 && h3 && h4 && h5 && h6 && h7 &&
      h8 && h9 && h10 && h11 && h12 && h13 && h14 && h15)
    t

/-- Short-circuiting existential check over all leaf values in `Radix V` via direct `@Radix.rec`. -/
def Radix.any {V : Type u} (t : Radix V) (p : V → Bool) : Bool :=
  @Radix.rec V (fun _ => Bool)
    false
    (fun v => p v)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
      h0 || h1 || h2 || h3 || h4 || h5 || h6 || h7 ||
      h8 || h9 || h10 || h11 || h12 || h13 || h14 || h15)
    t

/-- Structural map with `Option` over `Radix V` via direct `@Radix.rec`. -/
def Radix.mapOpt {V : Type u} {W : Type v} (f : V → Option W) (t : Radix V) : Option (Radix W) :=
  @Radix.rec V (fun _ => Option (Radix W))
    (some .empty)
    (fun v => match f v with | some w => some (.leaf w) | none => none)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 =>
      match r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15 with
      | some c0, some c1, some c2, some c3, some c4, some c5, some c6, some c7,
        some c8, some c9, some c10, some c11, some c12, some c13, some c14, some c15 =>
          some (Radix.mkNode c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15)
      | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => none)
    t

/-- Bounded index-range universal check `∀ i < n, p i = true` via direct `@Nat.rec`. -/
def allNatBelow (n : Nat) (p : Nat → Bool) : Bool :=
  @Nat.rec (fun _ => Bool)
    true
    (fun k ih => match p k with | false => false | true => ih)
    n

theorem allNatBelow_get {n i : Nat} {p : Nat → Bool}
    (hAll : allNatBelow n p = true) (hLt : i < n) : p i = true := by
  induction n with
  | zero => nomatch hLt
  | succ k ih =>
    change (match p k with | false => false | true => allNatBelow k p) = true at hAll
    cases hp : p k with
    | false => rw [hp] at hAll; nomatch hAll
    | true =>
      rw [hp] at hAll
      by_cases heq : i = k
      · subst heq; exact hp
      · exact ih hAll (by omega)

theorem Radix.all_get {V : Type u} {t : Radix V} {p : V → Bool} {idx : Nat} {v : V}
    (hAll : t.all p = true) (hGet : t.get idx = some v) : p v = true := by
  induction t generalizing idx with
  | empty => nomatch hGet
  | leaf v0 =>
    cases idx with
    | zero =>
      injection hGet with hv; subst hv; exact hAll
    | succ _ => nomatch hGet
  | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    change (((((((((((((((c0.all p && c1.all p) && c2.all p) && c3.all p) && c4.all p) &&
      c5.all p) && c6.all p) && c7.all p) && c8.all p) && c9.all p) && c10.all p) &&
      c11.all p) && c12.all p) && c13.all p) && c14.all p) && c15.all p) = true at hAll
    simp only [Bool.and_eq_true] at hAll
    rcases hAll with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    rw [Radix.get_node_eq] at hGet
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    rcases nibble_cases (idx % 16) hr with
      hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · rw [hm] at hGet; simp only [dispatch16] at hGet
      first | exact ih0 h0 hGet | exact ih1 h1 hGet | exact ih2 h2 hGet | exact ih3 h3 hGet
            | exact ih4 h4 hGet | exact ih5 h5 hGet | exact ih6 h6 hGet | exact ih7 h7 hGet
            | exact ih8 h8 hGet | exact ih9 h9 hGet | exact ih10 h10 hGet | exact ih11 h11 hGet
            | exact ih12 h12 hGet | exact ih13 h13 hGet | exact ih14 h14 hGet | exact ih15 h15 hGet

theorem Radix.any_false_get {V : Type u} {t : Radix V} {p : V → Bool} {idx : Nat} {v : V}
    (hNone : t.any p = false) (hGet : t.get idx = some v) : p v = false := by
  induction t generalizing idx with
  | empty => nomatch hGet
  | leaf v0 =>
    cases idx with
    | zero =>
      injection hGet with hv; subst hv; exact hNone
    | succ _ => nomatch hGet
  | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    change (((((((((((((((c0.any p || c1.any p) || c2.any p) || c3.any p) || c4.any p) ||
      c5.any p) || c6.any p) || c7.any p) || c8.any p) || c9.any p) || c10.any p) ||
      c11.any p) || c12.any p) || c13.any p) || c14.any p) || c15.any p) = false at hNone
    simp only [Bool.or_eq_false_iff] at hNone
    rcases hNone with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    rw [Radix.get_node_eq] at hGet
    have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
    rcases nibble_cases (idx % 16) hr with
      hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
    · rw [hm] at hGet; simp only [dispatch16] at hGet
      first | exact ih0 h0 hGet | exact ih1 h1 hGet | exact ih2 h2 hGet | exact ih3 h3 hGet
            | exact ih4 h4 hGet | exact ih5 h5 hGet | exact ih6 h6 hGet | exact ih7 h7 hGet
            | exact ih8 h8 hGet | exact ih9 h9 hGet | exact ih10 h10 hGet | exact ih11 h11 hGet
            | exact ih12 h12 hGet | exact ih13 h13 hGet | exact ih14 h14 hGet | exact ih15 h15 hGet

/-- Structural lockstep universal check over two `Radix` trees via direct `@Radix.rec`. -/
def Radix.zipAll {A : Type u} {B : Type v} (rel : A → B → Bool) (tA : Radix A) (tB : Radix B) : Bool :=
  @Radix.rec A (fun _ => Radix B → Bool)
    (fun b => match b with | .empty => true | _ => false)
    (fun va b => match b with | .leaf vb => rel va vb | _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 b =>
      match b with
      | .node _ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
        ih0 d0 && ih1 d1 && ih2 d2 && ih3 d3 && ih4 d4 && ih5 d5 && ih6 d6 && ih7 d7 &&
        ih8 d8 && ih9 d9 && ih10 d10 && ih11 d11 && ih12 d12 && ih13 d13 && ih14 d14 && ih15 d15
      | _ => false)
    tA tB

theorem Radix.zipAll_get_right {A : Type u} {B : Type v}
    {rel : A → B → Bool} {tA : Radix A} {tB : Radix B} {idx : Nat} {vb : B}
    (hZip : Radix.zipAll rel tA tB = true) (hGetB : tB.get idx = some vb) :
    ∃ va, tA.get idx = some va ∧ rel va vb = true := by
  induction tA generalizing tB idx with
  | empty =>
    cases tB with
    | empty => nomatch hGetB
    | leaf _ => nomatch hZip
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch hZip
  | leaf va =>
    cases tB with
    | empty => nomatch hZip
    | leaf vb0 =>
      cases idx with
      | zero =>
        injection hGetB with hv; subst hv
        exact ⟨va, rfl, hZip⟩
      | succ _ => nomatch hGetB
    | node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => nomatch hZip
  | node szA c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 ih8 ih9 ih10 ih11 ih12 ih13 ih14 ih15 =>
    cases tB with
    | empty => nomatch hZip
    | leaf _ => nomatch hZip
    | node szB d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 =>
      change (((((((((((((((Radix.zipAll rel c0 d0 && Radix.zipAll rel c1 d1) && Radix.zipAll rel c2 d2) &&
        Radix.zipAll rel c3 d3) && Radix.zipAll rel c4 d4) && Radix.zipAll rel c5 d5) &&
        Radix.zipAll rel c6 d6) && Radix.zipAll rel c7 d7) && Radix.zipAll rel c8 d8) &&
        Radix.zipAll rel c9 d9) && Radix.zipAll rel c10 d10) && Radix.zipAll rel c11 d11) &&
        Radix.zipAll rel c12 d12) && Radix.zipAll rel c13 d13) && Radix.zipAll rel c14 d14) &&
        Radix.zipAll rel c15 d15) = true at hZip
      simp only [Bool.and_eq_true] at hZip
      rcases hZip with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
      rw [Radix.get_node_eq] at hGetB
      rw [Radix.get_node_eq]
      have hr : idx % 16 < 16 := Nat.mod_lt idx (by decide)
      rcases nibble_cases (idx % 16) hr with
        hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;>
      · rw [hm] at hGetB ⊢; simp only [dispatch16] at hGetB ⊢
        first | exact ih0 h0 hGetB | exact ih1 h1 hGetB | exact ih2 h2 hGetB | exact ih3 h3 hGetB
              | exact ih4 h4 hGetB | exact ih5 h5 hGetB | exact ih6 h6 hGetB | exact ih7 h7 hGetB
              | exact ih8 h8 hGetB | exact ih9 h9 hGetB | exact ih10 h10 hGetB | exact ih11 h11 hGetB
              | exact ih12 h12 hGetB | exact ih13 h13 hGetB | exact ih14 h14 hGetB | exact ih15 h15 hGetB

/-! ## Packed `Nat` Bitset & Fixed-Width Map Helpers -/

/-- Empty packed `Nat` bitset. -/
@[inline] def bitsEmpty : Nat := 0

/-- Single-bit mask `2^i` via GMP-accelerated `Nat.shiftLeft`. -/
@[inline] def bitsBit (i : Nat) : Nat :=
  Nat.shiftLeft 1 i

/-- Low `width`-bit mask `2^width - 1`. -/
@[inline] def bitsMask (width : Nat) : Nat :=
  Nat.shiftLeft 1 width - 1

/-- Test bit `i` in packed bitset `bs` using GMP-accelerated `shiftRight`/`land`/`beq`. -/
@[inline] def bitsTest (bs : Nat) (i : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight bs i) 1) 1

/-- Set bit `i` in packed bitset `bs`. -/
@[inline] def bitsSet (bs : Nat) (i : Nat) : Nat :=
  Nat.lor bs (Nat.shiftLeft 1 i)

/-- Clear bit `i` in packed bitset `bs` without unbounded bitwise complement (pure GMP `xor`/`land`). -/
@[inline] def bitsClear (bs : Nat) (i : Nat) : Nat :=
  Nat.xor bs (Nat.land bs (Nat.shiftLeft 1 i))

/-- Union of two packed `Nat` bitsets. -/
@[inline] def bitsUnion (a b : Nat) : Nat :=
  Nat.lor a b

/-- Intersection of two packed `Nat` bitsets. -/
@[inline] def bitsInter (a b : Nat) : Nat :=
  Nat.land a b

/-- Set difference `a \ kill` on packed `Nat` bitsets (e.g. store kill masks). -/
@[inline] def bitsDiff (a kill : Nat) : Nat :=
  Nat.xor a (Nat.land a kill)

/-- Disjointness test `a ∩ b == ∅` on packed `Nat` bitsets. -/
@[inline] def bitsDisjoint (a b : Nat) : Bool :=
  Nat.beq (Nat.land a b) 0

/-- Subset test `a ⊆ b` on packed `Nat` bitsets. -/
@[inline] def bitsSubset (a b : Nat) : Bool :=
  Nat.beq (Nat.land a b) a

@[simp] theorem bitsTest_empty (i : Nat) : bitsTest bitsEmpty i = false := by
  unfold bitsTest bitsEmpty
  have h1 : Nat.shiftRight 0 i = 0 := Nat.zero_shiftRight i
  rw [h1]
  rfl

theorem bitsTest_eq_testBit (bs i : Nat) : bitsTest bs i = Nat.testBit bs i := by
  unfold bitsTest Nat.testBit
  have hComm : Nat.land (Nat.shiftRight bs i) 1 = (1 &&& (bs >>> i)) :=
    Nat.and_comm (bs >>> i) 1
  rw [hComm]
  have hle : (1 &&& (bs >>> i)) ≤ 1 := Nat.and_le_left
  cases h : (1 &&& (bs >>> i)) with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk
    rfl

theorem bitsTest_set_self (bs i : Nat) : bitsTest (bitsSet bs i) i = true := by
  rw [bitsTest_eq_testBit]
  change (bs ||| (1 <<< i)).testBit i = true
  have h1 : (1 <<< i) = 2 ^ i := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_or, Nat.testBit_two_pow_self]
  simp

theorem bitsTest_set_ne (bs i j : Nat) (hne : j ≠ i) :
    bitsTest (bitsSet bs i) j = bitsTest bs j := by
  rw [bitsTest_eq_testBit, bitsTest_eq_testBit]
  change (bs ||| (1 <<< i)).testBit j = bs.testBit j
  have h1 : (1 <<< i) = 2 ^ i := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_or]
  have h2 : Nat.testBit (2 ^ i) j = false := by
    rw [Nat.testBit_two_pow]
    simp [Ne.symm hne]
  rw [h2, Bool.or_false]

theorem bitsTest_clear_self (bs i : Nat) : bitsTest (bitsClear bs i) i = false := by
  rw [bitsTest_eq_testBit]
  change (bs ^^^ (bs &&& (1 <<< i))).testBit i = false
  have h1 : (1 <<< i) = 2 ^ i := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_self]
  cases bs.testBit i <;> rfl

theorem bitsTest_clear_ne (bs i j : Nat) (hne : j ≠ i) :
    bitsTest (bitsClear bs i) j = bitsTest bs j := by
  rw [bitsTest_eq_testBit, bitsTest_eq_testBit]
  change (bs ^^^ (bs &&& (1 <<< i))).testBit j = bs.testBit j
  have h1 : (1 <<< i) = 2 ^ i := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
  simp [Ne.symm hne]

/-- Read fixed-width `bits`-bit unsigned slot `idx` from packed map `m`. -/
@[inline] def packGetRaw (bits : Nat) (m : Nat) (idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight m (idx * bits)) (bitsMask bits)

/-- Write fixed-width `bits`-bit unsigned slot `idx` in packed map `m` (pure GMP `xor`/`land`/`lor`). -/
@[inline] def packSetRaw (bits : Nat) (m : Nat) (idx : Nat) (val : Nat) : Nat :=
  let shift := idx * bits
  let mask := bitsMask bits
  let cleared := Nat.xor m (Nat.land m (Nat.shiftLeft mask shift))
  Nat.lor cleared (Nat.shiftLeft (Nat.land val mask) shift)

/-- Read `Option Nat` from a packed fixed-width slot map (`0` = `none`, `v + 1` = `some v`). -/
@[inline] def packGetOpt (bits : Nat) (m : Nat) (idx : Nat) : Option Nat :=
  match packGetRaw bits m idx with
  | 0 => none
  | v + 1 => some v

/-- Write `Option Nat` into a packed fixed-width slot map (`0` = `none`, `v + 1` = `some v`,
    requiring `v + 1 < 2^bits`). -/
@[inline] def packSetOpt (bits : Nat) (m : Nat) (idx : Nat) (val : Option Nat) : Nat :=
  match val with
  | none => packSetRaw bits m idx 0
  | some v => packSetRaw bits m idx (v + 1)

private theorem testBit_two_mul_add_one_zero (x : Nat) :
    Nat.testBit (2 * x + 1) 0 = true := by
  unfold Nat.testBit
  rw [Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  have hMod : (2 * x + 1) % 2 = 1 := by omega
  rw [hMod]; rfl

private theorem testBit_two_mul_add_one_succ (x k : Nat) :
    Nat.testBit (2 * x + 1) (k + 1) = Nat.testBit x k := by
  rw [Nat.testBit_succ]
  have hDiv : (2 * x + 1) / 2 = x := by omega
  rw [hDiv]

theorem testBit_bitsMask (bits k : Nat) :
    (bitsMask bits).testBit k = decide (k < bits) := by
  induction bits generalizing k with
  | zero =>
    change Nat.testBit 0 k = decide (k < 0)
    simp [Nat.zero_testBit]
  | succ b ih =>
    have hStep : bitsMask (b + 1) = 2 * bitsMask b + 1 := by
      unfold bitsMask
      change 1 <<< (b + 1) - 1 = 2 * (1 <<< b - 1) + 1
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]
      have hPos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      omega
    rw [hStep]
    cases k with
    | zero =>
      rw [testBit_two_mul_add_one_zero]
      simp
    | succ k' =>
      rw [testBit_two_mul_add_one_succ, ih k']
      simp [Nat.succ_lt_succ_iff]

theorem packGetRaw_set_self (bits m idx val : Nat) :
    packGetRaw bits (packSetRaw bits m idx val) idx = Nat.land val (bitsMask bits) := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold packGetRaw packSetRaw
  dsimp only
  change ((((m ^^^ (m &&& ((bitsMask bits) <<< (idx * bits)))) |||
            (((val &&& bitsMask bits) <<< (idx * bits)))) >>> (idx * bits)) &&&
          bitsMask bits).testBit k = (val &&& bitsMask bits).testBit k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, testBit_bitsMask]
  by_cases hk : k < bits
  · have hGe : idx * bits + k ≥ idx * bits := Nat.le_add_right _ _
    have hSub : idx * bits + k - idx * bits = k := Nat.add_sub_cancel_left _ _
    simp only [hk, decide_true, Bool.and_true]
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    simp only [ge_iff_le, hGe, decide_true, Bool.true_and, hSub]
    rw [Nat.testBit_and, testBit_bitsMask]
    simp only [hk, decide_true, Bool.and_true]
    cases m.testBit (idx * bits + k) <;> simp
  · simp [hk]

theorem packGetRaw_set_ne (bits m idx j val : Nat) (hne : j ≠ idx) :
    packGetRaw bits (packSetRaw bits m idx val) j = packGetRaw bits m j := by
  cases bits with
  | zero =>
    unfold packGetRaw bitsMask
    change (_ &&& 0) = (_ &&& 0)
    simp
  | succ b =>
    let w := b + 1
    apply Nat.eq_of_testBit_eq
    intro k
    unfold packGetRaw packSetRaw
    dsimp only
    change ((((m ^^^ (m &&& ((bitsMask w) <<< (idx * w)))) |||
              (((val &&& bitsMask w) <<< (idx * w)))) >>> (j * w)) &&&
            bitsMask w).testBit k = ((m >>> (j * w)) &&& bitsMask w).testBit k
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, testBit_bitsMask]
    by_cases hk : k < w
    · simp only [hk, decide_true, Bool.and_true]
      rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
      have hShiftMaskFalse : (((bitsMask w) <<< (idx * w)).testBit (j * w + k)) = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hGe : j * w + k ≥ idx * w
        · have hji : idx + 1 ≤ j := by
            by_cases hlt : j ≤ idx
            · have hle : j + 1 ≤ idx := by omega
              have hMul : (j + 1) * w ≤ idx * w := Nat.mul_le_mul_right w hle
              rw [Nat.add_mul, Nat.one_mul] at hMul
              omega
            · omega
          have hMul : (idx + 1) * w ≤ j * w := Nat.mul_le_mul_right w hji
          rw [Nat.add_mul, Nat.one_mul] at hMul
          have hNotLt : ¬ (j * w + k - idx * w < w) := by omega
          rw [testBit_bitsMask]
          simp [hNotLt]
        · simp [hGe]
      have hShiftValFalse : (((val &&& bitsMask w) <<< (idx * w)).testBit (j * w + k)) = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases hGe : j * w + k ≥ idx * w
        · have hji : idx + 1 ≤ j := by
            by_cases hlt : j ≤ idx
            · have hle : j + 1 ≤ idx := by omega
              have hMul : (j + 1) * w ≤ idx * w := Nat.mul_le_mul_right w hle
              rw [Nat.add_mul, Nat.one_mul] at hMul
              omega
            · omega
          have hMul : (idx + 1) * w ≤ j * w := Nat.mul_le_mul_right w hji
          rw [Nat.add_mul, Nat.one_mul] at hMul
          have hNotLt : ¬ (j * w + k - idx * w < w) := by omega
          rw [Nat.testBit_and, testBit_bitsMask]
          simp [hNotLt]
        · simp [hGe]
      rw [hShiftMaskFalse, hShiftValFalse]
      cases m.testBit (j * w + k) <;> rfl
    · simp [hk]

end
end Pcb
