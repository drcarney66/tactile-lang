/- Source side of the checker: the `Tail` computed by `srcInsts` describes exactly what
   the Core evaluator does with the block. -/
import machine.lean.X64.Check

namespace X64.Chk
open Pcb X64.Exec

/-- How a block ends, with concrete values. -/
inductive Exit where
  | trapped (tc : TrapCode)
  | done (sh : Shape) (v : Nat)
  | go (to : Nat) (vals : List (Shape × Nat))

def argVals (ρ : Rho) (args : List (Shape × Sym)) : List (Shape × Nat) :=
  args.map (fun a => (a.1, eval ρ a.2))

def tailExit (ρ : Rho) : Tail → Exit
  | .check c tc r => bif truth (eval ρ c) then .trapped tc else tailExit ρ r
  | .jump to a => .go to (argVals ρ a)
  | .branch c t ta f fa => bif truth (eval ρ c) then .go t (argVals ρ ta) else .go f (argVals ρ fa)
  | .ret sh v => .done sh (eval ρ v)
  | .trap tc => .trapped tc

def ExitBounded : Exit → Prop
  | .trapped _ => True
  | .done sh v => v < sh.bound
  | .go _ vals => ∀ q ∈ vals, q.2 < q.1.bound

theorem tailExit_norm {K ρ} (hK : NamesOK K ρ) (tl : Tail) :
    tailExit ρ (normTail K tl) = tailExit ρ tl := by
  induction tl with
  | check c tc r ih => simp only [normTail, tailExit]; rw [simpC_eval hK, ih]
  | branch c t ta f fa => simp only [normTail, tailExit]; rw [simpC_eval hK]
  | jump _ _ => rfl
  | ret _ _ => rfl
  | trap _ => rfl

/-! ## Names grow monotonically -/

structure NInv (K : Names) (ρ : Rho) : Prop where
  ok : NamesOK K ρ
  len : ρ.res.length = K.ress.length
  defs : ∀ t i, (t, i) ∈ K.defs → i < K.ress.length ∧ closed K.ress.length t = true

def Extends (ρ ρ' : Rho) : Prop :=
  ρ'.var = ρ.var ∧ ρ'.ent = ρ.ent ∧ ρ'.sp0 = ρ.sp0 ∧ ρ'.opq = ρ.opq ∧ ρ'.data = ρ.data ∧
    ∃ l, ρ'.res = ρ.res ++ l

theorem Extends.refl (ρ : Rho) : Extends ρ ρ := ⟨rfl, rfl, rfl, rfl, rfl, [], (List.append_nil _).symm⟩

theorem Extends.trans {a b c : Rho} (h : Extends a b) (k : Extends b c) : Extends a c := by
  obtain ⟨h1, h2, h3, h4, hd, l, h5⟩ := h
  obtain ⟨k1, k2, k3, k4, kd, l', k5⟩ := k
  exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4, kd.trans hd, l ++ l',
    by rw [k5, h5, List.append_assoc]⟩

theorem getD_append_left {α} (a b : List α) (i : Nat) (d : α) (h : i < a.length) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem eval_closed {ρ ρ' : Rho} (h : Extends ρ ρ') (t : Sym) (hc : closed ρ.res.length t = true) :
    eval ρ' t = eval ρ t := by
  obtain ⟨hv, he, hs, ho, hd, l, hr⟩ := h
  have hreg : ∀ i, ρ'.region i = ρ.region i := fun i => by unfold Rho.region; rw [hd]
  induction t with
  | lit _ => rfl
  | var k => show ρ'.var.getD k 0 = ρ.var.getD k 0; rw [hv]
  | res i =>
    show ρ'.res.getD i 0 = ρ.res.getD i 0
    rw [hr]; simp only [closed, Nat.blt_eq] at hc; exact getD_append_left _ _ _ _ hc
  | ent r => show ρ'.ent.getD r 0 = ρ.ent.getD r 0; rw [he]
  | sp d => show ρ'.sp0 - d = ρ.sp0 - d; rw [hs]
  | opq i => show ρ'.opq.getD i 0 = ρ.opq.getD i 0; rw [ho]
  | bin op w a b iha ihb =>
    simp only [closed, Bool.and_eq_true] at hc
    show op.eval w (eval ρ' a) (eval ρ' b) = op.eval w (eval ρ a) (eval ρ b)
    rw [iha hc.1, ihb hc.2]
  | un op w a iha =>
    simp only [closed] at hc
    show op.eval w (eval ρ' a) = op.eval w (eval ρ a)
    rw [iha hc]
  | ins8 a b iha ihb =>
    simp only [closed, Bool.and_eq_true] at hc
    show eval ρ' a - eval ρ' a % 256 + eval ρ' b % 256 = eval ρ a - eval ρ a % 256 + eval ρ b % 256
    rw [iha hc.1, ihb hc.2]
  | sptr a iha =>
    simp only [closed] at hc
    show (ρ'.region (eval ρ' a)).ptr = (ρ.region (eval ρ a)).ptr
    rw [iha hc, hreg]
  | slen a iha =>
    simp only [closed] at hc
    show (ρ'.region (eval ρ' a)).words.length = (ρ.region (eval ρ a)).words.length
    rw [iha hc, hreg]
  | elem a i iha ihi =>
    simp only [closed, Bool.and_eq_true] at hc
    show (ρ'.region (eval ρ' a)).words.getD (eval ρ' i % two64) 0
      = (ρ.region (eval ρ a)).words.getD (eval ρ i % two64) 0
    rw [iha hc.1, ihi hc.2, hreg]

theorem closed_mono {n m : Nat} (h : n ≤ m) (t : Sym) (hc : closed n t = true) : closed m t = true := by
  induction t with
  | res i => simp only [closed, Nat.blt_eq] at hc ⊢; omega
  | bin op w a b iha ihb =>
    simp only [closed, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | un op w a iha => simp only [closed] at hc ⊢; exact iha hc
  | ins8 a b iha ihb =>
    simp only [closed, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | sptr a iha => simp only [closed] at hc ⊢; exact iha hc
  | slen a iha => simp only [closed] at hc ⊢; exact iha hc
  | elem a i iha ihi =>
    simp only [closed, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihi hc.2⟩
  | _ => rfl

theorem isValue_sound {K ρ sh t} (hI : NInv K ρ) (h : isValue K sh t = true) :
    eval ρ t < sh.bound ∧ closed K.ress.length t = true := by
  cases t with
  | lit n => simp only [isValue, Nat.blt_eq] at h; exact ⟨h, rfl⟩
  | var k =>
    simp only [isValue] at h
    have := hI.ok.var k; rw [Shape.eq_of_beq h] at this; exact ⟨this, rfl⟩
  | res i =>
    simp only [isValue, Bool.and_eq_true] at h
    have := hI.ok.res i; rw [Shape.eq_of_beq h.1] at this; exact ⟨this, h.2⟩
  | slen a =>
    cases a with
    | var k =>
      simp only [isValue, Bool.and_eq_true] at h
      rw [Shape.eq_of_beq h.1]
      refine ⟨?_, rfl⟩
      have := slen_le hI.ok (.var k)
      show eval ρ (.slen (.var k)) < two64
      simp only [two64] at this ⊢; omega
    | _ => cases h
  | _ => cases h

theorem termShape_bound {K ρ sh t} (hK : NamesOK K ρ) (h : termShape sh t = true) :
    eval ρ t < sh.bound := by
  cases t with
  | bin op w a b =>
    simp only [termShape, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hs, hp⟩ | hs
    · rw [Shape.eq_of_beq hs]
      exact Nat.lt_of_le_of_lt (BinOp.eval_pred hp _ _ _) (by decide)
    · rw [Shape.eq_of_beq hs]
      have e : (shOf w).bound = (szW w).mod := by cases w <;> rfl
      rw [e]; exact BinOp.eval_lt _ _ _ _
  | un op w a =>
    cases op <;> simp only [termShape, Bool.false_eq_true] at h
    all_goals
      rw [Shape.eq_of_beq h]
      exact Nat.lt_of_le_of_lt (b2n_le_one _) (by decide)
  | elem a i =>
    simp only [termShape] at h
    rw [Shape.eq_of_beq h]
    exact elem_lt hK a i
  | _ => cases h

theorem bindRes_sound {K K' ρ sh t v} (hI : NInv K ρ) (h : bindRes K sh t = some (K', v)) :
    ∃ ρ', NInv K' ρ' ∧ Extends ρ ρ' ∧ eval ρ' v = eval ρ t ∧ eval ρ' v < sh.bound ∧
      closed K'.ress.length v = true ∧ K.ress.length ≤ K'.ress.length := by
  unfold bindRes at h
  cases hv : isValue K sh t || (Shape.beq sh .w64 && isValue K .w32 t) with
  | true =>
    rw [hv, Bool.cond_true] at h
    injection h with h; injection h with h1 h2; subst h1; subst h2
    have : eval ρ t < sh.bound ∧ closed K.ress.length t = true := by
      rw [Bool.or_eq_true, Bool.and_eq_true] at hv
      rcases hv with hv | ⟨hs, hv⟩
      · exact isValue_sound hI hv
      · obtain ⟨a, b⟩ := isValue_sound hI hv
        rw [Shape.eq_of_beq hs]
        exact ⟨Nat.lt_trans a (by decide), b⟩
    exact ⟨ρ, hI, Extends.refl ρ, rfl, this.1, this.2, Nat.le_refl _⟩
  | false =>
    rw [hv, Bool.cond_false] at h
    cases hc : closed K.ress.length t && termShape sh t with
    | false => rw [hc] at h; cases h
    | true =>
      rw [hc, Bool.cond_true, fNat_eq] at h
      injection h with h; injection h with h1 h2; subst h1; subst h2
      rw [Bool.and_eq_true] at hc
      obtain ⟨hcl, hts⟩ := hc
      have hext : Extends ρ { ρ with res := ρ.res ++ [eval ρ t] } := ⟨rfl, rfl, rfl, rfl, rfl, _, rfl⟩
      have hnew : (ρ.res ++ [eval ρ t]).getD K.ress.length 0 = eval ρ t := by
        rw [← hI.len]; simp [List.getD_eq_getElem?_getD]
      have hlen : (K.ress ++ [sh]).length = K.ress.length + 1 := by simp
      have hbound := termShape_bound hI.ok hts
      have hvb : eval { ρ with res := ρ.res ++ [eval ρ t] } (.res K.ress.length) < sh.bound := by
        show (ρ.res ++ [eval ρ t]).getD K.ress.length 0 < sh.bound
        rw [hnew]; exact hbound
      refine ⟨{ ρ with res := ρ.res ++ [eval ρ t] }, ?_, hext, hnew, hvb, ?_, by rw [hlen]; omega⟩
      · constructor
        · constructor
          · exact hI.ok.var
          · intro i
            show (ρ.res ++ [eval ρ t]).getD i 0 < ((K.ress ++ [sh]).getD i .w64).bound
            rcases Nat.lt_trichotomy i K.ress.length with hi | hi | hi
            · rw [getD_append_left _ _ _ _ (by rw [hI.len]; exact hi), getD_append_left _ _ _ _ hi]
              exact hI.ok.res i
            · subst hi
              rw [hnew]
              have : (K.ress ++ [sh]).getD K.ress.length .w64 = sh := by
                simp [List.getD_eq_getElem?_getD]
              rw [this]; exact hbound
            · have : (ρ.res ++ [eval ρ t]).getD i 0 = 0 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [hI.len]; omega)]; rfl
              rw [this]
              exact Shape.bound_pos _
          · intro t' i hm
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · obtain ⟨hi, hc'⟩ := hI.defs t' i hm
              rw [eval_closed hext t' (by rw [hI.len]; exact hc'),
                getD_append_left _ _ _ _ (by rw [hI.len]; exact hi)]
              exact hI.ok.defs t' i hm
            · injection hm with h1 h2
              subst h1; subst h2
              rw [eval_closed hext _ (by rw [hI.len]; exact hcl), hnew]
          · exact hI.ok.data
        · show (ρ.res ++ [eval ρ t]).length = (K.ress ++ [sh]).length
          simp [hI.len]
        · intro t' i hm
          show i < (K.ress ++ [sh]).length ∧ closed (K.ress ++ [sh]).length t' = true
          rw [hlen]
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · obtain ⟨hi, hc'⟩ := hI.defs t' i hm
            exact ⟨by omega, closed_mono (by omega) _ hc'⟩
          · injection hm with h1 h2
            subst h1; subst h2
            exact ⟨by omega, closed_mono (by omega) _ hcl⟩
      · show closed (K.ress ++ [sh]).length (.res K.ress.length) = true
        simp [closed, hlen]

/-! ## What a view must satisfy -/

/-- The result `opSym` predicts for an operation. -/
def stepOf {D : Dialect} (val : Shape → Nat → D.Val) (ρ : Rho) (sh : Shape) (t : Sym) (st : D.St) :
    Option (Sym × TrapKind) → Step D.Val D.St
  | none => .Next [val sh (eval ρ t)] st
  | some q => bif truth (eval ρ q.1) then .Trap q.2 else .Next [val sh (eval ρ t)] st

/-- `val` gives the Core value of each shape: for `slice`, the array of region `data[n]`. -/
structure ViewOK {D : Dialect} (V : View D) (data : List Region) where
  val : Shape → Nat → D.Val
  lit : ∀ v sh n, V.lit v = some (sh, n) → v = val sh n ∧ n < sh.bound
  test : ∀ n, n ≤ 1 → D.test (val .bool n) = some (truth n)
  op : ∀ (o : D.Op) (c : CoreOp) (K : Names) (ρ : Rho) (args : List (Shape × Sym)) (sh : Shape)
      (t : Sym) (trap : Option (Sym × TrapKind)) (st : D.St),
    V.op o = some c → NamesOK K ρ → ρ.data = data → (∀ a ∈ args, eval ρ a.2 < a.1.bound) →
    opSym K c args = some (sh, t, trap) →
    D.op o (args.map (fun a => val a.1 (eval ρ a.2))) st = stepOf val ρ sh t st trap

/-! ## The block environment -/

structure EnvR {V : Type} (d : Nat) (vals : List V) (r : Radix V) : Prop where
  get : ∀ j, r.get j = vals[j]?
  bd : Radix.BoundedDepth d r

theorem EnvR.push {V : Type} {d : Nat} {vals : List V} {r : Radix V} (h : EnvR d vals r) (v : V)
    (hn : vals.length < 16 ^ d) : EnvR d (vals ++ [v]) (r.putDepth d vals.length v) where
  get j := by
    by_cases hj : j = vals.length
    · subst hj
      rw [Radix.get_putDepth_self d r _ v hn]; simp
    · rw [Radix.get_putDepth_ne d r _ j v h.bd hn hj, h.get]
      rcases Nat.lt_or_gt_of_ne hj with hl | hg
      · rw [List.getElem?_append_left hl]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  bd := Radix.boundedDepth_putDepth d r _ v h.bd

theorem EnvR.ofListAux {V : Type} {d : Nat} (xs : List V) :
    ∀ (pre : List V) (r : Radix V), EnvR d pre r → pre.length + xs.length ≤ 16 ^ d →
      EnvR d (pre ++ xs) (Radix.ofListDepthAux d xs pre.length r) := by
  induction xs with
  | nil => intro pre r h _; rw [List.append_nil]; exact h
  | cons x xs ih =>
    intro pre r h hn
    simp only [List.length_cons] at hn
    have h1 := h.push x (by omega)
    have := ih (pre ++ [x]) _ h1 (by simp; omega)
    rw [List.append_assoc, List.length_append] at this
    exact this

theorem EnvR.ofList {V : Type} {d : Nat} (vals : List V) (h : vals.length ≤ 16 ^ d) :
    EnvR d vals (Radix.ofListDepth d vals) := by
  have h0 : EnvR d ([] : List V) Radix.empty :=
    ⟨fun j => by rw [Radix.get_empty]; rfl, Radix.boundedDepth_empty d⟩
  have := EnvR.ofListAux vals [] _ h0 (by simpa using h)
  rwa [List.nil_append] at this

/-! ## Operands and terminators -/

def EnvInv (K : Names) (ρ : Rho) (env : List (Shape × Sym)) : Prop :=
  ∀ e ∈ env, eval ρ e.2 < e.1.bound ∧ closed K.ress.length e.2 = true

def envVals {D : Dialect} {V : View D} {data : List Region} (VO : ViewOK V data) (ρ : Rho) (env : List (Shape × Sym)) :
    List D.Val :=
  env.map (fun e => VO.val e.1 (eval ρ e.2))

theorem envVals_getElem? {D} {V : View D} {data : List Region} (VO : ViewOK V data) (ρ : Rho) (env : List (Shape × Sym))
    (i : Nat) (e : Shape × Sym) (h : env[i]? = some e) :
    (envVals VO ρ env)[i]? = some (VO.val e.1 (eval ρ e.2)) := by
  simp [envVals, h]

theorem srcOpnd_sound {D} {V : View D} {data : List Region} (VO : ViewOK V data) {K ρ np env o a} {d : Nat}
    (hE : EnvInv K ρ env) (hnp : np ≤ env.length) (h : srcOpnd V np env o = some a) :
    (eval ρ a.2 < a.1.bound ∧ closed K.ress.length a.2 = true) ∧
    ∀ renv, EnvR d (envVals VO ρ env) renv →
      evalOpnd np (env.length - np) renv o = some (VO.val a.1 (eval ρ a.2)) := by
  cases o with
  | Param k =>
    simp only [srcOpnd] at h
    cases hk : Nat.blt k np with
    | false => rw [hk] at h; cases h
    | true =>
      rw [hk, Bool.cond_true] at h
      refine ⟨hE _ (List.mem_of_getElem? h), fun renv hr => ?_⟩
      have hk' : natBlt k np = true := natBlt_eq_true.mpr (by simpa [Nat.blt_eq] using hk)
      simp only [evalOpnd, hk', ite_true]
      rw [hr.get]; exact envVals_getElem? VO ρ env k a h
  | Res k =>
    simp only [srcOpnd] at h
    refine ⟨hE _ (List.mem_of_getElem? h), fun renv hr => ?_⟩
    have hlt : np + k < env.length := by
      rcases Nat.lt_or_ge (np + k) env.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    have hk' : natBlt k (env.length - np) = true := natBlt_eq_true.mpr (by omega)
    simp only [evalOpnd, hk', ite_true]
    rw [hr.get]; exact envVals_getElem? VO ρ env (np + k) a h
  | Lit v =>
    simp only [srcOpnd] at h
    cases hl : V.lit v with
    | none => rw [hl] at h; cases h
    | some q =>
      obtain ⟨sh, n⟩ := q
      rw [hl] at h
      injection h with h; subst h
      obtain ⟨hv, hb⟩ := VO.lit v sh n hl
      refine ⟨⟨hb, rfl⟩, fun _ _ => ?_⟩
      show some v = some (VO.val sh n)
      rw [hv]

theorem srcOpnds_sound {D} {V : View D} {data : List Region} (VO : ViewOK V data) {K ρ np env} {d : Nat}
    (hE : EnvInv K ρ env) (hnp : np ≤ env.length) :
    ∀ (os : List (Opnd D)) (as : List (Shape × Sym)), srcOpnds V np env os = some as →
      (∀ a ∈ as, eval ρ a.2 < a.1.bound ∧ closed K.ress.length a.2 = true) ∧
      ∀ renv, EnvR d (envVals VO ρ env) renv →
        evalOpnds np (env.length - np) renv os = some (as.map (fun a => VO.val a.1 (eval ρ a.2))) := by
  intro os
  induction os with
  | nil =>
    intro as h
    simp only [srcOpnds, Option.some.injEq] at h
    subst h
    exact ⟨fun a ha => (by cases ha), fun _ _ => rfl⟩
  | cons o os ih =>
    intro as h
    simp only [srcOpnds] at h
    cases h1 : srcOpnd V np env o with
    | none => rw [h1] at h; cases h
    | some a =>
      cases h2 : srcOpnds V np env os with
      | none => rw [h1, h2] at h; cases h
      | some bs =>
        rw [h1, h2] at h
        injection h with h; subst h
        obtain ⟨ha, hae⟩ := srcOpnd_sound VO (d := d) hE hnp h1
        obtain ⟨hb, hbe⟩ := ih bs h2
        refine ⟨fun x hx => ?_, fun renv hr => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ha
          · exact hb x hx
        · simp only [evalOpnds, hae renv hr, hbe renv hr, List.map_cons]

theorem argVals_bounded {ρ : Rho} {as : List (Shape × Sym)} (h : ∀ a ∈ as, eval ρ a.2 < a.1.bound) :
    ∀ q ∈ argVals ρ as, q.2 < q.1.bound := by
  intro q hq
  simp only [argVals, List.mem_map] at hq
  obtain ⟨a, ha, rfl⟩ := hq
  exact h a ha

theorem argVals_vals {D} {V : View D} {data : List Region} (VO : ViewOK V data) (ρ : Rho) (as : List (Shape × Sym)) :
    (argVals ρ as).map (fun q => VO.val q.1 q.2) = as.map (fun a => VO.val a.1 (eval ρ a.2)) := by
  simp [argVals, List.map_map, Function.comp_def]

/-- What the Core evaluator returns for a block that ends as `e`. -/
noncomputable def exitRun {D} {V : View D} {data : List Region} (VO : ViewOK V data) (p : Prog D) (n : Nat) (f : FunId) (st : D.St) :
    Exit → Option (Out D)
  | .trapped tc => some (.Trapped tc)
  | .done sh v => some (.Ret [VO.val sh v] st)
  | .go t vals => run_block p n f t (vals.map (fun q => VO.val q.1 q.2)) st

theorem srcTerm_sound {D} {V : View D} {data : List Region} (VO : ViewOK V data) (p : Prog D) (f : FunId) (fd : Fun D)
    (b np atIdx : Nat) {K ρ env term tl} {d : Nat}
    (hE : EnvInv K ρ env) (hnp : np ≤ env.length) (h : srcTerm V np env term = some tl) :
    ExitBounded (tailExit ρ tl) ∧
    ∀ (renv : Radix D.Val) (st : D.St) (n : Nat), EnvR d (envVals VO ρ env) renv →
      runTermStep p (runCore p n) f fd b atIdx np (env.length - np) renv term st
        = exitRun VO p n f st (tailExit ρ tl) := by
  cases term with
  | Jump e =>
    simp only [srcTerm] at h
    cases ha : srcOpnds V np env e.args with
    | none => rw [ha] at h; cases h
    | some as =>
      rw [ha] at h; injection h with h; subst h
      obtain ⟨hb, he⟩ := srcOpnds_sound VO (d := d) hE hnp _ _ ha
      refine ⟨argVals_bounded (fun a ha => (hb a ha).1), fun renv st n hr => ?_⟩
      simp only [runTermStep, he renv hr, tailExit, exitRun, argVals_vals]
      rfl
  | Branch c t fe =>
    simp only [srcTerm] at h
    cases hc : srcOpnd V np env c with
    | none => rw [hc] at h; cases h
    | some cv =>
      obtain ⟨sh, c'⟩ := cv
      cases ht : srcOpnds V np env t.args with
      | none => rw [hc, ht] at h; cases sh <;> cases h
      | some ta =>
        cases hf : srcOpnds V np env fe.args with
        | none => rw [hc, ht, hf] at h; cases sh <;> cases h
        | some fa =>
          rw [hc, ht, hf] at h
          cases sh with
          | w32 => cases h
          | w64 => cases h
          | slice => cases h
          | unit => cases h
          | bool =>
            injection h with h; subst h
            obtain ⟨⟨hcb, _⟩, hce⟩ := srcOpnd_sound VO (d := d) hE hnp hc
            obtain ⟨htb, hte⟩ := srcOpnds_sound VO (d := d) hE hnp _ _ ht
            obtain ⟨hfb, hfe⟩ := srcOpnds_sound VO (d := d) hE hnp _ _ hf
            have hc1 : eval ρ c' ≤ 1 := by simp only [Shape.bound] at hcb; omega
            refine ⟨?_, fun renv st n hr => ?_⟩
            · simp only [tailExit]
              cases truth (eval ρ c')
              · exact argVals_bounded (fun a ha => (hfb a ha).1)
              · exact argVals_bounded (fun a ha => (htb a ha).1)
            · simp only [runTermStep, hce renv hr, VO.test _ hc1, tailExit]
              cases truth (eval ρ c')
              · simp only [hfe renv hr, Bool.cond_false, exitRun, argVals_vals]; rfl
              · simp only [hte renv hr, Bool.cond_true, exitRun, argVals_vals]; rfl
  | Return rs =>
    match rs, h with
    | [], h => simp [srcTerm] at h
    | _ :: _ :: _, h => simp [srcTerm] at h
    | [r], h =>
      simp only [srcTerm] at h
      cases hr' : srcOpnd V np env r with
      | none => rw [hr'] at h; cases h
      | some q =>
        obtain ⟨sh, v⟩ := q
        rw [hr'] at h; injection h with h; subst h
        obtain ⟨⟨hb, _⟩, he⟩ := srcOpnd_sound VO (d := d) hE hnp hr'
        refine ⟨hb, fun renv st n hr => ?_⟩
        simp only [runTermStep, evalOpnds, he renv hr, tailExit, exitRun]
  | Trap tc =>
    simp only [srcTerm, Option.some.injEq] at h
    subst h
    exact ⟨trivial, fun _ _ _ _ => rfl⟩
  | Switch _ _ _ => simp [srcTerm] at h
  | TailCall _ _ => simp [srcTerm] at h

theorem siteAt_eq (t : Tree Nat Pt) (pt : Pt) : siteAt t pt = findSite t pt := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    show _ = (match findSite l pt with
      | some s => some s
      | none => match Pt.beq v pt with | true => some k | false => findSite r pt)
    rw [← ihl, ← ihr]
    simp only [siteAt]
    cases siteAt l pt <;> cases Pt.beq v pt <;> rfl

theorem treeGet_eq {α : Type} (t : Tree FunId α) (x : FunId) : treeGet t x = t.get x := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    show (bif FunId.beq x k then some v else bif FunId.lt x k then treeGet l x else treeGet r x)
      = (match FunId.beq x k with
        | true => some v
        | false => match FunId.lt x k with | true => l.get x | false => r.get x)
    rw [ihl, ihr]
    cases FunId.beq x k <;> cases FunId.lt x k <;> rfl

theorem treeGetNat_eq {α : Type} (t : Tree Nat α) (x : Nat) : treeGetNat t x = t.getNat x := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    show (bif Nat.beq x k then some v else bif natBlt x k then treeGetNat l x else treeGetNat r x)
      = (match Nat.beq x k with
        | true => some v
        | false => match natBlt x k with | true => l.getNat x | false => r.getNat x)
    rw [ihl, ihr]
    cases Nat.beq x k <;> cases natBlt x k <;> rfl

/-! ## The block body -/

theorem srcInsts_sound {D} {V : View D} {data : List Region} (VO : ViewOK V data) (p : Prog D) (f : FunId) (fd : Fun D)
    (b np : Nat) (blk : Block D) (d : Nat) :
    ∀ (rem : List (Inst D × List D.Ty)) (atIdx : Nat) (env : List (Shape × Sym)) (K K' : Names)
      (tl : Tail) (ρ : Rho),
      srcInsts V f fd b np blk.term rem atIdx env K = some (K', tl) → NInv K ρ → EnvInv K ρ env →
      np ≤ env.length → env.length + countBlockRes rem ≤ 16 ^ d → ρ.data = data →
      ∃ ρ', NInv K' ρ' ∧ Extends ρ ρ' ∧ ExitBounded (tailExit ρ' tl) ∧
        ∀ (renv : Radix D.Val) (st : D.St) (n : Nat), EnvR d (envVals VO ρ env) renv →
          run_insts p (n + 1) f fd b blk atIdx np (env.length - np) d renv rem st
            = exitRun VO p n f st (tailExit ρ' tl) := by
  intro rem
  induction rem with
  | nil =>
    intro atIdx env K K' tl ρ h hI hE hnp _ _
    simp only [srcInsts] at h
    cases ht : srcTerm V np env blk.term with
    | none => rw [ht] at h; cases h
    | some tl' =>
      rw [ht] at h
      injection h with h; injection h with h1 h2; subst h1; subst h2
      obtain ⟨hb, he⟩ := srcTerm_sound VO p f fd b np atIdx (d := d) hE hnp ht
      exact ⟨ρ, hI, Extends.refl ρ, hb, fun renv st n hr => he renv st n hr⟩
  | cons it rest ih =>
    intro atIdx env K K' tl ρ h hI hE hnp hsz hd
    obtain ⟨inst, tys⟩ := it
    cases inst with
    | Call _ _ => simp [srcInsts] at h
    | CallInd _ _ => simp [srcInsts] at h
    | Op o args =>
    match tys, h, hsz with
    | [], h, _ => simp [srcInsts] at h
    | _ :: _ :: _, h, _ => simp [srcInsts] at h
    | [ty], h, hsz =>
      simp only [srcInsts] at h
      cases hvo : V.op o with
      | none => rw [hvo] at h; cases h
      | some c =>
      cases ha : srcOpnds V np env args with
      | none => rw [hvo, ha] at h; cases h
      | some as =>
      rw [hvo, ha] at h
      simp only at h
      cases hop : opSym K c as with
      | none => rw [hop] at h; cases h
      | some q =>
      obtain ⟨sh, t, trap⟩ := q
      rw [hop] at h
      simp only at h
      simp only [fShape_eq, fSym_eq] at h
      cases hbr : bindRes K sh t with
      | none => rw [hbr] at h; cases h
      | some q1 =>
      obtain ⟨K1, v⟩ := q1
      rw [hbr] at h
      simp only at h
      simp only [fNames_eq, fSpine_eq] at h
      cases hrec : srcInsts V f fd b np blk.term rest (atIdx + 1) (env ++ [(sh, v)]) K1 with
      | none => rw [hrec] at h; cases h
      | some q2 =>
      obtain ⟨K2, tl2⟩ := q2
      rw [hrec] at h
      simp only at h
      -- operands
      obtain ⟨hab, hae⟩ := srcOpnds_sound VO (d := d) hE hnp _ _ ha
      -- the result name
      obtain ⟨ρ1, hI1, hx1, hev, hvb, hvc, hle⟩ := bindRes_sound hI hbr
      have hkeep : ∀ e ∈ env, eval ρ1 e.2 = eval ρ e.2 := fun e he =>
        eval_closed hx1 _ (by rw [hI.len]; exact (hE e he).2)
      have hE1 : EnvInv K1 ρ1 (env ++ [(sh, v)]) := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · rw [hkeep e he]
          exact ⟨(hE e he).1, closed_mono hle _ (hE e he).2⟩
        · rw [List.mem_singleton.mp he]
          exact ⟨hvb, hvc⟩
      have hvals : envVals VO ρ1 (env ++ [(sh, v)]) = envVals VO ρ env ++ [VO.val sh (eval ρ t)] := by
        unfold envVals
        rw [List.map_append, List.map_cons, List.map_nil, hev]
        exact congrArg (· ++ _) (List.map_congr_left (fun e he => by rw [hkeep e he]))
      have hsz' : env.length + (1 + countBlockRes rest) ≤ 16 ^ d := hsz
      obtain ⟨ρ', hI', hx', hb', hrun⟩ := ih (atIdx + 1) _ K1 K2 tl2 ρ1 hrec hI1 hE1
        (by simp; omega) (by simp; omega) (by rw [hx1.2.2.2.2.1]; exact hd)
      -- the step of the evaluator, given the operation's result
      have hnext : ∀ (renv : Radix D.Val) (st : D.St) (n : Nat), EnvR d (envVals VO ρ env) renv →
          D.op o (as.map (fun a => VO.val a.1 (eval ρ a.2))) st = .Next [VO.val sh (eval ρ t)] st →
          run_insts p (n + 1) f fd b blk atIdx np (env.length - np) d renv
            ((.Op o args, [ty]) :: rest) st = exitRun VO p n f st (tailExit ρ' tl2) := by
        intro renv st n hr hopv
        rw [run_insts_cons_op]
        simp only [hae renv hr, hopv, List.length_cons, List.length_nil, Nat.beq_refl]
        have hslot : np + (env.length - np) = (envVals VO ρ env).length := by
          simp [envVals]; omega
        have hr' : EnvR d (envVals VO ρ1 (env ++ [(sh, v)]))
            (renv.putDepth d (envVals VO ρ env).length (VO.val sh (eval ρ t))) := by
          rw [hvals]
          exact hr.push _ (by simp [envVals]; omega)
        have hcount : env.length - np + 1 = (env ++ [(sh, v)]).length - np := by simp; omega
        show run_insts p (n + 1) f fd b blk (atIdx + 1) np (env.length - np + 1) d
          (renv.putDepth d (np + (env.length - np)) (VO.val sh (eval ρ t))) rest st = _
        rw [hslot, hcount]
        exact hrun _ st n hr'
      have hbounds : ∀ a ∈ as, eval ρ a.2 < a.1.bound := fun a ha => (hab a ha).1
      cases trap with
      | none =>
        injection h with h; injection h with h1 h2; subst h1; subst h2
        refine ⟨ρ', hI', hx1.trans hx', hb', fun renv st n hr => ?_⟩
        exact hnext renv st n hr (VO.op o c K ρ as sh t none st hvo hI.ok hd hbounds hop)
      | some q =>
        obtain ⟨cond, kind⟩ := q
        simp only at h
        cases hcc : closed K.ress.length cond with
        | false => rw [hcc] at h; cases h
        | true =>
        rw [hcc, Bool.cond_true] at h
        cases hsite : siteAt fd.sites ⟨b, atIdx⟩ with
        | none => rw [hsite] at h; cases h
        | some site =>
        rw [hsite] at h
        injection h with h; injection h with h1 h2; subst h1; subst h2
        have hcond : eval ρ' cond = eval ρ cond :=
          eval_closed (hx1.trans hx') _ (by rw [hI.len]; exact hcc)
        refine ⟨ρ', hI', hx1.trans hx', ?_, fun renv st n hr => ?_⟩
        · simp only [tailExit]
          cases truth (eval ρ' cond)
          · exact hb'
          · exact trivial
        · have hopv := VO.op o c K ρ as sh t (some (cond, kind)) st hvo hI.ok hd hbounds hop
          simp only [stepOf] at hopv
          simp only [tailExit, hcond]
          cases htc : truth (eval ρ cond) with
          | false =>
            rw [htc, Bool.cond_false] at hopv
            exact hnext renv st n hr hopv
          | true =>
            rw [htc, Bool.cond_true] at hopv
            rw [run_insts_cons_op]
            simp only [hae renv hr, hopv, ← siteAt_eq, hsite, Bool.cond_true, exitRun]

end X64.Chk
