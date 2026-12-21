/- The Core0 dialect satisfies `ViewOK`: Core's overflow tests and comparisons are the
   conditions the machine's flags compute. -/
import machine.lean.X64.SrcSound

namespace X64.Chk
open Pcb X64.Exec

/-- `e` is the Core array holding the 32-bit words `ws`. -/
structure Rep (e : ValRadix) (ws : List Nat) : Prop where
  size : e.size = ws.length
  get : ∀ i, i < ws.length → e.get i = some (.Word .W32 (ws.getD i 0))

/-- The Core value of a shape; `arr` gives the array of each region. -/
def coreVal (arr : Nat → ValRadix) : Shape → Nat → Pcb.Val
  | .w32, n => .Word .W32 n
  | .w64, n => .Word .W64 n
  | .bool, n => .Bool (truth n)
  | .slice, r => .Arr (arr r)
  | .unit, _ => .Unit

theorem coreLit_sound {arr v sh n} (h : coreLit v = some (sh, n)) : v = coreVal arr sh n ∧ n < sh.bound := by
  cases v with
  | Unit =>
    simp only [coreLit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by decide⟩
  | Bool b =>
    simp only [coreLit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by cases b <;> rfl, Nat.lt_of_le_of_lt (b2n_le_one b) (by decide)⟩
  | Word w m =>
    cases w <;> simp only [coreLit, reduceCtorEq] at h
    all_goals
      cases hb : Nat.blt m _ <;> rw [hb] at h <;> simp only [Bool.cond_true, Bool.cond_false, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simpa [Nat.blt_eq, Shape.bound] using hb⟩
  | _ => cases h

/-! ## Arithmetic -/

theorem bias (s : Sz) (x : Nat) (hx : x < s.mod) :
    (x + s.half) % s.mod = bif Nat.ble s.half x then x - s.half else x + s.half := by
  cases h : Nat.ble s.half x
  · rw [Bool.cond_false, Nat.mod_eq_of_lt]
    rw [← Bool.not_eq_true, Nat.ble_eq] at h
    cases s <;> simp only [Sz.mod, Sz.half] at hx h ⊢ <;> omega
  · rw [Bool.cond_true]
    rw [Nat.ble_eq] at h
    have e : x + s.half = (x - s.half) + s.mod := by
      cases s <;> simp only [Sz.mod, Sz.half] at hx h ⊢ <;> omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem bias_beq (s : Sz) (x y : Nat) (hx : x < s.mod) (hy : y < s.mod) :
    Nat.beq ((x + s.half) % s.mod) ((y + s.half) % s.mod) = Nat.beq x y := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, bias s x hx, bias s y hy]
  cases h1 : Nat.ble s.half x <;> cases h2 : Nat.ble s.half y <;>
    simp only [Bool.cond_true, Bool.cond_false] <;>
    simp only [← Bool.not_eq_true, Nat.ble_eq] at h1 h2 <;>
    cases s <;> simp only [Sz.mod, Sz.half] at * <;> omega_nc

theorem bool_eq_not {p q : Bool} (h : p = true ↔ q = false) : p = !q := by
  cases p <;> cases q <;> simp at h ⊢

set_option linter.unusedSimpArgs false in
theorem sadd_ovf (s : Sz) (x y : Nat) (hx : x < s.mod) (hy : y < s.mod) :
    (Nat.ble s.half ((x + s.half) % s.mod + (y + s.half) % s.mod) &&
      natBlt ((x + s.half) % s.mod + (y + s.half) % s.mod) (s.half + s.mod)) = !ovfAddB s x y := by
  apply bool_eq_not
  have hsum : (x + y) % s.mod = x + y ∧ x + y < s.mod ∨ (x + y) % s.mod = x + y - s.mod ∧ s.mod ≤ x + y := by
    rcases Nat.lt_or_ge (x + y) s.mod with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
    · exact Or.inr ⟨by rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)], h⟩
  have hr : (x + y) % s.mod < s.mod := Nat.mod_lt _ (Sz.mod_pos s)
  simp only [ovfAddB, msb, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hr,
    Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true, bias s x hx, bias s y hy]
  generalize (x + y) % s.mod = r at hsum hr ⊢
  cases h1 : Nat.ble s.half x <;> cases h2 : Nat.ble s.half y <;> cases h4 : Nat.ble s.half r <;>
    simp only [Bool.cond_true, Bool.cond_false, BEq.rfl, bne_self_eq_false, Bool.and_false, Bool.and_true,
      Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_bne, Bool.true_bne, iff_true, iff_false, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_eq_false, Bool.not_eq_true] <;>
    simp only [← Bool.not_eq_true, Nat.ble_eq] at h1 h2 h4 <;>
    cases s <;> simp only [Sz.mod, Sz.half] at hx hy hsum h1 h2 h4 ⊢ <;> omega_nc

set_option linter.unusedSimpArgs false in
theorem ssub_ovf (s : Sz) (x y : Nat) (hx : x < s.mod) (hy : y < s.mod) :
    (Nat.ble ((y + s.half) % s.mod) ((x + s.half) % s.mod + s.half) &&
      natBlt ((x + s.half) % s.mod + s.half) ((y + s.half) % s.mod + s.mod)) = !ovfSubB s x y := by
  apply bool_eq_not
  have hsum : (x + s.mod - y) % s.mod = x - y ∧ y ≤ x ∨ (x + s.mod - y) % s.mod = x + s.mod - y ∧ x < y := by
    rcases Nat.lt_or_ge x y with h | h
    · exact Or.inr ⟨Nat.mod_eq_of_lt (by omega), h⟩
    · have e : x + s.mod - y = (x - y) + s.mod := by omega
      exact Or.inl ⟨by rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)], h⟩
  have hr : (x + s.mod - y) % s.mod < s.mod := Nat.mod_lt _ (Sz.mod_pos s)
  simp only [ovfSubB, msb, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hr,
    Bool.and_eq_true, Nat.ble_eq, natBlt_eq_true, bias s x hx, bias s y hy]
  generalize (x + s.mod - y) % s.mod = r at hsum hr ⊢
  cases h1 : Nat.ble s.half x <;> cases h2 : Nat.ble s.half y <;> cases h4 : Nat.ble s.half r <;>
    simp only [Bool.cond_true, Bool.cond_false, BEq.rfl, bne_self_eq_false, Bool.and_false, Bool.and_true,
      Bool.false_beq, Bool.true_beq, Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and,
      Bool.false_bne, Bool.true_bne, iff_true, iff_false, Bool.false_eq_true, Bool.true_eq_false,
      Bool.not_eq_false, Bool.not_eq_true] <;>
    simp only [← Bool.not_eq_true, Nat.ble_eq] at h1 h2 h4 <;>
    cases s <;> simp only [Sz.mod, Sz.half] at hx hy hsum h1 h2 h4 ⊢ <;> omega_nc

/-! ## The operations -/

theorem wb?_spec (arr : Nat → ValRadix) {w : Pcb.W} {wb : Bool} (h : wb? w = some wb) :
    w.modulus = (szW wb).mod ∧ w.half = (szW wb).half ∧ Pcb.W.beq w w = true ∧
    ∀ n, coreVal arr (shOf wb) n = .Word w n := by
  cases w <;> simp only [wb?, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem cmpSym_sound {K ρ} (hK : NamesOK K ρ) (rel : CmpRel) (sg : Sg) {w : Pcb.W} {wb : Bool}
    (hw : wb? w = some wb) (a b : Sym) (ha : eval ρ a < (szW wb).mod) (hb : eval ρ b < (szW wb).mod) :
    truth (eval ρ (cmpSym K rel (isSigned sg) wb a b)) = evalCmp rel sg w (eval ρ a) (eval ρ b) := by
  obtain ⟨hm, hh, _, _⟩ := wb?_spec (fun _ => .empty) hw
  have hbin : ∀ (op : BinOp) (x y : Sym), eval ρ (mkBin K op wb x y) = op.eval wb (eval ρ x) (eval ρ y) :=
    fun op x y => mkBin_eval hK op wb x y
  have hnot : ∀ c, truth (eval ρ (mkNot K c)) = !truth (eval ρ c) := by
    intro c
    rw [mkNot_eval hK, truth_b2n]
    cases h : eval ρ c <;> rfl
  have hle : ∀ x y : Nat, (!Nat.blt y x) = Nat.ble x y := by
    intro x y
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.ble_eq]; omega_nc
  have hlt : ∀ x y : Nat, natBlt x y = Nat.blt x y := by
    intro x y
    rw [Bool.eq_iff_iff, natBlt_eq_true, Nat.blt_eq]
  cases sg <;> cases rel <;>
    simp only [cmpSym, isSigned, evalCmp, Bool.cond_true, Bool.cond_false, hnot, hbin, BinOp.eval,
      truth_b2n, hm, hh, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hle, hlt, bias_beq _ _ _ ha hb]

theorem coreOp_sound (Wo : Pcb.Oracle) (X : Exts) {data : List Region} {arr : Nat → ValRadix}
    (harr : ∀ r, Rep (arr r) (data.getD r Region.none).words) (o : Tagged) (K : Names) (ρ : Rho)
    (args : List (Shape × Sym)) (sh : Shape) (t : Sym) (trap : Option (Sym × TrapKind)) (st : CoreTrace)
    (hK : NamesOK K ρ) (hd : ρ.data = data) (hb : ∀ a ∈ args, eval ρ a.2 < a.1.bound)
    (h : opSym K o.op args = some (sh, t, trap)) :
    coreStepOp X o (args.map (fun a => coreVal arr a.1 (eval ρ a.2))) st
      = stepOf (D := CoreD Wo X) (coreVal arr) ρ sh t st trap := by
  have hrep : ∀ r, Rep (arr r) (ρ.region r).words := fun r => by
    unfold Rho.region; rw [hd]; exact harr r
  have hlen : ∀ a, eval ρ (.slen a) % two64 = eval ρ (.slen a) := fun a => by
    have := slen_le hK a
    exact Nat.mod_eq_of_lt (by simp only [two64] at this ⊢; omega)
  unfold opSym at h
  split at h
  · next s1 a s2 b =>
    have ha := hb (s1, a) (by simp)
    have hb' := hb (s2, b) (by simp)
    simp only at ha hb'
    cases hop : o.op with
    | Wrap bin w pk =>
      rw [hop] at h
      simp only at h
      cases h1 : wrapOp? bin with
      | none => rw [h1] at h; cases h
      | some bop =>
      cases h2 : wb? w with
      | none => rw [h1, h2] at h; cases h
      | some wb =>
      rw [h1, h2] at h
      simp only at h
      cases h3 : s1.beq (shOf wb) && s2.beq (shOf wb) with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Bool.and_eq_true] at h3
      obtain ⟨hm, _, hbq, hval⟩ := wb?_spec arr h2
      have e1 := Shape.eq_of_beq h3.1
      have e2 := Shape.eq_of_beq h3.2
      subst e1; subst e2
      simp only [List.map_cons, List.map_nil, hval]
      simp only [coreStepOp, hop, stepOf, mkBin_eval hK]
      cases bin <;> simp only [wrapOp?, Option.some.injEq, reduceCtorEq] at h1 <;> subst h1 <;>
        simp only [hbq, Bool.and_self, ite_true, evalWrapBin, BinOp.eval, hm, hval]
    | Chk bin sg w =>
      rw [hop] at h
      simp only at h
      cases h1 : chkSub? bin with
      | none => rw [h1] at h; cases h
      | some isSub =>
      cases h2 : wb? w with
      | none => rw [h1, h2] at h; cases h
      | some wb =>
      rw [h1, h2] at h
      simp only at h
      cases h3 : s1.beq (shOf wb) && s2.beq (shOf wb) with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Bool.and_eq_true] at h3
      obtain ⟨hm, hh, hbq, hval⟩ := wb?_spec arr h2
      have e1 := Shape.eq_of_beq h3.1
      have e2 := Shape.eq_of_beq h3.2
      subst e1; subst e2
      simp only [List.map_cons, List.map_nil, hval]
      have hbnd : (shOf wb).bound = (szW wb).mod := by cases wb <;> rfl
      rw [hbnd] at ha hb'
      simp only [coreStepOp, hop, stepOf]
      generalize hx : eval ρ a = x at ha ⊢
      generalize hy : eval ρ b = y at hb' ⊢
      have htr : truth (eval ρ (.bin (ovfOp isSub (isSigned sg)) wb a b))
          = truth ((ovfOp isSub (isSigned sg)).eval wb x y) := by rw [← hx, ← hy]; rfl
      simp only [htr, mkBin_eval hK, hx, hy]
      have hbias := fun (z : Nat) (hz : z < (szW wb).mod) => bias (szW wb) z hz
      cases bin <;> simp only [chkSub?, Option.some.injEq, reduceCtorEq] at h1 <;> subst h1 <;> cases sg <;>
        simp only [hbq, Bool.and_self, ite_true]
      all_goals
        simp only [evalChkBin, ovfOp, isSigned, BinOp.eval, Bool.cond_true, Bool.cond_false, truth_b2n,
          hm, hh, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb']
      · -- unsigned add
        cases hc : Nat.ble (szW wb).mod (x + y) with
        | true =>
          rw [Nat.ble_eq] at hc
          have : natBlt (x + y) (szW wb).mod = false := natBlt_eq_false.mpr (by omega)
          simp [this, hval]
        | false =>
          rw [← Bool.not_eq_true, Nat.ble_eq] at hc
          have : natBlt (x + y) (szW wb).mod = true := natBlt_eq_true.mpr (by omega)
          simp [this, hval, Nat.mod_eq_of_lt (show x + y < (szW wb).mod by omega)]
      · -- signed add
        rw [sadd_ovf (szW wb) x y ha hb']
        cases ovfAddB (szW wb) x y <;> simp [hval]
      · -- unsigned sub
        cases hc : Nat.ble y x with
        | true =>
          rw [Nat.ble_eq] at hc
          have h1 : Nat.blt x y = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
          have h2 : (x + (szW wb).mod - y) % (szW wb).mod = x - y := by
            have e : x + (szW wb).mod - y = (x - y) + (szW wb).mod := by omega
            rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp [h1, h2, hval]
        | false =>
          rw [← Bool.not_eq_true, Nat.ble_eq] at hc
          have h1 : Nat.blt x y = true := by rw [Nat.blt_eq]; omega
          simp [h1, hval]
      · -- signed sub
        rw [ssub_ovf (szW wb) x y ha hb']
        cases ovfSubB (szW wb) x y <;> simp [hval]
    | Cmp rel sg w =>
      rw [hop] at h
      simp only at h
      cases h2 : wb? w with
      | none => rw [h2] at h; cases h
      | some wb =>
      rw [h2] at h
      simp only at h
      cases h3 : s1.beq (shOf wb) && s2.beq (shOf wb) with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Bool.and_eq_true] at h3
      obtain ⟨_, _, hbq, hval⟩ := wb?_spec arr h2
      have e1 := Shape.eq_of_beq h3.1
      have e2 := Shape.eq_of_beq h3.2
      subst e1; subst e2
      have hbnd : (shOf wb).bound = (szW wb).mod := by cases wb <;> rfl
      rw [hbnd] at ha hb'
      simp only [List.map_cons, List.map_nil, hval]
      simp only [coreStepOp, hop, hbq, Bool.and_self, ite_true, stepOf, coreVal, cmpSym_sound hK rel sg h2 a b ha hb']
    | Index =>
      rw [hop] at h
      simp only at h
      cases h3 : s1.beq .slice && s2.beq .w64 with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Bool.and_eq_true] at h3
      have e1 := Shape.eq_of_beq h3.1
      have e2 := Shape.eq_of_beq h3.2
      subst e1; subst e2
      have hr := hrep (eval ρ a)
      have hl := hlen a
      have hsl : eval ρ (.slen a) = (ρ.region (eval ρ a)).words.length := rfl
      have hbm : eval ρ b % two64 = eval ρ b := Nat.mod_eq_of_lt (by exact hb')
      have hc : truth (eval ρ (mkNot K (mkBin K .ult true b (.slen a))))
          = !Nat.blt (eval ρ b) (eval ρ (.slen a)) := by
        rw [mkNot_eval hK, mkBin_eval hK, truth_b2n]
        show Nat.beq (b2n (Nat.blt (eval ρ b % two64) (eval ρ (.slen a) % two64))) 0 = _
        rw [hbm, hl]
        cases Nat.blt (eval ρ b) (eval ρ (.slen a)) <;> rfl
      have hel : eval ρ (.elem a b) = (ρ.region (eval ρ a)).words.getD (eval ρ b) 0 := by
        show (ρ.region (eval ρ a)).words.getD (eval ρ b % two64) 0 = _
        rw [hbm]
      simp only [List.map_cons, List.map_nil, coreVal, coreStepOp, hop, stepOf]
      rw [hr.size, hc, ← hsl]
      cases hlt : Nat.blt (eval ρ b) (eval ρ (.slen a)) with
      | true =>
        have hlt' : eval ρ b < (ρ.region (eval ρ a)).words.length := by rw [← hsl]; exact Nat.le_of_ble_eq_true hlt
        have hn : natBlt (eval ρ b) (eval ρ (.slen a)) = true := natBlt_eq_true.mpr hlt'
        simp only [hn, ite_true, hr.get _ hlt', valHasTokBool, Bool.not_true, Bool.cond_false, hel]
        rfl
      | false =>
        have hge : ¬ eval ρ b < eval ρ (.slen a) := fun c => by
          rw [Nat.blt_eq.mpr c] at hlt; cases hlt
        have hn : natBlt (eval ρ b) (eval ρ (.slen a)) = false := natBlt_eq_false.mpr hge
        simp only [hn, Bool.false_eq_true, ite_false, Bool.not_false, Bool.cond_true]
    | _ => rw [hop] at h; cases h
  · next s a =>
    have ha := hb (s, a) (by simp)
    simp only at ha
    cases hop : o.op with
    | BNot =>
      rw [hop] at h
      simp only at h
      cases h3 : s.beq .bool with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have e1 := Shape.eq_of_beq h3
      subst e1
      simp only [List.map_cons, List.map_nil, coreVal, coreStepOp, hop, stepOf, mkNot_eval hK, truth_b2n]
      cases eval ρ a <;> rfl
    | Len =>
      rw [hop] at h
      simp only at h
      cases h3 : s.beq .slice with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have e1 := Shape.eq_of_beq h3
      subst e1
      simp only [List.map_cons, List.map_nil, coreVal, coreStepOp, hop, stepOf]
      rw [(hrep (eval ρ a)).size]
      show Step.Next [Pcb.Val.Word Pcb.W.W64 (eval ρ (.slen a) % two64)] st = _
      rw [hlen]
    | Widen sg wFrom wTo =>
      rw [hop] at h
      cases sg <;> cases wFrom <;> cases wTo <;> simp only [reduceCtorEq] at h
      cases h3 : s.beq .w32 with
      | false => rw [h3] at h; cases h
      | true =>
      rw [h3, Bool.cond_true] at h
      injection h with h; simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have e1 := Shape.eq_of_beq h3
      subst e1
      have hx : eval ρ a % two32 = eval ρ a := Nat.mod_eq_of_lt ha
      simp only [List.map_cons, List.map_nil, coreVal, coreStepOp, hop, stepOf]
      show Step.Next [Pcb.Val.Word Pcb.W.W64 (eval ρ a % two32)] st = _
      rw [hx]
    | _ => rw [hop] at h; cases h
  · cases h

/-! ## Declared types -/

/-- `radixGet` is `Radix.get`. -/
theorem radixGet_eq {α : Type} (t : Radix α) : ∀ i, radixGet t i = t.get i := by
  induction t with
  | empty => intro i; rfl
  | leaf v => intro i; cases i <;> rfl
  | node sz c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      h11 h12 h13 h14 h15 =>
    intro i
    rw [Radix.get_node_eq]
    have hr : i % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [radixGet]
    generalize i % 16 = r at hr ⊢
    match r, hr with
    | 0, _ => exact h0 _
    | 1, _ => exact h1 _
    | 2, _ => exact h2 _
    | 3, _ => exact h3 _
    | 4, _ => exact h4 _
    | 5, _ => exact h5 _
    | 6, _ => exact h6 _
    | 7, _ => exact h7 _
    | 8, _ => exact h8 _
    | 9, _ => exact h9 _
    | 10, _ => exact h10 _
    | 11, _ => exact h11 _
    | 12, _ => exact h12 _
    | 13, _ => exact h13 _
    | 14, _ => exact h14 _
    | 15, _ => exact h15 _
    | n + 16, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 16 n))

/-- Core0 is a view of these regions when `arr` holds their words. -/
def coreViewOK (Wo : Pcb.Oracle) (X : Exts) (data : List Region) (arr : Nat → ValRadix)
    (harr : ∀ r, Rep (arr r) (data.getD r Region.none).words) : ViewOK (coreView Wo X) data where
  val := coreVal arr
  lit := fun _ _ _ h => coreLit_sound h
  test := fun _ _ => rfl
  op := by
    intro o c K ρ args sh t trap st hv hK hd hb h
    have : c = o.op := by
      simp only [coreView, Option.some.injEq] at hv
      exact hv.symm
    subst this
    exact coreOp_sound Wo X harr o K ρ args sh t trap st hK hd hb h

end X64.Chk
