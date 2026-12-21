/- Soundness of the machine walk and of `checkBlock` / `checkFun`. -/
import machine.lean.X64.RunLemmas

namespace X64.Chk
open Pcb X64.Exec

/-- What the machine state looks like once a block has ended as `e`. -/
def Arrives (L : Layout) (C : Ctx) (ρ : Rho) : Exit → State → Prop
  | .trapped tc, s => s.status = .trapped ∧ s.trace = [] ∧
      ∃ off, s.rip = L.base + off ∧ lookupNat C.traps off = some tc
  | .done sh v, s => s.status = .returned ∧ s.rip = L.ra ∧ s.trace = [] ∧ sh = C.fc.ret ∧
      s.reg 0 = v ∧ s.reg 4 = ρ.sp0 + 8 ∧ (∀ r, r ∈ calleeSaved → s.reg r = ρ.ent.getD r 0)
  | .go t vals, s => ∃ bc, lookupNat C.fc.blocks t = some bc ∧ s.rip = L.base + bc.off ∧
      vals.map Prod.fst = bc.shapes ∧ Sim L (blockRho ρ vals s) (blockSt C.fc bc) s

theorem seek_eq {C : Ctx} {coff t : Nat} {cbytes : List Nat} {k : List Nat → Bool}
    (h : cbytes = C.code.drop coff) : seek C coff cbytes t k = k (C.code.drop t) := by
  unfold seek
  cases hb : Nat.ble coff t with
  | true =>
    rw [Nat.ble_eq] at hb
    simp only [Bool.cond_true, fDrop_eq, h, List.drop_drop, Nat.add_sub_cancel' hb]
  | false => simp only [Bool.cond_false, fDrop_eq]

theorem trapAt_sound {L : Layout} {C : Ctx} {sp0 : Nat} (hcode : C.code = L.code)
    (hlen : C.len = L.code.length) (o : Oracle) (tc : TrapCode) (ρ : Rho) :
    ∀ (fuel off : Nat) (s : State), trapAt C tc fuel off (C.code.drop off) = true →
      MemInv L sp0 s.mem → s.status = .running → s.trace = [] → s.rip = L.base + off →
      off ≤ L.code.length → ∃ n, Reach L o s n (Arrives L C ρ (.trapped tc)) := by
  intro fuel
  induction fuel with
  | zero => intro off s h; cases h
  | succ fuel ih =>
    intro off s h hm hr hq hrip hoff
    simp only [trapAt] at h
    simp only [fTake_eq] at h
    cases hd : decode ((C.code.drop off).take 15) with
    | none => rw [hd] at h; cases h
    | some q =>
      obtain ⟨i, len⟩ := q
      rw [hd] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hle, hi⟩ := h
      rw [Nat.ble_eq] at hle
      have hlen' : off + len ≤ L.code.length := hlen ▸ hle
      have hstep : step o s = exec o i (L.base + (off + len)) s :=
        step_code o hm hr hrip hoff (by rwa [← hcode]) hlen'
      have hin : Inside L s := .of_decode (q := (i, len)) hr hq hrip (by rwa [← hcode])
      cases i with
      | ud2 =>
        refine ⟨1, Reach.step hin (Reach.here ?_)⟩
        rw [hstep]
        exact ⟨rfl, hq, off, hrip, trapIs_lookup hi⟩
      | movRI w d imm =>
        have e : step o s = adv (L.base + (off + len)) (s.setW w d imm) := hstep
        replace hi := (Bool.and_eq_true_iff.mp hi).2
        simp only [fDrop_eq, List.drop_drop] at hi
        obtain ⟨n, hn⟩ := ih (off + len) (step o s) hi (by rw [e]; exact hm) (by rw [e]; exact hr)
          (by rw [e]; exact hq) (by rw [e]; rfl) hlen'
        exact ⟨n + 1, hn.step hin⟩
      | _ => cases hi

/-- A taken relative branch lands at the offset `relOff` computed. -/
theorem relOff_sound {L : Layout} {C : Ctx} {sp0 : Nat} {m : Mem} (hm : MemInv L sp0 m)
    (hlen : C.len = L.code.length) {next rel t : Nat} (hn : next ≤ L.code.length)
    (h : relOff C next rel = some t) :
    relTarget (L.base + next) rel = L.base + t ∧ t ≤ L.code.length := by
  have he := hm.end64
  unfold relOff at h
  cases h1 : Nat.blt rel half64 with
  | true =>
    rw [h1, Bool.cond_true] at h
    cases h2 : Nat.ble (next + rel) C.len with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, Bool.cond_true] at h
      injection h with h; subst h
      rw [Nat.ble_eq, hlen] at h2
      refine ⟨?_, h2⟩
      show (rel + (L.base + next)) % two64 = L.base + (next + rel)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  | false =>
    rw [h1, Bool.cond_false] at h
    cases h2 : Nat.blt rel two64 && Nat.ble (two64 - rel) next with
    | false => rw [h2] at h; cases h
    | true =>
      rw [h2, Bool.cond_true] at h
      injection h with h; subst h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h2
      refine ⟨?_, by omega⟩
      show (rel + (L.base + next)) % two64 = L.base + (next - (two64 - rel))
      have e : rel + (L.base + next) = L.base + (next - (two64 - rel)) + two64 := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem walkTo_sound {L : Layout} {C : Ctx} (hcode : C.code = L.code)
    (hlen : C.len = L.code.length) (hF : C.fc.frame = L.F) (hcert : certOk C.fc = true) (o : Oracle)
    (K : Names) (ρ : Rho) (hK : NamesOK K ρ) (start to : Nat) (args : List (Shape × Sym)) :
    ∀ (fuel off : Nat) (σ : SymSt) (s : State),
      walkTo C K start to args fuel off (C.code.drop off) σ = true → Sim L ρ σ s →
      s.rip = L.base + off → off ≤ L.code.length →
      ∃ n, Reach L o s n (Arrives L C ρ (.go to (argVals ρ args))) := by
  intro fuel
  induction fuel with
  | zero => intro off σ s h; cases h
  | succ fuel ih =>
    intro off σ s h hs hrip hoff
    unfold walkTo at h
    try simp only at h
    cases hat : Nat.beq off start with
    | true =>
      rw [hat, Bool.cond_true] at h
      obtain ⟨bc, h1, h2, h3, h4⟩ := edge_sound hs hF hcert h
      exact ⟨0, Reach.here ⟨bc, h1, by rw [hrip, h2], h3, h4⟩⟩
    | false =>
      rw [hat, Bool.cond_false] at h
      simp only [fTake_eq] at h
      cases hd : decode ((C.code.drop off).take 15) with
      | none => rw [hd] at h; cases h
      | some q =>
      obtain ⟨i, len⟩ := q
      rw [hd] at h
      simp only at h
      cases hle : Nat.ble (off + len) C.len with
      | false => rw [hle] at h; cases h
      | true =>
      rw [hle] at h
      simp only [Bool.not_true, Bool.cond_false] at h
      simp only [fNat_eq, fDrop_eq] at h
      rw [Nat.ble_eq] at hle
      have hlen' : off + len ≤ L.code.length := hlen ▸ hle
      have hstep : step o s = exec o i (L.base + (off + len)) s :=
        step_code o hs.mem hs.running hrip hoff (by rwa [← hcode]) hlen'
      have hin : Inside L s := .of_decode (q := (i, len)) hs.running hs.quiet hrip (by rwa [← hcode])
      have straight : ∀ (σ' : SymSt), symStep K C.fc.frame i σ = some σ' →
          walkTo C K start to args fuel (off + len) (C.code.drop (off + len)) σ' = true →
          ∃ n, Reach L o s n (Arrives L C ρ (.go to (argVals ρ args))) := by
        intro σ' hsym hw
        obtain ⟨h1, h2⟩ := symStep_sound hK o i (L.base + (off + len)) (hF ▸ hsym) hs
        obtain ⟨n, hr⟩ := ih (off + len) σ' (step o s) hw (hstep ▸ h1) (hstep ▸ h2) hlen'
        exact ⟨n + 1, hr.step hin⟩
      cases i with
      | jmp rel =>
        simp only at h
        cases ht : relOff C (off + len) rel with
        | none => rw [ht] at h; cases h
        | some t =>
          rw [ht] at h
          simp only at h
          obtain ⟨htgt, _⟩ := relOff_sound hs.mem hlen hlen' ht
          have hstep' : step o s = { s with rip := L.base + t } := by
            rw [hstep]; show { s with rip := relTarget (L.base + (off + len)) rel } = _; rw [htgt]
          have hs' : Sim L ρ σ (step o s) := hstep' ▸ hs.setRip _
          obtain ⟨bc, h1, h2, h3, h4⟩ := edge_sound hs' hF hcert h
          exact ⟨1, Reach.step hin (Reach.here ⟨bc, h1, by rw [hstep', h2], h3, h4⟩)⟩
      | _ =>
        simp only at h
        split at h
        · cases h
        · next σ' hsym =>
          rw [fSymSt_eq, List.drop_drop] at h
          exact straight σ' hsym h

theorem edgeVia_sound {L : Layout} {C : Ctx} (hcode : C.code = L.code)
    (hlen : C.len = L.code.length) (hF : C.fc.frame = L.F) (hcert : certOk C.fc = true) (o : Oracle)
    (K : Names) (ρ : Rho) (hK : NamesOK K ρ) {t to : Nat} {args : List (Shape × Sym)} {σ : SymSt}
    {s : State} (h : edgeVia C K t σ to args = true) (hs : Sim L ρ σ s) (hrip : s.rip = L.base + t)
    (ht : t ≤ L.code.length) : ∃ n, Reach L o s n (Arrives L C ρ (.go to (argVals ρ args))) := by
  unfold edgeVia at h
  cases hbc : lookupNat C.fc.blocks to with
  | none => rw [hbc] at h; cases h
  | some bc =>
    rw [hbc] at h
    simp only [fDrop_eq] at h
    exact walkTo_sound hcode hlen hF hcert o K ρ hK bc.off to args _ t σ s h hs hrip ht

/-- A `ret` that takes its address from the entry frame's slot leaves the function. -/
theorem ret_ok (s : State) (a v : Nat) (ha : s.reg 4 = a) (hsl : s.retSlot = a)
    (hk : checkAccess s.mem Perm.readable a 8 = none) (hv : loadLE s.mem a 8 = v) :
    Exec.ret s = halt .returned { s.setReg 4 ((a + 8) % two64) with rip := v } := by
  unfold Exec.ret
  subst ha hv
  simp only [hk]
  have h : Nat.ble s.retSlot (s.reg 4) = true := Nat.ble_eq.mpr (Nat.le_of_eq hsl)
  show (bif Nat.ble s.retSlot (s.reg 4) then _ else _) = _
  rw [h]; rfl

theorem walk_sound {L : Layout} {C : Ctx} (hcode : C.code = L.code) (hlen : C.len = L.code.length)
    (hF : C.fc.frame = L.F) (hcert : certOk C.fc = true) (o : Oracle) (K : Names) (ρ : Rho)
    (hK : NamesOK K ρ) :
    ∀ (fuel off coff : Nat) (cbytes : List Nat) (σ : SymSt) (tl : Tail) (s : State),
      cbytes = C.code.drop coff →
      walk C K fuel off (C.code.drop off) coff cbytes σ tl = true → Sim L ρ σ s →
      s.rip = L.base + off →
      off ≤ L.code.length → ∃ n, 0 < n ∧ Reach L o s n (Arrives L C ρ (tailExit ρ tl)) := by
  intro fuel
  induction fuel with
  | zero => intro off coff cbytes σ tl s _ h; cases h
  | succ fuel ih =>
    intro off coff cbytes σ tl s hcur h hs hrip hoff
    unfold walk at h
    simp only [fTake_eq] at h
    cases hd : decode ((C.code.drop off).take 15) with
    | none => rw [hd] at h; cases h
    | some q =>
    obtain ⟨i, len⟩ := q
    rw [hd] at h
    simp only at h
    cases hle : Nat.ble (off + len) C.len with
    | false => rw [hle] at h; cases h
    | true =>
    rw [hle] at h
    simp only [Bool.not_true, Bool.cond_false] at h
    simp only [fNat_eq, fDrop_eq] at h
    rw [Nat.ble_eq] at hle
    have hlen' : off + len ≤ L.code.length := hlen ▸ hle
    have hstep : step o s = exec o i (L.base + (off + len)) s :=
      step_code o hs.mem hs.running hrip hoff (by rwa [← hcode]) hlen'
    have hin : Inside L s := .of_decode (q := (i, len)) hs.running hs.quiet hrip (by rwa [← hcode])
    have hdrop : (C.code.drop off).drop len = C.code.drop (off + len) := List.drop_drop
    -- the common case: a straight-line instruction
    have straight : ∀ (σ' : SymSt), symStep K C.fc.frame i σ = some σ' →
        walk C K fuel (off + len) (C.code.drop (off + len)) coff cbytes σ' tl = true →
        ∃ n, 0 < n ∧ Reach L o s n (Arrives L C ρ (tailExit ρ tl)) := by
      intro σ' hsym hw
      obtain ⟨h1, h2⟩ := symStep_sound hK o i (L.base + (off + len)) (hF ▸ hsym) hs
      obtain ⟨n, _, hr⟩ := ih (off + len) coff cbytes σ' tl (step o s) hcur hw (hstep ▸ h1)
        (hstep ▸ h2) hlen'
      exact ⟨n + 1, Nat.succ_pos _, hr.step hin⟩
    cases i with
    | jmp rel =>
      simp only at h
      cases ht : relOff C (off + len) rel with
      | none => rw [ht] at h; cases h
      | some t =>
      rw [ht] at h
      simp only at h
      obtain ⟨htgt, htle⟩ := relOff_sound hs.mem hlen hlen' ht
      have hstep' : step o s = { s with rip := L.base + t } := by
        rw [hstep]; show { s with rip := relTarget (L.base + (off + len)) rel } = _; rw [htgt]
      have hs' : Sim L ρ σ (step o s) := hstep' ▸ hs.setRip _
      cases tl with
      | jump to args =>
        obtain ⟨bc, h1, h2, h3, h4⟩ := edge_sound hs' hF hcert h
        refine ⟨1, Nat.one_pos, Reach.step hin (Reach.here ?_)⟩
        exact ⟨bc, h1, by rw [hstep', h2], h3, h4⟩
      | trap tc =>
        simp only [seek_eq hcur] at h
        obtain ⟨n, hr⟩ := trapAt_sound hcode hlen o tc ρ 4 t (step o s) h hs'.mem hs'.running
          hs'.quiet (by rw [hstep']) htle
        exact ⟨n + 1, Nat.succ_pos _, hr.step hin⟩
      | check _ _ _ => cases h
      | branch _ _ _ _ _ => cases h
      | ret _ _ => cases h
    | jcc cc rel =>
      simp only at h
      cases ht : relOff C (off + len) rel with
      | none => rw [ht] at h; cases h
      | some t =>
      cases hc0 : condRaw σ.flags cc with
      | none => rw [ht, hc0] at h; cases h
      | some c0 =>
      rw [ht, hc0] at h
      simp only at h
      obtain ⟨htgt, htle⟩ := relOff_sound hs.mem hlen hlen' ht
      have hflag : s.flags.test cc = some (truth (eval ρ (simpC K c0))) := by
        rw [simpC_eval hK]; exact hs.flags cc c0 hc0
      generalize hc : simpC K c0 = c at h hflag
      -- the two ways the machine can go
      have taken : truth (eval ρ c) = true → step o s = { s with rip := L.base + t } := by
        intro e
        rw [hstep]
        simp only [exec, hflag, e, htgt]
      have fell : truth (eval ρ c) = false → step o s = adv (L.base + (off + len)) s := by
        intro e
        rw [hstep]
        simp only [exec, hflag, e]
      have goEdge : ∀ to args, truth (eval ρ c) = true → edgeVia C K t σ to args = true →
          ∃ n, 0 < n ∧ Reach L o s n (Arrives L C ρ (.go to (argVals ρ args))) := by
        intro to args e he
        have hstep' := taken e
        have hs' : Sim L ρ σ (step o s) := hstep' ▸ hs.setRip _
        obtain ⟨n, hr⟩ := edgeVia_sound hcode hlen hF hcert o K ρ hK he hs' (by rw [hstep']) htle
        exact ⟨n + 1, Nat.succ_pos _, hr.step hin⟩
      have goOn : ∀ (σ1 : SymSt) tl' coff' cbytes', cbytes' = C.code.drop coff' →
          truth (eval ρ c) = false → (∀ a, Sim L ρ σ1 { s with rip := a }) →
          walk C K fuel (off + len) (C.code.drop (off + len)) coff' cbytes' σ1 tl' = true →
          ∃ n, 0 < n ∧ Reach L o s n (Arrives L C ρ (tailExit ρ tl')) := by
        intro σ1 tl' coff' cbytes' hcur' e hsim hw
        have hstep' := fell e
        have hs' : Sim L ρ σ1 (step o s) := hstep' ▸ hsim _
        obtain ⟨n, _, hr⟩ := ih (off + len) coff' cbytes' σ1 tl' (step o s) hcur' hw hs'
          (by rw [hstep']; rfl) hlen'
        exact ⟨n + 1, Nat.succ_pos _, hr.step hin⟩
      cases tl with
      | check c' tc rest =>
        simp only [seek_eq hcur, Bool.and_eq_true] at h
        obtain ⟨h1, h2, h3⟩ := h
        have e := Sym.eq_of_beq h1
        subst e
        rw [fSym_eq, hdrop] at h3
        cases hv : truth (eval ρ c') with
        | true =>
          have hstep' := taken hv
          have hs' : Sim L ρ σ (step o s) := hstep' ▸ hs.setRip _
          obtain ⟨n, hr⟩ := trapAt_sound hcode hlen o tc ρ 4 t (step o s) h2 hs'.mem hs'.running
            hs'.quiet (by rw [hstep']) htle
          refine ⟨n + 1, Nat.succ_pos _, ?_⟩
          simp only [tailExit, hv, Bool.cond_true]
          exact hr.step hin
        | false =>
          simp only [tailExit, hv, Bool.cond_false]
          have h0 : eval ρ c' = 0 := by
            unfold truth at hv
            cases hn : eval ρ c' with
            | zero => rfl
            | succ m => rw [hn] at hv; cases hv
          exact goOn (σ.assume c') rest t _ rfl hv (fun a => (hs.setRip a).assume h0) h3
      | branch c' bt ta bf fa =>
        simp only [Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
        · have e := Sym.eq_of_beq h1
          subst e
          rw [hdrop] at h3
          cases hv : truth (eval ρ c) with
          | true =>
            simp only [tailExit, hv, Bool.cond_true]
            exact goEdge bt ta hv h2
          | false =>
            simp only [tailExit, hv, Bool.cond_false]
            exact goOn σ (.jump bf fa) coff cbytes hcur hv hs.setRip h3
        · have e := Sym.eq_of_beq h1
          have hneg : truth (eval ρ c) = !truth (eval ρ c') := by
            rw [e, mkNot_eval hK, truth_b2n]
            cases eval ρ c' <;> rfl
          rw [hdrop] at h3
          cases hv : truth (eval ρ c') with
          | true =>
            simp only [tailExit, hv, Bool.cond_true]
            exact goOn σ (.jump bt ta) coff cbytes hcur (by rw [hneg, hv]; rfl) hs.setRip h3
          | false =>
            simp only [tailExit, hv, Bool.cond_false]
            exact goEdge bf fa (by rw [hneg, hv]; rfl) h2
      | jump _ _ => cases h
      | ret _ _ => cases h
      | trap _ => cases h
    | ret =>
      simp only at h
      cases tl with
      | ret sh v =>
        obtain ⟨h1, h2, h3, h4⟩ := retOk_spec h
        have h4' : s.reg 4 = ρ.sp0 := by rw [hs.reg 4, h3]; exact Nat.sub_zero _
        have htop := hs.mem.top
        have hk : checkAccess s.mem Perm.readable ρ.sp0 8 = none :=
          checkAccess_none _ _ _ _ (by omega) (fun x a b => by
            rw [hs.mem.stack x (by omega) (by omega)]; rfl)
        have e : step o s = halt .returned { s.setReg 4 (ρ.sp0 + 8) with rip := L.ra } := by
          rw [hstep]
          show Exec.ret s = _
          rw [ret_ok s ρ.sp0 L.ra h4' hs.slot hk hs.mem.retAddr, Nat.mod_eq_of_lt htop]
        have h5 : 4 < s.regs.length := by
          rw [hs.len]
          refine Nat.lt_of_not_le (fun hc => ?_)
          rw [SymSt.reg, List.getD_eq_getElem?_getD, List.getElem?_eq_none hc] at h3
          cases h3
        have other : ∀ r, r ≠ 4 → (s.setReg 4 (ρ.sp0 + 8)).reg r = s.reg r := by
          intro r hr
          show (s.regs.set 4 _).getD r 0 = s.regs.getD r 0
          rw [getD_set, ite_eq_right (fun c => hr c.1.symm)]
        refine ⟨1, Nat.one_pos, Reach.step hin (Reach.here ?_)⟩
        rw [e]
        refine ⟨rfl, rfl, hs.quiet, h1, ?_, ?_, fun r hr => ?_⟩
        · show (s.setReg 4 (ρ.sp0 + 8)).reg 0 = eval ρ v
          rw [other 0 (by omega), hs.reg 0, h2]
        · show (s.regs.set 4 (ρ.sp0 + 8)).getD 4 0 = ρ.sp0 + 8
          rw [getD_set, ite_eq_left ⟨rfl, h5⟩]
        · show (s.setReg 4 (ρ.sp0 + 8)).reg r = ρ.ent.getD r 0
          have hr4 : r ≠ 4 := by
            simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
            omega
          rw [other r hr4, hs.reg r, h4 r hr]; rfl
      | check _ _ _ => cases h
      | branch _ _ _ _ _ => cases h
      | jump _ _ => cases h
      | trap _ => cases h
    | ud2 =>
      simp only at h
      cases tl with
      | trap tc =>
        refine ⟨1, Nat.one_pos, Reach.step hin (Reach.here ?_)⟩
        rw [hstep]
        exact ⟨rfl, hs.quiet, off, hrip, trapIs_lookup h⟩
      | check _ _ _ => cases h
      | branch _ _ _ _ _ => cases h
      | jump _ _ => cases h
      | ret _ _ => cases h
    | _ =>
      simp only at h
      split at h
      · cases h
      · next σ' hsym =>
        rw [fSymSt_eq, hdrop] at h
        exact straight σ' hsym h

end X64.Chk
