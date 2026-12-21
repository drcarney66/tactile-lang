/- Machine side of the checker: running, fetching, and the pieces of a block exit. -/
import machine.lean.X64.CoreView
import machine.lean.X64.DecodePrefix

namespace X64.Chk
open Pcb X64.Exec

/-! ## Running -/

/-- While a checked function runs: `rip` is in its code and nothing has been written to a
    file descriptor. -/
def Inside (L : Layout) (s : State) : Prop :=
  s.status = .running ∧ s.trace = [] ∧ L.base ≤ s.rip ∧ s.rip < L.base + L.code.length

/-- About to decode an instruction of the code is being inside it. -/
theorem Inside.of_decode {L : Layout} {s : State} {off : Nat} {q : Instr × Nat}
    (hr : s.status = .running) (hq : s.trace = []) (hrip : s.rip = L.base + off)
    (hd : decode ((L.code.drop off).take 15) = some q) : Inside L s := by
  have h : off < L.code.length := by
    refine Nat.lt_of_not_le (fun hc => ?_)
    rw [List.drop_eq_nil_of_le hc] at hd
    cases hd
  exact ⟨hr, hq, by omega, by omega⟩

/-- After exactly `n` steps (inside the code at every earlier one) the state satisfies `P`. -/
def Reach (L : Layout) (o : Oracle) (s : State) (n : Nat) (P : State → Prop) : Prop :=
  (∀ m, m < n → Inside L (run o m s)) ∧ P (run o n s)

theorem Reach.here {L o s} {P : State → Prop} (h : P s) : Reach L o s 0 P :=
  ⟨fun _ hm => absurd hm (Nat.not_lt_zero _), h⟩

theorem Reach.step {L o s n} {P : State → Prop} (hs : Inside L s) (h : Reach L o (step o s) n P) :
    Reach L o s (n + 1) P := by
  refine ⟨fun m hm => ?_, h.2⟩
  cases m with
  | zero => exact hs
  | succ m => exact h.1 m (by omega)

theorem run_add (o : Oracle) (a b : Nat) (s : State) : run o (a + b) s = run o b (run o a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (step o s)

theorem step_stop (o : Oracle) (s : State) (h : s.status ≠ .running) : step o s = s := by
  unfold step
  split
  · next e => exact absurd e h
  · rfl

theorem run_stop (o : Oracle) (n : Nat) (s : State) (h : s.status ≠ .running) : run o n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => show run o n (step o s) = s; rw [step_stop o s h]; exact ih

theorem step_code {L : Layout} {sp0 : Nat} (o : Oracle) {s : State} (hm : MemInv L sp0 s.mem)
    (hr : s.status = .running) {off len : Nat} {i : Instr} (hrip : s.rip = L.base + off)
    (hoff : off ≤ L.code.length) (hd : decode ((L.code.drop off).take 15) = some (i, len))
    (hlen : off + len ≤ L.code.length) : step o s = exec o i (L.base + (off + len)) s := by
  -- the machine's window may run past the code, which the decoder ignores
  have hf : decode (fetchBytes s.mem s.rip 15) = some (i, len) := by
    obtain ⟨ext, he⟩ := hm.fetch 15 off hoff
    rw [hrip, he]; exact decode_append ext hd
  have hnext : (s.rip + len) % two64 = L.base + (off + len) := by
    have := hm.end64
    rw [hrip, Nat.add_assoc, Nat.mod_eq_of_lt (by omega)]
  unfold step
  split
  · rw [hf]
    simp only [hnext]
  · next e => exact absurd hr e

/-! ## Comparing trap codes -/

theorem kindCode_inj {a b : TrapKind} (h : kindCode a = kindCode b) : a = b := by
  cases a <;> cases b <;> simp only [kindCode] at h <;> first | rfl | omega | skip
  next x y =>
    have : x = y := UInt16.toNat_inj.mp (by omega)
    rw [this]

theorem tcBeq_eq {a b : TrapCode} (h : tcBeq a b = true) : a = b := by
  obtain ⟨ak, af, as⟩ := a
  obtain ⟨bk, bf, bs⟩ := b
  simp only [tcBeq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have k := kindCode_inj (Nat.eq_of_beq_eq_true h1)
  have f : af = bf := by
    obtain ⟨x⟩ := af
    obtain ⟨y⟩ := bf
    have : x = y := UInt64.toNat_inj.mp (Nat.eq_of_beq_eq_true h2)
    rw [this]
  have s := Nat.eq_of_beq_eq_true h3
  subst k f s
  rfl

theorem trapIs_lookup {traps off tc} (h : trapIs traps off tc = true) : lookupNat traps off = some tc := by
  unfold trapIs at h
  split at h
  · next t ht => rw [ht, tcBeq_eq h]
  · cases h

/-! ## Certificate lists -/

theorem indexOf_spec {x : Nat} : ∀ {l : List Nat} {k}, indexOf x l = some k → l[k]? = some x := by
  intro l
  induction l with
  | nil => intro k h; cases h
  | cons y ys ih =>
    intro k h
    simp only [indexOf] at h
    cases hb : Nat.beq y x with
    | false =>
      rw [hb, Bool.cond_false] at h
      cases hr : indexOf x ys with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h; injection h with h; subst h
        rw [List.getElem?_cons_succ]; exact ih hr
    | true =>
      rw [hb, Bool.cond_true] at h; injection h with h; subst h
      rw [Nat.eq_of_beq_eq_true hb]; rfl

theorem shapesOk_spec : ∀ {shapes args}, shapesOk shapes args = true → shapes = args.map Prod.fst := by
  intro shapes
  induction shapes with
  | nil => intro args h; cases args <;> simp only [shapesOk, Bool.false_eq_true] at h; rfl
  | cons sh shs ih =>
    intro args h
    cases args with
    | nil => simp only [shapesOk, Bool.false_eq_true] at h
    | cons a as =>
      obtain ⟨sh', t⟩ := a
      simp only [shapesOk, Bool.and_eq_true] at h
      rw [Shape.eq_of_beq h.1, ih h.2]; rfl

theorem wordsOk_spec {σ : SymSt} : ∀ {locs words}, wordsOk σ locs words = true →
    locs.length = words.length ∧ ∀ (k l : Nat), locs[k]? = some l → ∃ w, words[k]? = some w ∧ σ.reg l = w := by
  intro locs
  induction locs with
  | nil =>
    intro words h
    cases words <;> simp only [wordsOk, Bool.false_eq_true] at h
    exact ⟨rfl, fun k l hk => by cases hk⟩
  | cons m ms ih =>
    intro words h
    cases words with
    | nil => simp only [wordsOk, Bool.false_eq_true] at h
    | cons w ws =>
      simp only [wordsOk, Bool.and_eq_true] at h
      obtain ⟨⟨_, h2⟩, h3⟩ := h
      obtain ⟨el, rest⟩ := ih h3
      refine ⟨by simp [el], fun k l hk => ?_⟩
      cases k with
      | zero =>
        rw [List.getElem?_cons_zero] at hk; injection hk with hk; subst hk
        exact ⟨w, rfl, Sym.eq_of_beq h2⟩
      | succ k =>
        rw [List.getElem?_cons_succ] at hk
        exact rest k l hk

/-! ## Words of parameters -/

theorem shWords_eval {ρ ρ' : Rho} (hd : ρ'.data = ρ.data) {a b : Sym} (h : eval ρ' b = eval ρ a)
    (sh : Shape) : (shWords sh b).map (eval ρ') = (shWords sh a).map (eval ρ) := by
  cases sh <;> simp only [shWords, List.map_cons, List.map_nil, eval, h, Rho.region, hd]

/-- Parameter names evaluate to the argument words when parameter `i` holds argument `i`. -/
theorem paramWords_eval {ρ ρ' : Rho} (hd : ρ'.data = ρ.data) :
    ∀ (args : List (Shape × Sym)) (j : Nat),
      (∀ i a, args[i]? = some a → ρ'.var.getD (j + i) 0 = eval ρ a.2) →
      (paramWords j (args.map Prod.fst)).map (eval ρ') = (argWords args).map (eval ρ) := by
  intro args
  induction args with
  | nil => intro _ _; rfl
  | cons p rest ih =>
    obtain ⟨sh, a⟩ := p
    intro j h
    simp only [List.map_cons, paramWords, argWords, List.map_append]
    rw [shWords_eval hd (b := .var j) (a := a) (by exact h 0 (sh, a) rfl) sh,
      ih (j + 1) (fun i x hi => by
        rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) x hi)]

theorem shWords_closed (n : Nat) (sh : Shape) (k : Nat) : ∀ w ∈ shWords sh (.var k), closed n w = true := by
  intro w hw
  have h : w = .var k ∨ w = .sptr (.var k) ∨ w = .slen (.var k) := by
    cases sh <;> simp only [shWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    case slice => exact Or.inr hw
    all_goals exact Or.inl hw
  rcases h with rfl | rfl | rfl <;> rfl

theorem paramWords_closed (n : Nat) : ∀ (shapes : List Shape) (j : Nat),
    ∀ w ∈ paramWords j shapes, closed n w = true := by
  intro shapes
  induction shapes with
  | nil => intro _ _ h; cases h
  | cons sh rest ih =>
    intro j w h
    simp only [paramWords, List.mem_append] at h
    rcases h with h | h
    · exact shWords_closed n sh j w h
    · exact ih (j + 1) w h

theorem blockSt_reg (fc : FunCert) (bc : BlockCert) (r : Nat) :
    (blockSt fc bc).reg r = if r < 16 then blockReg fc bc.locs (paramWords 0 bc.shapes) r else .lit 0 := by
  have e : allRegs = List.range 16 := rfl
  show (allRegs.map (blockReg fc bc.locs (paramWords 0 bc.shapes))).getD r (.lit 0) = _
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by simpa using h)]; rfl

theorem otherReg_cases (fc : FunCert) (r : Nat) :
    otherReg fc r = .sp fc.frame ∨ otherReg fc r = .sp 8 ∨ otherReg fc r = .ent r ∨
      otherReg fc r = .opq r := by
  unfold otherReg
  cases Nat.beq r 4 with
  | true => exact Or.inl rfl
  | false =>
    cases fc.rbpFrame && Nat.beq r 5 with
    | true => exact Or.inr (Or.inl rfl)
    | false =>
      cases isCalleeSaved r && (lookupNat fc.saved r).isNone with
      | true => exact Or.inr (Or.inr (Or.inl rfl))
      | false => exact Or.inr (Or.inr (Or.inr rfl))

theorem slotGet_saved {saved : List (Nat × Nat)} {d : Nat} {t : Sym}
    (h : slotGet (savedSlots saved) d = some t) : ∃ p ∈ saved, p.2 = d ∧ t = .ent p.1 := by
  induction saved with
  | nil => cases h
  | cons p ps ih =>
    simp only [savedSlots, List.map_cons, slotGet] at h
    cases hb : Nat.beq p.2 d with
    | true =>
      rw [hb, Bool.cond_true] at h; injection h with h
      exact ⟨p, List.mem_cons_self, Nat.eq_of_beq_eq_true hb, h.symm⟩
    | false =>
      rw [hb, Bool.cond_false] at h
      obtain ⟨q, hq, h1, h2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem frameOk_spec {fc locs σ} (h : frameOk fc locs σ = true) :
    σ.regs.length = 16 ∧
    (∀ r, r < 16 → indexOf r locs = none → isOpq (otherReg fc r) = false → σ.reg r = otherReg fc r) ∧
    (∀ p ∈ fc.saved, slotGet σ.slots p.2 = some (.ent p.1)) := by
  simp only [frameOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Nat.eq_of_beq_eq_true h1, fun r hr hl ho => ?_, fun p hp => ?_⟩
  · have hm : r ∈ allRegs := by
      have e : allRegs = List.range 16 := rfl
      rw [e]; exact List.mem_range.mpr hr
    have := List.all_eq_true.mp h2 r hm
    rw [hl] at this
    simp only [ho, Bool.false_or] at this
    exact Sym.eq_of_beq this
  · have := List.all_eq_true.mp h3 p hp
    cases hs : slotGet σ.slots p.2 with
    | none => rw [hs] at this; cases this
    | some t => rw [hs] at this; rw [Sym.eq_of_beq this]

theorem retOk_spec {fc σ sh v} (h : retOk fc σ sh v = true) :
    sh = fc.ret ∧ σ.reg 0 = v ∧ σ.reg 4 = .sp 0 ∧ ∀ r ∈ calleeSaved, σ.reg r = .ent r := by
  simp only [retOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨Shape.eq_of_beq h1, Sym.eq_of_beq h2, Sym.eq_of_beq h3,
    fun r hr => Sym.eq_of_beq (List.all_eq_true.mp h4 r hr)⟩

/-! ## Entering a block -/

/-- The values a block sees: its parameters, and whatever the registers held on arrival. -/
def blockRho (ρ : Rho) (vals : List (Shape × Nat)) (s : State) : Rho :=
  ⟨vals.map Prod.snd, [], ρ.ent, ρ.sp0, s.regs, ρ.data⟩

theorem edge_sound {L C ρ σ s t to args} (hs : Sim L ρ σ s) (hF : C.fc.frame = L.F)
    (hcert : certOk C.fc = true) (h : edgeOk C t σ to args = true) :
    ∃ bc, lookupNat C.fc.blocks to = some bc ∧ t = bc.off ∧
      (argVals ρ args).map Prod.fst = bc.shapes ∧
      Sim L (blockRho ρ (argVals ρ args) s) (blockSt C.fc bc) s := by
  unfold edgeOk at h
  cases hbc : lookupNat C.fc.blocks to with
  | none => rw [hbc] at h; cases h
  | some bc =>
  rw [hbc] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ht, hargs⟩, hframe⟩ := h
  unfold argsOk at hargs
  rw [Bool.and_eq_true] at hargs
  have hsh := shapesOk_spec hargs.1
  obtain ⟨_, hloc⟩ := wordsOk_spec hargs.2
  obtain ⟨hlen, hregs, hslots⟩ := frameOk_spec hframe
  have hlen16 : s.regs.length = 16 := by rw [hs.len, hlen]
  refine ⟨bc, rfl, Nat.eq_of_beq_eq_true ht, by simp [argVals, hsh, List.map_map, Function.comp_def], ?_⟩
  have hwords : (paramWords 0 bc.shapes).map (eval (blockRho ρ (argVals ρ args) s))
      = (argWords args).map (eval ρ) := by
    rw [hsh]
    refine paramWords_eval (ρ' := blockRho ρ (argVals ρ args) s) (ρ := ρ) rfl args 0 (fun i a hi => ?_)
    show ((argVals ρ args).map Prod.snd).getD (0 + i) 0 = eval ρ a.2
    rw [Nat.zero_add]; simp [argVals, List.getD_eq_getElem?_getD, hi]
  refine ⟨hs.running, ?_, ?_, hs.bound, flagsOK_none _ _, ?_, hs.mem, hs.quiet, hs.data,
    (fun _ h => by cases h), hs.slot⟩
  · show s.regs.length = (allRegs.map (blockReg C.fc bc.locs (paramWords 0 bc.shapes))).length
    rw [hlen16, List.length_map]; rfl
  · intro r
    rw [blockSt_reg]
    split
    · next hr =>
      unfold blockReg
      cases hk : indexOf r bc.locs with
      | some k =>
        obtain ⟨w, hw, hreg⟩ := hloc k r (indexOf_spec hk)
        have hk' := congrArg (fun l => l[k]?) hwords
        simp only [List.getElem?_map, hw, Option.map_some] at hk'
        cases hp : (paramWords 0 bc.shapes)[k]? with
        | none => rw [hp] at hk'; cases hk'
        | some w' =>
          rw [hp] at hk'; injection hk' with hk'
          show s.reg r = eval _ ((paramWords 0 bc.shapes).getD k (.lit 0))
          rw [List.getD_eq_getElem?_getD, hp, hs.reg r, hreg]
          exact hk'.symm
      | none =>
        have other : isOpq (otherReg C.fc r) = false → s.reg r = eval ρ (otherReg C.fc r) := fun ho => by
          rw [hs.reg r, hregs r hr hk ho]
        rcases otherReg_cases C.fc r with e | e | e | e
        · show s.reg r = eval _ (otherReg C.fc r)
          rw [e]; rw [e] at other; exact other rfl
        · show s.reg r = eval _ (otherReg C.fc r)
          rw [e]; rw [e] at other; exact other rfl
        · show s.reg r = eval _ (otherReg C.fc r)
          rw [e]; rw [e] at other; exact other rfl
        · show s.reg r = eval _ (otherReg C.fc r)
          rw [e]; rfl
    · next hr =>
      show s.regs.getD r 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  · intro d t' hd
    obtain ⟨p, hp, hpd, ht'⟩ := slotGet_saved hd
    unfold certOk at hcert
    rw [Bool.and_eq_true] at hcert
    have hc := List.all_eq_true.mp hcert.2 p hp
    rw [Bool.and_eq_true] at hc
    subst hpd; subst ht'
    refine ⟨hF ▸ hc.1, ?_⟩
    exact (hs.slots _ _ (hslots p hp)).2

end X64.Chk
