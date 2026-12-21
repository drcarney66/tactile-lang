/- `check_sound`: a certificate that passes means the bytes do what Core does.

   For an accepted image, started at the function entry with canonical arguments:
   at every step count the machine is still running inside the function's code, having
   written nothing, or it has returned or trapped with exactly the result of the Core
   evaluator (never a fault, never stuck), and every finite Core run is reproduced by the
   machine. -/
import machine.lean.X64.WalkSound

namespace X64.Chk
open Pcb X64.Exec

/-- The machine state that corresponds to a Core outcome. -/
def Final {D : Dialect} {V : View D} {data : List Region} (VO : ViewOK V data) (L : Layout) (C : Ctx)
    (sp0 : Nat) (ent : List Nat) (st : D.St) : Out D → State → Prop
  | .Ret vs st', s => st' = st ∧ s.status = .returned ∧ s.rip = L.ra ∧ s.trace = [] ∧
      (∃ v, v < C.fc.ret.bound ∧ vs = [VO.val C.fc.ret v] ∧ s.reg 0 = v) ∧
      s.reg 4 = sp0 + 8 ∧ (∀ r, r ∈ calleeSaved → s.reg r = ent.getD r 0)
  | .Trapped tc, s => s.status = .trapped ∧ s.trace = [] ∧
      ∃ off, s.rip = L.base + off ∧ lookupNat C.traps off = some tc
  | _, _ => False

theorem lookupNat_mem {α : Type} {x : Nat} {v : α} :
    ∀ {l : List (Nat × α)}, lookupNat l x = some v → (x, v) ∈ l := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons p ps ih =>
    obtain ⟨k, w⟩ := p
    intro h
    simp only [lookupNat] at h
    cases hb : Nat.beq k x with
    | false => rw [hb, Bool.cond_false] at h; exact List.mem_cons_of_mem _ (ih h)
    | true =>
      rw [hb, Bool.cond_true] at h; injection h with h
      rw [Nat.eq_of_beq_eq_true hb, h]; exact List.mem_cons_self

theorem paramEnvFrom_getElem? (shapes : List Shape) (j k : Nat) :
    (paramEnvFrom j shapes)[k]? = shapes[k]?.map (fun sh => (sh, .var (j + k))) := by
  induction shapes generalizing j k with
  | nil => simp [paramEnvFrom]
  | cons sh rest ih =>
    cases k with
    | zero => simp [paramEnvFrom]
    | succ k =>
      simp only [paramEnvFrom, List.getElem?_cons_succ, ih]
      rw [Nat.add_right_comm]; rfl

theorem paramEnv_getElem? (shapes : List Shape) (k : Nat) :
    (paramEnv shapes)[k]? = shapes[k]?.map (fun sh => (sh, .var k)) := by
  rw [paramEnv, paramEnvFrom_getElem?, Nat.zero_add]

theorem paramEnvFrom_length (shapes : List Shape) (j : Nat) :
    (paramEnvFrom j shapes).length = shapes.length := by
  induction shapes generalizing j with
  | nil => rfl
  | cons sh rest ih => simp only [paramEnvFrom, List.length_cons, ih]

theorem paramEnv_length (shapes : List Shape) : (paramEnv shapes).length = shapes.length :=
  paramEnvFrom_length shapes 0

/-- Evaluating the parameter names gives back the values. -/
theorem argVals_paramEnv (ρ : Rho) (vals : List (Shape × Nat)) (h : ρ.var = vals.map Prod.snd) :
    argVals ρ (paramEnv (vals.map Prod.fst)) = vals := by
  apply List.ext_getElem?
  intro k
  simp only [argVals, List.getElem?_map, paramEnv_getElem?, Option.map_map]
  cases hk : vals[k]? with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Function.comp, eval]
    rw [h, List.getD_eq_getElem?_getD, List.getElem?_map, hk]
    rfl

theorem names_ok (ρ : Rho) (vals : List (Shape × Nat)) (hv : ρ.var = vals.map Prod.snd)
    (hr : ρ.res = []) (hb : ∀ q ∈ vals, q.2 < q.1.bound) (hd : ∀ g ∈ ρ.data, g.ok) :
    NInv ⟨vals.map Prod.fst, [], []⟩ ρ := by
  refine ⟨⟨fun k => ?_, fun i => ?_, fun _ _ h => (by cases h), hd⟩, by rw [hr]; rfl,
    fun _ _ h => (by cases h)⟩
  · show ρ.var.getD k 0 < ((vals.map Prod.fst).getD k .w64).bound
    rw [hv]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hk : vals[k]? with
    | none => decide
    | some q => exact hb q (List.mem_of_getElem? hk)
  · show ρ.res.getD i 0 < (([] : List Shape).getD i .w64).bound
    rw [hr]
    show 0 < two64
    decide

theorem paramEnv_inv (ρ : Rho) (vals : List (Shape × Nat)) (hv : ρ.var = vals.map Prod.snd)
    (hb : ∀ q ∈ vals, q.2 < q.1.bound) :
    EnvInv ⟨vals.map Prod.fst, [], []⟩ ρ (paramEnv (vals.map Prod.fst)) := by
  intro e he
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  rw [paramEnv_getElem?, List.getElem?_map, Option.map_map] at hk
  cases hq : vals[k]? with
  | none => rw [hq] at hk; cases hk
  | some q =>
    rw [hq] at hk; injection hk with hk; subst hk
    refine ⟨?_, rfl⟩
    show ρ.var.getD k 0 < q.1.bound
    rw [hv, List.getD_eq_getElem?_getD, List.getElem?_map, hq]
    exact hb q (List.mem_of_getElem? hq)

theorem blockReg_closed (fc : FunCert) (bc : BlockCert) (r : Nat) :
    closed 0 ((blockSt fc bc).reg r) = true := by
  rw [blockSt_reg]
  split
  · unfold blockReg
    cases indexOf r bc.locs with
    | some k =>
      show closed 0 ((paramWords 0 bc.shapes).getD k (.lit 0)) = true
      rw [List.getD_eq_getElem?_getD]
      cases h : (paramWords 0 bc.shapes)[k]? with
      | none => rfl
      | some w => exact paramWords_closed 0 bc.shapes 0 w (List.mem_of_getElem? h)
    | none =>
      show closed 0 (otherReg fc r) = true
      rcases otherReg_cases fc r with e | e | e | e <;> rw [e] <;> rfl
  · rfl

/-- Block states mention no result names, so results may be added. -/
theorem Sim.extendBlock {L ρ ρ' fc bc s} (hx : Extends ρ ρ') (hr : ρ.res = [])
    (h : Sim L ρ (blockSt fc bc) s) : Sim L ρ' (blockSt fc bc) s := by
  have hsp : ρ'.sp0 = ρ.sp0 := hx.2.2.1
  refine ⟨h.running, h.len, fun r => ?_, h.bound, flagsOK_none _ _, fun d t hd => ?_,
    hsp ▸ h.mem, h.quiet, by rw [hx.2.2.2.2.1]; exact h.data, (fun _ c => by cases c),
    hsp.symm ▸ h.slot⟩
  · rw [eval_closed hx _ (by rw [hr]; exact blockReg_closed fc bc r)]
    exact h.reg r
  · obtain ⟨p, _, _, ht⟩ := slotGet_saved hd
    obtain ⟨h1, h2⟩ := h.slots d t hd
    refine ⟨h1, ?_⟩
    rw [hsp, h2, eval_closed hx _ (by rw [ht]; rfl)]

/-! ## One block -/

/-- A checked block: the Core evaluator and the machine agree on how it ends. -/
theorem block_exit {D : Dialect} {V : View D} {L : Layout} (VO : ViewOK V L.data) (p : Prog D)
    (f : FunId) (fd : Fun D) {C : Ctx} (hf : p.funs.get f = some fd) (hcode : C.code = L.code)
    (hlen : C.len = L.code.length) (hF : C.fc.frame = L.F) (hcert : certOk C.fc = true)
    (o : Oracle) (bid : Nat) (bc : BlockCert) (blk : Block D)
    (hb : fd.blocks.getNat bid = some blk) (hck : checkBlock V C f fd bid bc blk = true)
    (ρ : Rho) (vals : List (Shape × Nat)) (s : State) (hv : ρ.var = vals.map Prod.snd)
    (hr : ρ.res = []) (hsh : vals.map Prod.fst = bc.shapes) (hvb : ∀ q ∈ vals, q.2 < q.1.bound)
    (hs : Sim L ρ (blockSt C.fc bc) s) (hrip : s.rip = L.base + bc.off) :
    ∃ (ex : Exit) (ρ' : Rho) (n : Nat), 0 < n ∧ ρ'.sp0 = ρ.sp0 ∧ ρ'.ent = ρ.ent ∧
      ρ'.data = ρ.data ∧ Reach L o s n (Arrives L C ρ' ex) ∧ ExitBounded ex ∧
      ∀ (st : D.St) (m : Nat),
        run_block p (m + 1) f bid (vals.map (fun q => VO.val q.1 q.2)) st = exitRun VO p m f st ex := by
  unfold checkBlock at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨⟨hparams, hoff⟩, hbody⟩ := hck
  have hparams := Nat.eq_of_beq_eq_true hparams
  rw [Nat.ble_eq, hlen] at hoff
  cases hsrc : srcInsts V f fd bid bc.shapes.length blk.term blk.body 0 (paramEnv bc.shapes)
      ⟨bc.shapes, [], []⟩ with
  | none => rw [hsrc] at hbody; cases hbody
  | some q =>
  obtain ⟨K, tl⟩ := q
  rw [hsrc] at hbody
  simp only at hbody
  simp only [fDrop_eq, fSymSt_eq] at hbody
  rw [← hsh] at hparams hsrc
  have hn : (vals.map Prod.fst).length = vals.length := List.length_map _
  have hsz : (paramEnv (vals.map Prod.fst)).length + countBlockRes blk.body
      ≤ 16 ^ Radix.depthFor (vals.length + countBlockRes blk.body) := by
    rw [paramEnv_length, hn]; exact Radix.le_pow_depthFor _
  have hok : ∀ g ∈ ρ.data, g.ok := by
    rw [hs.data]; exact fun g hg => (hs.mem.data g hg).fits
  obtain ⟨ρ', hI, hx, hbound, hrun⟩ := srcInsts_sound VO p f fd bid _ blk
    (Radix.depthFor (vals.length + countBlockRes blk.body)) blk.body 0 _ _ K tl ρ hsrc
    (names_ok ρ vals hv hr hvb hok) (paramEnv_inv ρ vals hv hvb)
    (by rw [paramEnv_length]; exact Nat.le_refl _) hsz hs.data
  have hs' : Sim L ρ' (blockSt C.fc bc) s := hs.extendBlock hx hr
  obtain ⟨n, hpos, hreach⟩ := walk_sound hcode hlen hF hcert o K ρ' hI.ok (C.len + 1) bc.off 0
    C.code _ _ s rfl
    hbody hs' hrip hoff
  rw [tailExit_norm hI.ok] at hreach
  refine ⟨tailExit ρ' tl, ρ', n, hpos, hx.2.2.1, hx.2.1, hx.2.2.2.2.1, hreach, hbound, fun st m => ?_⟩
  have hvals : envVals VO ρ (paramEnv (vals.map Prod.fst)) = vals.map (fun q => VO.val q.1 q.2) := by
    have e : envVals VO ρ (paramEnv (vals.map Prod.fst))
        = (argVals ρ (paramEnv (vals.map Prod.fst))).map (fun q => VO.val q.1 q.2) :=
      (argVals_vals VO ρ _).symm
    rw [e, argVals_paramEnv ρ vals hv]
  have hlenv : (vals.map (fun q => VO.val q.1 q.2)).length = vals.length := List.length_map _
  have henv : EnvR (Radix.depthFor (vals.length + countBlockRes blk.body))
      (envVals VO ρ (paramEnv (vals.map Prod.fst)))
      (Radix.ofListDepth (Radix.depthFor (vals.length + countBlockRes blk.body))
        (vals.map (fun q => VO.val q.1 q.2))) := by
    rw [hvals]
    refine EnvR.ofList _ ?_
    rw [hlenv]
    exact Nat.le_trans (Nat.le_add_right _ _) (Radix.le_pow_depthFor _)
  have hbeq : Nat.beq (vals.map (fun q => VO.val q.1 q.2)).length blk.params.length = true := by
    rw [hlenv, ← hn, hparams]; exact Nat.beq_refl _
  have hrun' := hrun _ st m henv
  rw [paramEnv_length, hn, Nat.sub_self] at hrun'
  rw [run_block_succ]
  simp only [hf, hb, hbeq]
  rw [hlenv]
  exact hrun'

/-! ## The function -/

/-- Every block the certificate names has passed `checkBlock`. -/
def BlocksOK {D : Dialect} (V : View D) (C : Ctx) (f : FunId) (fd : Fun D) : Prop :=
  ∀ t bc, lookupNat C.fc.blocks t = some bc →
    ∃ blk, fd.blocks.getNat t = some blk ∧ checkBlock V C f fd t bc blk = true

section
variable {D : Dialect} {V : View D} {L : Layout} (VO : ViewOK V L.data) (p : Prog D) (f : FunId)
  (fd : Fun D) {C : Ctx} (hf : p.funs.get f = some fd) (hcode : C.code = L.code)
  (hlen : C.len = L.code.length) (hF : C.fc.frame = L.F) (hcert : certOk C.fc = true)
  (hblocks : BlocksOK V C f fd) (o : Oracle)
include hf hcode hlen hF hcert hblocks

/-- Safety: from a block entry the machine never goes wrong, and if it stops it stops
    with a Core result. -/
theorem blocks_safe (sp0 : Nat) (ent : List Nat) (st : D.St) :
    ∀ (k bid : Nat) (bc : BlockCert) (ρ : Rho) (vals : List (Shape × Nat)) (s : State),
      lookupNat C.fc.blocks bid = some bc → ρ.var = vals.map Prod.snd → ρ.res = [] →
      ρ.sp0 = sp0 → ρ.ent = ent → vals.map Prod.fst = bc.shapes → (∀ q ∈ vals, q.2 < q.1.bound) →
      Sim L ρ (blockSt C.fc bc) s → s.rip = L.base + bc.off →
      Inside L (run o k s) ∨
        ∃ m out, run_block p m f bid (vals.map (fun q => VO.val q.1 q.2)) st = some out ∧
          Final VO L C sp0 ent st out (run o k s) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro bid bc ρ vals s hbc hv hr hsp hent hsh hvb hs hrip
    obtain ⟨blk, hb, hck⟩ := hblocks bid bc hbc
    obtain ⟨ex, ρ', n, hpos, hsp', hent', _, hreach, hbound, hrun⟩ :=
      block_exit VO p f fd hf hcode hlen hF hcert o bid bc blk hb hck ρ vals s hv hr hsh hvb hs hrip
    rcases Nat.lt_or_ge k n with hk | hk
    · exact Or.inl (hreach.1 k hk)
    have hsplit : run o k s = run o (k - n) (run o n s) := by
      rw [← run_add, Nat.add_sub_cancel' hk]
    have harr := hreach.2
    cases ex with
    | trapped tc =>
      obtain ⟨h1, h2, off, h3, h4⟩ := harr
      have hstop : run o k s = run o n s := by
        rw [hsplit, run_stop]; rw [h1]; exact fun c => by cases c
      refine Or.inr ⟨1, .Trapped tc, hrun st 0, ?_⟩
      rw [hstop]; exact ⟨h1, h2, off, h3, h4⟩
    | done sh v =>
      obtain ⟨h1, hra, h2, h3, h4, h5, h6⟩ := harr
      have hstop : run o k s = run o n s := by
        rw [hsplit, run_stop]; rw [h1]; exact fun c => by cases c
      refine Or.inr ⟨1, .Ret [VO.val sh v] st, hrun st 0, ?_⟩
      rw [hstop]
      subst h3
      exact ⟨rfl, h1, hra, h2, ⟨v, hbound, rfl, h4⟩, by rw [h5, hsp', hsp], fun r hm => by
        rw [h6 r hm, hent', hent]⟩
    | go t vals' =>
      obtain ⟨bc', h1, h2, h3, h4⟩ := harr
      have := ih (k - n) (by omega) t bc' (blockRho ρ' vals' (run o n s)) vals' (run o n s) h1 rfl
        rfl (by show ρ'.sp0 = sp0; rw [hsp', hsp]) (by show ρ'.ent = ent; rw [hent', hent]) h3
        hbound h4 h2
      rw [hsplit]
      rcases this with h | ⟨m, out, hm, hfin⟩
      · exact Or.inl h
      · cases m with
        | zero => cases hm
        | succ m =>
          refine Or.inr ⟨m + 1 + 1, out, ?_, hfin⟩
          rw [hrun st (m + 1)]; exact hm

/-- Completeness of runs: every finite Core run is reproduced by the machine. -/
theorem blocks_forward (sp0 : Nat) (ent : List Nat) (st : D.St) :
    ∀ (m bid : Nat) (bc : BlockCert) (ρ : Rho) (vals : List (Shape × Nat)) (s : State) (out : Out D),
      lookupNat C.fc.blocks bid = some bc → ρ.var = vals.map Prod.snd → ρ.res = [] →
      ρ.sp0 = sp0 → ρ.ent = ent → vals.map Prod.fst = bc.shapes → (∀ q ∈ vals, q.2 < q.1.bound) →
      Sim L ρ (blockSt C.fc bc) s → s.rip = L.base + bc.off →
      run_block p m f bid (vals.map (fun q => VO.val q.1 q.2)) st = some out →
      ∃ k, Final VO L C sp0 ent st out (run o k s) := by
  intro m
  induction m with
  | zero => intro bid bc ρ vals s out _ _ _ _ _ _ _ _ _ h; cases h
  | succ m ih =>
    intro bid bc ρ vals s out hbc hv hr hsp hent hsh hvb hs hrip h
    obtain ⟨blk, hb, hck⟩ := hblocks bid bc hbc
    obtain ⟨ex, ρ', n, _, hsp', hent', _, hreach, hbound, hrun⟩ :=
      block_exit VO p f fd hf hcode hlen hF hcert o bid bc blk hb hck ρ vals s hv hr hsh hvb hs hrip
    rw [hrun st m] at h
    have harr := hreach.2
    cases ex with
    | trapped tc =>
      injection h with h; subst h
      exact ⟨n, harr⟩
    | done sh v =>
      injection h with h; subst h
      obtain ⟨h1, hra, h2, h3, h4, h5, h6⟩ := harr
      subst h3
      exact ⟨n, rfl, h1, hra, h2, ⟨v, hbound, rfl, h4⟩, by rw [h5, hsp', hsp], fun r hm => by
        rw [h6 r hm, hent', hent]⟩
    | go t vals' =>
      obtain ⟨bc', h1, h2, h3, h4⟩ := harr
      obtain ⟨k, hk⟩ := ih t bc' (blockRho ρ' vals' (run o n s)) vals' (run o n s) out h1 rfl rfl
        (by show ρ'.sp0 = sp0; rw [hsp', hsp]) (by show ρ'.ent = ent; rw [hent', hent]) h3 hbound h4
        h2 h
      exact ⟨n + k, by rw [run_add]; exact hk⟩

end

/-! ## `check_sound` -/

/-- The machine words of an argument: a slice passes its pointer and its length. -/
def wordVals (data : List Region) (sh : Shape) (v : Nat) : List Nat :=
  match sh with
  | .slice => [(data.getD v Region.none).ptr, (data.getD v Region.none).words.length]
  | .unit => []
  | _ => [v]

/-- The state at the call of a function whose code is loaded per `L`. The caller's return
    address is whatever the slot at `rsp` holds (`L.ra`, by `mem.retAddr`), and `ret` from
    that slot leaves the function. `args` are the parameters with their shapes, which are those of
    the declared types: a scalar is a zero-extended value, a slice the index of a region of
    `L.data`. Their words are in the System V argument registers. -/
structure EntryOK {D : Dialect} (V : View D) (L : Layout) (fd : Fun D) (args : List (Shape × Nat))
    (s : State) : Prop where
  running : s.status = .running
  rip : s.rip = L.base
  quiet : s.trace = []
  regs : s.regs.length = 16
  bound : ∀ r, s.reg r < two64
  mem : MemInv L (s.reg 4) s.mem
  slot : s.retSlot = s.reg 4
  arity : args.length = fd.arity
  typed : ∀ blk, fd.blocks.getNat fd.entry = some blk →
    blk.params.map (V.param fd.spec) = args.map (fun q => some q.1)
  canon : ∀ q ∈ args, q.2 < q.1.bound
  passed : ∀ (k r v : Nat), argRegs[k]? = some r →
    (args.flatMap (fun q => wordVals L.data q.1 q.2))[k]? = some v → s.reg r = v

/-- A certificate whose entry shapes pass `paramsOk` has those of the arguments. -/
theorem paramsOk_shapes {D : Dialect} {V : View D} {spec : D.Spec} :
    ∀ (tys : List D.Ty) (shs : List Shape) (args : List (Shape × Nat)),
      paramsOk V spec tys shs = true → tys.map (V.param spec) = args.map (fun q => some q.1) →
      args.map Prod.fst = shs := by
  intro tys
  induction tys with
  | nil =>
    intro shs args hp ha
    cases shs with
    | cons _ _ => cases hp
    | nil =>
      cases args with
      | nil => rfl
      | cons _ _ => cases ha
  | cons t ts ih =>
    intro shs args hp ha
    cases shs with
    | nil => cases hp
    | cons sh shs =>
      cases args with
      | nil => cases ha
      | cons q qs =>
        simp only [paramsOk, Bool.and_eq_true] at hp
        simp only [List.map_cons, List.cons.injEq] at ha
        obtain ⟨h1, h2⟩ := hp
        rw [ha.1] at h1
        rw [List.map_cons, Shape.eq_of_beq h1, ih shs qs h2 ha.2]

def entryRho (data : List Region) (args : List (Shape × Nat)) (s : State) : Rho :=
  ⟨args.map Prod.snd, [], s.regs, s.reg 4, s.regs, data⟩

/-- Parameter names evaluate to the argument words when parameter `i` holds argument `i`. -/
theorem paramWords_vals {ρ : Rho} :
    ∀ (args : List (Shape × Nat)) (j : Nat), (∀ i q, args[i]? = some q → ρ.var.getD (j + i) 0 = q.2) →
      (paramWords j (args.map Prod.fst)).map (eval ρ)
        = args.flatMap (fun q => wordVals ρ.data q.1 q.2) := by
  intro args
  induction args with
  | nil => intro _ _; rfl
  | cons p rest ih =>
    obtain ⟨sh, v⟩ := p
    intro j h
    have hv : eval ρ (.var j) = v := h 0 (sh, v) rfl
    simp only [List.map_cons, paramWords, List.map_append, List.flatMap_cons]
    rw [ih (j + 1) (fun i q hi => by
      rw [show j + 1 + i = j + (i + 1) by omega]; exact h (i + 1) q hi)]
    congr 1
    have e1 : eval ρ (.sptr (.var j)) = (ρ.data.getD v Region.none).ptr := by
      show (ρ.region (eval ρ (.var j))).ptr = _
      rw [hv]; rfl
    have e2 : eval ρ (.slen (.var j)) = (ρ.data.getD v Region.none).words.length := by
      show (ρ.region (eval ρ (.var j))).words.length = _
      rw [hv]; rfl
    cases sh <;> simp only [shWords, wordVals, List.map_cons, List.map_nil, hv, e1, e2]

theorem entry_sim {D : Dialect} {V : View D} {L} {fd : Fun D} {args s} (h : EntryOK V L fd args s) :
    Sim L (entryRho L.data args s) (entrySt (args.map Prod.fst)) s := by
  refine ⟨h.running, ?_, fun r => ?_, h.bound, flagsOK_none _ _, fun _ _ hd => (by cases hd), h.mem,
    h.quiet, rfl, (fun _ c => by cases c), h.slot⟩
  · rw [h.regs]; rfl
  · have e : allRegs = List.range 16 := rfl
    have hw : (paramWords 0 (args.map Prod.fst)).map (eval (entryRho L.data args s))
        = args.flatMap (fun q => wordVals L.data q.1 q.2) := by
      refine paramWords_vals args 0 (fun i q hi => ?_)
      show (args.map Prod.snd).getD (0 + i) 0 = q.2
      rw [Nat.zero_add]; simp [List.getD_eq_getElem?_getD, hi]
    simp only [entrySt, SymSt.reg, e, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases Nat.lt_or_ge r 16 with hr | hr
    · rw [List.getElem?_range hr]
      simp only [Option.map_some, Option.getD_some]
      cases hk : indexOf r (argRegs.take (paramWords 0 (args.map Prod.fst)).length) with
      | some k =>
        have hk' := indexOf_spec hk
        rw [List.getElem?_take] at hk'
        split at hk'
        · next hlt =>
          simp only [List.getElem?_eq_getElem hlt, Option.getD_some]
          refine h.passed k r _ hk' ?_
          rw [← hw, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
        · cases hk'
      | none =>
        cases h4 : Nat.beq r 4 with
        | true => rw [Nat.eq_of_beq_eq_true h4]; exact (Nat.sub_zero _).symm
        | false => cases isCalleeSaved r <;> rfl
    · rw [List.getElem?_eq_none (by simpa using hr)]
      show s.regs.getD r 0 = 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.regs]; exact hr)]; rfl

/-- The certificate check is sound. -/
theorem check_sound {D : Dialect} {V : View D} {L : Layout} (VO : ViewOK V L.data) (p : Prog D)
    (f : FunId) (fd : Fun D) (C : Ctx) (hf : p.funs.get f = some fd) (hcode : C.code = L.code)
    (hF : C.fc.frame = L.F) (h : checkFun V p f C = true) (o : Oracle) (s : State)
    (args : List (Shape × Nat)) (st : D.St) (hs : EntryOK V L fd args s) :
    (∀ k, Inside L (run o k s) ∨
      ∃ m out, run_fun p m f (args.map (fun q => VO.val q.1 q.2)) st = some out ∧
        Final VO L C (s.reg 4) s.regs st out (run o k s)) ∧
    (∀ m out, run_fun p m f (args.map (fun q => VO.val q.1 q.2)) st = some out →
      ∃ k, Final VO L C (s.reg 4) s.regs st out (run o k s)) := by
  unfold checkFun at h
  rw [treeGet_eq, hf] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hlenb, hcert⟩, hentry⟩, hall⟩ := h
  have hlen : C.len = L.code.length := by rw [← hcode]; exact Nat.eq_of_beq_eq_true hlenb
  rw [treeGetNat_eq] at hentry
  cases hbc : lookupNat C.fc.blocks fd.entry with
  | none => rw [hbc] at hentry; cases hentry
  | some bc =>
  cases hblk : fd.blocks.getNat fd.entry with
  | none => rw [hbc, hblk] at hentry; cases hentry
  | some blk =>
  rw [hbc, hblk] at hentry
  simp only [Bool.and_eq_true] at hentry
  obtain ⟨⟨⟨hparams, har⟩, _⟩, hwalk⟩ := hentry
  have hsh := paramsOk_shapes _ _ args hparams (hs.typed blk hblk)
  have hblocks : BlocksOK V C f fd := by
    intro t bc' ht
    have := List.all_eq_true.mp hall _ (lookupNat_mem ht)
    simp only [treeGetNat_eq] at this
    cases hg : fd.blocks.getNat t with
    | none => rw [hg] at this; cases this
    | some blk => rw [hg] at this; exact ⟨blk, rfl, this⟩
  -- run the prologue
  let ρ := entryRho L.data args s
  have hok : ∀ g ∈ ρ.data, g.ok := fun g hg => (hs.mem.data g hg).fits
  have hn : NInv ⟨bc.shapes, [], []⟩ ρ := hsh ▸ names_ok ρ args rfl rfl hs.canon hok
  obtain ⟨n, hreach⟩ := walkTo_sound hcode hlen hF hcert o _ ρ hn.ok bc.off fd.entry
    (paramEnv bc.shapes) (C.len + 1) 0 (entrySt bc.shapes) s hwalk (hsh ▸ entry_sim hs)
    (by rw [hs.rip]; rfl) (Nat.zero_le _)
  have hargs : argVals ρ (paramEnv bc.shapes) = args := hsh ▸ argVals_paramEnv ρ args rfl
  rw [hargs] at hreach
  obtain ⟨bc', h1, h2, h3, h4⟩ := hreach.2
  have hbc' : bc' = bc := by rw [hbc] at h1; injection h1 with h1; exact h1.symm
  subst hbc'
  -- the function is its entry block
  have hfun : ∀ m, run_fun p (m + 1) f (args.map (fun q => VO.val q.1 q.2)) st
      = run_block p (m + 1) f fd.entry (args.map (fun q => VO.val q.1 q.2)) st := by
    intro m
    have hb : Nat.beq (args.map (fun q => VO.val q.1 q.2)).length fd.arity = true := by
      rw [List.length_map, hs.arity]; exact Nat.beq_refl _
    rw [run_fun_succ]
    simp only [hf, hb]
  constructor
  · intro k
    rcases Nat.lt_or_ge k n with hk | hk
    · exact Or.inl (hreach.1 k hk)
    have hsplit : run o k s = run o (k - n) (run o n s) := by
      rw [← run_add, Nat.add_sub_cancel' hk]
    have := blocks_safe VO p f fd hf hcode hlen hF hcert hblocks o (s.reg 4) s.regs st (k - n)
      fd.entry bc' (blockRho ρ args (run o n s)) args (run o n s) hbc rfl rfl rfl rfl h3 hs.canon h4 h2
    rw [hsplit]
    rcases this with h | ⟨m, out, hm, hfin⟩
    · exact Or.inl h
    · cases m with
      | zero => cases hm
      | succ m => exact Or.inr ⟨m + 1, out, by rw [hfun]; exact hm, hfin⟩
  · intro m out hm
    cases m with
    | zero => cases hm
    | succ m =>
      rw [hfun] at hm
      obtain ⟨k, hk⟩ := blocks_forward VO p f fd hf hcode hlen hF hcert hblocks o (s.reg 4) s.regs st
        (m + 1) fd.entry bc' (blockRho ρ args (run o n s)) args (run o n s) out hbc rfl rfl rfl rfl
        h3 hs.canon h4 h2 hm
      exact ⟨n + k, by rw [run_add]; exact hk⟩

/-- `check_sound` for Core0, for regions whose words the arrays `arr` hold. -/
theorem check_sound_core (Wo : Pcb.Oracle) (X : Exts) (p : Prog (CoreD Wo X)) (f : FunId)
    (fd : Fun (CoreD Wo X)) (L : Layout) (C : Ctx) (arr : Nat → ValRadix)
    (harr : ∀ r, Rep (arr r) (L.data.getD r Region.none).words) (hf : p.funs.get f = some fd)
    (hcode : C.code = L.code) (hF : C.fc.frame = L.F)
    (h : checkFun (coreView Wo X) p f C = true) (o : Oracle) (s : State)
    (args : List (Shape × Nat)) (st : CoreTrace) (hs : EntryOK (coreView Wo X) L fd args s) :
    (∀ k, Inside L (run o k s) ∨
      ∃ m out, run_fun p m f (args.map (fun q => coreVal arr q.1 q.2)) st = some out ∧
        Final (coreViewOK Wo X L.data arr harr) L C (s.reg 4) s.regs st out (run o k s)) ∧
    (∀ m out, run_fun p m f (args.map (fun q => coreVal arr q.1 q.2)) st = some out →
      ∃ k, Final (coreViewOK Wo X L.data arr harr) L C (s.reg 4) s.regs st out (run o k s)) :=
  check_sound (coreViewOK Wo X L.data arr harr) p f fd C hf hcode hF h o s args st hs

end X64.Chk
