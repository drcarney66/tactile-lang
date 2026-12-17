/-
  pcb/lean/Trans.lean
  Tactile Core Calculus (L2 `pcb`): Transitivity of Backward Refinement (`refines_trans`)
  over Joint `Rel.then` and Canonical Dialect-Skipping Composition.:


  - `safe_req_mid` & `safe_req_mid_of_nonstuck`: propagates `safe_req` from source `p` to
    intermediate program `q` via `out_stuck_reflect` / `out_nonstuck` and `init_req`.
  - `refines_trans` & `refines_trans_nonstuck`: full machine-checked proof that
      `refines_bwd p q x → refines_bwd q r y → refines_bwd p r (x.then y)`
    under `x.out_stuck_reflect` (or `x.out_nonstuck`) and `y.init_req q`.
  - `LawfulRel`: bundled certificate relation carrying `out_stuck_reflect`, `out_nonstuck`,
    and `init_req`, closed under `Rel.then`, `Rel.frame`, `Rel.ofRepr`, and `iface_rel`.
  - `refines_trans_canonical` & `refines_prog_trans_canonical`: composing consecutive
    `iface_rel` / `iface_rel_prog` steps across an intermediate dialect `B` (`[Composes B]`)
    directly into `iface_rel` / `iface_rel_prog` between `A` and `C`.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Refine

namespace Pcb
noncomputable section

/-! ## 1. Propagating `safe_req` to the Intermediate Program -/

/-- Propagate `safe_req` from source `p` to intermediate program `q` using `x.out_nonstuck`
    and `y.init_req q`. -/
theorem safe_req_mid_of_nonstuck {A B C : Dialect}
    [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B}
    {x : Rel A B} {y : Rel B C}
    (hPQ : refines_bwd p q x)
    (hxNon : x.out_nonstuck)
    (hyReq : y.init_req q)
    {f : FunId} {a : List A.Val} {s : A.St}
    {b : List B.Val} {t : B.St} {c : List C.Val} {u : C.St}
    (hxInit : x.init f a s b t)
    (hyInit : y.init (x.funs f) b t c u)
    (hSafeP : safe_req p f a s) :
    safe_req q (x.funs f) b t := by
  have hReqQ : progReq q (x.funs f) b t :=
    hyReq (x.funs f) b t c u hyInit
  have hNotStuckQ : ∀ k : Nat, run_fun q k (x.funs f) b t ≠ some .Stuck := by
    intro k hStuckQ
    rcases refines_bwd_run hPQ hxInit hSafeP hStuckQ with ⟨m, o1, hRunP, hxOut⟩
    have hNotStuckP : run_fun p m f a s ≠ some .Stuck := safe_req_not_stuck hSafeP m
    have ho1Not : o1 ≠ .Stuck := by
      intro hEq; subst hEq; exact hNotStuckP hRunP
    exact hxNon f a s b t o1 .Stuck ho1Not hxOut rfl
  have hSubQ : ∀ k : Nat, subcalls_req_upto q k (x.funs f) b t :=
    refines_bwd_subcalls hPQ hxInit hSafeP hReqQ
  exact (safe_req_iff q (x.funs f) b t).mpr ⟨hReqQ, hNotStuckQ, hSubQ⟩

/-- Propagate `safe_req` from source `p` to intermediate program `q` using `x.out_stuck_reflect`
    and `y.init_req q`. -/
theorem safe_req_mid {A B C : Dialect}
    [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B}
    {x : Rel A B} {y : Rel B C}
    (hPQ : refines_bwd p q x)
    (hxStuck : x.out_stuck_reflect)
    (hyReq : y.init_req q)
    {f : FunId} {a : List A.Val} {s : A.St}
    {b : List B.Val} {t : B.St} {c : List C.Val} {u : C.St}
    (hxInit : x.init f a s b t)
    (hyInit : y.init (x.funs f) b t c u)
    (hSafeP : safe_req p f a s) :
    safe_req q (x.funs f) b t :=
  safe_req_mid_of_nonstuck hPQ
    ((Rel.out_nonstuck_iff_stuck_reflect x).mpr hxStuck)
    hyReq hxInit hyInit hSafeP

/-! ## 2. Transitivity of Backward Refinement (`refines_trans`) -/

/-- **`refines_trans`**:
    Backward refinement composes transitively over `Rel.then`, propagating `safe_req`
    from `p` to the intermediate program `q` via `x.out_stuck_reflect` and `y.init_req q`. -/
theorem refines_trans {A B C : Dialect}
    [DialectReq A] [DialectReq B] [DialectReq C]
    {p : Prog A} {q : Prog B} {r : Prog C}
    {x : Rel A B} {y : Rel B C}
    (hPQ : refines_bwd p q x)
    (hQR : refines_bwd q r y)
    (hxStuck : x.out_stuck_reflect)
    (hyReq : y.init_req q) :
    refines_bwd p r (x.then y) := by
  intro f a s c u ⟨b, t, hxInit, hyInit⟩ hSafeP
  have hSafeQ : safe_req q (x.funs f) b t :=
    safe_req_mid hPQ hxStuck hyReq hxInit hyInit hSafeP
  refine ⟨?_, ?_⟩
  · intro hReqR n
    exact refines_bwd_subcalls hQR hyInit hSafeQ hReqR n
  · intro n o3 hRunR
    rcases refines_bwd_run hQR hyInit hSafeQ hRunR with ⟨m2, o2, hRunQ, hyOut⟩
    rcases refines_bwd_run hPQ hxInit hSafeP hRunQ with ⟨m1, o1, hRunP, hxOut⟩
    exact ⟨m1, o1, hRunP, ⟨b, t, o2, hxOut, hyOut⟩⟩

/-- Variant of `refines_trans` phrased directly over `x.out_nonstuck`. -/
theorem refines_trans_nonstuck {A B C : Dialect}
    [DialectReq A] [DialectReq B] [DialectReq C]
    {p : Prog A} {q : Prog B} {r : Prog C}
    {x : Rel A B} {y : Rel B C}
    (hPQ : refines_bwd p q x)
    (hQR : refines_bwd q r y)
    (hxNon : x.out_nonstuck)
    (hyReq : y.init_req q) :
    refines_bwd p r (x.then y) :=
  refines_trans hPQ hQR ((Rel.out_nonstuck_iff_stuck_reflect x).mp hxNon) hyReq

/-! ## 3. Bundled `LawfulRel` & Canonical `Composes` Chain Lemmas -/

/-- A refinement relation `r: Rel A B` equipped with all three `pcb` laws relative to `p`:
    `out_stuck_reflect`, `out_nonstuck`, and `init_req p`. -/
structure LawfulRel {A B : Dialect} [DialectReq A] (p : Prog A) (r : Rel A B) : Prop where
  stuck_reflect : r.out_stuck_reflect
  nonstuck      : r.out_nonstuck
  req           : r.init_req p

theorem LawfulRel.then {A B C : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {x : Rel A B} {y : Rel B C}
    (hx : LawfulRel p x) (hy : LawfulRel q y) :
    LawfulRel p (x.then y) :=
  { stuck_reflect := Rel.then_out_stuck_reflect hx.stuck_reflect hy.stuck_reflect
    nonstuck      := Rel.then_out_nonstuck hx.nonstuck hy.nonstuck
    req           := Rel.then_init_req y hx.req }

theorem LawfulRel.frame {A B : Dialect} [DialectReq A]
    {p : Prog A} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (outFrame : FunId → List A.Val → A.St → List B.Val → B.St → Out A → Out B → Prop)
    (hr : LawfulRel p r) :
    LawfulRel p (r.frame initFrame outFrame) :=
  { stuck_reflect := Rel.frame_out_stuck_reflect initFrame outFrame hr.stuck_reflect
    nonstuck      := Rel.frame_out_nonstuck initFrame outFrame hr.nonstuck
    req           := Rel.frame_init_req initFrame outFrame hr.req }

theorem LawfulRel.retFrame {A B : Dialect} [DialectReq A]
    {p : Prog A} {r : Rel A B}
    (initFrame : FunId → List A.Val → A.St → List B.Val → B.St → Prop)
    (retPred : FunId → List A.Val → A.St → List B.Val → B.St →
               List A.Val → A.St → List B.Val → B.St → Prop)
    (hr : LawfulRel p r) :
    LawfulRel p (r.retFrame initFrame retPred) :=
  { stuck_reflect := Rel.retFrame_out_stuck_reflect initFrame retPred hr.stuck_reflect
    nonstuck      := Rel.retFrame_out_nonstuck initFrame retPred hr.nonstuck
    req           := Rel.retFrame_init_req initFrame retPred hr.req }

theorem LawfulRel.ofRepr {A B : Dialect} [DialectReq A]
    (p : Prog A)
    (funs : FunId → FunId)
    (valRepr : A.Val → B.Val → B.St → Prop)
    (stRepr : A.St → B.St → Prop)
    (allowExhaust : Bool := false) :
    LawfulRel p (Rel.ofRepr funs (progReq p) valRepr stRepr allowExhaust) :=
  { stuck_reflect := Rel.ofRepr_out_stuck_reflect funs (progReq p) valRepr stRepr allowExhaust
    nonstuck      := Rel.ofRepr_out_nonstuck funs (progReq p) valRepr stRepr allowExhaust
    req           := Rel.ofRepr_init_req p funs valRepr stRepr allowExhaust }

theorem LawfulRel.id {A : Dialect} [DialectReq A] (p : Prog A) :
    LawfulRel p (Rel.id p) :=
  { stuck_reflect := Rel.id_out_stuck_reflect p
    nonstuck      := Rel.id_out_nonstuck p
    req           := Rel.id_init_req p }

theorem LawfulRel.iface_rel {A B : Dialect} [bA : DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {i : MachIface}
    (hAll : ∀ f fa, p.funs.get f = some fa → bA.specMatchesIface fa i) :
    LawfulRel p (iface_rel (A := A) (B := B) i) :=
  { stuck_reflect := iface_rel_out_stuck_reflect i
    nonstuck      := iface_rel_out_nonstuck i
    req           := iface_rel_init_req hAll }

theorem LawfulRel.iface_rel_prog {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs) :
    LawfulRel p (iface_rel_prog (A := A) (B := B) ifaces) :=
  { stuck_reflect := iface_rel_prog_out_stuck_reflect ifaces
    nonstuck      := iface_rel_prog_out_nonstuck ifaces
    req           := iface_rel_prog_init_req hCover }

theorem LawfulRel.iface_rel_exported {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs) :
    LawfulRel p (iface_rel_exported (A := A) (B := B) ifaces) :=
  { stuck_reflect := iface_rel_exported_out_stuck_reflect ifaces
    nonstuck      := iface_rel_exported_out_nonstuck ifaces
    req           := iface_rel_exported_init_req hCover }

theorem LawfulRel.refines_trans {A B C : Dialect}
    [DialectReq A] [DialectReq B] [DialectReq C]
    {p : Prog A} {q : Prog B} {r : Prog C}
    {x : Rel A B} {y : Rel B C}
    (hx : LawfulRel p x) (hy : LawfulRel q y)
    (hPQ : refines_bwd p q x) (hQR : refines_bwd q r y) :
    refines_bwd p r (x.then y) :=
  Pcb.refines_trans hPQ hQR hx.stuck_reflect hy.req

/-- Compose two single-interface `iface_rel i` refinements across an intermediate dialect `B`
    (`[Composes B]`) directly into `refines_bwd p r (iface_rel i)` (`compose_canonical`). -/
theorem refines_trans_canonical {A B C : Dialect}
    [DialectBoundary A] [bB : DialectBoundary B] [DialectBoundary C] [Composes B]
    {p : Prog A} {q : Prog B} {r : Prog C} {i : MachIface}
    (hqMatch : ∀ f fb, q.funs.get f = some fb → bB.specMatchesIface fb i)
    (hPQ : refines_bwd p q (iface_rel (A := A) (B := B) i))
    (hQR : refines_bwd q r (iface_rel (A := B) (B := C) i)) :
    refines_bwd p r (iface_rel (A := A) (B := C) i) := by
  have hComp : refines_bwd p r
      ((iface_rel (A := A) (B := B) i).then (iface_rel (A := B) (B := C) i)) :=
    refines_trans hPQ hQR
      (iface_rel_out_stuck_reflect (A := A) (B := B) i)
      (iface_rel_init_req (A := B) (B := C) hqMatch)
  exact refines_bwd_of_implies (Composes.compose_canonical (D := B) i) hComp

theorem iface_rel_prog_compose_implies {A B C : Dialect}
    [DialectBoundary A] [DialectBoundary B] [DialectBoundary C] [Composes B]
    (ifaces : Tree FunId MachIface) :
    ((iface_rel_prog (A := A) (B := B) ifaces).then
      (iface_rel_prog (A := B) (B := C) ifaces)).implies
      (iface_rel_prog (A := A) (B := C) ifaces) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro f a s c u ⟨fi, hIf, hInitAC⟩
    have hCan := Composes.compose_canonical (D := B) (A := A) (B := C) fi
    rcases hCan.2.1 f a s c u hInitAC with ⟨b, t, hInitAB, hInitBC⟩
    exact ⟨b, t, ⟨fi, hIf, hInitAB⟩, ⟨fi, hIf, hInitBC⟩⟩
  · intro f a s c u oA oC ⟨b, t, oB, hOutAB, hOutBC⟩
    dsimp only [iface_rel_prog] at hOutAB hOutBC ⊢
    cases hIf : ifaces.get f with
    | none =>
      rw [hIf] at hOutAB hOutBC
      exact ⟨hOutAB.1, hOutBC.2⟩
    | some fi =>
      rw [hIf] at hOutAB hOutBC
      have hCan := Composes.compose_canonical (D := B) (A := A) (B := C) fi
      exact hCan.2.2 f a s c u oA oC ⟨b, t, oB, hOutAB, hOutBC⟩

/-- Compose two linked program certificates (`iface_rel_prog ifaces`) across an intermediate
    dialect `B` (`[Composes B]`) directly into `refines_bwd p r (iface_rel_prog ifaces)`. -/
theorem refines_prog_trans_canonical {A B C : Dialect}
    [DialectBoundary A] [DialectBoundary B] [DialectBoundary C] [Composes B]
    {p : Prog A} {q : Prog B} {r : Prog C}
    {ifaces : Tree FunId MachIface}
    (hyReq : (iface_rel_prog (A := B) (B := C) ifaces).init_req q)
    (hPQ : refines_bwd p q (iface_rel_prog (A := A) (B := B) ifaces))
    (hQR : refines_bwd q r (iface_rel_prog (A := B) (B := C) ifaces)) :
    refines_bwd p r (iface_rel_prog (A := A) (B := C) ifaces) :=
  refines_bwd_of_implies
    (iface_rel_prog_compose_implies ifaces)
    (refines_trans hPQ hQR (iface_rel_prog_out_stuck_reflect ifaces) hyReq)

theorem iface_rel_exported_compose_implies {A B C : Dialect}
    [DialectBoundary A] [DialectBoundary B] [DialectBoundary C] [Composes B]
    (ifaces : Tree FunId MachIface) :
    ((iface_rel_exported (A := A) (B := B) ifaces).then
      (iface_rel_exported (A := B) (B := C) ifaces)).implies
      (iface_rel_exported (A := A) (B := C) ifaces) := by
  refine ⟨fun _ => rfl, ?_, (iface_rel_prog_compose_implies (A := A) (B := B) (C := C) ifaces).2.2⟩
  intro f a s c u ⟨fi, hIf, hExp, hAbi, hInitAC⟩
  have hCan := Composes.compose_canonical (D := B) (A := A) (B := C) fi
  rcases hCan.2.1 f a s c u hInitAC with ⟨b, t, hInitAB, hInitBC⟩
  exact ⟨b, t, ⟨fi, hIf, hExp, hAbi, hInitAB⟩, ⟨fi, hIf, hExp, hAbi, hInitBC⟩⟩

/-- Compose two exported-boundary program certificates (`iface_rel_exported ifaces`) across
    an intermediate dialect `B` (`[Composes B]`) directly into `refines_bwd p r (iface_rel_exported ifaces)`. -/
theorem refines_exported_trans_canonical {A B C : Dialect}
    [DialectBoundary A] [DialectBoundary B] [DialectBoundary C] [Composes B]
    {p : Prog A} {q : Prog B} {r : Prog C}
    {ifaces : Tree FunId MachIface}
    (hyReq : (iface_rel_exported (A := B) (B := C) ifaces).init_req q)
    (hPQ : refines_bwd p q (iface_rel_exported (A := A) (B := B) ifaces))
    (hQR : refines_bwd q r (iface_rel_exported (A := B) (B := C) ifaces)) :
    refines_bwd p r (iface_rel_exported (A := A) (B := C) ifaces) :=
  refines_bwd_of_implies
    (iface_rel_exported_compose_implies ifaces)
    (refines_trans hPQ hQR (iface_rel_exported_out_stuck_reflect ifaces) hyReq)

end
end Pcb
