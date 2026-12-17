/-
  pcb/lean/Refine.lean
  Tactile Core Calculus (L2 `pcb`): Backward Refinement (`refines_bwd`, `refines_upto`),
  Per-Function Refinement (`fun_refines_upto`, `calls_refine`), and Modular Linking
  (`refines_link` & internal `Abi` elimination at exported boundaries).:


  - `refines_at_upto`, `refines_upto`, `refines_bwd` and `refines_bwd_iff_forall_upto`.
  - Monotonicity along `Rel.implies` (`refines_bwd_of_implies`, `refines_upto_of_implies`)
    and reflexivity (`refines_refl`).
  - `calls_refine` (callee refinement strictly below fuel `n`) and `fun_refines_upto`.
  - `FunCert`, `certs_cover`, `iface_rel_prog`, `iface_rel_exported` (with `out_stuck_reflect`,
    `out_nonstuck`, and `init_req` proved).
  - `refines_link` & `refines_link_exported`: composing per-function certificates over one
    `MachIface` table by fuel induction and eliminating internal `Abi` conventions at
    exported boundaries.

  Zero nested inductives, zero `sorry`, zero `axiom`, zero `Classical`, zero `partial`/`unsafe`.
-/

import pcb.lean.Safe

namespace Pcb
noncomputable section

/-! ## 1. Backward Refinement (`refines_upto` & `refines_bwd`) -/

/-- Backward refinement at a single function `f` up to target fuel `n`:
    from jointly related `(a, s)` and `(b, t)` where `p` is requirement-safe at `(f, a, s)`,
    1. target sub-calls reached within `n` steps respect `q`'s requirements (once `q`'s root
       entry requirement holds), and
    2. every finished target run of fuel `k ≤ n` is matched by a finished source run with
       jointly related outcomes `r.out f a s b t o1 o`. -/
def refines_at_upto {A B : Dialect} [DialectReq A] [DialectReq B]
    (p : Prog A) (q : Prog B) (r : Rel A B) (f : FunId) (n : Nat) : Prop :=
  ∀ (a : List A.Val) (s : A.St) (b : List B.Val) (t : B.St),
    r.init f a s b t →
    safe_req p f a s →
    (progReq q (r.funs f) b t → subcalls_req_upto q n (r.funs f) b t) ∧
    ∀ (k : Nat), k ≤ n → ∀ (o : Out B),
      run_fun q k (r.funs f) b t = some o →
      ∃ (m : Nat) (o1 : Out A),
        run_fun p m f a s = some o1 ∧ r.out f a s b t o1 o

/-- **`refines_upto`**:
    Whole-program backward refinement for target runs of fuel at most `n`. -/
def refines_upto {A B : Dialect} [DialectReq A] [DialectReq B]
    (p : Prog A) (q : Prog B) (r : Rel A B) (n : Nat) : Prop :=
  ∀ f : FunId, refines_at_upto p q r f n

/-- **`refines_bwd`**:
    Whole-program backward refinement across all target fuel bounds. -/
def refines_bwd {A B : Dialect} [DialectReq A] [DialectReq B]
    (p : Prog A) (q : Prog B) (r : Rel A B) : Prop :=
  ∀ (f : FunId) (a : List A.Val) (s : A.St) (b : List B.Val) (t : B.St),
    r.init f a s b t →
    safe_req p f a s →
    (progReq q (r.funs f) b t → ∀ n : Nat, subcalls_req_upto q n (r.funs f) b t) ∧
    ∀ (n : Nat) (o : Out B),
      run_fun q n (r.funs f) b t = some o →
      ∃ (m : Nat) (o1 : Out A),
        run_fun p m f a s = some o1 ∧ r.out f a s b t o1 o

/-- Direct outcome backward-simulation projection matching the specification. -/
theorem refines_bwd_run {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r : Rel A B}
    (hRef : refines_bwd p q r)
    {f : FunId} {a : List A.Val} {s : A.St} {b : List B.Val} {t : B.St}
    {n : Nat} {o : Out B}
    (hInit : r.init f a s b t)
    (hSafe : safe_req p f a s)
    (hRun : run_fun q n (r.funs f) b t = some o) :
    ∃ (m : Nat) (o1 : Out A),
      run_fun p m f a s = some o1 ∧ r.out f a s b t o1 o :=
  (hRef f a s b t hInit hSafe).2 n o hRun

theorem refines_bwd_subcalls {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r : Rel A B}
    (hRef : refines_bwd p q r)
    {f : FunId} {a : List A.Val} {s : A.St} {b : List B.Val} {t : B.St}
    (hInit : r.init f a s b t)
    (hSafe : safe_req p f a s)
    (hReqQ : progReq q (r.funs f) b t)
    (n : Nat) :
    subcalls_req_upto q n (r.funs f) b t :=
  (hRef f a s b t hInit hSafe).1 hReqQ n

/-- Exact equivalence between `refines_bwd` and `∀ n, refines_upto`. -/
theorem refines_bwd_iff_forall_upto {A B : Dialect} [DialectReq A] [DialectReq B]
    (p : Prog A) (q : Prog B) (r : Rel A B) :
    refines_bwd p q r ↔ ∀ n : Nat, refines_upto p q r n := by
  constructor
  · intro hBwd n f a s b t hInit hSafe
    have ⟨hSub, hOut⟩ := hBwd f a s b t hInit hSafe
    exact ⟨fun hReqQ => hSub hReqQ n, fun k _ o hRun => hOut k o hRun⟩
  · intro hUpto f a s b t hInit hSafe
    refine ⟨fun hReqQ n => (hUpto n f a s b t hInit hSafe).1 hReqQ, ?_⟩
    intro n o hRun
    exact (hUpto n f a s b t hInit hSafe).2 n (Nat.le_refl n) o hRun

theorem refines_at_upto_anti {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r : Rel A B} {f : FunId} {n1 n2 : Nat}
    (hle : n1 ≤ n2) (h : refines_at_upto p q r f n2) :
    refines_at_upto p q r f n1 := by
  intro a s b t hInit hSafe
  have ⟨hSub, hOut⟩ := h a s b t hInit hSafe
  refine ⟨fun hReqQ => subcalls_req_upto_anti q hle (r.funs f) b t (hSub hReqQ), ?_⟩
  intro k hkn1 o hRun
  exact hOut k (Nat.le_trans hkn1 hle) o hRun

theorem refines_upto_anti {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r : Rel A B} {n1 n2 : Nat}
    (hle : n1 ≤ n2) (h : refines_upto p q r n2) :
    refines_upto p q r n1 :=
  fun f => refines_at_upto_anti hle (h f)

/-! ## 2. Consequence (`Rel.implies`) & Reflexivity (`refines_refl`) -/

theorem refines_at_upto_of_implies {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r1 r2 : Rel A B} {f : FunId} {n : Nat}
    (hImp : r1.implies r2) (hRef : refines_at_upto p q r1 f n) :
    refines_at_upto p q r2 f n := by
  rcases hImp with ⟨hFuns, hInitImp, hOutImp⟩
  intro a s b t hInit2 hSafe
  have hInit1 : r1.init f a s b t := hInitImp f a s b t hInit2
  have ⟨hSub1, hOut1⟩ := hRef a s b t hInit1 hSafe
  refine ⟨?_, ?_⟩
  · rw [← hFuns f]
    exact hSub1
  · intro k hkn o hRun
    rw [← hFuns f] at hRun
    rcases hOut1 k hkn o hRun with ⟨m, o1, hRunP, hRelOut1⟩
    exact ⟨m, o1, hRunP, hOutImp f a s b t o1 o hRelOut1⟩

theorem refines_upto_of_implies {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r1 r2 : Rel A B} {n : Nat}
    (hImp : r1.implies r2) (hRef : refines_upto p q r1 n) :
    refines_upto p q r2 n :=
  fun f => refines_at_upto_of_implies hImp (hRef f)

theorem refines_bwd_of_implies {A B : Dialect} [DialectReq A] [DialectReq B]
    {p : Prog A} {q : Prog B} {r1 r2 : Rel A B}
    (hImp : r1.implies r2) (hRef : refines_bwd p q r1) :
    refines_bwd p q r2 := by
  rw [refines_bwd_iff_forall_upto] at hRef ⊢
  exact fun n => refines_upto_of_implies hImp (hRef n)

/-- Reflexivity of `refines_bwd` under `Rel.id p`. -/
theorem refines_refl {A : Dialect} [DialectReq A] (p : Prog A) :
    refines_bwd p p (Rel.id p) := by
  intro f a s b t ⟨_, hStEq, hArgsEq⟩ hSafe
  have hAB : a = b := (ListRel2.eq_iff a b).mp hArgsEq
  subst hAB; subst hStEq
  refine ⟨fun _ n => safe_req_subcalls hSafe n, ?_⟩
  intro n o hRun
  refine ⟨n, o, hRun, ?_⟩
  dsimp [Rel.id, Rel.ofRepr]
  cases o with
  | Stuck => trivial
  | Trapped _ => rfl
  | Exhausted => trivial
  | Ret rA s' => exact ⟨rfl, ListRel2.refl (fun _ => rfl) rA⟩

/-! ## 3. Per-Function Refinement (`calls_refine`, `fun_refines_upto`) & `refines_link` -/

/-- Whether a block contains any indirect call instruction (`Inst.CallInd`). -/
def instsHaveCallInd {D : Dialect} : List (Inst D × List D.Ty) → Bool
  | [] => false
  | (.CallInd _ _, _) :: _ => true
  | _ :: rest => instsHaveCallInd rest

def funHasCallInd {D : Dialect} (fd : Fun D) : Bool :=
  fd.blocks.any (fun _ blk => instsHaveCallInd blk.body)

/-- **`calls_refine`**:
    Every callee `(g, gi)` in `callees` matches its specification in `p` and `q` and
    refines between `p` and `q` under `iface_rel gi` at all fuel bounds strictly below `n` (`k < n`). -/
def calls_refine {A B : Dialect} [bA : DialectBoundary A] [bB : DialectBoundary B]
    (p : Prog A) (q : Prog B) (callees : Tree FunId MachIface) (n : Nat) : Prop :=
  ∀ (g : FunId) (gi : MachIface),
    callees.get g = some gi →
    (∀ ga, p.funs.get g = some ga → bA.specMatchesIface ga gi) ∧
    (∀ gb, q.funs.get g = some gb → bB.specMatchesIface gb gi) ∧
    ∀ k : Nat, k < n →
      refines_at_upto p q (iface_rel (A := A) (B := B) gi) g k

theorem calls_refine_anti {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B} {callees : Tree FunId MachIface} {n1 n2 : Nat}
    (hle : n1 ≤ n2) (h : calls_refine p q callees n2) :
    calls_refine p q callees n1 := by
  intro g gi hGet
  rcases h g gi hGet with ⟨hMA, hMB, hRef⟩
  exact ⟨hMA, hMB, fun k hk1 => hRef k (Nat.lt_of_lt_of_le hk1 hle)⟩

/-- **`fun_refines_upto`**:
    Per-function refinement up to fuel `n`, abstracting over all linking programs `(p, q)`
    that map `fid` to `fa` and `r.funs fid` to `fb`, share `externs`, and satisfy
    `calls_refine p q callees n` (plus full function-table coverage in `callees` only when
    `fb` executes indirect `CallInd` calls). -/
def fun_refines_upto {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (fa : Fun A) (fb : Fun B) (callees : Tree FunId MachIface)
    (r : Rel A B) (n : Nat) : Prop :=
  ∀ (p : Prog A) (q : Prog B) (fid : FunId),
    p.funs.get fid = some fa →
    q.funs.get (r.funs fid) = some fb →
    p.externs = q.externs →
    calls_refine p q callees n →
    (funHasCallInd fb = true →
      ∀ g ga, p.funs.get g = some ga → ∃ gi, callees.get g = some gi) →
    refines_at_upto p q r fid n

/-- Per-function certificate record consumed by `refines_link`. -/
structure FunCert (A B : Dialect) [bA : DialectBoundary A] [bB : DialectBoundary B] : Type where
  fa          : Fun A
  fb          : Fun B
  iface       : MachIface
  callees     : Tree FunId MachIface
  src_matches : bA.specMatchesIface fa iface
  tgt_matches : bB.specMatchesIface fb iface
  sound       : ∀ n : Nat, fun_refines_upto fa fb callees (iface_rel (A := A) (B := B) iface) n

/-- Coverage and interface agreement predicate for `refines_link`:
    every function in `p` has a checked certificate in `certs` matching `q` and `ifaces`,
    every entry in `ifaces` belongs to `p`, and each certificate's local `callees` map
    agrees with `ifaces` (covering `ifaces` when `fb` uses `CallInd`). -/
def certs_cover {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (p : Prog A) (q : Prog B)
    (ifaces : Tree FunId MachIface)
    (certs : Tree FunId (FunCert A B)) : Prop :=
  p.externs = q.externs ∧
  (∀ f fi, ifaces.get f = some fi → ∃ fa, p.funs.get f = some fa) ∧
  (∀ f fa, p.funs.get f = some fa →
    ∃ cert : FunCert A B,
      certs.get f = some cert ∧
      cert.fa = fa ∧
      q.funs.get f = some cert.fb ∧
      ifaces.get f = some cert.iface ∧
      (∀ g gi, cert.callees.get g = some gi → ifaces.get g = some gi) ∧
      (funHasCallInd cert.fb = true →
        ∀ g fi, ifaces.get g = some fi → cert.callees.get g = some fi))

/-- Linked program-wide interface relation over an interface table `ifaces`. -/
def iface_rel_prog {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) : Rel A B where
  funs := fun f => f
  init := fun f a s b t =>
    ∃ fi : MachIface,
      ifaces.get f = some fi ∧
      (iface_rel (A := A) (B := B) fi).init f a s b t
  out := fun f a s b t oA oB =>
    match ifaces.get f with
    | some fi => (iface_rel (A := A) (B := B) fi).out f a s b t oA oB
    | none => oA = .Stuck ∧ oB = .Stuck

theorem iface_rel_prog_out_stuck_reflect {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) :
    (iface_rel_prog (A := A) (B := B) ifaces).out_stuck_reflect := by
  intro f a s b t o1 hOut
  dsimp only [iface_rel_prog] at hOut
  cases hIf : ifaces.get f with
  | some fi =>
    rw [hIf] at hOut
    exact iface_rel_out_stuck_reflect fi f a s b t o1 hOut
  | none =>
    rw [hIf] at hOut
    exact hOut.1

theorem iface_rel_prog_out_nonstuck {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) :
    (iface_rel_prog (A := A) (B := B) ifaces).out_nonstuck :=
  (Rel.out_nonstuck_iff_stuck_reflect _).mpr (iface_rel_prog_out_stuck_reflect ifaces)

theorem iface_rel_prog_init_req {A B : Dialect}
    [bA : DialectBoundary A] [bB : DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs) :
    (iface_rel_prog (A := A) (B := B) ifaces).init_req p := by
  intro f a s b t ⟨fi, hIf, hInit⟩
  unfold progReq
  cases hGetF : p.funs.get f with
  | none => trivial
  | some fa =>
    rcases hCover.2.2 f fa hGetF with ⟨cert, _, hCertFa, _, hCertIf, _⟩
    subst hCertFa
    rw [hIf] at hCertIf
    injection hCertIf with hEqFi
    subst hEqFi
    exact iface_rel_fun_init_req (B := B) cert.src_matches a s b t hInit

/-- Exported-boundary interface relation:
    Restricts program entry points to exported functions (`fi.exported = true`) using the
    canonical platform ABI (`fi.abiId = 0`), composing away all internal `Abi` predicates. -/
def iface_rel_exported {A B : Dialect} [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) : Rel A B where
  funs := fun f => f
  init := fun f a s b t =>
    ∃ fi : MachIface,
      ifaces.get f = some fi ∧
      fi.exported = true ∧
      fi.abiId = 0 ∧
      (iface_rel (A := A) (B := B) fi).init f a s b t
  out := (iface_rel_prog (A := A) (B := B) ifaces).out

theorem iface_rel_prog_implies_exported {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) :
    (iface_rel_prog (A := A) (B := B) ifaces).implies
      (iface_rel_exported (A := A) (B := B) ifaces) := by
  refine ⟨fun _ => rfl, ?_, fun _ _ _ _ _ _ _ h => h⟩
  intro f a s b t ⟨fi, hIf, _, _, hInit⟩
  exact ⟨fi, hIf, hInit⟩

theorem iface_rel_exported_out_stuck_reflect {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) :
    (iface_rel_exported (A := A) (B := B) ifaces).out_stuck_reflect :=
  iface_rel_prog_out_stuck_reflect ifaces

theorem iface_rel_exported_out_nonstuck {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (ifaces : Tree FunId MachIface) :
    (iface_rel_exported (A := A) (B := B) ifaces).out_nonstuck :=
  iface_rel_prog_out_nonstuck ifaces

theorem iface_rel_exported_init_req {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs) :
    (iface_rel_exported (A := A) (B := B) ifaces).init_req p := by
  intro f a s b t ⟨fi, hIf, _, _, hInit⟩
  exact iface_rel_prog_init_req hCover f a s b t ⟨fi, hIf, hInit⟩

private theorem certs_cover_matches {A B : Dialect}
    [bA : DialectBoundary A] [bB : DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs)
    {g : FunId} {gi : MachIface} (hIf : ifaces.get g = some gi) :
    (∀ ga, p.funs.get g = some ga → bA.specMatchesIface ga gi) ∧
    (∀ gb, q.funs.get g = some gb → bB.specMatchesIface gb gi) := by
  rcases hCover.2.1 g gi hIf with ⟨ga0, hGetGa0⟩
  rcases hCover.2.2 g ga0 hGetGa0 with ⟨gCert, _, hCertFa, hGetGb0, hCertIf, _⟩
  subst hCertFa
  rw [hIf] at hCertIf
  injection hCertIf with hEqGi
  subst hEqGi
  refine ⟨?_, ?_⟩
  · intro ga hGa
    rw [hGetGa0] at hGa
    injection hGa with hEqGa
    subst hEqGa
    exact gCert.src_matches
  · intro gb hGb
    rw [hGetGb0] at hGb
    injection hGb with hEqGb
    subst hEqGb
    exact gCert.tgt_matches

/-- Bounded fuel-induction core of `refines_link` (pure `Nat.rec`, zero `WellFounded`). -/
private theorem refines_link_upto_bound {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    {p : Prog A} {q : Prog B}
    {ifaces : Tree FunId MachIface} {certs : Tree FunId (FunCert A B)}
    (hCover : certs_cover p q ifaces certs) :
    ∀ (bound n : Nat), n ≤ bound →
      ∀ (f : FunId) (fi : MachIface),
        ifaces.get f = some fi →
        refines_at_upto p q (iface_rel (A := A) (B := B) fi) f n
  | 0, n, hle, f, fi, hIf => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hle
    subst hn0
    rcases hCover.2.1 f fi hIf with ⟨fa, hGetFa⟩
    rcases hCover.2.2 f fa hGetFa with ⟨cert, _, hCertFa, hGetFb, hCertIf, hSubCallees, hIndCov⟩
    subst hCertFa
    rw [hIf] at hCertIf
    injection hCertIf with hEqFi
    subst hEqFi
    have hCalls0 : calls_refine p q cert.callees 0 := by
      intro g gi hCallee
      have ⟨hMA, hMB⟩ := certs_cover_matches hCover (hSubCallees g gi hCallee)
      exact ⟨hMA, hMB, fun _ hk => nomatch hk⟩
    have hInd : funHasCallInd cert.fb = true →
        ∀ g ga, p.funs.get g = some ga → ∃ gi, cert.callees.get g = some gi := by
      intro hHas g ga hGa
      rcases hCover.2.2 g ga hGa with ⟨gCert, _, _, _, hGIf, _⟩
      exact ⟨gCert.iface, hIndCov hHas g gCert.iface hGIf⟩
    exact cert.sound 0 p q f hGetFa hGetFb hCover.1 hCalls0 hInd
  | bound + 1, n, hle, f, fi, hIf => by
    cases Nat.eq_or_lt_of_le hle with
    | inr hlt =>
      exact refines_link_upto_bound hCover bound n (Nat.le_of_lt_succ hlt) f fi hIf
    | inl hEq =>
      subst hEq
      rcases hCover.2.1 f fi hIf with ⟨fa, hGetFa⟩
      rcases hCover.2.2 f fa hGetFa with ⟨cert, _, hCertFa, hGetFb, hCertIf, hSubCallees, hIndCov⟩
      subst hCertFa
      rw [hIf] at hCertIf
      injection hCertIf with hEqFi
      subst hEqFi
      have hCalls : calls_refine p q cert.callees (bound + 1) := by
        intro g gi hCallee
        have hIfG := hSubCallees g gi hCallee
        have ⟨hMA, hMB⟩ := certs_cover_matches hCover hIfG
        refine ⟨hMA, hMB, ?_⟩
        intro k hk
        have hkb : k ≤ bound := Nat.le_of_lt_succ hk
        exact refines_link_upto_bound hCover bound k hkb g gi hIfG
      have hInd : funHasCallInd cert.fb = true →
          ∀ g ga, p.funs.get g = some ga → ∃ gi, cert.callees.get g = some gi := by
        intro hHas g ga hGa
        rcases hCover.2.2 g ga hGa with ⟨gCert, _, _, _, hGIf, _⟩
        exact ⟨gCert.iface, hIndCov hHas g gCert.iface hGIf⟩
      exact cert.sound (bound + 1) p q f hGetFa hGetFb hCover.1 hCalls hInd

/-- **`refines_link`**:
    Proved once for every checker: per-function certificates over one shared `MachIface`
    table `ifaces` compose by fuel induction into `refines_bwd` of the linked program `p` -> `q`. -/
theorem refines_link {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (p : Prog A) (q : Prog B)
    (ifaces : Tree FunId MachIface) (certs : Tree FunId (FunCert A B))
    (hCover : certs_cover p q ifaces certs) :
    refines_bwd p q (iface_rel_prog (A := A) (B := B) ifaces) := by
  rw [refines_bwd_iff_forall_upto]
  intro n f a s b t ⟨fi, hIf, hInit⟩ hSafe
  have hAt := refines_link_upto_bound hCover n n (Nat.le_refl n) f fi hIf a s b t hInit hSafe
  refine ⟨hAt.1, ?_⟩
  intro k hkn o hRun
  rcases hAt.2 k hkn o hRun with ⟨m, o1, hRunP, hOutFi⟩
  refine ⟨m, o1, hRunP, ?_⟩
  dsimp only [iface_rel_prog]
  rw [hIf]
  exact hOutFi

/-- **`refines_link_exported`**:
    Composes per-function certificates over `ifaces` (where internal helpers may use arbitrary
    internal `Abi` conventions `abiId`) and eliminates all internal `Abi` predicates at the
    exported program boundary (`exported = true, abiId = 0`). -/
theorem refines_link_exported {A B : Dialect}
    [DialectBoundary A] [DialectBoundary B]
    (p : Prog A) (q : Prog B)
    (ifaces : Tree FunId MachIface) (certs : Tree FunId (FunCert A B))
    (hCover : certs_cover p q ifaces certs) :
    refines_bwd p q (iface_rel_exported (A := A) (B := B) ifaces) :=
  refines_bwd_of_implies
    (iface_rel_prog_implies_exported ifaces)
    (refines_link p q ifaces certs hCover)

end
end Pcb
