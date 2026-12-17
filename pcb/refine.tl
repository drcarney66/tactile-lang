//! Joint refinement relations, requirement safety, backward refinement, linking, and transitivity (`pcb/refine.tl`).
//!
//! Ghost-only definitions and metatheory laws bound 1-to-1 to `pcb/lean/Rel.lean`
//! (`Pcb.funReq`, `Pcb.progReq`, `Pcb.Rel`, `Pcb.ListRel2`), `pcb/lean/Safe.lean`
//! (`Pcb.safeReqCore`, `Pcb.subcallsReqCore`, `Pcb.safe_req_upto`, `Pcb.subcalls_req_upto`,
//! `Pcb.safe_req`, `Pcb.SafeAllFuel`), `pcb/lean/Refine.lean` (`Pcb.refines_at_upto`,
//! `Pcb.refines_upto`, `Pcb.refines_bwd`, `Pcb.calls_refine`, `Pcb.fun_refines_upto`,
//! `Pcb.FunCert`, `Pcb.certs_cover`, `Pcb.iface_rel_prog`, `Pcb.iface_rel_exported`,
//! `Pcb.refines_link`, `Pcb.refines_link_exported`), and `pcb/lean/Trans.lean`
//! (`Pcb.safe_req_mid`, `Pcb.refines_trans`, `Pcb.LawfulRel`, `Pcb.refines_trans_canonical`,
//! `Pcb.refines_prog_trans_canonical`, `Pcb.refines_exported_trans_canonical`)..
//!

use crate::blk::sem::{Out, RunTag, run_core, run_fun};
use crate::blk::syntax::{Fun, Inst, Prog};
use crate::check::{Composes, DialectBoundary, MachIface, iface_rel};
use crate::dialect::{Dialect, DialectReq, FunId};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;

// ============================================================================
// 1. Entry Requirement Predicates (`fun_req`, `prog_req`, `ListRel2`)
// ============================================================================

/// Single-function entry requirement predicate `DialectReq::req(fd.spec, args, s)` (`Pcb.funReq`).
#[kernel("Pcb.funReq")]
pub ghost fn fun_req<D: DialectReq>(fd: &Fun<D>, args: Seq<D::Val>, s: D::St) -> Prop;

/// Program-level entry requirement lookup `prog_req(p, f, args, s)` (`Pcb.progReq`).
/// Holds trivially when `f` is absent from `p.funs` (`run_fun` yields `Out::Stuck` there, so
/// `safe_req` still rejects missing functions while `Rel::init_req` stays independent of unmentioned IDs).
#[kernel("Pcb.progReq")]
pub ghost fn prog_req<D: DialectReq>(p: &Prog<D>, f: FunId, args: Seq<D::Val>, s: D::St) -> Prop;

/// When `p.funs.get(f) == Option::Some(fd)`, `prog_req(p, f, args, s)` agrees with `fun_req(&fd, args, s)` (`Pcb.progReq_of_get`).
#[kernel("Pcb.progReq_of_get")]
pub law prog_req_of_get<D: DialectReq>(
    p: &Prog<D>,
    f: FunId,
    fd: Fun<D>,
    args: Seq<D::Val>,
    s: D::St,
)
    requires p.funs.get(f) == Option::Some(fd)
    ensures prog_req(p, f, args, s) <==> fun_req(&fd, args, s);

/// Pointwise binary relation over two sequences of equal length (`Pcb.ListRel2`).
#[kernel("Pcb.ListRel2")]
pub ghost fn list_rel2<A, B>(r: ghost fn(A, B) -> Prop, xs: Seq<A>, ys: Seq<B>) -> Prop;

/// Reflexivity of `list_rel2` for any reflexive element relation `r` (`Pcb.ListRel2.refl`).
#[kernel("Pcb.ListRel2.refl")]
pub law list_rel2_refl<A>(r: ghost fn(A, A) -> Prop, xs: Seq<A>)
    requires forall x: A { r(x, x) }
    ensures list_rel2(r, xs, xs);

/// Pointwise equality `list_rel2(|a, b| a == b, xs, ys)` is equivalent to `xs == ys` (`Pcb.ListRel2.eq_iff`).
#[kernel("Pcb.ListRel2.eq_iff")]
pub law list_rel2_eq_iff<A>(xs: Seq<A>, ys: Seq<A>)
    ensures list_rel2(|a: A, b: A| -> Prop { a == b }, xs, ys) <==> (xs == ys);

// ============================================================================
// 2. Joint Refinement Relations (`Rel<A, B>`) and Combinators
// ============================================================================

/// Joint refinement relation between dialects `A` and `B` (`Pcb.Rel`).
///
/// - `funs` maps source `FunId`s to target `FunId`s;
/// - `init` jointly relates source `(a, s)` and target `(b, t)`, supporting pointer arguments
///   whose referents live in target state `t` and implying source `requires` via `init_req`;
/// - `out` relates finished outcomes `Out<A>` and `Out<B>` taking both initial configurations
///   `(a, s)` and `(b, t)` for two-state frame preservation.
#[kernel("Pcb.Rel")]
pub ghost struct Rel<A: Dialect, B: Dialect> {
    /// Mapping from source function IDs to target function IDs.
    pub funs: ghost fn(FunId) -> FunId,
    /// Joint initial argument-and-state relation implying source `requires`.
    pub init: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    /// Two-initial-state outcome relation preserving frames across calls and returns.
    pub out: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
}

impl<A: Dialect, B: Dialect> Rel<A, B> {
    /// Refinement relation implication `self.implies(other)` (`Pcb.Rel.implies`):
    /// equal `funs`, contravariant on `init`, and covariant on `out`.
    #[kernel("Pcb.Rel.implies")]
    pub fn implies(&self, other: &Rel<A, B>) -> Prop;

    /// Law 1 (`out_stuck_reflect`): a target `Out::Stuck` relates only to a source `Out::Stuck` (`Pcb.Rel.out_stuck_reflect`).
    #[kernel("Pcb.Rel.out_stuck_reflect")]
    pub fn out_stuck_reflect(&self) -> Prop;

    /// Law 2 (`out_nonstuck`): a non-`Stuck` source outcome relates only to non-`Stuck` target outcomes (`Pcb.Rel.out_nonstuck`).
    #[kernel("Pcb.Rel.out_nonstuck")]
    pub fn out_nonstuck(&self) -> Prop;

    /// Law 3 (`init_req_for`): `self.init` implies source precondition family `pre` (`Pcb.Rel.init_req_for`).
    #[kernel("Pcb.Rel.init_req_for")]
    pub fn init_req_for(&self, pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop) -> Prop;

    /// Sequential composition `self.then(next)` over one existential intermediate `(b, t)` (`Pcb.Rel.then`).
    #[kernel("Pcb.Rel.then")]
    pub fn then<C: Dialect>(&self, next: &Rel<B, C>) -> Rel<A, C>;

    /// Frame extension conjoining joint initial `init_frame` and two-state `out_frame` (`Pcb.Rel.frame`).
    #[kernel("Pcb.Rel.frame")]
    pub fn frame(
        &self,
        init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
        out_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
    ) -> Rel<A, B>;

    /// Two-state normal-return frame extension constraining `Out::Ret` outcomes against `(a, s, b, t)` (`Pcb.Rel.retFrame`).
    #[kernel("Pcb.Rel.retFrame")]
    pub fn ret_frame(
        &self,
        init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
        ret_pred: ghost fn(
            FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St,
            Seq<A::Val>, A::St, Seq<B::Val>, B::St,
        ) -> Prop,
    ) -> Rel<A, B>;

    /// Argument-wise `Repr` lifting over value representation `val_repr` and state relation `st_repr` (`Pcb.Rel.ofRepr`).
    /// Setting `allow_exhaust = true` (MIR -> physical machine step) permits target `Out::Exhausted` against any non-`Stuck` source outcome.
    #[kernel("Pcb.Rel.ofRepr")]
    pub fn of_repr(
        funs: ghost fn(FunId) -> FunId,
        pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
        val_repr: ghost fn(A::Val, B::Val, B::St) -> Prop,
        st_repr: ghost fn(A::St, B::St) -> Prop,
        allow_exhaust: bool,
    ) -> Rel<A, B>;
}

impl<A: DialectReq, B: Dialect> Rel<A, B> {
    /// Program-level `init_req`: `self.init` implies `prog_req(p, ..)` for every function in `p` (`Pcb.Rel.init_req`).
    #[kernel("Pcb.Rel.init_req")]
    pub fn init_req(&self, p: &Prog<A>) -> Prop;

    /// Single-function `init_req`: `self.init(fid, ..)` implies `fun_req(fa, ..)` (`Pcb.Rel.fun_init_req`).
    #[kernel("Pcb.Rel.fun_init_req")]
    pub fn fun_init_req(&self, fid: FunId, fa: &Fun<A>) -> Prop;
}

/// Free sequential relation composition `then(x, y)` (`Pcb.Rel.then`).
#[kernel("Pcb.Rel.then")]
pub ghost fn then<A: Dialect, B: Dialect, C: Dialect>(x: &Rel<A, B>, y: &Rel<B, C>) -> Rel<A, C>;

/// Identity refinement relation on `p: &Prog<A>`, guarded by `prog_req(p, ..)` (`Pcb.Rel.id`).
#[kernel("Pcb.Rel.id")]
pub ghost fn rel_id<A: DialectReq>(p: &Prog<A>) -> Rel<A, A>;

/// Reflexivity of `Rel::implies` (`Pcb.Rel.implies_refl`).
#[kernel("Pcb.Rel.implies_refl")]
pub law rel_implies_refl<A: Dialect, B: Dialect>(r: &Rel<A, B>)
    ensures r.implies(r);

/// Transitivity of `Rel::implies` (`Pcb.Rel.implies_trans`).
#[kernel("Pcb.Rel.implies_trans")]
pub law rel_implies_trans<A: Dialect, B: Dialect>(r1: &Rel<A, B>, r2: &Rel<A, B>, r3: &Rel<A, B>)
    requires r1.implies(r2) && r2.implies(r3)
    ensures r1.implies(r3);

/// Constructive equivalence of `out_nonstuck` and `out_stuck_reflect` (`Pcb.Rel.out_nonstuck_iff_stuck_reflect`).
#[kernel("Pcb.Rel.out_nonstuck_iff_stuck_reflect")]
pub law out_nonstuck_iff_stuck_reflect<A: Dialect, B: Dialect>(r: &Rel<A, B>)
    ensures r.out_nonstuck() <==> r.out_stuck_reflect();

/// `Rel::then` preserves `out_stuck_reflect` (`Pcb.Rel.then_out_stuck_reflect`).
#[kernel("Pcb.Rel.then_out_stuck_reflect")]
pub law then_out_stuck_reflect<A: Dialect, B: Dialect, C: Dialect>(x: &Rel<A, B>, y: &Rel<B, C>)
    requires x.out_stuck_reflect() && y.out_stuck_reflect()
    ensures x.then(y).out_stuck_reflect();

/// `Rel::then` preserves `out_nonstuck` (`Pcb.Rel.then_out_nonstuck`).
#[kernel("Pcb.Rel.then_out_nonstuck")]
pub law then_out_nonstuck<A: Dialect, B: Dialect, C: Dialect>(x: &Rel<A, B>, y: &Rel<B, C>)
    requires x.out_nonstuck() && y.out_nonstuck()
    ensures x.then(y).out_nonstuck();

/// `Rel::then` preserves `init_req_for` (`Pcb.Rel.then_init_req_for`).
#[kernel("Pcb.Rel.then_init_req_for")]
pub law then_init_req_for<A: Dialect, B: Dialect, C: Dialect>(
    x: &Rel<A, B>,
    y: &Rel<B, C>,
    pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
)
    requires x.init_req_for(pre)
    ensures x.then(y).init_req_for(pre);

/// `Rel::then` preserves program-level `init_req` (`Pcb.Rel.then_init_req`).
#[kernel("Pcb.Rel.then_init_req")]
pub law then_init_req<A: DialectReq, B: Dialect, C: Dialect>(
    p: &Prog<A>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
)
    requires x.init_req(p)
    ensures x.then(y).init_req(p);

/// `Rel::then` preserves single-function `fun_init_req` (`Pcb.Rel.then_fun_init_req`).
#[kernel("Pcb.Rel.then_fun_init_req")]
pub law then_fun_init_req<A: DialectReq, B: Dialect, C: Dialect>(
    fid: FunId,
    fa: &Fun<A>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
)
    requires x.fun_init_req(fid, fa)
    ensures x.then(y).fun_init_req(fid, fa);

/// Monotonicity of `Rel::then` with respect to `Rel::implies` (`Pcb.Rel.then_implies_mono`).
#[kernel("Pcb.Rel.then_implies_mono")]
pub law then_implies_mono<A: Dialect, B: Dialect, C: Dialect>(
    x1: &Rel<A, B>,
    x2: &Rel<A, B>,
    y1: &Rel<B, C>,
    y2: &Rel<B, C>,
)
    requires x1.implies(x2) && y1.implies(y2)
    ensures x1.then(y1).implies(&x2.then(y2));

/// Left-to-right associativity of `Rel::then` under `Rel::implies` (`Pcb.Rel.then_assoc_implies`).
#[kernel("Pcb.Rel.then_assoc_implies")]
pub law then_assoc_implies<A: Dialect, B: Dialect, C: Dialect, D: Dialect>(
    x: &Rel<A, B>,
    y: &Rel<B, C>,
    z: &Rel<C, D>,
)
    ensures x.then(y).then(z).implies(&x.then(&y.then(z)));

/// `Rel::frame` preserves `out_stuck_reflect` unconditionally (`Pcb.Rel.frame_out_stuck_reflect`).
#[kernel("Pcb.Rel.frame_out_stuck_reflect")]
pub law frame_out_stuck_reflect<A: Dialect, B: Dialect>(
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    out_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
)
    requires r.out_stuck_reflect()
    ensures r.frame(init_frame, out_frame).out_stuck_reflect();

/// `Rel::frame` preserves `out_nonstuck` unconditionally (`Pcb.Rel.frame_out_nonstuck`).
#[kernel("Pcb.Rel.frame_out_nonstuck")]
pub law frame_out_nonstuck<A: Dialect, B: Dialect>(
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    out_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
)
    requires r.out_nonstuck()
    ensures r.frame(init_frame, out_frame).out_nonstuck();

/// `Rel::frame` preserves `init_req_for` unconditionally (`Pcb.Rel.frame_init_req_for`).
#[kernel("Pcb.Rel.frame_init_req_for")]
pub law frame_init_req_for<A: Dialect, B: Dialect>(
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    out_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
    pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
)
    requires r.init_req_for(pre)
    ensures r.frame(init_frame, out_frame).init_req_for(pre);

/// `Rel::frame` preserves program-level `init_req` unconditionally (`Pcb.Rel.frame_init_req`).
#[kernel("Pcb.Rel.frame_init_req")]
pub law frame_init_req<A: DialectReq, B: Dialect>(
    p: &Prog<A>,
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    out_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, Out<A>, Out<B>) -> Prop,
)
    requires r.init_req(p)
    ensures r.frame(init_frame, out_frame).init_req(p);

/// `Rel::ret_frame` preserves `out_stuck_reflect` (`Pcb.Rel.retFrame_out_stuck_reflect`).
#[kernel("Pcb.Rel.retFrame_out_stuck_reflect")]
pub law ret_frame_out_stuck_reflect<A: Dialect, B: Dialect>(
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    ret_pred: ghost fn(
        FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St,
        Seq<A::Val>, A::St, Seq<B::Val>, B::St,
    ) -> Prop,
)
    requires r.out_stuck_reflect()
    ensures r.ret_frame(init_frame, ret_pred).out_stuck_reflect();

/// `Rel::ret_frame` preserves `out_nonstuck` (`Pcb.Rel.retFrame_out_nonstuck`).
#[kernel("Pcb.Rel.retFrame_out_nonstuck")]
pub law ret_frame_out_nonstuck<A: Dialect, B: Dialect>(
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    ret_pred: ghost fn(
        FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St,
        Seq<A::Val>, A::St, Seq<B::Val>, B::St,
    ) -> Prop,
)
    requires r.out_nonstuck()
    ensures r.ret_frame(init_frame, ret_pred).out_nonstuck();

/// `Rel::ret_frame` preserves program-level `init_req` (`Pcb.Rel.retFrame_init_req`).
#[kernel("Pcb.Rel.retFrame_init_req")]
pub law ret_frame_init_req<A: DialectReq, B: Dialect>(
    p: &Prog<A>,
    r: &Rel<A, B>,
    init_frame: ghost fn(FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St) -> Prop,
    ret_pred: ghost fn(
        FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St,
        Seq<A::Val>, A::St, Seq<B::Val>, B::St,
    ) -> Prop,
)
    requires r.init_req(p)
    ensures r.ret_frame(init_frame, ret_pred).init_req(p);

/// `Rel::of_repr` satisfies `out_stuck_reflect` (`Pcb.Rel.ofRepr_out_stuck_reflect`).
#[kernel("Pcb.Rel.ofRepr_out_stuck_reflect")]
pub law of_repr_out_stuck_reflect<A: Dialect, B: Dialect>(
    funs: ghost fn(FunId) -> FunId,
    pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
    val_repr: ghost fn(A::Val, B::Val, B::St) -> Prop,
    st_repr: ghost fn(A::St, B::St) -> Prop,
    allow_exhaust: bool,
)
    ensures Rel::<A, B>::of_repr(funs, pre, val_repr, st_repr, allow_exhaust).out_stuck_reflect();

/// `Rel::of_repr` satisfies `out_nonstuck` (`Pcb.Rel.ofRepr_out_nonstuck`).
#[kernel("Pcb.Rel.ofRepr_out_nonstuck")]
pub law of_repr_out_nonstuck<A: Dialect, B: Dialect>(
    funs: ghost fn(FunId) -> FunId,
    pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
    val_repr: ghost fn(A::Val, B::Val, B::St) -> Prop,
    st_repr: ghost fn(A::St, B::St) -> Prop,
    allow_exhaust: bool,
)
    ensures Rel::<A, B>::of_repr(funs, pre, val_repr, st_repr, allow_exhaust).out_nonstuck();

/// `Rel::of_repr` satisfies `init_req_for(pre)` (`Pcb.Rel.ofRepr_init_req_for`).
#[kernel("Pcb.Rel.ofRepr_init_req_for")]
pub law of_repr_init_req_for<A: Dialect, B: Dialect>(
    funs: ghost fn(FunId) -> FunId,
    pre: ghost fn(FunId, Seq<A::Val>, A::St) -> Prop,
    val_repr: ghost fn(A::Val, B::Val, B::St) -> Prop,
    st_repr: ghost fn(A::St, B::St) -> Prop,
    allow_exhaust: bool,
)
    ensures Rel::<A, B>::of_repr(funs, pre, val_repr, st_repr, allow_exhaust).init_req_for(pre);

/// `Rel::of_repr` guarded by `prog_req(p)` satisfies `init_req(p)` (`Pcb.Rel.ofRepr_init_req`).
#[kernel("Pcb.Rel.ofRepr_init_req")]
pub law of_repr_init_req<A: DialectReq, B: Dialect>(
    p: &Prog<A>,
    funs: ghost fn(FunId) -> FunId,
    val_repr: ghost fn(A::Val, B::Val, B::St) -> Prop,
    st_repr: ghost fn(A::St, B::St) -> Prop,
    allow_exhaust: bool,
)
    ensures Rel::<A, B>::of_repr(
        funs,
        |f: FunId, a: Seq<A::Val>, s: A::St| -> Prop { prog_req(p, f, a, s) },
        val_repr,
        st_repr,
        allow_exhaust,
    ).init_req(p);

/// `rel_id(p)` satisfies `out_stuck_reflect` (`Pcb.Rel.id_out_stuck_reflect`).
#[kernel("Pcb.Rel.id_out_stuck_reflect")]
pub law rel_id_out_stuck_reflect<A: DialectReq>(p: &Prog<A>)
    ensures rel_id(p).out_stuck_reflect();

/// `rel_id(p)` satisfies `out_nonstuck` (`Pcb.Rel.id_out_nonstuck`).
#[kernel("Pcb.Rel.id_out_nonstuck")]
pub law rel_id_out_nonstuck<A: DialectReq>(p: &Prog<A>)
    ensures rel_id(p).out_nonstuck();

/// `rel_id(p)` satisfies `init_req(p)` (`Pcb.Rel.id_init_req`).
#[kernel("Pcb.Rel.id_init_req")]
pub law rel_id_init_req<A: DialectReq>(p: &Prog<A>)
    ensures rel_id(p).init_req(p);

// ============================================================================
// 3. Fuel-Recursive Requirement Safety (`safe_req`, `Safe.lean`)
// ============================================================================

/// Single `Nat.rec` fuel-recursive requirement safety predicate matching `run_core` (`Pcb.safeReqCore`).
#[kernel("Pcb.safeReqCore")]
pub ghost fn safe_req_core<D: Dialect>(
    p: &Prog<D>,
    req: ghost fn(FunId, Seq<D::Val>, D::St) -> Prop,
    n: Nat,
    tag: RunTag<D>,
) -> Prop;

/// Fuel-recursive reached sub-call requirement satisfaction within `n` steps (`Pcb.subcallsReqCore`).
#[kernel("Pcb.subcallsReqCore")]
pub ghost fn subcalls_req_core<D: Dialect>(
    p: &Prog<D>,
    req: ghost fn(FunId, Seq<D::Val>, D::St) -> Prop,
    n: Nat,
    tag: RunTag<D>,
) -> Prop;

/// Fuel-bounded requirement safety of function `f` in program `p` up to fuel `n` (`Pcb.safe_req_upto`).
#[kernel("Pcb.safe_req_upto")]
pub ghost fn safe_req_upto<A: DialectReq>(
    p: &Prog<A>,
    n: Nat,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
) -> Prop;

/// Every strict sub-call reached within `n` fuel steps from `(f, a, s)` satisfies `prog_req(p)` (`Pcb.subcalls_req_upto`).
#[kernel("Pcb.subcalls_req_upto")]
pub ghost fn subcalls_req_upto<A: DialectReq>(
    p: &Prog<A>,
    n: Nat,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
) -> Prop;

/// **Requirement Safety (`safe_req`):**
/// From `(f, a, s)`, `f`'s own `requires` holds, no run at any fuel is `Out::Stuck`, and every
/// reached call at any nesting level satisfies its callee's `requires` (`Pcb.safe_req`).
#[kernel("Pcb.safe_req")]
pub ghost fn safe_req<A: DialectReq>(
    p: &Prog<A>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
) -> Prop;

/// All-fuel requirement safety from an arbitrary `RunTag<A>` configuration (`Pcb.SafeAllFuel`).
#[kernel("Pcb.SafeAllFuel")]
pub ghost fn safe_all_fuel<A: DialectReq>(p: &Prog<A>, tag: RunTag<A>) -> Prop;

/// Exact characterization of `safe_req`: root `prog_req`, non-stuckness at all fuel, and all reached sub-calls safe (`Pcb.safe_req_iff`).
#[kernel("Pcb.safe_req_iff")]
pub law safe_req_iff<A: DialectReq>(p: &Prog<A>, f: FunId, a: Seq<A::Val>, s: A::St)
    ensures safe_req(p, f, a, s)
        <==> (prog_req(p, f, a, s)
            && (forall n: Nat { run_fun(p, n, f, a, s) != Option::Some(Out::Stuck) })
            && (forall n: Nat { subcalls_req_upto(p, n, f, a, s) }));

/// `safe_req(p, f, a, s)` implies `f`'s entry requirement `prog_req(p, f, a, s)` (`Pcb.safe_req_entry_req`).
#[kernel("Pcb.safe_req_entry_req")]
pub law safe_req_entry_req<A: DialectReq>(p: &Prog<A>, f: FunId, a: Seq<A::Val>, s: A::St)
    requires safe_req(p, f, a, s)
    ensures prog_req(p, f, a, s);

/// `safe_req(p, f, a, s)` guarantees `run_fun(p, n, f, a, s) != Option::Some(Out::Stuck)` at every fuel `n` (`Pcb.safe_req_not_stuck`).
#[kernel("Pcb.safe_req_not_stuck")]
pub law safe_req_not_stuck<A: DialectReq>(
    p: &Prog<A>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    n: Nat,
)
    requires safe_req(p, f, a, s)
    ensures run_fun(p, n, f, a, s) != Option::Some(Out::Stuck);

/// `safe_req(p, f, a, s)` guarantees `subcalls_req_upto(p, n, f, a, s)` at every fuel `n` (`Pcb.safe_req_subcalls`).
#[kernel("Pcb.safe_req_subcalls")]
pub law safe_req_subcalls<A: DialectReq>(
    p: &Prog<A>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    n: Nat,
)
    requires safe_req(p, f, a, s)
    ensures subcalls_req_upto(p, n, f, a, s);

/// Downward fuel monotonicity of `subcalls_req_upto` (`Pcb.subcalls_req_upto_anti`).
#[kernel("Pcb.subcalls_req_upto_anti")]
pub law subcalls_req_upto_anti<A: DialectReq>(
    p: &Prog<A>,
    n: Nat,
    m: Nat,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
)
    requires n <= m && subcalls_req_upto(p, m, f, a, s)
    ensures subcalls_req_upto(p, n, f, a, s);

/// Downward fuel monotonicity of `safe_req_core` (`Pcb.safeReqCore_anti`).
#[kernel("Pcb.safeReqCore_anti")]
pub law safe_req_core_anti<D: Dialect>(
    p: &Prog<D>,
    req: ghost fn(FunId, Seq<D::Val>, D::St) -> Prop,
    n: Nat,
    m: Nat,
    tag: RunTag<D>,
)
    requires n <= m && safe_req_core(p, req, m, tag)
    ensures safe_req_core(p, req, n, tag);

/// Equivalence between `safe_req` and `safe_all_fuel` on `RunTag::Fun` (`Pcb.safe_req_iff_safeAllFuel`).
#[kernel("Pcb.safe_req_iff_safeAllFuel")]
pub law safe_req_iff_safe_all_fuel<A: DialectReq>(
    p: &Prog<A>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
)
    ensures safe_req(p, f, a, s) <==> safe_all_fuel(p, RunTag::Fun(f, a, s));

/// Non-stuckness of `run_core` from `safe_all_fuel` (`Pcb.SafeAllFuel.not_stuck`).
#[kernel("Pcb.SafeAllFuel.not_stuck")]
pub law safe_all_fuel_not_stuck<A: DialectReq>(p: &Prog<A>, tag: RunTag<A>, n: Nat)
    requires safe_all_fuel(p, tag)
    ensures run_core(p, n, tag) != Option::Some(Out::Stuck);

// ============================================================================
// 4. Backward Refinement (`refines_bwd`, `refines_upto`, `Refine.lean`)
// ============================================================================

/// Backward refinement at a single function `f` up to target fuel `n` (`Pcb.refines_at_upto`).
#[kernel("Pcb.refines_at_upto")]
pub ghost fn refines_at_upto<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    f: FunId,
    n: Nat,
) -> Prop;

/// Whole-program backward refinement for target runs of fuel at most `n` (`Pcb.refines_upto`).
#[kernel("Pcb.refines_upto")]
pub ghost fn refines_upto<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    n: Nat,
) -> Prop;

/// **Whole-Program Backward Refinement (`refines_bwd`):**
/// Every finished target run from jointly related requirement-safe inputs is matched by a finished
/// source run whose outcome relates via `r.out`, while target sub-calls preserve `q`'s requirements (`Pcb.refines_bwd`).
#[kernel("Pcb.refines_bwd")]
pub ghost fn refines_bwd<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
) -> Prop;

/// Outcome backward-simulation projection of `refines_bwd` (`Pcb.refines_bwd_run`).
#[kernel("Pcb.refines_bwd_run")]
pub law refines_bwd_run<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    b: Seq<B::Val>,
    t: B::St,
    n: Nat,
    o: Out<B>,
)
    requires refines_bwd(p, q, r)
        && (r.init)(f, a, s, b, t)
        && safe_req(p, f, a, s)
        && run_fun(q, n, (r.funs)(f), b, t) == Option::Some(o)
    ensures exists m: Nat, o1: Out<A> {
        run_fun(p, m, f, a, s) == Option::Some(o1) && (r.out)(f, a, s, b, t, o1, o)
    };

/// Sub-call requirement safety projection of `refines_bwd` (`Pcb.refines_bwd_subcalls`).
#[kernel("Pcb.refines_bwd_subcalls")]
pub law refines_bwd_subcalls<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    b: Seq<B::Val>,
    t: B::St,
    n: Nat,
)
    requires refines_bwd(p, q, r)
        && (r.init)(f, a, s, b, t)
        && safe_req(p, f, a, s)
        && prog_req(q, (r.funs)(f), b, t)
    ensures subcalls_req_upto(q, n, (r.funs)(f), b, t);

/// Exact equivalence between `refines_bwd(p, q, r)` and `forall n: Nat { refines_upto(p, q, r, n) }` (`Pcb.refines_bwd_iff_forall_upto`).
#[kernel("Pcb.refines_bwd_iff_forall_upto")]
pub law refines_bwd_iff_forall_upto<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
)
    ensures refines_bwd(p, q, r) <==> (forall n: Nat { refines_upto(p, q, r, n) });

/// Downward fuel monotonicity of `refines_at_upto` (`Pcb.refines_at_upto_anti`).
#[kernel("Pcb.refines_at_upto_anti")]
pub law refines_at_upto_anti<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    f: FunId,
    n1: Nat,
    n2: Nat,
)
    requires n1 <= n2 && refines_at_upto(p, q, r, f, n2)
    ensures refines_at_upto(p, q, r, f, n1);

/// Downward fuel monotonicity of `refines_upto` (`Pcb.refines_upto_anti`).
#[kernel("Pcb.refines_upto_anti")]
pub law refines_upto_anti<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
    n1: Nat,
    n2: Nat,
)
    requires n1 <= n2 && refines_upto(p, q, r, n2)
    ensures refines_upto(p, q, r, n1);

/// Consequence rule weakening `refines_at_upto` along `r1.implies(r2)` (`Pcb.refines_at_upto_of_implies`).
#[kernel("Pcb.refines_at_upto_of_implies")]
pub law refines_at_upto_of_implies<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r1: &Rel<A, B>,
    r2: &Rel<A, B>,
    f: FunId,
    n: Nat,
)
    requires r1.implies(r2) && refines_at_upto(p, q, r1, f, n)
    ensures refines_at_upto(p, q, r2, f, n);

/// Consequence rule weakening `refines_upto` along `r1.implies(r2)` (`Pcb.refines_upto_of_implies`).
#[kernel("Pcb.refines_upto_of_implies")]
pub law refines_upto_of_implies<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r1: &Rel<A, B>,
    r2: &Rel<A, B>,
    n: Nat,
)
    requires r1.implies(r2) && refines_upto(p, q, r1, n)
    ensures refines_upto(p, q, r2, n);

/// Consequence rule weakening `refines_bwd` along `r1.implies(r2)` (`Pcb.refines_bwd_of_implies`).
#[kernel("Pcb.refines_bwd_of_implies")]
pub law refines_bwd_of_implies<A: DialectReq, B: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r1: &Rel<A, B>,
    r2: &Rel<A, B>,
)
    requires r1.implies(r2) && refines_bwd(p, q, r1)
    ensures refines_bwd(p, q, r2);

/// Reflexivity of `refines_bwd` under `rel_id(p)` (`Pcb.refines_refl`).
#[kernel("Pcb.refines_refl")]
pub law refines_refl<A: DialectReq>(p: &Prog<A>)
    ensures refines_bwd(p, p, &rel_id(p));

// ============================================================================
// 5. Per-Function Refinement & Modular Linking (`refines_link`)
// ============================================================================

/// Whether an instruction sequence contains any `Inst::CallInd` (`Pcb.instsHaveCallInd`).
#[kernel("Pcb.instsHaveCallInd")]
pub ghost fn insts_have_call_ind<D: Dialect>(body: Seq<(Inst<D>, Seq<D::Ty>)>) -> bool;

/// Whether any block in function `fd` executes an indirect `Inst::CallInd` (`Pcb.funHasCallInd`).
#[kernel("Pcb.funHasCallInd")]
pub ghost fn fun_has_call_ind<D: Dialect>(fd: &Fun<D>) -> bool;

/// Callee refinement hypothesis: every `(g, gi)` in `callees` matches its specs in `p` and `q` and
/// refines under `iface_rel(&gi)` at every fuel strictly below `n` (`Pcb.calls_refine`).
#[kernel("Pcb.calls_refine")]
pub ghost fn calls_refine<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
) -> Prop;

/// Downward fuel monotonicity of `calls_refine` (`Pcb.calls_refine_anti`).
#[kernel("Pcb.calls_refine_anti")]
pub law calls_refine_anti<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    callees: &Tree<FunId, MachIface>,
    n1: Nat,
    n2: Nat,
)
    requires n1 <= n2 && calls_refine(p, q, callees, n2)
    ensures calls_refine(p, q, callees, n1);

/// Per-function refinement up to fuel `n`, abstracting over all linking programs `(p, q)` sharing
/// `externs` and satisfying `calls_refine(p, q, callees, n)` (`Pcb.fun_refines_upto`).
#[kernel("Pcb.fun_refines_upto")]
pub ghost fn fun_refines_upto<A: DialectBoundary, B: DialectBoundary>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    callees: &Tree<FunId, MachIface>,
    r: &Rel<A, B>,
    n: Nat,
) -> Prop;

/// Per-function certificate record consumed by `refines_link` (`Pcb.FunCert`).
#[kernel("Pcb.FunCert")]
pub ghost struct FunCert<A: DialectBoundary, B: DialectBoundary> {
    /// Source dialect function body.
    pub fa: Fun<A>,
    /// Target dialect function body.
    pub fb: Fun<B>,
    /// Machine interface shared by `fa` and `fb`.
    pub iface: MachIface,
    /// Callee interface table checked by this certificate.
    pub callees: Tree<FunId, MachIface>,
    /// Proof that `fa` matches `iface` under `A::spec_matches_iface`.
    pub src_matches: Proof[A::spec_matches_iface(&self.fa, &self.iface)],
    /// Proof that `fb` matches `iface` under `B::spec_matches_iface`.
    pub tgt_matches: Proof[B::spec_matches_iface(&self.fb, &self.iface)],
    /// Fuel-indexed per-function refinement theorem under `iface_rel(&self.iface)`.
    pub sound: Proof[
        forall n: Nat {
            fun_refines_upto(&self.fa, &self.fb, &self.callees, &iface_rel::<A, B>(&self.iface), n)
        }
    ],
}

/// Whole-program certificate coverage and interface agreement predicate for `refines_link` (`Pcb.certs_cover`).
#[kernel("Pcb.certs_cover")]
pub ghost fn certs_cover<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    ifaces: &Tree<FunId, MachIface>,
    certs: &Tree<FunId, FunCert<A, B>>,
) -> Prop;

/// Linked program-wide interface relation over an interface table `ifaces` (`Pcb.iface_rel_prog`).
#[kernel("Pcb.iface_rel_prog")]
pub ghost fn iface_rel_prog<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
) -> Rel<A, B>;

/// `iface_rel_prog(ifaces)` satisfies `out_stuck_reflect` (`Pcb.iface_rel_prog_out_stuck_reflect`).
#[kernel("Pcb.iface_rel_prog_out_stuck_reflect")]
pub law iface_rel_prog_out_stuck_reflect<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_prog::<A, B>(ifaces).out_stuck_reflect();

/// `iface_rel_prog(ifaces)` satisfies `out_nonstuck` (`Pcb.iface_rel_prog_out_nonstuck`).
#[kernel("Pcb.iface_rel_prog_out_nonstuck")]
pub law iface_rel_prog_out_nonstuck<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_prog::<A, B>(ifaces).out_nonstuck();

/// Under `certs_cover`, `iface_rel_prog(ifaces)` satisfies `init_req(p)` (`Pcb.iface_rel_prog_init_req`).
#[kernel("Pcb.iface_rel_prog_init_req")]
pub law iface_rel_prog_init_req<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    ifaces: &Tree<FunId, MachIface>,
    certs: &Tree<FunId, FunCert<A, B>>,
)
    requires certs_cover(p, q, ifaces, certs)
    ensures iface_rel_prog::<A, B>(ifaces).init_req(p);

/// Exported-boundary interface relation restricting entry points to `exported == true && abi_id == 0`,
/// eliminating internal ABI predicates at exported program boundaries (`Pcb.iface_rel_exported`).
#[kernel("Pcb.iface_rel_exported")]
pub ghost fn iface_rel_exported<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
) -> Rel<A, B>;

/// `iface_rel_prog(ifaces)` implies `iface_rel_exported(ifaces)` (`Pcb.iface_rel_prog_implies_exported`).
#[kernel("Pcb.iface_rel_prog_implies_exported")]
pub law iface_rel_prog_implies_exported<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_prog::<A, B>(ifaces).implies(&iface_rel_exported::<A, B>(ifaces));

/// `iface_rel_exported(ifaces)` satisfies `out_stuck_reflect` (`Pcb.iface_rel_exported_out_stuck_reflect`).
#[kernel("Pcb.iface_rel_exported_out_stuck_reflect")]
pub law iface_rel_exported_out_stuck_reflect<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_exported::<A, B>(ifaces).out_stuck_reflect();

/// `iface_rel_exported(ifaces)` satisfies `out_nonstuck` (`Pcb.iface_rel_exported_out_nonstuck`).
#[kernel("Pcb.iface_rel_exported_out_nonstuck")]
pub law iface_rel_exported_out_nonstuck<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_exported::<A, B>(ifaces).out_nonstuck();

/// Under `certs_cover`, `iface_rel_exported(ifaces)` satisfies `init_req(p)` (`Pcb.iface_rel_exported_init_req`).
#[kernel("Pcb.iface_rel_exported_init_req")]
pub law iface_rel_exported_init_req<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    ifaces: &Tree<FunId, MachIface>,
    certs: &Tree<FunId, FunCert<A, B>>,
)
    requires certs_cover(p, q, ifaces, certs)
    ensures iface_rel_exported::<A, B>(ifaces).init_req(p);

/// **Modular Linking Theorem (`refines_link`):**
/// Per-function certificates over one shared `MachIface` table `ifaces` compose by fuel induction
/// into whole-program `refines_bwd(p, q, &iface_rel_prog(ifaces))` (`Pcb.refines_link`).
#[kernel("Pcb.refines_link")]
pub law refines_link<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    ifaces: &Tree<FunId, MachIface>,
    certs: &Tree<FunId, FunCert<A, B>>,
)
    requires certs_cover(p, q, ifaces, certs)
    ensures refines_bwd(p, q, &iface_rel_prog::<A, B>(ifaces));

/// **Exported-Boundary Linking Theorem (`refines_link_exported`):**
/// Composes per-function certificates over `ifaces` and eliminates internal ABI conventions at
/// exported program boundaries (`Pcb.refines_link_exported`).
#[kernel("Pcb.refines_link_exported")]
pub law refines_link_exported<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    ifaces: &Tree<FunId, MachIface>,
    certs: &Tree<FunId, FunCert<A, B>>,
)
    requires certs_cover(p, q, ifaces, certs)
    ensures refines_bwd(p, q, &iface_rel_exported::<A, B>(ifaces));

// ============================================================================
// 6. Transitivity & Canonical Dialect-Skipping Composition (`Trans.lean`)
// ============================================================================

/// Propagates `safe_req` from source `p` to intermediate `q` via `x.out_nonstuck()` and `y.init_req(q)` (`Pcb.safe_req_mid_of_nonstuck`).
#[kernel("Pcb.safe_req_mid_of_nonstuck")]
pub law safe_req_mid_of_nonstuck<A: DialectReq, B: DialectReq, C: Dialect>(
    p: &Prog<A>,
    q: &Prog<B>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    b: Seq<B::Val>,
    t: B::St,
    c: Seq<C::Val>,
    u: C::St,
)
    requires refines_bwd(p, q, x)
        && x.out_nonstuck()
        && y.init_req(q)
        && (x.init)(f, a, s, b, t)
        && (y.init)((x.funs)(f), b, t, c, u)
        && safe_req(p, f, a, s)
    ensures safe_req(q, (x.funs)(f), b, t);

/// Propagates `safe_req` from source `p` to intermediate `q` via `x.out_stuck_reflect()` and `y.init_req(q)` (`Pcb.safe_req_mid`).
#[kernel("Pcb.safe_req_mid")]
pub law safe_req_mid<A: DialectReq, B: DialectReq, C: Dialect>(
    p: &Prog<A>,
    q: &Prog<B>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
    f: FunId,
    a: Seq<A::Val>,
    s: A::St,
    b: Seq<B::Val>,
    t: B::St,
    c: Seq<C::Val>,
    u: C::St,
)
    requires refines_bwd(p, q, x)
        && x.out_stuck_reflect()
        && y.init_req(q)
        && (x.init)(f, a, s, b, t)
        && (y.init)((x.funs)(f), b, t, c, u)
        && safe_req(p, f, a, s)
    ensures safe_req(q, (x.funs)(f), b, t);

/// **Transitivity of Backward Refinement (`refines_trans`):**
/// Composes `refines_bwd(p, q, x)` and `refines_bwd(q, r, y)` into `refines_bwd(p, r, &x.then(y))`
/// using `x.out_stuck_reflect()` and `y.init_req(q)` (`Pcb.refines_trans`).
#[kernel("Pcb.refines_trans")]
pub law refines_trans<A: DialectReq, B: DialectReq, C: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Prog<C>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
)
    requires refines_bwd(p, q, x)
        && refines_bwd(q, r, y)
        && x.out_stuck_reflect()
        && y.init_req(q)
    ensures refines_bwd(p, r, &x.then(y));

/// Variant of `refines_trans` phrased directly over `x.out_nonstuck()` (`Pcb.refines_trans_nonstuck`).
#[kernel("Pcb.refines_trans_nonstuck")]
pub law refines_trans_nonstuck<A: DialectReq, B: DialectReq, C: DialectReq>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Prog<C>,
    x: &Rel<A, B>,
    y: &Rel<B, C>,
)
    requires refines_bwd(p, q, x)
        && refines_bwd(q, r, y)
        && x.out_nonstuck()
        && y.init_req(q)
    ensures refines_bwd(p, r, &x.then(y));

/// Bundled refinement relation laws (`out_stuck_reflect`, `out_nonstuck`, `init_req(p)`) (`Pcb.LawfulRel`).
#[kernel("Pcb.LawfulRel")]
pub ghost fn lawful_rel<A: DialectReq, B: Dialect>(p: &Prog<A>, r: &Rel<A, B>) -> Prop;

/// Composes two single-interface `iface_rel(i)` refinements across an intermediate dialect `B: Composes` (`Pcb.refines_trans_canonical`).
#[kernel("Pcb.refines_trans_canonical")]
pub law refines_trans_canonical<A: DialectBoundary, B: Composes, C: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Prog<C>,
    i: &MachIface,
)
    requires (forall f: FunId, fb: Fun<B> {
            q.funs.get(f) == Option::Some(fb) ==> B::spec_matches_iface(&fb, i)
        })
        && refines_bwd(p, q, &iface_rel::<A, B>(i))
        && refines_bwd(q, r, &iface_rel::<B, C>(i))
    ensures refines_bwd(p, r, &iface_rel::<A, C>(i));

/// Canonical composition of `iface_rel_prog(ifaces)` across an intermediate `B: Composes` (`Pcb.iface_rel_prog_compose_implies`).
#[kernel("Pcb.iface_rel_prog_compose_implies")]
pub law iface_rel_prog_compose_implies<A: DialectBoundary, B: Composes, C: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_prog::<A, B>(ifaces)
        .then(&iface_rel_prog::<B, C>(ifaces))
        .implies(&iface_rel_prog::<A, C>(ifaces));

/// Composes two linked program refinements (`iface_rel_prog(ifaces)`) across `B: Composes` (`Pcb.refines_prog_trans_canonical`).
#[kernel("Pcb.refines_prog_trans_canonical")]
pub law refines_prog_trans_canonical<A: DialectBoundary, B: Composes, C: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Prog<C>,
    ifaces: &Tree<FunId, MachIface>,
)
    requires iface_rel_prog::<B, C>(ifaces).init_req(q)
        && refines_bwd(p, q, &iface_rel_prog::<A, B>(ifaces))
        && refines_bwd(q, r, &iface_rel_prog::<B, C>(ifaces))
    ensures refines_bwd(p, r, &iface_rel_prog::<A, C>(ifaces));

/// Canonical composition of `iface_rel_exported(ifaces)` across `B: Composes` (`Pcb.iface_rel_exported_compose_implies`).
#[kernel("Pcb.iface_rel_exported_compose_implies")]
pub law iface_rel_exported_compose_implies<A: DialectBoundary, B: Composes, C: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
)
    ensures iface_rel_exported::<A, B>(ifaces)
        .then(&iface_rel_exported::<B, C>(ifaces))
        .implies(&iface_rel_exported::<A, C>(ifaces));

/// Composes two exported-boundary program refinements across `B: Composes` (`Pcb.refines_exported_trans_canonical`).
#[kernel("Pcb.refines_exported_trans_canonical")]
pub law refines_exported_trans_canonical<A: DialectBoundary, B: Composes, C: DialectBoundary>(
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Prog<C>,
    ifaces: &Tree<FunId, MachIface>,
)
    requires iface_rel_exported::<B, C>(ifaces).init_req(q)
        && refines_bwd(p, q, &iface_rel_exported::<A, B>(ifaces))
        && refines_bwd(q, r, &iface_rel_exported::<B, C>(ifaces))
    ensures refines_bwd(p, r, &iface_rel_exported::<A, C>(ifaces));
