//! Interior invariants, representation laws, and the `SymCorr<A, B>` dialect-correspondence trait (`pcb/sim/symcorr.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.ListRel3`, `Pcb.SrcOpKind`,
//! `Pcb.Interior`, `Pcb.ReprLaw`, `Pcb.SymCorr`).
//!
//! A dialect pair (such as Core->Core `CorrCore`, Core->MIR `CoreMir`, or MIR->A64 `MirA64`)
//! implements `SymCorr<A, B>` and proves its three core soundness laws (`sym_a_sound`,
//! `sym_b_sound`, `repr_sound`); the generic `Sim<K>` checker then delivers `fun_refines_upto`
//! at `iface_rel` with zero per-pass simulation boilerplate.

use crate::blk::sem::Out;
use crate::blk::syntax::{ExternId, Fun};
use crate::check::{DialectBoundary, MachIface, iface_rel};
use crate::dialect::{FunId, Step};
use crate::refine::list_rel2;
use crate::sim::rule::{ScalarSort, SymEnv, SymOp, sym_eval_op, sym_op_sorts};
use crate::sim::witness::{Loc, SimWitness};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;

/// Ternary pointwise relation over three sequences of equal length (`Pcb.ListRel3`).
#[kernel("Pcb.ListRel3")]
pub ghost fn list_rel3<A, B, C>(
    r: ghost fn(A, B, C) -> Prop,
    xs: Seq<A>,
    ys: Seq<B>,
    zs: Seq<C>,
) -> Prop;

/// Classification of source operations for pure DAG advancement versus barrier synchronization (`Pcb.SrcOpKind`).
#[kernel("Pcb.SrcOpKind")]
pub ghost enum SrcOpKind {
    /// Single-result, never traps, never exhausts, preserves `A::St` (`Pcb.SrcOpKind.pureTotal`).
    PureTotal,
    /// Single-result, preserves `A::St` on `Step::Next`, never exhausts, may `Step::Trap` (`Pcb.SrcOpKind.pureMayTrap`).
    PureMayTrap,
    /// Barrier op (multi-result, state-changing, or uncited trapping; `Pcb.SrcOpKind.sync`).
    Sync,
}

/// **Interior Invariant (`Interior<A, B>`):**
/// Value and two-state representation invariant maintained between boundary transitions (`Pcb.Interior`).
#[kernel("Pcb.Interior")]
pub ghost struct Interior<A: DialectBoundary, B: DialectBoundary> {
    /// Relates a source value `A::Val` to a target value `B::Val` in target state `B::St`.
    pub val_rel: ghost fn(A::Val, B::Val, B::St) -> Prop,
    /// Two-state invariant relating current `(s, t)` against entry `(fi, fid, a0, s0, b0, t0)`.
    pub st_rel: ghost fn(
        MachIface, FunId, Seq<A::Val>, A::St, Seq<B::Val>, B::St, A::St, B::St,
    ) -> Prop,
    /// Entry boundary relation `iface_rel(fi).init` establishes initial `st_rel` and pairwise `val_rel`.
    pub entry_sound: Proof[
        forall fi: MachIface, fid: FunId, a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St {
            (iface_rel::<A, B>(&fi).init)(fid, a0, s0, b0, t0)
                ==> ((self.st_rel)(fi, fid, a0, s0, b0, t0, s0, t0)
                    && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t0) }, a0, b0))
        }
    ],
    /// Related return values and states establish `iface_rel(fi).out` on `Out::Ret`.
    pub return_sound: Proof[
        forall fi: MachIface, fid: FunId, a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St,
               r_a: Seq<A::Val>, s: A::St, r_b: Seq<B::Val>, t: B::St {
            (r_a.len() == fi.ret_arity
                && r_b.len() == fi.ret_arity
                && (self.st_rel)(fi, fid, a0, s0, b0, t0, s, t)
                && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t) }, r_a, r_b))
                ==> (iface_rel::<A, B>(&fi).out)(fid, a0, s0, b0, t0, Out::Ret(r_a, s), Out::Ret(r_b, t))
        }
    ],
    /// Interior state and related arguments establish callee entry relation `iface_rel(gi).init`.
    pub call_init_sound: Proof[
        forall fi: MachIface, gi: MachIface, fid: FunId, g: FunId, ga: Fun<A>,
               a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St,
               args_a: Seq<A::Val>, s: A::St, args_b: Seq<B::Val>, t: B::St {
            (A::spec_matches_iface(&ga, &gi)
                && A::req(ga.spec, args_a, s)
                && args_a.len() == ga.arity
                && args_b.len() == ga.arity
                && (self.st_rel)(fi, fid, a0, s0, b0, t0, s, t)
                && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t) }, args_a, args_b))
                ==> (iface_rel::<A, B>(&gi).init)(g, args_a, s, args_b, t)
        }
    ],
    /// Callee normal return re-establishes caller `st_rel`, relates return values, and preserves live `val_rel`.
    pub call_ret_sound: Proof[
        forall fi: MachIface, gi: MachIface, fid: FunId, g: FunId,
               a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St,
               args_a: Seq<A::Val>, s: A::St, args_b: Seq<B::Val>, t: B::St,
               res_a: Seq<A::Val>, s_out: A::St, res_b: Seq<B::Val>, t_out: B::St {
            ((self.st_rel)(fi, fid, a0, s0, b0, t0, s, t)
                && (iface_rel::<A, B>(&gi).out)(g, args_a, s, args_b, t, Out::Ret(res_a, s_out), Out::Ret(res_b, t_out)))
                ==> ((self.st_rel)(fi, fid, a0, s0, b0, t0, s_out, t_out)
                    && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t_out) }, res_a, res_b)
                    && (forall v1: A::Val, v2: B::Val { (self.val_rel)(v1, v2, t) ==> (self.val_rel)(v1, v2, t_out) }))
        }
    ],
    /// Tail-callee outcome relation implies caller outcome relation when return arities agree.
    pub tailcall_ret_sound: Proof[
        forall fi: MachIface, gi: MachIface, fid: FunId, g: FunId,
               a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St,
               args_a: Seq<A::Val>, s: A::St, args_b: Seq<B::Val>, t: B::St,
               o_a: Out<A>, o_b: Out<B> {
            (gi.ret_arity == fi.ret_arity
                && (self.st_rel)(fi, fid, a0, s0, b0, t0, s, t)
                && (iface_rel::<A, B>(&gi).out)(g, args_a, s, args_b, t, o_a, o_b))
                ==> (iface_rel::<A, B>(&fi).out)(fid, a0, s0, b0, t0, o_a, o_b)
        }
    ],
    /// Extern calls preserve `st_rel` and relate return values, traps, or exhaustion in lockstep.
    pub ext_call_sound: Proof[
        forall fi: MachIface, fid: FunId, eid: ExternId,
               a0: Seq<A::Val>, s0: A::St, b0: Seq<B::Val>, t0: B::St,
               args_a: Seq<A::Val>, s: A::St, args_b: Seq<B::Val>, t: B::St {
            (A::ext_call(eid, args_a, s) != Step::Stuck
                && (self.st_rel)(fi, fid, a0, s0, b0, t0, s, t)
                && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t) }, args_a, args_b))
                ==> ((exists res_a: Seq<A::Val>, s_out: A::St, res_b: Seq<B::Val>, t_out: B::St {
                        A::ext_call(eid, args_a, s) == Step::Next(res_a, s_out)
                            && B::ext_call(eid, args_b, t) == Step::Next(res_b, t_out)
                            && res_a.len() == res_b.len()
                            && (self.st_rel)(fi, fid, a0, s0, b0, t0, s_out, t_out)
                            && list_rel2(|va: A::Val, vb: B::Val| -> Prop { (self.val_rel)(va, vb, t_out) }, res_a, res_b)
                            && (forall v1: A::Val, v2: B::Val { (self.val_rel)(v1, v2, t) ==> (self.val_rel)(v1, v2, t_out) })
                    })
                    || (exists kind: crate::dialect::TrapKind {
                        A::ext_call(eid, args_a, s) == Step::Trap(kind)
                            && B::ext_call(eid, args_b, t) == Step::Trap(kind)
                    })
                    || (A::ext_call(eid, args_a, s) == Step::Exhausted
                        && B::ext_call(eid, args_b, t) == Step::Exhausted))
        }
    ],
    /// Related values yield identical `Dialect::test` branch decisions.
    pub test_sound: Proof[
        forall v_a: A::Val, v_b: B::Val, t: B::St, b: bool {
            ((self.val_rel)(v_a, v_b, t) && A::test(v_a) == Option::Some(b))
                ==> B::test(v_b) == Option::Some(b)
        }
    ],
    /// Related values yield identical `Dialect::key` switch scrutinee keys.
    pub key_sound: Proof[
        forall v_a: A::Val, v_b: B::Val, t: B::St, k: Nat {
            ((self.val_rel)(v_a, v_b, t) && A::key(v_a) == Option::Some(k))
                ==> B::key(v_b) == Option::Some(k)
        }
    ],
    /// Related values yield identical `Dialect::fn_target` indirect call targets.
    pub fn_target_sound: Proof[
        forall v_a: A::Val, v_b: B::Val, t: B::St, g: FunId {
            ((self.val_rel)(v_a, v_b, t) && A::fn_target(v_a) == Option::Some(g))
                ==> B::fn_target(v_b) == Option::Some(g)
        }
    ],
}

/// Bundled representation-preservation law (`Pcb.ReprLaw`, `SymCorr::repr_sound`):
/// covers pure source DAG ops, pure op pairs, synchronized barrier op pairs, and literal matching.
#[kernel("Pcb.ReprLaw")]
pub ghost fn repr_law<A: DialectBoundary, B: DialectBoundary>(
    inv: ghost fn(SimWitness) -> Interior<A, B>,
    op_kind_a: ghost fn(A::Op) -> SrcOpKind,
    check_pure_op_pair: ghost fn(A::Op, B::Op) -> bool,
    check_sync_op_pair: ghost fn(A::Op, B::Op) -> bool,
    lit_eq: ghost fn(A::Val, B::Val) -> bool,
    w: &SimWitness,
) -> Prop;

/// **Dialect Symbolic Correspondence (`SymCorr<A, B>`):**
/// Connects source dialect `A` and target dialect `B` through `SymOp` / `sym_eval` and an
/// `Interior<A, B>` invariant via three core laws: `sym_a_sound`, `sym_b_sound`, and `repr_sound` (`Pcb.SymCorr`).
#[kernel("Pcb.SymCorr")]
pub ghost trait SymCorr<A: DialectBoundary, B: DialectBoundary> {
    /// Symbolic environment interpreting extension operations, `Calc` helpers, and rule side conditions.
    fn sym_env() -> SymEnv;

    /// Maps each source operation `A::Op` to its symbolic reading `SymOp`.
    fn sym_a(o: A::Op) -> SymOp;

    /// Maps each target operation `B::Op` to its symbolic reading `SymOp`.
    fn sym_b(o: B::Op) -> SymOp;

    /// Builds the interior representation invariant `Interior<A, B>` for witness `w`.
    fn inv(w: &SimWitness) -> Interior<A, B>;

    /// Classifies source operation `o` as `PureTotal`, `PureMayTrap`, or `Sync`.
    fn op_kind_a(o: A::Op) -> SrcOpKind;

    /// Whether target operation `o` is a pure single-result op eligible for symbolic DAG matching.
    fn is_pure_b(o: B::Op) -> bool;

    /// Whether source operation `o` supports inline `Rule` rewriting.
    fn supports_rule_a(o: A::Op) -> bool;

    /// Whether target operation `o` supports inline `Rule` rewriting.
    fn supports_rule_b(o: B::Op) -> bool;

    /// Checks whether pure source/target pair `(o_a, o_b)` is directly equivalent (including checked->wrapping).
    fn check_pure_op_pair(o_a: A::Op, o_b: B::Op) -> bool;

    /// Checks whether barrier source/target pair `(o_a, o_b)` synchronizes in lockstep.
    fn check_sync_op_pair(o_a: A::Op, o_b: B::Op) -> bool;

    /// Extracts a masked `Nat` scalar from a source literal value if applicable.
    fn lit_sym_a(v: A::Val) -> Option<Nat>;

    /// Extracts a masked `Nat` scalar from a target literal value if applicable.
    fn lit_sym_b(v: B::Val) -> Option<Nat>;

    /// Structural equality check between a source literal and target literal.
    fn lit_eq(v_a: A::Val, v_b: B::Val) -> bool;

    /// Checks whether target literal `v` matches scalar sort `sc` with raw value `c`.
    fn check_lit_sort_b(sc: ScalarSort, v: B::Val, c: Nat) -> bool;

    /// Verifies a load operation's `Loc` against the active packed region bitset `mask`.
    fn check_load_region(op: SymOp, loc: Loc, mask: Nat) -> bool;

    /// Verifies a store operation's `Loc` against its packed region `kill` mask.
    fn check_store_kill(op: SymOp, loc: Loc, kill: Nat) -> bool;

    /// Relates source values of sort `sc` to their masked `Nat` scalar representation.
    fn val_sym_a(sc: ScalarSort, v: A::Val, n: Nat) -> Prop;

    /// Relates target values of sort `sc` to their masked `Nat` scalar representation.
    fn val_sym_b(sc: ScalarSort, v: B::Val, n: Nat) -> Prop;

    /// Determinism of `val_sym_a` (`Pcb.SymCorr.valSymA_det`).
    law val_sym_a_det(sc: ScalarSort, v: A::Val, n1: Nat, n2: Nat)
        requires Self::val_sym_a(sc, v, n1) && Self::val_sym_a(sc, v, n2)
        ensures n1 == n2;

    /// Sort-subsumption monotonicity of `val_sym_a` (`Pcb.SymCorr.valSymA_sub`).
    law val_sym_a_sub(sc1: ScalarSort, sc2: ScalarSort, v: A::Val, n: Nat)
        requires sc1.subsumes(sc2) == true && Self::val_sym_a(sc1, v, n)
        ensures Self::val_sym_a(sc2, v, n);

    /// Soundness of source literal scalar extraction `lit_sym_a` (`Pcb.SymCorr.litSymA_sound`).
    law lit_sym_a_sound(sc: ScalarSort, v: A::Val, c: Nat, n: Nat)
        requires Self::lit_sym_a(v) == Option::Some(c) && Self::val_sym_a(sc, v, n)
        ensures n == c;

    /// Soundness of target literal sort check `check_lit_sort_b` (`Pcb.SymCorr.litSymB_sound`).
    law lit_sym_b_sound(sc: ScalarSort, v: B::Val, c: Nat)
        requires Self::check_lit_sort_b(sc, v, c) == true
        ensures Self::val_sym_b(sc, v, c);

    /// `val_rel` transports `val_sym_a` to `val_sym_b` (`Pcb.SymCorr.valRel_sym`).
    law val_rel_sym(w: &SimWitness, sc: ScalarSort, v_a: A::Val, v_b: B::Val, t: B::St, n: Nat)
        requires (Self::inv(w).val_rel)(v_a, v_b, t) && Self::val_sym_a(sc, v_a, n)
        ensures Self::val_sym_b(sc, v_b, n);

    /// Agreeing concrete scalar representations imply `val_rel` (`Pcb.SymCorr.valRel_of_sym`).
    law val_rel_of_sym(w: &SimWitness, sc: ScalarSort, v_a: A::Val, v_b: B::Val, t: B::St, n: Nat)
        requires sc.is_concrete() == true
            && Self::val_sym_a(sc, v_a, n)
            && Self::val_sym_b(sc, v_b, n)
        ensures (Self::inv(w).val_rel)(v_a, v_b, t);

    /// **Law 1 (`sym_a_sound`):** `sym_a` computes `A::op` through `sym_eval_op`.
    law sym_a_sound(
        o_a: A::Op,
        args_a: Seq<A::Val>,
        s: A::St,
        s_out: A::St,
        v_a: A::Val,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
    )
        requires Self::supports_rule_a(o_a) == true
            && sym_op_sorts(&Self::sym_env(), Self::sym_a(o_a)) == Option::Some((arg_sorts, out_sort))
            && A::op(o_a, args_a, s) == Step::Next(Seq::singleton(v_a), s_out)
        ensures exists raw_args: Seq<Nat>, res_nat: Nat {
            list_rel3(|sc: ScalarSort, v: A::Val, n: Nat| -> Prop { Self::val_sym_a(sc, v, n) }, arg_sorts, args_a, raw_args)
                && sym_eval_op(&Self::sym_env(), Self::sym_a(o_a), raw_args) == Option::Some(res_nat)
                && Self::val_sym_a(out_sort, v_a, res_nat)
        };

    /// **Law 2 (`sym_b_sound`):** `sym_b` computes `B::op` through `sym_eval_op`.
    law sym_b_sound(
        o_b: B::Op,
        args_b: Seq<B::Val>,
        t: B::St,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
        raw_args: Seq<Nat>,
        res_nat: Nat,
    )
        requires Self::supports_rule_b(o_b) == true
            && sym_op_sorts(&Self::sym_env(), Self::sym_b(o_b)) == Option::Some((arg_sorts, out_sort))
            && list_rel3(|sc: ScalarSort, v: B::Val, n: Nat| -> Prop { Self::val_sym_b(sc, v, n) }, arg_sorts, args_b, raw_args)
            && sym_eval_op(&Self::sym_env(), Self::sym_b(o_b), raw_args) == Option::Some(res_nat)
        ensures exists v_b: B::Val {
            B::op(o_b, args_b, t) == Step::Next(Seq::singleton(v_b), t)
                && Self::val_sym_b(out_sort, v_b, res_nat)
        };

    /// **Law 3 (`repr_sound`):** values related by the interior invariant stay related.
    law repr_sound(w: &SimWitness)
        ensures repr_law::<A, B>(
            |sw: SimWitness| -> Interior<A, B> { Self::inv(&sw) },
            |o: A::Op| -> SrcOpKind { Self::op_kind_a(o) },
            |o_a: A::Op, o_b: B::Op| -> bool { Self::check_pure_op_pair(o_a, o_b) },
            |o_a: A::Op, o_b: B::Op| -> bool { Self::check_sync_op_pair(o_a, o_b) },
            |v_a: A::Val, v_b: B::Val| -> bool { Self::lit_eq(v_a, v_b) },
            w,
        );
}
