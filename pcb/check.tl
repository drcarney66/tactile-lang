//! Machine interfaces, boundary relations, `NatInf`, `Fact`, `Cites`, `Checker`, and `Composes` (`pcb/check.tl`).
//!
//! Ghost-only definitions and laws bound 1-to-1 to `pcb/lean/Rel.lean` (`Pcb.NatInf`,
//! `Pcb.BoundaryLoc`, `Pcb.MachIface`, `Pcb.DialectBoundary`, `Pcb.iface_rel`, `Pcb.Composes`,
//! `Pcb.coreDialectBoundary`, `Pcb.coreComposes`) and `pcb/lean/Sim.lean` (`Pcb.Fact`,
//! `Pcb.instFactNoTrap`, `Pcb.instFactUse`, `Pcb.Cites`, `Pcb.cites_hold_prog`, `Pcb.cites_hold`,
//! `Pcb.Checker`, `Pcb.Checker.toFunCert`)..
//!

use crate::blk::syntax::{Fun, Prog};
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::val::Val;
use crate::dialect::{Dialect, DialectReq, FunId};
use crate::refine::{FunCert, Rel, fun_refines_upto};
use crate::sim::rule::{Rule, SymEnv};
use crate::sim::witness::FactUse;
use crate::spec::{Clause, NoTrap, eval_pre_clauses, no_trap};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

// ============================================================================
// 1. Extended Naturals `NatInf`
// ============================================================================

/// Static bound that may be infinite (for example `stack_need` on recursive call graphs; `Pcb.NatInf`).
#[kernel("Pcb.NatInf")]
pub ghost enum NatInf {
    /// Finite bound `n`.
    Fin(Nat),
    /// Unbounded / recursive bound (`∞`).
    Inf,
}

impl NatInf {
    /// Structural boolean equality on `NatInf` (`Pcb.NatInf.beq`).
    #[kernel("Pcb.NatInf.beq")]
    pub fn beq(self, other: NatInf) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.NatInf.eq_of_beq`).
    #[kernel("Pcb.NatInf.eq_of_beq")]
    pub law eq_of_beq(a: NatInf, b: NatInf)
        requires a.beq(b) == true
        ensures a == b;

    /// Saturating addition on `NatInf` (`Inf` absorbs any operand; `Pcb.NatInf.add`).
    #[kernel("Pcb.NatInf.add")]
    pub fn add(self, other: NatInf) -> NatInf;

    /// Maximum of two `NatInf` bounds (`Pcb.NatInf.max`).
    #[kernel("Pcb.NatInf.max")]
    pub fn max(self, other: NatInf) -> NatInf;

    /// Non-strict order `self <= other` on `NatInf` (`Pcb.NatInf.le`).
    #[kernel("Pcb.NatInf.le")]
    pub fn le(self, other: NatInf) -> bool;

    /// Strict order `self < other` on `NatInf` (`Pcb.NatInf.lt`).
    #[kernel("Pcb.NatInf.lt")]
    pub fn lt(self, other: NatInf) -> bool;

    /// Reflexivity of `NatInf::le` (`Pcb.NatInf.le_refl`).
    #[kernel("Pcb.NatInf.le_refl")]
    pub law le_refl(x: NatInf)
        ensures x.le(x) == true;

    /// Transitivity of `NatInf::le` (`Pcb.NatInf.le_trans`).
    #[kernel("Pcb.NatInf.le_trans")]
    pub law le_trans(x: NatInf, y: NatInf, z: NatInf)
        requires x.le(y) == true && y.le(z) == true
        ensures x.le(z) == true;

    /// Commutativity of `NatInf::add` (`Pcb.NatInf.add_comm`).
    #[kernel("Pcb.NatInf.add_comm")]
    pub law add_comm(x: NatInf, y: NatInf)
        ensures x.add(y) == y.add(x);

    /// Associativity of `NatInf::add` (`Pcb.NatInf.add_assoc`).
    #[kernel("Pcb.NatInf.add_assoc")]
    pub law add_assoc(x: NatInf, y: NatInf, z: NatInf)
        ensures x.add(y).add(z) == x.add(y.add(z));
}

// ============================================================================
// 2. Boundary Locations & `MachIface`
// ============================================================================

/// ABI boundary placement for one logical argument or return value under an ISA convention (`Pcb.BoundaryLoc`).
#[kernel("Pcb.BoundaryLoc")]
pub ghost enum BoundaryLoc {
    /// Physical or ABI register index.
    Reg(Nat),
    /// Caller/frame stack slot `(byte_offset, byte_size)`.
    StackSlot(Nat, Nat),
    /// Indirect pointer in register `(reg_index, byte_size)` for large aggregates.
    IndPtr(Nat, Nat),
    /// Erased linear ghost token at the boundary.
    Ghost,
}

impl BoundaryLoc {
    /// Structural boolean equality on `BoundaryLoc` (`Pcb.BoundaryLoc.beq`).
    #[kernel("Pcb.BoundaryLoc.beq")]
    pub fn beq(self, other: BoundaryLoc) -> (eq: bool)
        ensures eq <==> (self == other);

    /// `a.beq(b) == true` implies `a == b` (`Pcb.BoundaryLoc.eq_of_beq`).
    #[kernel("Pcb.BoundaryLoc.eq_of_beq")]
    pub law eq_of_beq(a: BoundaryLoc, b: BoundaryLoc)
        requires a.beq(b) == true
        ensures a == b;
}

/// Structural boolean equality on `Seq<BoundaryLoc>` (`Pcb.boundaryLocsBeq`).
#[kernel("Pcb.boundaryLocsBeq")]
pub ghost fn boundary_locs_beq(xs: Seq<BoundaryLoc>, ys: Seq<BoundaryLoc>) -> (eq: bool)
    ensures eq <==> (xs == ys);

/// `boundary_locs_beq(xs, ys) == true` implies `xs == ys` (`Pcb.boundaryLocs_eq_of_beq`).
#[kernel("Pcb.boundaryLocs_eq_of_beq")]
pub law boundary_locs_eq_of_beq(xs: Seq<BoundaryLoc>, ys: Seq<BoundaryLoc>)
    requires boundary_locs_beq(xs, ys) == true
    ensures xs == ys;

/// First-order machine interface of a function (`Pcb.MachIface`).
///
/// At exported boundaries (`exported == true`), `abi_id == 0` names the canonical platform convention
/// (`AAPCS64` / `SysV`); internal helpers (`exported == false`) may carry arbitrary `abi_id` values
/// eliminated at link time by `refines_link_exported`.
#[kernel("Pcb.MachIface")]
pub ghost struct MachIface {
    /// Logical entry parameter count.
    pub arity: Nat,
    /// Logical return value count.
    pub ret_arity: Nat,
    /// Entry `requires` clauses evaluated over canonical Core arguments and trace.
    pub pre_clauses: Seq<Clause>,
    /// Boundary argument locations under the ISA calling convention.
    pub arg_locs: Seq<BoundaryLoc>,
    /// Boundary return locations under the ISA calling convention.
    pub ret_locs: Seq<BoundaryLoc>,
    /// Packed `Nat` bitset of callee-saved registers/slots.
    pub callee_saved: Nat,
    /// Packed `Nat` region/capability memory footprint mask.
    pub footprint: Nat,
    /// Certified local stack frame bound (`NatInf::Inf` if unbounded).
    pub stack_bound: NatInf,
    /// Content digest of the function's public model contract.
    pub contract_hash: u64,
    /// Whether this function is exported under the canonical platform ABI.
    pub exported: bool,
    /// ABI convention selector (`0` = canonical platform ABI; `> 0` = internal convention).
    pub abi_id: u64,
}

impl MachIface {
    /// Structural comparison of the machine-level ABI fields of two `MachIface`s (`Pcb.MachIface.abiBeq`).
    #[kernel("Pcb.MachIface.abiBeq")]
    pub fn abi_beq(&self, other: &MachIface) -> bool;
}

// ============================================================================
// 3. `DialectBoundary`, Canonical `iface_rel`, and `Composes`
// ============================================================================

/// Per-dialect boundary projection into canonical `(Seq<Val>, CoreTrace)` observations under a `MachIface`
/// (`Pcb.DialectBoundary`).
#[kernel("Pcb.DialectBoundary")]
pub ghost trait DialectBoundary: DialectReq {
    /// Relates entry `(i, f, args, st)` to canonical `(abs_args, abs_trace)`, enforcing `Self`'s ABI placement.
    fn entry_repr(
        i: &MachIface,
        f: FunId,
        args: Seq<Self::Val>,
        st: Self::St,
        abs_args: Seq<Val>,
        abs_trace: CoreTrace,
    ) -> Prop;

    /// Relates normal return `(i, f, init_args, init_st, ret_vals, ret_st)` to canonical `(abs_ret, abs_trace_out)`,
    /// enforcing return ABI placement and frame preservation (`callee_saved`, memory outside `footprint`).
    fn ret_repr(
        i: &MachIface,
        f: FunId,
        init_args: Seq<Self::Val>,
        init_st: Self::St,
        ret_vals: Seq<Self::Val>,
        ret_st: Self::St,
        abs_ret: Seq<Val>,
        abs_trace_out: CoreTrace,
    ) -> Prop;

    /// Whether `Self` is a physical machine dialect that admits `Out::Exhausted`.
    fn may_exhaust() -> bool;

    /// Whether function `fd` matches interface `i`'s specification metadata.
    fn spec_matches_iface(fd: &Fun<Self>, i: &MachIface) -> Prop;

    /// Entry representation under `i` establishes `fd`'s requirement `DialectReq::req` (`Pcb.DialectBoundary.entry_implies_req`).
    law entry_implies_req(
        fd: &Fun<Self>,
        i: &MachIface,
        f: FunId,
        args: Seq<Self::Val>,
        s: Self::St,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    )
        requires Self::spec_matches_iface(fd, i)
            && Self::entry_repr(i, f, args, s, abs_args, tr)
        ensures Self::req(fd.spec, args, s);
}

impl<Wo: Oracle, X: Exts> DialectBoundary for CoreD<Wo, X> {
    open(pub) fn entry_repr(
        i: &MachIface,
        _f: FunId,
        args: Seq<Val>,
        tr: CoreTrace,
        abs_args: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        args == abs_args
            && tr == abs_tr
            && args.len() == i.arity
            && eval_pre_clauses(i.pre_clauses, abs_args, abs_tr)
    }

    open(pub) fn ret_repr(
        i: &MachIface,
        _f: FunId,
        _init_args: Seq<Val>,
        _init_st: CoreTrace,
        ret_vals: Seq<Val>,
        ret_tr: CoreTrace,
        abs_ret: Seq<Val>,
        abs_tr: CoreTrace,
    ) -> Prop {
        ret_vals == abs_ret && ret_tr == abs_tr && ret_vals.len() == i.ret_arity
    }

    open(pub) fn may_exhaust() -> bool {
        false
    }

    open(pub) fn spec_matches_iface(fd: &Fun<CoreD<Wo, X>>, i: &MachIface) -> Prop {
        fd.arity == i.arity && fd.spec.contract.pre == i.pre_clauses
    }

    #[kernel("Pcb.coreDialectBoundary")]
    law entry_implies_req(
        fd: &Fun<CoreD<Wo, X>>,
        i: &MachIface,
        f: FunId,
        args: Seq<Val>,
        s: CoreTrace,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    );
}

/// Extracts the canonical `MachIface` of a Core function `fa` (`Pcb.coreFunIface`).
#[kernel("Pcb.coreFunIface")]
pub ghost fn core_fun_iface<Wo: Oracle, X: Exts>(
    fa: &Fun<CoreD<Wo, X>>,
    ret_arity: Nat,
    exported: bool,
    abi_id: u64,
) -> MachIface;

/// `core_fun_iface(fa, ..)` satisfies `CoreD::spec_matches_iface` (`Pcb.coreFunIface_matches`).
#[kernel("Pcb.coreFunIface_matches")]
pub law core_fun_iface_matches<Wo: Oracle, X: Exts>(
    fa: &Fun<CoreD<Wo, X>>,
    ret_arity: Nat,
    exported: bool,
    abi_id: u64,
)
    ensures CoreD::<Wo, X>::spec_matches_iface(
        fa,
        &core_fun_iface(fa, ret_arity, exported, abi_id),
    );

/// **Canonical Machine-Interface Relation (`iface_rel`):**
/// Fixed by `pcb` per `MachIface` so every checker meets its neighbours at one boundary relation
/// and consecutive steps compose via `Composes::compose_canonical` (`Pcb.iface_rel`).
#[kernel("Pcb.iface_rel")]
pub ghost fn iface_rel<A: DialectBoundary, B: DialectBoundary>(i: &MachIface) -> Rel<A, B>;

/// `iface_rel(i)` satisfies `out_stuck_reflect` (`Pcb.iface_rel_out_stuck_reflect`).
#[kernel("Pcb.iface_rel_out_stuck_reflect")]
pub law iface_rel_out_stuck_reflect<A: DialectBoundary, B: DialectBoundary>(i: &MachIface)
    ensures iface_rel::<A, B>(i).out_stuck_reflect();

/// `iface_rel(i)` satisfies `out_nonstuck` (`Pcb.iface_rel_out_nonstuck`).
#[kernel("Pcb.iface_rel_out_nonstuck")]
pub law iface_rel_out_nonstuck<A: DialectBoundary, B: DialectBoundary>(i: &MachIface)
    ensures iface_rel::<A, B>(i).out_nonstuck();

/// `iface_rel(i)` satisfies single-function `fun_init_req` whenever `fa` matches `i` (`Pcb.iface_rel_fun_init_req`).
#[kernel("Pcb.iface_rel_fun_init_req")]
pub law iface_rel_fun_init_req<A: DialectBoundary, B: DialectBoundary>(
    fid: FunId,
    fa: &Fun<A>,
    i: &MachIface,
)
    requires A::spec_matches_iface(fa, i)
    ensures iface_rel::<A, B>(i).fun_init_req(fid, fa);

/// `iface_rel(i)` satisfies `init_req(p)` whenever every function in `p` matches `i` (`Pcb.iface_rel_init_req`).
#[kernel("Pcb.iface_rel_init_req")]
pub law iface_rel_init_req<A: DialectBoundary, B: DialectBoundary>(
    p: &Prog<A>,
    i: &MachIface,
)
    requires forall f: FunId, fa: Fun<A> {
        p.funs.get(f) == Option::Some(fa) ==> A::spec_matches_iface(&fa, i)
    }
    ensures iface_rel::<A, B>(i).init_req(p);

/// **Dialect Canonical Composition (`Composes`):**
/// Proved once per intermediate dialect `D` in `D`'s crate: relations meeting at `iface_rel(i)` on
/// both sides of `D` compose to `iface_rel(i)` directly between `A` and `B` (`Pcb.Composes`).
#[kernel("Pcb.Composes")]
pub ghost trait Composes: DialectBoundary {
    /// Skipping `Self` across `Rel::then` preserves the canonical boundary relation `iface_rel(i)` (`Pcb.Composes.compose_canonical`).
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface)
        ensures iface_rel::<A, Self>(i)
            .then(&iface_rel::<Self, B>(i))
            .implies(&iface_rel::<A, B>(i));
}

impl<Wo: Oracle, X: Exts> Composes for CoreD<Wo, X> {
    #[kernel("Pcb.coreComposes")]
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface);
}

/// General criterion establishing `compose_canonical` for any non-exhausting intermediate dialect `D`
/// whose `entry_repr` is realizable and whose `ret_repr` uniquely determines `(abs_ret, tr_out)` (`Pcb.Composes.ofRealizableDet`).
#[kernel("Pcb.Composes.ofRealizableDet")]
pub law composes_of_realizable_det<A: DialectBoundary, D: DialectBoundary, B: DialectBoundary>(
    i: &MachIface,
)
    requires D::may_exhaust() == false
        && (forall mi: MachIface, f: FunId, abs_args: Seq<Val>, tr: CoreTrace {
            (abs_args.len() == mi.arity && eval_pre_clauses(mi.pre_clauses, abs_args, tr))
                ==> exists d_args: Seq<D::Val>, d_st: D::St {
                    D::entry_repr(&mi, f, d_args, d_st, abs_args, tr)
                }
        })
        && (forall mi: MachIface, f: FunId, b: Seq<D::Val>, t: D::St,
                   r_d: Seq<D::Val>, t_out: D::St,
                   abs_ret1: Seq<Val>, abs_ret2: Seq<Val>, tr1: CoreTrace, tr2: CoreTrace {
            (D::ret_repr(&mi, f, b, t, r_d, t_out, abs_ret1, tr1)
                && D::ret_repr(&mi, f, b, t, r_d, t_out, abs_ret2, tr2))
                ==> (abs_ret1 == abs_ret2 && tr1 == tr2)
        })
    ensures iface_rel::<A, D>(i)
        .then(&iface_rel::<D, B>(i))
        .implies(&iface_rel::<A, B>(i));

// ============================================================================
// 4. `Fact<A>`, `Cites`, `cites_hold`, and `Checker<A, B>` (`Sim.lean`)
// ============================================================================

/// Extensible trait of source-program facts a checker may cite (`Pcb.Fact`).
/// `NoTrap` and `FactUse` are the built-in instances.
#[kernel("Pcb.Fact")]
pub ghost trait Fact<A: Dialect> {
    /// Semantic validity of fact `self` for function `fid` in source program `p`.
    fn holds(&self, p: &Prog<A>, fid: FunId) -> Prop;
}

/// Built-in `Fact` instance for `NoTrap` (`Pcb.instFactNoTrap`).
impl<A: DialectReq> Fact<A> for NoTrap {
    open(pub) fn holds(&self, p: &Prog<A>, _fid: FunId) -> Prop {
        no_trap(p, *self)
    }
}

/// Built-in `Fact` instance for `FactUse` (`Pcb.instFactUse`).
impl<A: DialectReq> Fact<A> for FactUse {
    open(pub) fn holds(&self, p: &Prog<A>, fid: FunId) -> Prop {
        no_trap(p, NoTrap { fun: fid, site: self.site })
    }
}

/// The safety facts and rewrite rules a simulation or specialization witness relies on (`Pcb.Cites`).
#[kernel("Pcb.Cites")]
pub ghost struct Cites {
    /// Cited site-safety `FactUse` records (in witness walk order).
    pub facts: Seq<FactUse>,
    /// Cited symbolic rewrite `Rule` records.
    pub rules: Seq<Rule>,
}

/// Program-scoped citation validity: every `FactUse` holds in `(p, fid)` and every `Rule` is `rule_valid(env, r)` (`Pcb.cites_hold_prog`).
#[kernel("Pcb.cites_hold_prog")]
pub ghost fn cites_hold_prog<A: DialectReq>(
    env: &SymEnv,
    p: &Prog<A>,
    fid: FunId,
    c: &Cites,
) -> Prop;

/// Per-function citation validity over `fa: &Fun<A>` (`Pcb.cites_hold`).
#[kernel("Pcb.cites_hold")]
pub ghost fn cites_hold<A: DialectReq>(env: &SymEnv, fa: &Fun<A>, c: &Cites) -> Prop;

/// Instantiates per-function `cites_hold` to a concrete program `p` mapping `fid` to `fa` (`Pcb.cites_hold.to_prog`).
#[kernel("Pcb.cites_hold.to_prog")]
pub law cites_hold_to_prog<A: DialectReq>(
    env: &SymEnv,
    fa: &Fun<A>,
    c: &Cites,
    p: &Prog<A>,
    fid: FunId,
)
    requires cites_hold(env, fa, c) && p.funs.get(fid) == Option::Some(*fa)
    ensures cites_hold_prog(env, p, fid, c);

/// **Uniform Per-Function Certificate Checker (`Checker<A, B>`):**
/// Every checker — `Sim<K>`, `InstChecker`, and userland checkers — meets `pcb` at `iface_rel`
/// so `refines_link` and `Composes::compose_canonical` compose them uniformly (`Pcb.Checker`).
#[kernel("Pcb.Checker")]
pub ghost trait Checker<A: DialectBoundary, B: DialectBoundary> {
    /// Witness type emitted by the untrusted pass and checked by `check_fun`.
    type W;

    /// Symbolic environment interpreting extension ops, `Calc` helpers, and rule side conditions.
    fn sym_env() -> SymEnv;

    /// Kernel-evaluated per-function certificate check returning `true` on acceptance.
    fn check_fun(
        fa: &Fun<A>,
        fb: &Fun<B>,
        fi: &MachIface,
        w: &Self::W,
        callees: &Tree<FunId, MachIface>,
    ) -> bool;

    /// Extracts the `FactUse`s and `Rule`s cited by witness `w`.
    fn cites(w: &Self::W) -> Cites;

    /// Soundness theorem: a passing `check_fun` with valid citations yields `fun_refines_upto` under `iface_rel(fi)`.
    law sound_fun(
        fa: &Fun<A>,
        fb: &Fun<B>,
        fi: &MachIface,
        w: &Self::W,
        callees: &Tree<FunId, MachIface>,
        n: Nat,
    )
        requires A::spec_matches_iface(fa, fi)
            && B::spec_matches_iface(fb, fi)
            && Self::check_fun(fa, fb, fi, w, callees) == true
            && cites_hold(&Self::sym_env(), fa, &Self::cites(w))
        ensures fun_refines_upto(fa, fb, callees, &iface_rel::<A, B>(fi), n);
}

/// Packages a passing `Checker` run directly into a `FunCert<A, B>` for `refines_link` (`Pcb.Checker.toFunCert`).
#[kernel("Pcb.Checker.toFunCert")]
pub ghost fn checker_to_fun_cert<A: DialectBoundary, B: DialectBoundary, C: Checker<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &C::W,
    callees: &Tree<FunId, MachIface>,
) -> FunCert<A, B>
    requires A::spec_matches_iface(fa, fi)
        && B::spec_matches_iface(fb, fi)
        && C::check_fun(fa, fb, fi, w, callees) == true
        && cites_hold(&C::sym_env(), fa, &C::cites(w));
