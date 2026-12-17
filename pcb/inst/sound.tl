//! Soundness theorems for `inst_check` and `inst_check_prog` (`pcb::inst::sound`).
//!
//! Binds the Lean kernel proofs from `pcb/lean/Inst.lean`:
//! - `subst_tagged_step_eq` and `check_tagged_subst_step_eq`
//! - `core_step_op_no_trap_of_can_trap_false`
//! - `inst_sound_fun`, `inst_sound`, `inst_sound_exported`
//! - `inst_preserves_wf`, `wf_prog_trapped_site_in_fun`, and `inst_maps_notrap`.
//!
//! 100% ghost-only: zero executable items.

use crate::blk::sem::{Out, run_fun};
use crate::blk::syntax::{Fun, Prog, Pt};
use crate::blk::wf::{wf, wf_prog};
use crate::check::{DialectBoundary, MachIface, iface_rel};
use crate::corelang::dialect::{CoreD, core_step_op};
use crate::corelang::ext::Exts;
use crate::corelang::ops::Tagged;
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::types::TyIx;
use crate::corelang::val::Val;
use crate::dialect::{FunId, Step, TrapCode, TrapKind};
use crate::inst::inst::{
    InstWitness, check_tagged_subst, core_op_can_trap, inst_check, inst_check_prog,
    inst_prog_certs, subst_tagged,
};
use crate::model::lemmas::core_eq_safe;
use crate::radix::Radix;
use crate::refine::{
    calls_refine, fun_has_call_ind, iface_rel_exported, iface_rel_prog, refines_at_upto,
    refines_bwd, safe_req,
};
use crate::spec::{NoTrap, no_trap};
use crate::tree::Tree;
use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Type substitution on `Tagged` preserves `core_step_op` bit-for-bit on all runtime values.
#[kernel("Pcb.substTagged_step_eq")]
pub law subst_tagged_step_eq<X: Exts>(
    ty_map: Radix<TyIx>,
    t: Tagged,
    t_sub: Tagged,
    args: Seq<Val>,
    s: CoreTrace,
)
    requires subst_tagged(ty_map, t) == Option::Some(t_sub)
    ensures core_step_op::<X>(t_sub, args, s) == core_step_op::<X>(t, args, s);

/// `check_tagged_subst` guarantees identical `core_step_op` runtime behavior.
#[kernel("Pcb.checkTaggedSubst_step_eq")]
pub law check_tagged_subst_step_eq<X: Exts>(
    ty_map: Radix<TyIx>,
    t_a: Tagged,
    t_b: Tagged,
    args: Seq<Val>,
    s: CoreTrace,
)
    requires check_tagged_subst(ty_map, t_a, t_b)
    ensures core_step_op::<X>(t_b, args, s) == core_step_op::<X>(t_a, args, s);

/// Any `CoreOp` with `core_op_can_trap(t.op) == false` never produces `Step::Trap(kind)`.
#[kernel("Pcb.coreStepOp_no_trap_of_canTrap_false")]
pub law core_step_op_no_trap_of_can_trap_false<X: Exts>(
    t: Tagged,
    args: Seq<Val>,
    s: CoreTrace,
    kind: TrapKind,
)
    requires core_op_can_trap(t.op) == false
    ensures core_step_op::<X>(t, args, s) != Step::Trap(kind);

/// Per-function refinement theorem for `inst_check`:
/// whenever `inst_check(inlined, fa, fb, fi, w, callees)` succeeds, `inlined` is a submap
/// of `p.funs`, and every cited `NoTrap` in `w.callee_facts` holds in `p`, `fa` refines
/// `fb` under `iface_rel(fi)` up to any fuel bound `n`.
#[kernel("Pcb.inst_sound_fun")]
pub law inst_sound_fun<Wo: Oracle, X: Exts>(
    inlined: &Tree<FunId, Fun<CoreD<Wo, X>>>,
    fa: &Fun<CoreD<Wo, X>>,
    fb: &Fun<CoreD<Wo, X>>,
    fi: &MachIface,
    w: &InstWitness,
    callees: &Tree<FunId, MachIface>,
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    n: Nat,
)
    requires CoreD::<Wo, X>::spec_matches_iface(fa, fi)
    requires CoreD::<Wo, X>::spec_matches_iface(fb, fi)
    requires inst_check(inlined, fa, fb, fi, w, callees)
    requires p.funs.get(fid) == Option::Some(*fa)
    requires q.funs.get(fid) == Option::Some(*fb)
    requires forall cid: FunId, fc: Fun<CoreD<Wo, X>> {
        inlined.get(cid) == Option::Some(fc) ==> p.funs.get(cid) == Option::Some(fc)
    }
    requires p.externs == q.externs
    requires forall i: Nat { i < w.callee_facts.len() ==> no_trap(p, w.callee_facts.index_at(i)) }
    requires calls_refine(p, q, callees, n)
    requires fun_has_call_ind(fb) ==> forall g: FunId, ga: Fun<CoreD<Wo, X>> {
        p.funs.get(g) == Option::Some(ga)
            ==> exists gi: MachIface { callees.get(g) == Option::Some(gi) }
    }
    ensures refines_at_upto(p, q, &iface_rel::<CoreD<Wo, X>, CoreD<Wo, X>>(fi), fid, n);

/// Program-level soundness of `inst_check_prog`:
/// establishes `refines_bwd(p, q, &iface_rel_prog(ifaces))` across simultaneous type and
/// dictionary instantiation, `CallInd` specialization, and affine call inlining.
#[kernel("Pcb.inst_sound")]
pub law inst_sound<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
)
    requires inst_check_prog(p, q, ifaces, witnesses)
    requires inst_prog_certs(p, q, ifaces, witnesses)
    ensures refines_bwd(p, q, &iface_rel_prog::<CoreD<Wo, X>, CoreD<Wo, X>>(ifaces));

/// Exported-boundary corollary of `inst_sound`.
#[kernel("Pcb.inst_sound_exported")]
pub law inst_sound_exported<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
)
    requires inst_check_prog(p, q, ifaces, witnesses)
    requires inst_prog_certs(p, q, ifaces, witnesses)
    ensures refines_bwd(p, q, &iface_rel_exported::<CoreD<Wo, X>, CoreD<Wo, X>>(ifaces));

/// `inst_check_prog` preserves whole-program `wf_prog` and per-function `wf`.
#[kernel("Pcb.inst_preserves_wf")]
pub law inst_preserves_wf<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
)
    requires inst_check_prog(p, q, ifaces, witnesses)
    ensures wf_prog(q) && (forall f: FunId { wf(p, f) ==> wf(q, f) });

/// In any well-formed Core program `p`, every `Out::Trapped(code)` outcome produced by
/// `run_fun` names an existing function `fd` in `p.funs` whose `fd.sites` contains `code.site`.
#[kernel("Pcb.wfProg_trapped_site_in_fun")]
pub law wf_prog_trapped_site_in_fun<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    m: Nat,
    f: FunId,
    args: Seq<Val>,
    s: CoreTrace,
    code: TrapCode,
)
    requires wf_prog(p)
    requires run_fun(p, m, f, args, s) == Option::Some(Out::Trapped(code))
    ensures exists fd: Fun<CoreD<Wo, X>> {
        p.funs.get(code.fun) == Option::Some(fd)
            && fd.sites.all(|s_id: Nat, _pt: Pt| s_id != code.site) == false
    };

/// Maps `NoTrap` facts from `p` to `q` across `w.site_origins`:
/// preserved caller sites transport directly and affine-shifted inlined callee sites
/// transport via `wf_prog(p)` and the cited callee `NoTrap` facts.
#[kernel("Pcb.inst_maps_notrap")]
pub law inst_maps_notrap<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<CoreD<Wo, X>>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, InstWitness>,
    fid: FunId,
    fa: &Fun<CoreD<Wo, X>>,
    fb: &Fun<CoreD<Wo, X>>,
    fi: &MachIface,
    w: &InstWitness,
    s_b: Nat,
    src_nt: NoTrap,
)
    requires wf_prog(p)
    requires inst_check_prog(p, q, ifaces, witnesses)
    requires inst_prog_certs(p, q, ifaces, witnesses)
    requires p.funs.get(fid) == Option::Some(*fa)
    requires q.funs.get(fid) == Option::Some(*fb)
    requires ifaces.get(fid) == Option::Some(*fi)
    requires witnesses.get(fid) == Option::Some(*w)
    requires core_eq_safe(p, fid)
    requires forall a: Seq<Val>, tr: CoreTrace {
        safe_req(q, fid, a, tr) ==> a.len() == fi.arity
    }
    requires w.site_origins.get_nat(s_b) == Option::Some(src_nt)
    requires (src_nt == (NoTrap { fun: fid, site: s_b }) && no_trap(p, src_nt))
        || fa.sites.all(|s_id: Nat, _pt: Pt| s_id != s_b)
    ensures no_trap(q, NoTrap { fun: fid, site: s_b });
