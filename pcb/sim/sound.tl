//! Generic simulation soundness theorems (`Sim::sound_prog`, `Sim::sound_fun`, `sim_check_sound`) (`pcb/sim/sound.tl`).
//!
//! Ghost-only metatheory laws bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.ReachesFrom`,
//! `Pcb.ReachesFrom.refl`, `Pcb.ReachesFrom.no_trap_at_op`, `Pcb.Sim.sound_prog`,
//! `Pcb.Sim.sound_fun`, `Pcb.sim_check_sound`).
//!
//! Proved once from `K: SymCorr<A, B>`'s three laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`),
//! delivering per-function `fun_refines_upto` under `iface_rel` for every dialect pair.

use crate::blk::sem::{RunTag, eval_opnds, find_site};
use crate::blk::syntax::{Block, Fun, Inst, Opnd, Prog, Pt};
use crate::check::{DialectBoundary, MachIface, cites_hold, cites_hold_prog, iface_rel};
use crate::dialect::{Dialect, DialectReq, FunId, Step, TrapKind};
use crate::radix::Radix;
use crate::refine::{calls_refine, fun_has_call_ind, fun_refines_upto, refines_at_upto, safe_req};
use crate::sim::check::sim_check_fun;
use crate::sim::symcorr::SymCorr;
use crate::sim::witness::{SimWitness, sim_cites};
use crate::spec::{NoTrap, no_trap};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Execution-prefix forwarding invariant from root entry `(fid, a0, s0)` to configuration `tag` (`Pcb.ReachesFrom`):
/// every finished outcome produced from `tag` is produced by `run_fun(p, m, fid, a0, s0)` at some fuel `m`.
#[kernel("Pcb.ReachesFrom")]
pub ghost fn reaches_from<D: Dialect>(
    p: &Prog<D>,
    fid: FunId,
    a0: Seq<D::Val>,
    s0: D::St,
    tag: RunTag<D>,
) -> Prop;

/// Reflexivity of `reaches_from` at root `RunTag::Fun(fid, a0, s0)` (`Pcb.ReachesFrom.refl`).
#[kernel("Pcb.ReachesFrom.refl")]
pub law reaches_from_refl<D: Dialect>(
    p: &Prog<D>,
    fid: FunId,
    a0: Seq<D::Val>,
    s0: D::St,
)
    ensures reaches_from(p, fid, a0, s0, RunTag::Fun(fid, a0, s0));

/// Refutes `Step::Trap(kind)` at a reachable source `Inst::Op` using a cited `no_trap` fact (`Pcb.ReachesFrom.no_trap_at_op`).
#[kernel("Pcb.ReachesFrom.no_trap_at_op")]
pub law reaches_from_no_trap_at_op<A: DialectReq>(
    p: &Prog<A>,
    fid: FunId,
    a0: Seq<A::Val>,
    s0: A::St,
    fa: Fun<A>,
    b_src: Nat,
    blk_a: Block<A>,
    at_idx: Nat,
    np: Nat,
    nr: Nat,
    env_tier: Nat,
    env_a: Radix<A::Val>,
    o_a: A::Op,
    arg_opnds_a: Seq<Opnd<A>>,
    res_tys_a: Seq<A::Ty>,
    rest_a: Seq<(Inst<A>, Seq<A::Ty>)>,
    s: A::St,
    arg_vals_a: Seq<A::Val>,
    site_id: Nat,
    kind: TrapKind,
)
    requires safe_req(p, fid, a0, s0)
        && reaches_from(
            p,
            fid,
            a0,
            s0,
            RunTag::Insts(
                fid,
                fa,
                b_src,
                blk_a,
                at_idx,
                np,
                nr,
                env_tier,
                env_a,
                Seq::cons((Inst::Op(o_a, arg_opnds_a), res_tys_a), rest_a),
                s,
            ),
        )
        && eval_opnds(np, nr, env_a, arg_opnds_a) == Option::Some(arg_vals_a)
        && find_site(fa.sites, Pt { blk: b_src, at: at_idx }) == Option::Some(site_id)
        && no_trap(p, NoTrap { fun: fid, site: site_id })
    ensures A::op(o_a, arg_vals_a, s) != Step::Trap(kind);

/// **Program-Scoped Simulation Soundness (`Sim::sound_prog`):**
/// When `sim_check_fun` passes and `cites_hold_prog` discharges the witness's cited `NoTrap` facts
/// and rewrite rules in `(p, fid)`, `fa` refines `fb` under `iface_rel(fi)` up to fuel `n` (`Pcb.Sim.sound_prog`).
#[kernel("Pcb.Sim.sound_prog")]
pub law sim_sound_prog<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    p: &Prog<A>,
    q: &Prog<B>,
    fid: FunId,
    n: Nat,
)
    requires A::spec_matches_iface(fa, fi)
        && B::spec_matches_iface(fb, fi)
        && sim_check_fun::<A, B, K>(fa, fb, fi, w, callees) == true
        && p.funs.get(fid) == Option::Some(*fa)
        && q.funs.get(fid) == Option::Some(*fb)
        && p.externs == q.externs
        && cites_hold_prog(&K::sym_env(), p, fid, &sim_cites(w))
        && calls_refine(p, q, callees, n)
        && (fun_has_call_ind(fb) == true
            ==> forall g: FunId, ga: Fun<A> {
                p.funs.get(g) == Option::Some(ga)
                    ==> exists gi: MachIface { callees.get(g) == Option::Some(gi) }
            })
    ensures refines_at_upto(p, q, &iface_rel::<A, B>(fi), fid, n);

/// **Per-Function Simulation Soundness (`Sim::sound_fun`):**
/// Derived once from `K: SymCorr<A, B>`'s three laws (`Pcb.Sim.sound_fun`).
#[kernel("Pcb.Sim.sound_fun")]
pub law sim_sound_fun<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires A::spec_matches_iface(fa, fi)
        && B::spec_matches_iface(fb, fi)
        && sim_check_fun::<A, B, K>(fa, fb, fi, w, callees) == true
        && cites_hold(&K::sym_env(), fa, &sim_cites(w))
    ensures fun_refines_upto(fa, fb, callees, &iface_rel::<A, B>(fi), n);

/// Top-level alias `sim_check_sound` for `Sim::sound_fun` (`Pcb.sim_check_sound`).
#[kernel("Pcb.sim_check_sound")]
pub law sim_check_sound<A: DialectBoundary, B: DialectBoundary, K: SymCorr<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires A::spec_matches_iface(fa, fi)
        && B::spec_matches_iface(fb, fi)
        && sim_check_fun::<A, B, K>(fa, fb, fi, w, callees) == true
        && cites_hold(&K::sym_env(), fa, &sim_cites(w))
    ensures fun_refines_upto(fa, fb, callees, &iface_rel::<A, B>(fi), n);
