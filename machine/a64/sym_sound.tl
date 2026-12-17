//! Kernel-verified MIR -> A64 simulation, guard-exhaustion, and layout-composition soundness
//! theorems (`machine/a64/sym_sound.tl`).
//!
//! Binds every machine-checked theorem in `machine/lean/MirA64.lean` (`{propext, Quot.sound}`
//! only, 0 `sorry`, `numNested == 0`) 1-to-1 via `#[kernel("Machine...")]` (`machine/lock.toml` `[theorems] mir_a64`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::dialect::{
    A64PhysD, A64PhysOp, A64PhysSt, A64SelD, a64_phys_exhaust_rel, a64_phys_step_op,
    in_stack_guard, phys_eff_addr,
};
use crate::a64::isa::{A64Insn, A64Isa, a64_decode};
use crate::a64::sym::{
    SimMirA64, SimMirSel, a64_phys_op_to_sym_op, a64_phys_supports_rule_b, mir_a64_check_pure_pair,
    mir_a64_check_sync_pair, mir_a64_interior, mir_a64_lit_eq, mir_sel_check_pure_pair,
    mir_sel_check_sync_pair, mir_sel_interior, mir_sel_lit_eq, mir_src_op_kind,
    mir_supports_rule_a,
};
use crate::mir::dialect::{MirD, MirOp, MirSt, MirVal, mir_op_to_sym_op};
use crate::mir::sym::mir_val_sym;
use lang::bool::bool;
use lang::ghost_num::{Int, Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::blk::sem::Out;
use pcb::blk::syntax::{Fun, Prog};
use pcb::check::{Checker, DialectBoundary, MachIface, cites_hold, iface_rel};
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Val, W};
use pcb::dialect::{Dialect, FunId, Step};
use pcb::layout::isa::{ByteMap, BytesD, Image, LayoutWitness, phys_boundary_coherent};
use pcb::layout::layout::{bytes_fun, bytes_prog, layout_check, layout_check_prog};
use pcb::refine::{fun_refines_upto, iface_rel_prog, refines_bwd};
use pcb::sim::corr_core::core_val_sym;
use pcb::sim::rule::{ScalarSort, SymEnv, sym_eval_op, sym_op_sorts};
use pcb::sim::symcorr::{list_rel3, repr_law};
use pcb::sim::witness::SimWitness;
use pcb::tree::Tree;

// ---- Stack-Guard Exhaustion Theorems (`MirA64.lean`) ------------------------------------------------

/// ** Guard-Access Exhaustion (Load, any base register, `Machine.a64_load_guard_exhausts`):**
/// Any `LdrPhys` data load whose effective address overlaps `[st.guard_base, st.guard_base + st.guard_len)`
/// returns `Step::Exhausted`, regardless of `base_reg` (`sp`, `x29`, or any GPR).
#[kernel("Machine.a64_load_guard_exhausts")]
pub law a64_load_guard_exhausts<X: Exts>(
    w: W,
    base_reg: Nat,
    off: Int,
    base: Nat,
    st: A64PhysSt,
)
    requires in_stack_guard(st, phys_eff_addr(base, off), w.bits() / 8) == true
    ensures a64_phys_step_op::<X>(
        A64PhysOp::LdrPhys(w, base_reg, off),
        Seq::singleton(Val::Ptr(base)),
        st,
    ) == Step::Exhausted;

/// ** Guard-Access Exhaustion (Store, any base register, `Machine.a64_store_guard_exhausts`):**
/// Any `StrPhys` data store whose effective address overlaps `[st.guard_base, st.guard_base + st.guard_len)`
/// returns `Step::Exhausted`, regardless of `base_reg` (`sp`, `x29`, or any GPR).
#[kernel("Machine.a64_store_guard_exhausts")]
pub law a64_store_guard_exhausts<X: Exts>(
    w: W,
    base_reg: Nat,
    off: Int,
    base: Nat,
    v: Val,
    st: A64PhysSt,
)
    requires in_stack_guard(st, phys_eff_addr(base, off), w.bits() / 8) == true
    ensures a64_phys_step_op::<X>(
        A64PhysOp::StrPhys(w, base_reg, off),
        Seq::from([Val::Ptr(base), v]),
        st,
    ) == Step::Exhausted;

/// ** Guard-Access Exhaustion (Stack Probe Touch, `Machine.a64_probe_guard_exhausts`):**
/// A stack-probe touch `str xzr, [sp]` whose address hits the guard returns `Step::Exhausted`.
#[kernel("Machine.a64_probe_guard_exhausts")]
pub law a64_probe_guard_exhausts<X: Exts>(sp_addr: Nat, sz: Nat, st: A64PhysSt)
    requires in_stack_guard(st, sp_addr, sz) == true
    ensures a64_phys_step_op::<X>(
        A64PhysOp::ProbeTouch(sz),
        Seq::singleton(Val::Ptr(sp_addr)),
        st,
    ) == Step::Exhausted;

/// `a64_phys_exhaust_rel` reflects `Out::Stuck` (`Machine.a64PhysExhaustRel_out_stuck_reflect`).
#[kernel("Machine.a64PhysExhaustRel_out_stuck_reflect")]
pub law a64_phys_exhaust_rel_out_stuck_reflect<Wo: Oracle, X: Exts>(p_mir: &Prog<MirD<Wo, X>>)
    ensures a64_phys_exhaust_rel(p_mir).out_stuck_reflect();

/// `a64_phys_exhaust_rel` preserves non-stuckness (`Machine.a64PhysExhaustRel_out_nonstuck`).
#[kernel("Machine.a64PhysExhaustRel_out_nonstuck")]
pub law a64_phys_exhaust_rel_out_nonstuck<Wo: Oracle, X: Exts>(p_mir: &Prog<MirD<Wo, X>>)
    ensures a64_phys_exhaust_rel(p_mir).out_nonstuck();

/// `a64_phys_exhaust_rel` accepts `Out::Exhausted` on the physical A64 side against any non-`Stuck`
/// MIR outcome (`Machine.a64PhysExhaustRel_accepts_exhausted`).
#[kernel("Machine.a64PhysExhaustRel_accepts_exhausted")]
pub law a64_phys_exhaust_rel_accepts_exhausted<Wo: Oracle, X: Exts>(
    p_mir: &Prog<MirD<Wo, X>>,
    f: FunId,
    a: Seq<MirVal>,
    s: MirSt,
    b: Seq<Val>,
    t: A64PhysSt,
    o_mir: Out<MirD<Wo, X>>,
)
    requires o_mir != Out::Stuck
    ensures (a64_phys_exhaust_rel(p_mir).out)(f, a, s, b, t, o_mir, Out::Exhausted);

// ---- `SymCorr` Pair Laws & `SimMirSel` / `SimMirA64` Soundness (`MirA64.lean`) ----------------------

/// **Law 1 (`sym_a_sound`) for MIR source ops (`Machine.mir_sym_a_sound`).**
#[kernel("Machine.mir_sym_a_sound")]
pub law mir_sym_a_sound<Wo: Oracle, X: Exts>(
    o_a: MirOp,
    args_a: Seq<MirVal>,
    s: MirSt,
    s_out: MirSt,
    v_a: MirVal,
    arg_sorts: Seq<ScalarSort>,
    out_sort: ScalarSort,
)
    requires mir_supports_rule_a(o_a) == true
    requires sym_op_sorts(&SymEnv::of_exts::<X>(W::W64), mir_op_to_sym_op(o_a))
        == Option::Some((arg_sorts, out_sort))
    requires MirD::<Wo, X>::op(o_a, args_a, s) == Step::Next(Seq::singleton(v_a), s_out)
    ensures exists raw_args: Seq<Nat>, res_nat: Nat {
        list_rel3(
            |sc: ScalarSort, v: MirVal, n: Nat| -> Prop { mir_val_sym(sc, v, n) },
            arg_sorts,
            args_a,
            raw_args,
        )
            && sym_eval_op(&SymEnv::of_exts::<X>(W::W64), mir_op_to_sym_op(o_a), raw_args)
                == Option::Some(res_nat)
            && mir_val_sym(out_sort, v_a, res_nat)
    };

/// **Law 2 (`sym_b_sound`) for `a64.phys` target ops (`Machine.a64Phys_sym_b_sound`).**
#[kernel("Machine.a64Phys_sym_b_sound")]
pub law a64_phys_sym_b_sound<Wo: Oracle, X: Exts>(
    o_b: A64PhysOp,
    args_b: Seq<Val>,
    t: A64PhysSt,
    arg_sorts: Seq<ScalarSort>,
    out_sort: ScalarSort,
    raw_args: Seq<Nat>,
    res_nat: Nat,
)
    requires a64_phys_supports_rule_b(o_b) == true
    requires sym_op_sorts(&SymEnv::of_exts::<X>(W::W64), a64_phys_op_to_sym_op(o_b))
        == Option::Some((arg_sorts, out_sort))
    requires list_rel3(
        |sc: ScalarSort, v: Val, n: Nat| -> Prop { core_val_sym(sc, v, n) },
        arg_sorts,
        args_b,
        raw_args,
    )
    requires sym_eval_op(&SymEnv::of_exts::<X>(W::W64), a64_phys_op_to_sym_op(o_b), raw_args)
        == Option::Some(res_nat)
    ensures exists v_b: Val {
        A64PhysD::<Wo, X>::op(o_b, args_b, t) == Step::Next(Seq::singleton(v_b), t)
            && core_val_sym(out_sort, v_b, res_nat)
    };

/// **Law 3 (`repr_sound`) for MIR -> `a64.phys` (`Machine.mirA64_repr_sound`).**
#[kernel("Machine.mirA64_repr_sound")]
pub law mir_a64_repr_sound<Wo: Oracle, X: Exts>(w: &SimWitness)
    ensures repr_law::<MirD<Wo, X>, A64PhysD<Wo, X>>(
        |sw: SimWitness| -> pcb::sim::symcorr::Interior<MirD<Wo, X>, A64PhysD<Wo, X>> {
            mir_a64_interior::<Wo, X>(&sw)
        },
        |o: MirOp| -> pcb::sim::symcorr::SrcOpKind { mir_src_op_kind(o) },
        |o_a: MirOp, o_b: A64PhysOp| -> bool { mir_a64_check_pure_pair(o_a, o_b) },
        |o_a: MirOp, o_b: A64PhysOp| -> bool { mir_a64_check_sync_pair(o_a, o_b) },
        |v_a: MirVal, v_b: Val| -> bool { mir_a64_lit_eq(v_a, v_b) },
        w,
    );

/// **Law 3 (`repr_sound`) for MIR -> `a64.sel` (`Machine.mirSel_repr_sound`).**
#[kernel("Machine.mirSel_repr_sound")]
pub law mir_sel_repr_sound<Wo: Oracle, X: Exts>(w: &SimWitness)
    ensures repr_law::<MirD<Wo, X>, A64SelD<Wo, X>>(
        |sw: SimWitness| -> pcb::sim::symcorr::Interior<MirD<Wo, X>, A64SelD<Wo, X>> {
            mir_sel_interior::<Wo, X>(&sw)
        },
        |o: MirOp| -> pcb::sim::symcorr::SrcOpKind { mir_src_op_kind(o) },
        |o_a: MirOp, o_b: crate::a64::dialect::A64SelOp| -> bool {
            mir_sel_check_pure_pair(o_a, o_b)
        },
        |o_a: MirOp, o_b: crate::a64::dialect::A64SelOp| -> bool {
            mir_sel_check_sync_pair(o_a, o_b)
        },
        |v_a: MirVal, v_b: MirVal| -> bool { mir_sel_lit_eq(v_a, v_b) },
        w,
    );

/// **Soundness of `SimMirA64` (`Machine.simMirA64_sound`).**
#[kernel("Machine.simMirA64_sound")]
pub law sim_mir_a64_sound<Wo: Oracle, X: Exts>(
    fa: &Fun<MirD<Wo, X>>,
    fb: &Fun<A64PhysD<Wo, X>>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires MirD::<Wo, X>::spec_matches_iface(fa, fi)
    requires A64PhysD::<Wo, X>::spec_matches_iface(fb, fi)
    requires SimMirA64::<Wo, X>::check_fun(fa, fb, fi, w, callees) == true
    requires cites_hold(&SymEnv::of_exts::<X>(W::W64), fa, &SimMirA64::<Wo, X>::cites(w))
    ensures fun_refines_upto(fa, fb, callees, &iface_rel::<MirD<Wo, X>, A64PhysD<Wo, X>>(fi), n);

/// **Soundness of `SimMirSel` (`Machine.simMirSel_sound`).**
#[kernel("Machine.simMirSel_sound")]
pub law sim_mir_sel_sound<Wo: Oracle, X: Exts>(
    fa: &Fun<MirD<Wo, X>>,
    fb: &Fun<A64SelD<Wo, X>>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires MirD::<Wo, X>::spec_matches_iface(fa, fi)
    requires A64SelD::<Wo, X>::spec_matches_iface(fb, fi)
    requires SimMirSel::<Wo, X>::check_fun(fa, fb, fi, w, callees) == true
    requires cites_hold(&SymEnv::of_exts::<X>(W::W64), fa, &SimMirSel::<Wo, X>::cites(w))
    ensures fun_refines_upto(fa, fb, callees, &iface_rel::<MirD<Wo, X>, A64SelD<Wo, X>>(fi), n);

// ---- A64 Decode Locality, Boundary Coherence, Layout Soundness & End-to-End Composition -------------

/// Locality of `a64_decode`: depends strictly on the 4 bytes `[off, off + 4)`
/// (`Machine.a64Decode_local`, required by `pcb::layout::isa::Isa::decode_local`).
#[kernel("Machine.a64Decode_local")]
pub law a64_decode_local(m1: ByteMap, m2: ByteMap, shift: Nat, off: Nat, sz: Nat, insn: A64Insn)
    requires a64_decode(m1, off) == Option::Some((insn, sz))
    requires forall k: Nat { k < sz ==> m2.get(shift + off + k) == m1.get(off + k) }
    ensures a64_decode(m2, shift + off) == Option::Some((insn, sz));

/// Boundary coherence witness for `A64Isa<Wo, X>` (`Machine.a64PhysBoundaryCoherent`),
/// discharging `phys_boundary_coherent::<A64Isa<Wo, X>>()`.
#[kernel("Machine.a64PhysBoundaryCoherent")]
pub law a64_phys_boundary_coherent<Wo: Oracle, X: Exts>()
    ensures phys_boundary_coherent::<A64Isa<Wo, X>>();

/// **Per-Function A64 `layout_sound` (`Machine.a64_layout_sound`):**
/// Every function accepted by `layout_check::<A64Isa<Wo, X>>` refines `A64PhysD` to decoded
/// executable bytes `BytesD<A64Isa<Wo, X>>`.
#[kernel("Machine.a64_layout_sound")]
pub law a64_layout_sound<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    img: &Image,
    w: &LayoutWitness,
    fi: &MachIface,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires A64PhysD::<Wo, X>::spec_matches_iface(fp, fi)
    requires layout_check::<A64Isa<Wo, X>>(fp, img, w, callees) == true
    ensures fun_refines_upto(
        fp,
        &bytes_fun::<A64Isa<Wo, X>>(fp, img, w),
        callees,
        &iface_rel::<A64PhysD<Wo, X>, BytesD<A64Isa<Wo, X>>>(fi),
        n,
    );

/// **Whole-Program A64 `layout_prog_sound` (`Machine.a64_layout_prog_sound`):**
/// Links per-function A64 layout proofs via `refines_link` into whole-program backward refinement.
#[kernel("Machine.a64_layout_prog_sound")]
pub law a64_layout_prog_sound<Wo: Oracle, X: Exts>(
    p: &Prog<A64PhysD<Wo, X>>,
    img: &Image,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
)
    requires layout_check_prog::<A64Isa<Wo, X>>(p, img, ifaces, witnesses) == true
    requires forall f: FunId, fp: Fun<A64PhysD<Wo, X>>, fi: MachIface {
        (p.funs.get(f) == Option::Some(fp) && ifaces.get(f) == Option::Some(fi))
            ==> A64PhysD::<Wo, X>::spec_matches_iface(&fp, &fi)
    }
    ensures refines_bwd(
        p,
        &bytes_prog::<A64Isa<Wo, X>>(p, img, witnesses),
        &iface_rel_prog::<A64PhysD<Wo, X>, BytesD<A64Isa<Wo, X>>>(ifaces),
    );

/// **End-to-End Core -> MIR -> `a64.phys` -> A64 Bytes Pipeline Composition
/// (`Machine.core_to_a64_bytes_compose`):**
/// Composes verified Core->MIR, MIR->`a64.phys`, and `a64.phys`->`BytesD<A64Isa>` backward
/// refinements via `Composes::compose_canonical` into one Core-to-machine-bytes theorem.
#[kernel("Machine.core_to_a64_bytes_compose")]
pub law core_to_a64_bytes_compose<Wo: Oracle, X: Exts>(
    p_core: &Prog<CoreD<Wo, X>>,
    p_mir: &Prog<MirD<Wo, X>>,
    p_phys: &Prog<A64PhysD<Wo, X>>,
    img: &Image,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
)
    requires refines_bwd(
        p_core,
        p_mir,
        &iface_rel_prog::<CoreD<Wo, X>, MirD<Wo, X>>(ifaces),
    )
    requires refines_bwd(
        p_mir,
        p_phys,
        &iface_rel_prog::<MirD<Wo, X>, A64PhysD<Wo, X>>(ifaces),
    )
    requires layout_check_prog::<A64Isa<Wo, X>>(p_phys, img, ifaces, witnesses) == true
    requires forall f: FunId, fm: Fun<MirD<Wo, X>>, fi: MachIface {
        (p_mir.funs.get(f) == Option::Some(fm) && ifaces.get(f) == Option::Some(fi))
            ==> MirD::<Wo, X>::spec_matches_iface(&fm, &fi)
    }
    requires forall f: FunId, fp: Fun<A64PhysD<Wo, X>>, fi: MachIface {
        (p_phys.funs.get(f) == Option::Some(fp) && ifaces.get(f) == Option::Some(fi))
            ==> A64PhysD::<Wo, X>::spec_matches_iface(&fp, &fi)
    }
    ensures refines_bwd(
        p_core,
        &bytes_prog::<A64Isa<Wo, X>>(p_phys, img, witnesses),
        &iface_rel_prog::<CoreD<Wo, X>, BytesD<A64Isa<Wo, X>>>(ifaces),
    );
