//! Symbolic correspondences `MirSel` (`MIR -> a64.sel`), `MirA64` (`MIR -> a64.phys`), and
//! `SelPhys` (`a64.sel -> a64.phys`) (`machine/a64/sym.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `machine/lean/MirA64.lean` (`Machine.mirSrcOpKind`,
//! `Machine.mirSupportsRuleA`, `Machine.a64PhysOpToSymOp`, `Machine.a64PhysIsPureB`,
//! `Machine.a64PhysSupportsRuleB`, `Machine.mirA64CheckPurePair`, `Machine.mirA64CheckSyncPair`,
//! `Machine.mirA64LitEq`, `Machine.mirA64Interior`, `Machine.corr_mir_a64`, `Machine.SimMirA64`,
//! `Machine.a64SelIsPureB`, `Machine.a64SelSupportsRuleB`, `Machine.mirSelCheckPurePair`,
//! `Machine.mirSelCheckSyncPair`, `Machine.mirSelLitEq`, `Machine.mirSelValRel`,
//! `Machine.mirSelInterior`, `Machine.corr_mir_sel`, `Machine.SimMirSel`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::dialect::{
    A64PhysD, A64PhysOp, A64PhysSt, A64SelD, A64SelOp, a64_sel_op_to_sym_op,
};
use crate::mir::dialect::{MirD, MirOp, MirSt, MirVal, mir_op_to_sym_op};
use crate::mir::sym::{mir_check_lit_sort_b, mir_lit_sym, mir_val_sym};
use ir::dialect::DefaultOracle;
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Val, W};
use pcb::pack::bits_test;
use pcb::sim::check::Sim;
use pcb::sim::corr_core::{core_check_lit_sort_b, core_lit_sym, core_val_sym};
use pcb::sim::rule::{ScalarSort, SymEnv, SymOp};
use pcb::sim::symcorr::{Interior, SrcOpKind, SymCorr};
use pcb::sim::witness::{Loc, Placement, SimWitness};

// ---- MIR -> `a64.phys` Correspondence Primitives (`MirA64.lean`) ------------------------------------

/// Classifies a `MirOp` as `PureTotal`, `PureMayTrap`, or `Sync` (`Machine.mirSrcOpKind`).
#[kernel("Machine.mirSrcOpKind")]
pub ghost fn mir_src_op_kind(op: MirOp) -> SrcOpKind;

/// Whether source `MirOp` supports inline `Rule` rewriting (`Machine.mirSupportsRuleA`).
#[kernel("Machine.mirSupportsRuleA")]
pub open(pub) ghost fn mir_supports_rule_a(op: MirOp) -> bool;

/// Symbolic reading of `A64PhysOp` into `pcb::sim::rule::SymOp` (`Machine.a64PhysOpToSymOp`).
#[kernel("Machine.a64PhysOpToSymOp")]
pub ghost fn a64_phys_op_to_sym_op(op: A64PhysOp) -> SymOp;

/// Whether target `A64PhysOp` is pure and single-result (`Machine.a64PhysIsPureB`).
#[kernel("Machine.a64PhysIsPureB")]
pub ghost fn a64_phys_is_pure_b(op: A64PhysOp) -> bool;

/// Whether target `A64PhysOp` participates in inline `Rule` rewriting (`Machine.a64PhysSupportsRuleB`).
#[kernel("Machine.a64PhysSupportsRuleB")]
pub ghost fn a64_phys_supports_rule_b(op: A64PhysOp) -> bool;

/// Pure op-pair check for MIR -> `a64.phys` (identity pure lowering + `NoTrap`-cited check dropping,
/// `Machine.mirA64CheckPurePair`).
#[kernel("Machine.mirA64CheckPurePair")]
pub ghost fn mir_a64_check_pure_pair(o_a: MirOp, o_b: A64PhysOp) -> bool;

/// Synchronized op-pair check for MIR -> `a64.phys`: covers exact MIR passthrough plus checked
/// `Chk(Add)`/`Chk(Sub)` lowered to A64 `AddsTrap`/`SubsTrap` (`Machine.mirA64CheckSyncPair`).
#[kernel("Machine.mirA64CheckSyncPair")]
pub ghost fn mir_a64_check_sync_pair(o_a: MirOp, o_b: A64PhysOp) -> bool;

/// Literal equality check between MIR `MirVal` and physical `Val` (`Machine.mirA64LitEq`).
#[kernel("Machine.mirA64LitEq")]
pub ghost fn mir_a64_lit_eq(v_a: MirVal, v_b: Val) -> bool;

/// Interior invariant for MIR -> `a64.phys` (`Machine.mirA64Interior`).
#[kernel("Machine.mirA64Interior")]
pub ghost fn mir_a64_interior<Wo: Oracle, X: Exts>(
    w: &SimWitness,
) -> Interior<MirD<Wo, X>, A64PhysD<Wo, X>>;

// ---- `MirA64`: `SymCorr<MirD, A64PhysD>` & `SimMirA64` (`MirA64.lean`) ------------------------------

/// **MIR-to-Physical-A64 Symbolic Correspondence (`MirA64`, `Machine.corr_mir_a64`):**
/// Machine-checked `SymCorr<MirD<Wo, X>, A64PhysD<Wo, X>>` instance covering pure lowering,
/// `NoTrap`-cited check dropping, and checked `adds`/`subs` + `b.cond` trap fusion.
#[kernel("Machine.corr_mir_a64")]
pub ghost struct MirA64<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<MirD<Wo, X>, A64PhysD<Wo, X>> for MirA64<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: A64PhysOp) -> SymOp {
        a64_phys_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<MirD<Wo, X>, A64PhysD<Wo, X>> {
        mir_a64_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: MirOp) -> SrcOpKind {
        mir_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: A64PhysOp) -> bool {
        a64_phys_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: MirOp) -> bool {
        mir_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: A64PhysOp) -> bool {
        a64_phys_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: MirOp, o_b: A64PhysOp) -> bool {
        mir_a64_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: MirOp, o_b: A64PhysOp) -> bool {
        mir_a64_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: Val) -> bool {
        mir_a64_lit_eq(v_a, v_b)
    }

    open(pub) fn check_lit_sort_b(sc: ScalarSort, v: Val, c: Nat) -> bool {
        core_check_lit_sort_b(sc, v, c)
    }

    open(pub) fn check_load_region(_op: SymOp, loc: Loc, mask: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(mask, bit),
            _ => true,
        }
    }

    open(pub) fn check_store_kill(_op: SymOp, loc: Loc, kill: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(kill, bit),
            _ => true,
        }
    }

    open(pub) fn val_sym_a(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: Val, n: Nat) -> Prop {
        core_val_sym(sc, v, n)
    }

    #[kernel("Machine.corr_mir_a64")]
    law val_sym_a_det(sc: ScalarSort, v: MirVal, n1: Nat, n2: Nat);

    #[kernel("Machine.corr_mir_a64")]
    law val_sym_a_sub(sc1: ScalarSort, sc2: ScalarSort, v: MirVal, n: Nat);

    #[kernel("Machine.corr_mir_a64")]
    law lit_sym_a_sound(sc: ScalarSort, v: MirVal, c: Nat, n: Nat);

    #[kernel("Machine.corr_mir_a64")]
    law lit_sym_b_sound(sc: ScalarSort, v: Val, c: Nat);

    #[kernel("Machine.corr_mir_a64")]
    law val_rel_sym(w: &SimWitness, sc: ScalarSort, v_a: MirVal, v_b: Val, t: A64PhysSt, n: Nat);

    #[kernel("Machine.corr_mir_a64")]
    law val_rel_of_sym(
        w: &SimWitness,
        sc: ScalarSort,
        v_a: MirVal,
        v_b: Val,
        t: A64PhysSt,
        n: Nat,
    );

    #[kernel("Machine.mir_sym_a_sound")]
    law sym_a_sound(
        o_a: MirOp,
        args_a: Seq<MirVal>,
        s: MirSt,
        s_out: MirSt,
        v_a: MirVal,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
    );

    #[kernel("Machine.a64Phys_sym_b_sound")]
    law sym_b_sound(
        o_b: A64PhysOp,
        args_b: Seq<Val>,
        t: A64PhysSt,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
        raw_args: Seq<Nat>,
        res_nat: Nat,
    );

    #[kernel("Machine.mirA64_repr_sound")]
    law repr_sound(w: &SimWitness);
}

/// Simulation checker `Sim<MirA64<Wo, X>>` for MIR -> `a64.phys` (`Machine.SimMirA64`).
#[kernel("Machine.SimMirA64")]
pub ghost type SimMirA64<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<MirA64<Wo, X>>;

// ---- MIR -> `a64.sel` Correspondence Primitives (`MirA64.lean`) -------------------------------------

/// Whether target `A64SelOp` is pure and single-result (`Machine.a64SelIsPureB`).
#[kernel("Machine.a64SelIsPureB")]
pub ghost fn a64_sel_is_pure_b(op: A64SelOp) -> bool;

/// Whether target `A64SelOp` participates in inline `Rule` rewriting (`Machine.a64SelSupportsRuleB`).
#[kernel("Machine.a64SelSupportsRuleB")]
pub ghost fn a64_sel_supports_rule_b(op: A64SelOp) -> bool;

/// Pure op-pair check for MIR -> `a64.sel` (`Machine.mirSelCheckPurePair`).
#[kernel("Machine.mirSelCheckPurePair")]
pub ghost fn mir_sel_check_pure_pair(o_a: MirOp, o_b: A64SelOp) -> bool;

/// Synchronized op-pair check for MIR -> `a64.sel` (exact MIR passthrough + `Chk` -> `AddsTrap`/`SubsTrap`,
/// `Machine.mirSelCheckSyncPair`).
#[kernel("Machine.mirSelCheckSyncPair")]
pub ghost fn mir_sel_check_sync_pair(o_a: MirOp, o_b: A64SelOp) -> bool;

/// Literal equality check between two `MirVal`s for MIR -> `a64.sel` (`Machine.mirSelLitEq`).
#[kernel("Machine.mirSelLitEq")]
pub open(pub) ghost fn mir_sel_lit_eq(v_a: MirVal, v_b: MirVal) -> bool;

/// Symmetric `MirVal` value relation for MIR -> `a64.sel` (`Machine.mirSelValRel`).
#[kernel("Machine.mirSelValRel")]
pub ghost fn mir_sel_val_rel(v_a: MirVal, v_b: MirVal) -> Prop;

/// Interior invariant for MIR -> `a64.sel` (`Machine.mirSelInterior`).
#[kernel("Machine.mirSelInterior")]
pub ghost fn mir_sel_interior<Wo: Oracle, X: Exts>(
    w: &SimWitness,
) -> Interior<MirD<Wo, X>, A64SelD<Wo, X>>;

/// **MIR-to-Selected-A64 Symbolic Correspondence (`MirSel`, `Machine.corr_mir_sel`):**
/// Machine-checked `SymCorr<MirD<Wo, X>, A64SelD<Wo, X>>` instance backing the `isel` pass.
#[kernel("Machine.corr_mir_sel")]
pub ghost struct MirSel<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<MirD<Wo, X>, A64SelD<Wo, X>> for MirSel<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: A64SelOp) -> SymOp {
        a64_sel_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<MirD<Wo, X>, A64SelD<Wo, X>> {
        mir_sel_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: MirOp) -> SrcOpKind {
        mir_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: A64SelOp) -> bool {
        a64_sel_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: MirOp) -> bool {
        mir_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: A64SelOp) -> bool {
        a64_sel_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: MirOp, o_b: A64SelOp) -> bool {
        mir_sel_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: MirOp, o_b: A64SelOp) -> bool {
        mir_sel_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: MirVal) -> bool {
        mir_sel_lit_eq(v_a, v_b)
    }

    open(pub) fn check_lit_sort_b(sc: ScalarSort, v: MirVal, c: Nat) -> bool {
        mir_check_lit_sort_b(sc, v, c)
    }

    open(pub) fn check_load_region(_op: SymOp, loc: Loc, mask: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(mask, bit),
            _ => true,
        }
    }

    open(pub) fn check_store_kill(_op: SymOp, loc: Loc, kill: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(kill, bit),
            _ => true,
        }
    }

    open(pub) fn val_sym_a(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    #[kernel("Machine.corr_mir_sel")]
    law val_sym_a_det(sc: ScalarSort, v: MirVal, n1: Nat, n2: Nat);

    #[kernel("Machine.corr_mir_sel")]
    law val_sym_a_sub(sc1: ScalarSort, sc2: ScalarSort, v: MirVal, n: Nat);

    #[kernel("Machine.corr_mir_sel")]
    law lit_sym_a_sound(sc: ScalarSort, v: MirVal, c: Nat, n: Nat);

    #[kernel("Machine.corr_mir_sel")]
    law lit_sym_b_sound(sc: ScalarSort, v: MirVal, c: Nat);

    #[kernel("Machine.corr_mir_sel")]
    law val_rel_sym(w: &SimWitness, sc: ScalarSort, v_a: MirVal, v_b: MirVal, t: MirSt, n: Nat);

    #[kernel("Machine.corr_mir_sel")]
    law val_rel_of_sym(
        w: &SimWitness,
        sc: ScalarSort,
        v_a: MirVal,
        v_b: MirVal,
        t: MirSt,
        n: Nat,
    );

    #[kernel("Machine.mir_sym_a_sound")]
    law sym_a_sound(
        o_a: MirOp,
        args_a: Seq<MirVal>,
        s: MirSt,
        s_out: MirSt,
        v_a: MirVal,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
    );

    #[kernel("Machine.corr_mir_sel")]
    law sym_b_sound(
        o_b: A64SelOp,
        args_b: Seq<MirVal>,
        t: MirSt,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
        raw_args: Seq<Nat>,
        res_nat: Nat,
    );

    #[kernel("Machine.mirSel_repr_sound")]
    law repr_sound(w: &SimWitness);
}

/// Simulation checker `Sim<MirSel<Wo, X>>` for MIR -> `a64.sel` (`Machine.SimMirSel`).
#[kernel("Machine.SimMirSel")]
pub ghost type SimMirSel<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<MirSel<Wo, X>>;

// ---- `a64.sel` -> `a64.phys` Symbolic Correspondence (`SelPhys`, RA Pass) ---------------------------

/// Classifies an `A64SelOp` as `PureTotal`, `PureMayTrap`, or `Sync` for `a64.sel -> a64.phys`.
pub open(pub) ghost fn a64_sel_src_op_kind(op: A64SelOp) -> SrcOpKind {
    match op {
        A64SelOp::Mir(m) => mir_src_op_kind(m),
        A64SelOp::AddsTrap(_, _) | A64SelOp::SubsTrap(_, _) => SrcOpKind::Sync,
        A64SelOp::Madd(_)
        | A64SelOp::Msub(_)
        | A64SelOp::Bic(_)
        | A64SelOp::Orn(_)
        | A64SelOp::Eon(_)
        | A64SelOp::AddrOff
        | A64SelOp::AddrScale
        | A64SelOp::Clz(_)
        | A64SelOp::Rbit(_)
        | A64SelOp::Crc32(_)
        | A64SelOp::Crc32c(_) => SrcOpKind::PureTotal,
    }
}

/// Pure op-pair check for `a64.sel -> a64.phys`: matches `op` lowered into `A64PhysOp::Sel(op)`
/// or pure MIR check-elision pairs.
pub open(pub) ghost fn sel_phys_check_pure_pair(o_a: A64SelOp, o_b: A64PhysOp) -> bool {
    match (o_a, o_b) {
        (A64SelOp::Mir(m_a), A64PhysOp::Sel(A64SelOp::Mir(m_b))) => {
            mir_a64_check_pure_pair(m_a, A64PhysOp::Sel(A64SelOp::Mir(m_b)))
        }
        (s_a, A64PhysOp::Sel(s_b)) => s_a == s_b,
        _ => false,
    }
}

/// Synchronized op-pair check for `a64.sel -> a64.phys`: matches identical `A64SelOp` wrapped in
/// `A64PhysOp::Sel`.
pub open(pub) ghost fn sel_phys_check_sync_pair(o_a: A64SelOp, o_b: A64PhysOp) -> bool {
    match o_b {
        A64PhysOp::Sel(s_b) => o_a == s_b,
        _ => false,
    }
}

/// Interior invariant for `a64.sel -> a64.phys` (identical value/state representation to
/// `mir_a64_interior`, since `A64SelD` shares `MirVal` and `MirSt` with `MirD`).
pub open(pub) ghost fn sel_phys_interior<Wo: Oracle, X: Exts>(
    w: &SimWitness,
) -> Interior<A64SelD<Wo, X>, A64PhysD<Wo, X>> {
    let base = mir_a64_interior::<Wo, X>(w);
    Interior {
        val_rel: base.val_rel,
        st_rel: base.st_rel,
        entry_sound: base.entry_sound,
        return_sound: base.return_sound,
        call_init_sound: base.call_init_sound,
        call_ret_sound: base.call_ret_sound,
        tailcall_ret_sound: base.tailcall_ret_sound,
        ext_call_sound: base.ext_call_sound,
        test_sound: base.test_sound,
        key_sound: base.key_sound,
        fn_target_sound: base.fn_target_sound,
    }
}

/// **Selected-to-Physical-A64 Symbolic Correspondence (`SelPhys`):**
/// Connects `A64SelD<Wo, X>` to `A64PhysD<Wo, X>` for register allocation (`machine/a64/ra.tl`),
/// composing with `MirSel` via `Composes::compose_canonical` to match `MirA64`.
pub ghost struct SelPhys<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<A64SelD<Wo, X>, A64PhysD<Wo, X>> for SelPhys<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: A64SelOp) -> SymOp {
        a64_sel_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: A64PhysOp) -> SymOp {
        a64_phys_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<A64SelD<Wo, X>, A64PhysD<Wo, X>> {
        sel_phys_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: A64SelOp) -> SrcOpKind {
        a64_sel_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: A64PhysOp) -> bool {
        a64_phys_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: A64SelOp) -> bool {
        match o {
            A64SelOp::Mir(m) => mir_supports_rule_a(m),
            _ => false,
        }
    }

    open(pub) fn supports_rule_b(o: A64PhysOp) -> bool {
        a64_phys_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: A64SelOp, o_b: A64PhysOp) -> bool {
        sel_phys_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: A64SelOp, o_b: A64PhysOp) -> bool {
        sel_phys_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: Val) -> bool {
        mir_a64_lit_eq(v_a, v_b)
    }

    open(pub) fn check_lit_sort_b(sc: ScalarSort, v: Val, c: Nat) -> bool {
        core_check_lit_sort_b(sc, v, c)
    }

    open(pub) fn check_load_region(_op: SymOp, loc: Loc, mask: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(mask, bit),
            _ => true,
        }
    }

    open(pub) fn check_store_kill(_op: SymOp, loc: Loc, kill: Nat) -> bool {
        match loc.placement {
            Placement::Region(bit) => bits_test(kill, bit),
            _ => true,
        }
    }

    open(pub) fn val_sym_a(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: Val, n: Nat) -> Prop {
        core_val_sym(sc, v, n)
    }

    law val_sym_a_det(sc, v, n1, n2)
        by crush([MirA64::<Wo, X>::val_sym_a_det(sc, v, n1, n2)]);

    law val_sym_a_sub(sc1, sc2, v, n)
        by crush([MirA64::<Wo, X>::val_sym_a_sub(sc1, sc2, v, n)]);

    law lit_sym_a_sound(sc, v, c, n)
        by crush([MirA64::<Wo, X>::lit_sym_a_sound(sc, v, c, n)]);

    law lit_sym_b_sound(sc, v, c)
        by crush([MirA64::<Wo, X>::lit_sym_b_sound(sc, v, c)]);

    law val_rel_sym(w, sc, v_a, v_b, t, n)
        by crush([MirA64::<Wo, X>::val_rel_sym(w, sc, v_a, v_b, t, n), sel_phys_interior]);

    law val_rel_of_sym(w, sc, v_a, v_b, t, n)
        by crush([MirA64::<Wo, X>::val_rel_of_sym(w, sc, v_a, v_b, t, n), sel_phys_interior]);

    law sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)
        by crush([MirA64::<Wo, X>::sym_a_sound]);

    law sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)
        by crush([MirA64::<Wo, X>::sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)]);

    law repr_sound(w)
        by crush([MirA64::<Wo, X>::repr_sound(w), sel_phys_interior]);
}

/// Simulation checker `Sim<SelPhys<Wo, X>>` for `a64.sel` -> `a64.phys` (RA pass).
pub ghost type SimSelPhys<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<SelPhys<Wo, X>>;
