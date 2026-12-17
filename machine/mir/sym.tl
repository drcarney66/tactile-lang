//! Core-to-MIR symbolic correspondence `CoreMir` (`SymCorr<CoreD, MirD>`) and `SimCoreMir`
//! (`machine/mir/sym.tl`).
//!
//! Ghost-only definitions bound 1-to-1 to `machine/lean/CoreMir.lean`
//! (`Machine.coreMirOpMatch`, `Machine.mirIsPureB`, `Machine.coreMirCheckPurePair`,
//! `Machine.coreMirCheckSyncPair`, `Machine.mirSupportsRuleB`, `Machine.mirLitSym`,
//! `Machine.mirCheckLitSortB`, `Machine.mirValSym`, `Machine.coreMirLitEq`,
//! `Machine.coreMirInterior`, `Machine.corr_core_mir`, `Machine.SimCoreMir`,
//! `Machine.MirMemAgreesRegions`, `Machine.KillMaskCoversAddr`, `Machine.checkStoreLiveSafe`).
//!
//! Instantiates `pcb::sim::symcorr::SymCorr<CoreD<Wo, X>, MirD<Wo, X>>` so the generic
//! `pcb::sim::check::Sim` checker certifies Core->MIR memory lowering, packed `RegionFacts`
//! loads, kill-mask stores with post-fixpoint `LiveSet` liveness, in-place `SetField`/`Update`,
//! `Freeze`/`SliceOf`/`Thaw`, callee footprint framing, and `NoTrap`-cited check elimination.

use crate::mir::dialect::{MirD, MirOp, MirSt, MirVal, mir_op_to_sym_op};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::ops::{CoreOp, Tagged};
use pcb::corelang::trace::{CoreTrace, Oracle};
use pcb::corelang::val::{Val, W};
use pcb::pack::bits_test;
use pcb::sim::check::Sim;
use pcb::sim::corr_core::{
    core_lit_sym, core_op_to_sym_op, core_src_op_kind, core_supports_rule_a, core_val_sym,
};
use pcb::sim::rule::{ScalarSort, SymEnv, SymOp};
use pcb::sim::symcorr::{Interior, SrcOpKind, SymCorr};
use pcb::sim::witness::{Loc, Placement, SimWitness};

// ============================================================================
// 1. Core->MIR Operation, Literal, Value, and Memory-Bridge Predicates
// ============================================================================

/// Structural correspondence between a Core `CoreOp` and a lowered `MirOp` (`Machine.coreMirOpMatch`).
#[kernel("Machine.coreMirOpMatch")]
pub ghost fn core_mir_op_match(o_a: CoreOp, o_b: MirOp) -> bool;

/// Whether `o: MirOp` is a pure single-result op eligible for symbolic DAG matching (`Machine.mirIsPureB`).
#[kernel("Machine.mirIsPureB")]
pub ghost fn mir_is_pure_b(o: MirOp) -> bool;

/// Source-side operation classification of `MirOp` for `MirD`-source `SymCorr`s (`Machine.mirSrcOpKind`).
#[kernel("Machine.mirSrcOpKind")]
pub ghost fn mir_src_op_kind(op: MirOp) -> SrcOpKind;

/// Whether a source-side `MirOp` may participate in `#[rule]` rewriting (`Machine.mirSupportsRuleA`).
#[kernel("Machine.mirSupportsRuleA")]
pub open(pub) ghost fn mir_supports_rule_a(op: MirOp) -> bool;

/// Literal equality predicate on `MirVal` pairs for `MirD -> MirD` / `MirD -> Sel` (`Machine.mirSelLitEq`).
#[kernel("Machine.mirSelLitEq")]
pub open(pub) ghost fn mir_sel_lit_eq(v_a: MirVal, v_b: MirVal) -> bool;

/// Pure op-pair check for Core->MIR: exact pure lowering plus `NoTrap`-cited check dropping
/// (`Chk` -> `Wrap`, `Index` -> `IndexU`, `Update` -> `UpdateU`; `Machine.coreMirCheckPurePair`).
#[kernel("Machine.coreMirCheckPurePair")]
pub ghost fn core_mir_check_pure_pair(o_a: Tagged, o_b: MirOp) -> bool;

/// Synchronized barrier op-pair check for Core->MIR stateful/memory/token ops (`Machine.coreMirCheckSyncPair`).
#[kernel("Machine.coreMirCheckSyncPair")]
pub ghost fn core_mir_check_sync_pair(o_a: Tagged, o_b: MirOp) -> bool;

/// Whether `o: MirOp` participates in inline symbolic `Rule` rewriting (`Machine.mirSupportsRuleB`).
#[kernel("Machine.mirSupportsRuleB")]
pub open(pub) ghost fn mir_supports_rule_b(o: MirOp) -> bool;

/// Extracts a masked `Nat` scalar from `MirVal::Word64` or `MirVal::Bool` (`Machine.mirLitSym`).
#[kernel("Machine.mirLitSym")]
pub open(pub) ghost fn mir_lit_sym(v: MirVal) -> Option<Nat>;

/// Verifies target MIR literal `v` matches scalar sort `sc` with raw value `c` (`Machine.mirCheckLitSortB`).
#[kernel("Machine.mirCheckLitSortB")]
pub open(pub) ghost fn mir_check_lit_sort_b(sc: ScalarSort, v: MirVal, c: Nat) -> bool;

/// Scalar sort interpretation predicate on `MirVal` (`Machine.mirValSym`).
#[kernel("Machine.mirValSym")]
pub open(pub) ghost fn mir_val_sym(sc: ScalarSort, v: MirVal, n: Nat) -> Prop;

/// Structural equality check between a token-free Core literal `Val` and MIR literal `MirVal`
/// (`Machine.coreMirLitEq`).
#[kernel("Machine.coreMirLitEq")]
pub ghost fn core_mir_lit_eq(v_a: Val, v_b: MirVal) -> bool;

/// Interior invariant for Core->MIR connecting `CoreD<Wo, X>` and `MirD<Wo, X>` (`Machine.coreMirInterior`).
#[kernel("Machine.coreMirInterior")]
pub ghost fn core_mir_interior<Wo: Oracle, X: Exts>(
    w: &SimWitness,
) -> Interior<CoreD<Wo, X>, MirD<Wo, X>>;

/// Packed `RegionFacts` memory agreement invariant: every region bit `r` set in `mask`
/// (`bits_test(mask, r) == true`) has a registered `MirRegion` and tracked logical value `v`
/// stored at `reg.base` in `st.mem` (`Machine.MirMemAgreesRegions`).
#[kernel("Machine.MirMemAgreesRegions")]
pub ghost fn mir_mem_agrees_regions(st: MirSt, mask: Nat) -> Prop;

/// Kill-mask soundness predicate: `kill` sets every region bit `r'` whose region contains `addr`
/// (`Machine.KillMaskCoversAddr`).
#[kernel("Machine.KillMaskCoversAddr")]
pub ghost fn kill_mask_covers_addr(st: MirSt, addr: Nat, kill: Nat) -> Prop;

/// Decidable liveness-safety guard on a store: verifies that `kill` is bitwise disjoint from
/// `live_after` (from a verified post-fixpoint `LiveSet`; `Machine.checkStoreLiveSafe`).
#[kernel("Machine.checkStoreLiveSafe")]
pub ghost fn check_store_live_safe(live_after: Nat, kill: Nat) -> bool;

// ============================================================================
// 2. `CoreMir<Wo, X>: SymCorr<CoreD<Wo, X>, MirD<Wo, X>>` & `SimCoreMir`
// ============================================================================

/// **Core-to-MIR Symbolic Correspondence (`CoreMir`, `Machine.corr_core_mir`):**
/// Machine-checked `SymCorr<CoreD<Wo, X>, MirD<Wo, X>>` bridging Core values and linear tokens to
/// 64-bit MIR words, flat memory, packed region facts, store kill masks, and `NoTrap`-cited check
/// elision.
#[kernel("Machine.corr_core_mir")]
pub ghost struct CoreMir<Wo: Oracle, X: Exts>;

impl<Wo: Oracle, X: Exts> SymCorr<CoreD<Wo, X>, MirD<Wo, X>> for CoreMir<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: Tagged) -> SymOp {
        core_op_to_sym_op(o.op)
    }

    open(pub) fn sym_b(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<CoreD<Wo, X>, MirD<Wo, X>> {
        core_mir_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: Tagged) -> SrcOpKind {
        core_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: MirOp) -> bool {
        mir_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: Tagged) -> bool {
        core_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: MirOp) -> bool {
        mir_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: Tagged, o_b: MirOp) -> bool {
        core_mir_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: Tagged, o_b: MirOp) -> bool {
        core_mir_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: Val, v_b: MirVal) -> bool {
        core_mir_lit_eq(v_a, v_b)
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

    open(pub) fn val_sym_a(sc: ScalarSort, v: Val, n: Nat) -> Prop {
        core_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: MirVal, n: Nat) -> Prop {
        mir_val_sym(sc, v, n)
    }

    #[kernel("Machine.corr_core_mir")]
    law val_sym_a_det(sc: ScalarSort, v: Val, n1: Nat, n2: Nat);

    #[kernel("Machine.corr_core_mir")]
    law val_sym_a_sub(sc1: ScalarSort, sc2: ScalarSort, v: Val, n: Nat);

    #[kernel("Machine.corr_core_mir")]
    law lit_sym_a_sound(sc: ScalarSort, v: Val, c: Nat, n: Nat);

    #[kernel("Machine.corr_core_mir")]
    law lit_sym_b_sound(sc: ScalarSort, v: MirVal, c: Nat);

    #[kernel("Machine.corr_core_mir")]
    law val_rel_sym(w: &SimWitness, sc: ScalarSort, v_a: Val, v_b: MirVal, t: MirSt, n: Nat);

    #[kernel("Machine.corr_core_mir")]
    law val_rel_of_sym(w: &SimWitness, sc: ScalarSort, v_a: Val, v_b: MirVal, t: MirSt, n: Nat);

    #[kernel("Machine.corr_core_mir")]
    law sym_a_sound(
        o_a: Tagged,
        args_a: Seq<Val>,
        s: CoreTrace,
        s_out: CoreTrace,
        v_a: Val,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
    );

    #[kernel("Machine.mir_sym_b_sound")]
    law sym_b_sound(
        o_b: MirOp,
        args_b: Seq<MirVal>,
        t: MirSt,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
        raw_args: Seq<Nat>,
        res_nat: Nat,
    );

    #[kernel("Machine.coreMir_repr_sound")]
    law repr_sound(w: &SimWitness);
}

/// Canonical Core-to-MIR simulation `Checker` (`Sim<CoreMir<Wo, X>>`, `Machine.SimCoreMir`).
///
/// Because `ir::pass` implements `CheckerX<A, B>` uniformly for `Sim<K>`, any pass targeting
/// `CoreD<Wo, X> -> MirD<Wo, X>` sets `type C = SimCoreMir<Wo, X>;` and returns `ir::witness::SimWitness`.
pub ghost type SimCoreMir<Wo: Oracle, X: Exts> = Sim<CoreMir<Wo, X>>;
