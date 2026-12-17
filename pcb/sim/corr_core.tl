//! Core-to-Core symbolic correspondence `CorrCore` (`corr_core`) and `SimCore` (`pcb/sim/corr_core.tl`).
//!
//! Ghost-only definitions and laws bound 1-to-1 to `pcb/lean/Sim.lean` (`Pcb.evalChkBin_next_eq_evalWrapBin`,
//! `Pcb.coreOpBeq`, `Pcb.coreOp_eq_of_beq`, `Pcb.coreLitBeq`, `Pcb.coreLit_eq_of_beq`,
//! `Pcb.coreOpToSymOp`, `Pcb.coreSrcOpKind`, `Pcb.coreIsPureB`, `Pcb.coreSupportsRuleA`,
//! `Pcb.coreSupportsRuleB`, `Pcb.coreCheckPureOpPair`, `Pcb.coreCheckSyncOpPair`,
//! `Pcb.coreLitSym`, `Pcb.coreCheckLitSortB`, `Pcb.coreValSym`, `Pcb.coreInterior`,
//! `Pcb.corr_core`, `Pcb.SimCore`).
//!
//! Instantiates `SymCorr<CoreD<Wo, X>, CoreD<Wo, X>>` for Core-to-Core CFG restructuring,
//! CSE, dead-code elimination, token-region tracking, checked-to-unchecked lowering under
//! `NoTrap` citations, and algebraic `Rule` rewrites.

use crate::corelang::dialect::{CoreD, eval_wrap_bin};
use crate::corelang::ext::Exts;
use crate::corelang::ops::{CoreOp, Tagged};
use crate::corelang::tags::PrimKey;
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::val::{Bin, Sg, Val, ValRadix, W};
use crate::dialect::Step;
use crate::pack::bits_test;
use crate::sim::check::Sim;
use crate::sim::rule::{ScalarSort, SymEnv, SymOp};
use crate::sim::symcorr::{Interior, SrcOpKind, SymCorr};
use crate::sim::witness::{Loc, Placement, SimWitness};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Masked-`Nat` checked binary word step (`Pcb.evalChkBin` in `Blk.lean`).
#[kernel("Pcb.evalChkBin")]
pub ghost fn eval_chk_bin(
    b: Bin,
    sg: Sg,
    w: W,
    x: Nat,
    y: Nat,
    fallback: Step<Val, CoreTrace>,
    s: CoreTrace,
) -> Step<Val, CoreTrace>;

/// Exact masked-`Nat` agreement between non-trapping `eval_chk_bin` and wrapping `eval_wrap_bin`
/// (`Pcb.evalChkBin_next_eq_evalWrapBin`).
#[kernel("Pcb.evalChkBin_next_eq_evalWrapBin")]
pub law eval_chk_bin_next_eq_eval_wrap_bin(
    b: Bin,
    sg: Sg,
    w: W,
    pk: PrimKey,
    x: Nat,
    y: Nat,
    s: CoreTrace,
    s_out: CoreTrace,
    v: Val,
)
    requires pk.is_signed() == sg.beq(Sg::S)
        && eval_chk_bin(b, sg, w, x, y, Step::Stuck, s) == Step::Next(Seq::singleton(v), s_out)
    ensures exists res: Nat {
        eval_wrap_bin(b, w, pk, x, y) == Option::Some(res)
            && v == Val::Word(w, res)
            && s_out == s
    };

/// Structural boolean equality on `CoreOp` (`Pcb.coreOpBeq`).
#[kernel("Pcb.coreOpBeq")]
pub ghost fn core_op_beq(a: CoreOp, b: CoreOp) -> (eq: bool)
    ensures eq <==> (a == b);

/// `core_op_beq(a, b) == true` implies `a == b` (`Pcb.coreOp_eq_of_beq`).
#[kernel("Pcb.coreOp_eq_of_beq")]
pub law core_op_eq_of_beq(a: CoreOp, b: CoreOp)
    requires core_op_beq(a, b) == true
    ensures a == b;

/// Structural boolean equality on token-free Core literal `Val`s (`Pcb.coreLitBeq`).
#[kernel("Pcb.coreLitBeq")]
pub ghost fn core_lit_beq(a: Val, b: Val) -> bool;

/// Structural boolean equality on token-free `ValRadix` literals (`Pcb.coreLitRadixBeq`).
#[kernel("Pcb.coreLitRadixBeq")]
pub ghost fn core_lit_radix_beq(a: ValRadix, b: ValRadix) -> bool;

/// `core_lit_beq(v1, v2) == true` implies `v1 == v2` (`Pcb.coreLit_eq_of_beq`).
#[kernel("Pcb.coreLit_eq_of_beq")]
pub law core_lit_eq_of_beq(v1: Val, v2: Val)
    requires core_lit_beq(v1, v2) == true
    ensures v1 == v2;

/// `core_lit_radix_beq(r1, r2) == true` implies `r1 == r2` (`Pcb.coreLitRadix_eq_of_beq`).
#[kernel("Pcb.coreLitRadix_eq_of_beq")]
pub law core_lit_radix_eq_of_beq(r1: ValRadix, r2: ValRadix)
    requires core_lit_radix_beq(r1, r2) == true
    ensures r1 == r2;

/// Maps every `CoreOp` to its `SymOp` reading (`Chk`/`Wrap` share `Word`/`WordSg`,
/// `Index`/`IndexU` share `Elem`, `Update`/`UpdateU` share `ElemUpd`; `Pcb.coreOpToSymOp`).
#[kernel("Pcb.coreOpToSymOp")]
pub ghost fn core_op_to_sym_op(op: CoreOp) -> SymOp;

/// Classifies a `Tagged` Core source op as `PureTotal`, `PureMayTrap`, or `Sync` (`Pcb.coreSrcOpKind`).
#[kernel("Pcb.coreSrcOpKind")]
pub ghost fn core_src_op_kind(t: Tagged) -> SrcOpKind;

/// Whether a `Tagged` Core target op is pure and total (`Pcb.coreIsPureB`).
#[kernel("Pcb.coreIsPureB")]
pub ghost fn core_is_pure_b(t: Tagged) -> bool;

/// Whether a `Tagged` Core source op participates in inline `Rule` rewriting (`Pcb.coreSupportsRuleA`).
#[kernel("Pcb.coreSupportsRuleA")]
pub ghost fn core_supports_rule_a(t: Tagged) -> bool;

/// Whether a `Tagged` Core target op participates in inline `Rule` rewriting (`Pcb.coreSupportsRuleB`).
#[kernel("Pcb.coreSupportsRuleB")]
pub ghost fn core_supports_rule_b(t: Tagged) -> bool;

/// Pure op-pair compatibility for Core-to-Core (identity or checked-to-unchecked lowering; `Pcb.coreCheckPureOpPair`).
#[kernel("Pcb.coreCheckPureOpPair")]
pub ghost fn core_check_pure_op_pair(o_a: Tagged, o_b: Tagged) -> bool;

/// Barrier op-pair compatibility for Core-to-Core (`Pcb.coreCheckSyncOpPair`).
#[kernel("Pcb.coreCheckSyncOpPair")]
pub ghost fn core_check_sync_op_pair(o_a: Tagged, o_b: Tagged) -> bool;

/// Extracts masked `Nat` scalar from `Val::Word` or `Val::Bool` (`Pcb.coreLitSym`).
#[kernel("Pcb.coreLitSym")]
pub ghost fn core_lit_sym(v: Val) -> Option<Nat>;

/// Verifies target literal `v` matches `(sc, c)` (`Pcb.coreCheckLitSortB`).
#[kernel("Pcb.coreCheckLitSortB")]
pub open(pub) ghost fn core_check_lit_sort_b(sc: ScalarSort, v: Val, c: Nat) -> bool;

/// Scalar sort interpretation predicate on Core `Val`s (`Pcb.coreValSym`).
#[kernel("Pcb.coreValSym")]
pub open(pub) ghost fn core_val_sym(sc: ScalarSort, v: Val, n: Nat) -> Prop;

/// Interior identity invariant for Core-to-Core passes (`Pcb.coreInterior`).
#[kernel("Pcb.coreInterior")]
pub ghost fn core_interior<Wo: Oracle, X: Exts>(w: &SimWitness) -> Interior<CoreD<Wo, X>, CoreD<Wo, X>>;

/// **Core-to-Core Symbolic Correspondence (`CorrCore`, `Pcb.corr_core`):**
/// Machine-checked `SymCorr<CoreD<Wo, X>, CoreD<Wo, X>>` marker type bound 1-to-1 to `Pcb.corr_core`.
#[kernel("Pcb.corr_core")]
pub ghost struct CorrCore<Wo: Oracle, X: Exts>;

impl<Wo: Oracle, X: Exts> SymCorr<CoreD<Wo, X>, CoreD<Wo, X>> for CorrCore<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: Tagged) -> SymOp {
        core_op_to_sym_op(o.op)
    }

    open(pub) fn sym_b(o: Tagged) -> SymOp {
        core_op_to_sym_op(o.op)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<CoreD<Wo, X>, CoreD<Wo, X>> {
        core_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: Tagged) -> SrcOpKind {
        core_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: Tagged) -> bool {
        core_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: Tagged) -> bool {
        core_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: Tagged) -> bool {
        core_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: Tagged, o_b: Tagged) -> bool {
        core_check_pure_op_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: Tagged, o_b: Tagged) -> bool {
        core_check_sync_op_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: Val, v_b: Val) -> bool {
        core_lit_beq(v_a, v_b)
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

    open(pub) fn val_sym_a(sc: ScalarSort, v: Val, n: Nat) -> Prop {
        core_val_sym(sc, v, n)
    }

    open(pub) fn val_sym_b(sc: ScalarSort, v: Val, n: Nat) -> Prop {
        core_val_sym(sc, v, n)
    }

    #[kernel("Pcb.corr_core")]
    law val_sym_a_det(sc: ScalarSort, v: Val, n1: Nat, n2: Nat);

    #[kernel("Pcb.corr_core")]
    law val_sym_a_sub(sc1: ScalarSort, sc2: ScalarSort, v: Val, n: Nat);

    #[kernel("Pcb.corr_core")]
    law lit_sym_a_sound(sc: ScalarSort, v: Val, c: Nat, n: Nat);

    #[kernel("Pcb.corr_core")]
    law lit_sym_b_sound(sc: ScalarSort, v: Val, c: Nat);

    #[kernel("Pcb.corr_core")]
    law val_rel_sym(w: &SimWitness, sc: ScalarSort, v_a: Val, v_b: Val, t: CoreTrace, n: Nat);

    #[kernel("Pcb.corr_core")]
    law val_rel_of_sym(w: &SimWitness, sc: ScalarSort, v_a: Val, v_b: Val, t: CoreTrace, n: Nat);

    #[kernel("Pcb.corr_core")]
    law sym_a_sound(
        o_a: Tagged,
        args_a: Seq<Val>,
        s: CoreTrace,
        s_out: CoreTrace,
        v_a: Val,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
    );

    #[kernel("Pcb.corr_core")]
    law sym_b_sound(
        o_b: Tagged,
        args_b: Seq<Val>,
        t: CoreTrace,
        arg_sorts: Seq<ScalarSort>,
        out_sort: ScalarSort,
        raw_args: Seq<Nat>,
        res_nat: Nat,
    );

    #[kernel("Pcb.corr_core")]
    law repr_sound(w: &SimWitness);
}

/// Canonical Core-to-Core simulation `Checker` (`Sim<CorrCore<Wo, X>>`, `Pcb.SimCore`).
pub ghost type SimCore<Wo: Oracle, X: Exts> = Sim<CorrCore<Wo, X>>;
