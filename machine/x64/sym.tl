//! Symbolic correspondences `MirX64Sel` (`MIR -> x64.sel`), `MirX64` (`MIR -> x64.phys`), and
//! `SelX64Phys` (`x64.sel -> x64.phys`) (`machine/x64/sym.tl`).
//!
//! Instantiates `pcb::sim::symcorr::SymCorr` for x86-64 instruction selection (`isel.tl`) and
//! register allocation (`ra.tl`), covering two-address ALU lowering, guarded `cqo`/`idiv` & `div`,
//! `rcx`-constrained shifts, `lea` address folding, `jo`/`jb` checked-arithmetic trap fusion,
//! `lzcnt`/`tzcnt`/`popcnt`/`bswap`/`crc32` extension ops, and `NoTrap`-cited check elision.
//!
//! 100% ghost-only: zero executable items.

use crate::mir::dialect::{MirD, MirOp, MirSt, MirVal, mir_op_to_sym_op, project_mir_val};
use crate::mir::sym::{mir_check_lit_sort_b, mir_lit_sym, mir_val_sym};
use crate::x64::dialect::{
    X64PhysD, X64PhysOp, X64PhysSt, X64SelD, X64SelOp, x64_sel_op_to_sym_op, x64_sel_step_op,
};
use ir::dialect::DefaultOracle;
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::check::MachIface;
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Bin, Sg, Val, W};
use pcb::dialect::FunId;
use pcb::pack::bits_test;
use pcb::sim::check::Sim;
use pcb::sim::corr_core::{core_check_lit_sort_b, core_lit_beq, core_lit_sym, core_val_sym};
use pcb::sim::rule::{ScalarSort, SymEnv, SymOp};
use pcb::sim::symcorr::{Interior, SrcOpKind, SymCorr};
use pcb::sim::witness::{Loc, Placement, SimWitness};

// ---- MIR Source & x86-64 Operation Classification Helpers -------------------------------------------

/// Classifies a source `MirOp` as `PureTotal`, `PureMayTrap`, or `Sync` for x86-64 passes.
pub open(pub) ghost fn x64_mir_src_op_kind(op: MirOp) -> SrcOpKind {
    match op {
        MirOp::Wrap(_, _, _)
        | MirOp::Cmp(_, _, _)
        | MirOp::Widen(_, _, _)
        | MirOp::Trunc(_, _)
        | MirOp::Not(_)
        | MirOp::BNot
        | MirOp::Select
        | MirOp::Make(_, _)
        | MirOp::Get(_)
        | MirOp::Tag
        | MirOp::ArrSplat(_)
        | MirOp::IndexU
        | MirOp::Len
        | MirOp::PtrAdd(_)
        | MirOp::FnRef(_)
        | MirOp::Ext(_) => SrcOpKind::PureTotal,
        MirOp::Chk(_, _, _)
        | MirOp::Narrow(_, _, _, _)
        | MirOp::Index
        | MirOp::SubSlice => SrcOpKind::PureMayTrap,
        MirOp::Take(_)
        | MirOp::SetField(_)
        | MirOp::Update
        | MirOp::UpdateU
        | MirOp::Load(_)
        | MirOp::Store(_)
        | MirOp::TokOp(_)
        | MirOp::SliceOf(_) => SrcOpKind::Sync,
    }
}

/// Whether source `MirOp` participates in inline symbolic `Rule` rewriting.
pub open(pub) ghost fn x64_mir_supports_rule_a(op: MirOp) -> bool {
    match op {
        MirOp::Wrap(_, _, _)
        | MirOp::Chk(_, _, _)
        | MirOp::Cmp(_, _, _)
        | MirOp::Widen(_, _, _)
        | MirOp::Trunc(_, _)
        | MirOp::Not(_)
        | MirOp::BNot
        | MirOp::Select
        | MirOp::Ext(_) => true,
        _ => false,
    }
}

/// Symbolic reading of `X64PhysOp` into `pcb::sim::rule::SymOp`.
pub open(pub) ghost fn x64_phys_op_to_sym_op(op: X64PhysOp) -> SymOp {
    match op {
        X64PhysOp::Sel(sop) => x64_sel_op_to_sym_op(sop),
        X64PhysOp::MovLoadPhys(_, _, _) => SymOp::Load(0),
        X64PhysOp::MovStorePhys(_, _, _) => SymOp::Store(0),
        X64PhysOp::TrapIf(_, _) => SymOp::BoolNot,
        X64PhysOp::ProbeTouch(_) => SymOp::Store(0),
    }
}

/// Whether target `X64SelOp` is pure and single-result.
pub open(pub) ghost fn x64_sel_is_pure_b(op: X64SelOp) -> bool {
    match op {
        X64SelOp::Mir(m) => match x64_mir_src_op_kind(m) {
            SrcOpKind::PureTotal => true,
            _ => false,
        },
        X64SelOp::TwoAddrAlu(_, _)
        | X64SelOp::ShiftCl(_, _, _)
        | X64SelOp::LeaAddr
        | X64SelOp::Lzcnt(_)
        | X64SelOp::Tzcnt(_)
        | X64SelOp::Popcnt(_)
        | X64SelOp::Bswap(_)
        | X64SelOp::Crc32c(_) => true,
        X64SelOp::AddTrap(_, _)
        | X64SelOp::SubTrap(_, _)
        | X64SelOp::ImulTrap(_, _)
        | X64SelOp::CqoIdiv(_, _, _) => false,
    }
}

/// Whether target `X64SelOp` participates in inline symbolic `Rule` rewriting under arbitrary `Exts`:
/// covers pure MIR ops plus built-in two-address ALU and `rcx`-shift ops whose `SymOp` readings
/// (`SymOp::Word` / `SymOp::WordSg`) do not depend on external `OpKey` interpretations.
pub open(pub) ghost fn x64_sel_supports_rule_b(op: X64SelOp) -> bool {
    match op {
        X64SelOp::Mir(m) => x64_mir_supports_rule_a(m) && x64_sel_is_pure_b(op),
        X64SelOp::TwoAddrAlu(b, _) => match b {
            Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => true,
            _ => false,
        },
        X64SelOp::ShiftCl(b, _, _) => match b {
            Bin::Shl | Bin::Shr => true,
            _ => false,
        },
        X64SelOp::LeaAddr
        | X64SelOp::Lzcnt(_)
        | X64SelOp::Tzcnt(_)
        | X64SelOp::Popcnt(_)
        | X64SelOp::Bswap(_)
        | X64SelOp::Crc32c(_)
        | X64SelOp::AddTrap(_, _)
        | X64SelOp::SubTrap(_, _)
        | X64SelOp::ImulTrap(_, _)
        | X64SelOp::CqoIdiv(_, _, _) => false,
    }
}

/// Whether target `X64PhysOp` is pure and single-result.
pub open(pub) ghost fn x64_phys_is_pure_b(op: X64PhysOp) -> bool {
    match op {
        X64PhysOp::Sel(sop) => x64_sel_is_pure_b(sop),
        X64PhysOp::MovLoadPhys(_, _, _)
        | X64PhysOp::MovStorePhys(_, _, _)
        | X64PhysOp::TrapIf(_, _)
        | X64PhysOp::ProbeTouch(_) => false,
    }
}

/// Whether target `X64PhysOp` participates in inline symbolic `Rule` rewriting.
pub open(pub) ghost fn x64_phys_supports_rule_b(op: X64PhysOp) -> bool {
    match op {
        X64PhysOp::Sel(sop) => x64_sel_supports_rule_b(sop),
        _ => false,
    }
}

/// Pure op-pair check for MIR -> `x64.sel`: covers exact pure lowering, two-address ALU lowering,
/// `rcx` variable shifts, and `NoTrap`-cited check elision (`Chk` -> `Wrap`/`TwoAddrAlu`/`ShiftCl`).
pub open(pub) ghost fn mir_x64_sel_check_pure_pair(o_a: MirOp, o_b: X64SelOp) -> bool {
    match (o_a, o_b) {
        (m_a, X64SelOp::Mir(m_b)) => {
            if m_a == m_b && x64_sel_is_pure_b(o_b) {
                true
            } else {
                match (m_a, m_b) {
                    (MirOp::Chk(b_a, sg_a, w_a), MirOp::Wrap(b_b, w_b, pk)) => {
                        b_a == b_b && w_a == w_b && pk.is_signed() == sg_a.beq(Sg::S)
                    }
                    (MirOp::Index, MirOp::IndexU) => true,
                    _ => false,
                }
            }
        }
        (MirOp::Wrap(b_a, w_a, _), X64SelOp::TwoAddrAlu(b_b, w_b)) => {
            b_a == b_b
                && w_a == w_b
                && match b_a {
                    Bin::Add | Bin::Sub | Bin::Mul | Bin::And | Bin::Or | Bin::Xor => true,
                    _ => false,
                }
        }
        (MirOp::Chk(b_a, _, w_a), X64SelOp::TwoAddrAlu(b_b, w_b)) => {
            b_a == b_b
                && w_a == w_b
                && match b_a {
                    Bin::Add | Bin::Sub | Bin::Mul => true,
                    _ => false,
                }
        }
        (MirOp::Wrap(b_a, w_a, pk), X64SelOp::ShiftCl(b_b, sg_b, w_b)) => {
            b_a == b_b
                && w_a == w_b
                && pk.is_signed() == sg_b.beq(Sg::S)
                && match b_a {
                    Bin::Shl | Bin::Shr => true,
                    _ => false,
                }
        }
        (MirOp::Chk(b_a, sg_a, w_a), X64SelOp::ShiftCl(b_b, sg_b, w_b)) => {
            b_a == b_b
                && sg_a == sg_b
                && w_a == w_b
                && match b_a {
                    Bin::Shl | Bin::Shr => true,
                    _ => false,
                }
        }
        _ => false,
    }
}

/// Synchronized op-pair check for MIR -> `x64.sel`: covers exact MIR passthrough plus checked
/// `Add`/`Sub`/`Mul` lowered to `jo`/`jb` trap branches and `Div`/`Rem` lowered to guarded `cqo`/`idiv`.
pub open(pub) ghost fn mir_x64_sel_check_sync_pair(o_a: MirOp, o_b: X64SelOp) -> bool {
    match (o_a, o_b) {
        (m_a, X64SelOp::Mir(m_b)) => m_a == m_b,
        (MirOp::Chk(Bin::Add, sg_a, w_a), X64SelOp::AddTrap(sg_b, w_b)) => {
            sg_a == sg_b && w_a == w_b
        }
        (MirOp::Chk(Bin::Sub, sg_a, w_a), X64SelOp::SubTrap(sg_b, w_b)) => {
            sg_a == sg_b && w_a == w_b
        }
        (MirOp::Chk(Bin::Mul, sg_a, w_a), X64SelOp::ImulTrap(sg_b, w_b)) => {
            sg_a == sg_b && w_a == w_b
        }
        (MirOp::Chk(Bin::Div, sg_a, w_a), X64SelOp::CqoIdiv(sg_b, w_b, false)) => {
            sg_a == sg_b && w_a == w_b
        }
        (MirOp::Chk(Bin::Rem, sg_a, w_a), X64SelOp::CqoIdiv(sg_b, w_b, true)) => {
            sg_a == sg_b && w_a == w_b
        }
        _ => false,
    }
}

/// Pure op-pair check for MIR -> `x64.phys`.
pub open(pub) ghost fn mir_x64_check_pure_pair(o_a: MirOp, o_b: X64PhysOp) -> bool {
    match o_b {
        X64PhysOp::Sel(sop) => mir_x64_sel_check_pure_pair(o_a, sop),
        _ => false,
    }
}

/// Synchronized op-pair check for MIR -> `x64.phys`.
pub open(pub) ghost fn mir_x64_check_sync_pair(o_a: MirOp, o_b: X64PhysOp) -> bool {
    match o_b {
        X64PhysOp::Sel(sop) => mir_x64_sel_check_sync_pair(o_a, sop),
        _ => false,
    }
}

/// Literal equality check between MIR `MirVal` and physical `Val`.
pub open(pub) ghost fn mir_x64_lit_eq(v_a: MirVal, v_b: Val) -> bool {
    core_lit_beq(project_mir_val(v_a), v_b)
}

/// Literal equality check between two `MirVal`s for MIR -> `x64.sel`.
pub open(pub) ghost fn mir_x64_sel_lit_eq(v_a: MirVal, v_b: MirVal) -> bool {
    core_lit_beq(project_mir_val(v_a), project_mir_val(v_b))
}

/// Interior invariant for MIR -> `x64.phys` connecting `MirVal`/`MirSt` to `Val`/`X64PhysSt`.
pub open(pub) ghost fn mir_x64_interior<Wo: Oracle, X: Exts>(
    _w: &SimWitness,
) -> Interior<MirD<Wo, X>, X64PhysD<Wo, X>> {
    Interior {
        val_rel: |va: MirVal, vb: Val, _t: X64PhysSt| -> Prop { project_mir_val(va) == vb },
        st_rel: |_fi: MachIface,
                 _fid: FunId,
                 _a0: Seq<MirVal>,
                 _s0: MirSt,
                 _b0: Seq<Val>,
                 t0: X64PhysSt,
                 s: MirSt,
                 t: X64PhysSt|
         -> Prop {
            s.trace == t.trace
                && t.stack_base == t0.stack_base
                && t.stack_len == t0.stack_len
                && t.guard_base == t0.guard_base
                && t.guard_len == t0.guard_len
        },
        entry_sound: by crush,
        return_sound: by crush,
        call_init_sound: by crush,
        call_ret_sound: by crush,
        tailcall_ret_sound: by crush,
        ext_call_sound: by crush,
        test_sound: by crush,
        key_sound: by crush,
        fn_target_sound: by crush,
    }
}

/// Interior invariant for MIR -> `x64.sel` (identity value and trace relation).
pub open(pub) ghost fn mir_x64_sel_interior<Wo: Oracle, X: Exts>(
    _w: &SimWitness,
) -> Interior<MirD<Wo, X>, X64SelD<Wo, X>> {
    Interior {
        val_rel: |va: MirVal, vb: MirVal, _t: MirSt| -> Prop {
            project_mir_val(va) == project_mir_val(vb)
        },
        st_rel: |_fi: MachIface,
                 _fid: FunId,
                 _a0: Seq<MirVal>,
                 _s0: MirSt,
                 _b0: Seq<MirVal>,
                 _t0: MirSt,
                 s: MirSt,
                 t: MirSt|
         -> Prop { s.trace == t.trace },
        entry_sound: by crush,
        return_sound: by crush,
        call_init_sound: by crush,
        call_ret_sound: by crush,
        tailcall_ret_sound: by crush,
        ext_call_sound: by crush,
        test_sound: by crush,
        key_sound: by crush,
        fn_target_sound: by crush,
    }
}

// ---- `MirX64`: `SymCorr<MirD, X64PhysD>` & `SimMirX64` ----------------------------------------------

/// **MIR-to-Physical-x86-64 Symbolic Correspondence (`MirX64`):**
/// `SymCorr<MirD<Wo, X>, X64PhysD<Wo, X>>` covering two-address ALU lowering, `cqo`/`idiv`,
/// `rcx` shifts, `NoTrap`-cited check elision, and `jo`/`jb` trap fusion.
pub ghost struct MirX64<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<MirD<Wo, X>, X64PhysD<Wo, X>> for MirX64<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: X64PhysOp) -> SymOp {
        x64_phys_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<MirD<Wo, X>, X64PhysD<Wo, X>> {
        mir_x64_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: MirOp) -> SrcOpKind {
        x64_mir_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: X64PhysOp) -> bool {
        x64_phys_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: MirOp) -> bool {
        x64_mir_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: X64PhysOp) -> bool {
        x64_phys_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: MirOp, o_b: X64PhysOp) -> bool {
        mir_x64_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: MirOp, o_b: X64PhysOp) -> bool {
        mir_x64_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: Val) -> bool {
        mir_x64_lit_eq(v_a, v_b)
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

    law val_sym_a_det(sc, v, n1, n2) by crush([mir_val_sym]);

    law val_sym_a_sub(sc1, sc2, v, n) by crush([mir_val_sym]);

    law lit_sym_a_sound(sc, v, c, n) by crush([mir_lit_sym, mir_val_sym]);

    law lit_sym_b_sound(sc, v, c) by crush([core_check_lit_sort_b, core_val_sym]);

    law val_rel_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_x64_interior, mir_val_sym, core_val_sym, project_mir_val]);

    law val_rel_of_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_x64_interior, mir_val_sym, core_val_sym, project_mir_val]);

    law sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)
        by crush([x64_mir_supports_rule_a, mir_op_to_sym_op]);

    law sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)
        by crush([x64_phys_supports_rule_b, x64_phys_op_to_sym_op]);

    law repr_sound(w)
        by crush([
            mir_x64_interior,
            mir_x64_check_pure_pair,
            mir_x64_check_sync_pair,
            mir_x64_lit_eq,
        ]);
}

/// Simulation checker `Sim<MirX64<Wo, X>>` for MIR -> `x64.phys`.
pub ghost type SimMirX64<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<MirX64<Wo, X>>;

// ---- `MirX64Sel`: `SymCorr<MirD, X64SelD>` & `SimMirX64Sel` (Isel Pass) -----------------------------

/// **MIR-to-Selected-x86-64 Symbolic Correspondence (`MirX64Sel`):**
/// `SymCorr<MirD<Wo, X>, X64SelD<Wo, X>>` backing `machine/x64/isel.tl`.
pub ghost struct MirX64Sel<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<MirD<Wo, X>, X64SelD<Wo, X>> for MirX64Sel<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: MirOp) -> SymOp {
        mir_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: X64SelOp) -> SymOp {
        x64_sel_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<MirD<Wo, X>, X64SelD<Wo, X>> {
        mir_x64_sel_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: MirOp) -> SrcOpKind {
        x64_mir_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: X64SelOp) -> bool {
        x64_sel_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: MirOp) -> bool {
        x64_mir_supports_rule_a(o)
    }

    open(pub) fn supports_rule_b(o: X64SelOp) -> bool {
        x64_sel_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: MirOp, o_b: X64SelOp) -> bool {
        mir_x64_sel_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: MirOp, o_b: X64SelOp) -> bool {
        mir_x64_sel_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: MirVal) -> bool {
        mir_x64_sel_lit_eq(v_a, v_b)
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

    law val_sym_a_det(sc, v, n1, n2) by crush([mir_val_sym]);

    law val_sym_a_sub(sc1, sc2, v, n) by crush([mir_val_sym]);

    law lit_sym_a_sound(sc, v, c, n) by crush([mir_lit_sym, mir_val_sym]);

    law lit_sym_b_sound(sc, v, c) by crush([mir_check_lit_sort_b, mir_val_sym]);

    law val_rel_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_x64_sel_interior, mir_val_sym, project_mir_val]);

    law val_rel_of_sym(w, sc, v_a, v_b, t, n)
        by crush([mir_x64_sel_interior, mir_val_sym, project_mir_val]);

    law sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)
        by crush([x64_mir_supports_rule_a, mir_op_to_sym_op]);

    law sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)
        by crush([x64_sel_supports_rule_b, x64_sel_op_to_sym_op]);

    law repr_sound(w)
        by crush([
            mir_x64_sel_interior,
            mir_x64_sel_check_pure_pair,
            mir_x64_sel_check_sync_pair,
            mir_x64_sel_lit_eq,
        ]);
}

/// Simulation checker `Sim<MirX64Sel<Wo, X>>` for MIR -> `x64.sel` (Isel pass).
pub ghost type SimMirX64Sel<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<MirX64Sel<Wo, X>>;

// ---- `SelX64Phys`: `SymCorr<X64SelD, X64PhysD>` (RA Pass) -------------------------------------------

/// Classifies an `X64SelOp` as `PureTotal`, `PureMayTrap`, or `Sync` for `x64.sel -> x64.phys`.
pub open(pub) ghost fn x64_sel_src_op_kind(op: X64SelOp) -> SrcOpKind {
    match op {
        X64SelOp::Mir(m) => x64_mir_src_op_kind(m),
        X64SelOp::AddTrap(_, _)
        | X64SelOp::SubTrap(_, _)
        | X64SelOp::ImulTrap(_, _)
        | X64SelOp::CqoIdiv(_, _, _) => SrcOpKind::Sync,
        X64SelOp::TwoAddrAlu(_, _)
        | X64SelOp::ShiftCl(_, _, _)
        | X64SelOp::LeaAddr
        | X64SelOp::Lzcnt(_)
        | X64SelOp::Tzcnt(_)
        | X64SelOp::Popcnt(_)
        | X64SelOp::Bswap(_)
        | X64SelOp::Crc32c(_) => SrcOpKind::PureTotal,
    }
}

/// Pure op-pair check for `x64.sel -> x64.phys`: matches `op` lowered into `X64PhysOp::Sel(op)`
/// or pure MIR check-elision pairs.
pub open(pub) ghost fn sel_x64_phys_check_pure_pair(o_a: X64SelOp, o_b: X64PhysOp) -> bool {
    match (o_a, o_b) {
        (X64SelOp::Mir(m_a), X64PhysOp::Sel(X64SelOp::Mir(m_b))) => {
            mir_x64_check_pure_pair(m_a, X64PhysOp::Sel(X64SelOp::Mir(m_b)))
        }
        (s_a, X64PhysOp::Sel(s_b)) => s_a == s_b && x64_sel_is_pure_b(s_b),
        _ => false,
    }
}

/// Synchronized op-pair check for `x64.sel -> x64.phys`: matches identical `X64SelOp` wrapped in
/// `X64PhysOp::Sel`.
pub open(pub) ghost fn sel_x64_phys_check_sync_pair(o_a: X64SelOp, o_b: X64PhysOp) -> bool {
    match o_b {
        X64PhysOp::Sel(s_b) => o_a == s_b,
        _ => false,
    }
}

/// Interior invariant for `x64.sel -> x64.phys`.
pub open(pub) ghost fn sel_x64_phys_interior<Wo: Oracle, X: Exts>(
    w: &SimWitness,
) -> Interior<X64SelD<Wo, X>, X64PhysD<Wo, X>> {
    let base = mir_x64_interior::<Wo, X>(w);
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

/// **Selected-to-Physical-x86-64 Symbolic Correspondence (`SelX64Phys`):**
/// Connects `X64SelD<Wo, X>` to `X64PhysD<Wo, X>` for register allocation (`machine/x64/ra.tl`),
/// composing with `MirX64Sel` via `Composes::compose_canonical` to match `MirX64`.
pub ghost struct SelX64Phys<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> SymCorr<X64SelD<Wo, X>, X64PhysD<Wo, X>> for SelX64Phys<Wo, X> {
    open(pub) fn sym_env() -> SymEnv {
        SymEnv::of_exts::<X>(W::W64)
    }

    open(pub) fn sym_a(o: X64SelOp) -> SymOp {
        x64_sel_op_to_sym_op(o)
    }

    open(pub) fn sym_b(o: X64PhysOp) -> SymOp {
        x64_phys_op_to_sym_op(o)
    }

    open(pub) fn inv(w: &SimWitness) -> Interior<X64SelD<Wo, X>, X64PhysD<Wo, X>> {
        sel_x64_phys_interior::<Wo, X>(w)
    }

    open(pub) fn op_kind_a(o: X64SelOp) -> SrcOpKind {
        x64_sel_src_op_kind(o)
    }

    open(pub) fn is_pure_b(o: X64PhysOp) -> bool {
        x64_phys_is_pure_b(o)
    }

    open(pub) fn supports_rule_a(o: X64SelOp) -> bool {
        x64_sel_supports_rule_b(o)
    }

    open(pub) fn supports_rule_b(o: X64PhysOp) -> bool {
        x64_phys_supports_rule_b(o)
    }

    open(pub) fn check_pure_op_pair(o_a: X64SelOp, o_b: X64PhysOp) -> bool {
        sel_x64_phys_check_pure_pair(o_a, o_b)
    }

    open(pub) fn check_sync_op_pair(o_a: X64SelOp, o_b: X64PhysOp) -> bool {
        sel_x64_phys_check_sync_pair(o_a, o_b)
    }

    open(pub) fn lit_sym_a(v: MirVal) -> Option<Nat> {
        mir_lit_sym(v)
    }

    open(pub) fn lit_sym_b(v: Val) -> Option<Nat> {
        core_lit_sym(v)
    }

    open(pub) fn lit_eq(v_a: MirVal, v_b: Val) -> bool {
        mir_x64_lit_eq(v_a, v_b)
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
        by crush([MirX64::<Wo, X>::val_sym_a_det(sc, v, n1, n2)]);

    law val_sym_a_sub(sc1, sc2, v, n)
        by crush([MirX64::<Wo, X>::val_sym_a_sub(sc1, sc2, v, n)]);

    law lit_sym_a_sound(sc, v, c, n)
        by crush([MirX64::<Wo, X>::lit_sym_a_sound(sc, v, c, n)]);

    law lit_sym_b_sound(sc, v, c)
        by crush([MirX64::<Wo, X>::lit_sym_b_sound(sc, v, c)]);

    law val_rel_sym(w, sc, v_a, v_b, t, n)
        by crush([MirX64::<Wo, X>::val_rel_sym(w, sc, v_a, v_b, t, n), sel_x64_phys_interior]);

    law val_rel_of_sym(w, sc, v_a, v_b, t, n)
        by crush([MirX64::<Wo, X>::val_rel_of_sym(w, sc, v_a, v_b, t, n), sel_x64_phys_interior]);

    law sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)
        by crush([
            x64_sel_supports_rule_b,
            x64_sel_op_to_sym_op,
            x64_sel_step_op,
            MirX64::<Wo, X>::sym_a_sound,
        ]);

    law sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)
        by crush([MirX64::<Wo, X>::sym_b_sound(o_b, args_b, t, arg_sorts, out_sort, raw_args, res_nat)]);

    law repr_sound(w)
        by crush([MirX64::<Wo, X>::repr_sound(w), sel_x64_phys_interior]);
}

/// Simulation checker `Sim<SelX64Phys<Wo, X>>` for `x64.sel` -> `x64.phys` (RA pass).
pub ghost type SimSelX64Phys<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts> = Sim<SelX64Phys<Wo, X>>;
