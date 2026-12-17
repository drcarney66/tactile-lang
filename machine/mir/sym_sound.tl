//! Core->MIR memory-bridge and `SymCorr<CoreD, MirD>` soundness bindings (`machine/mir/sym_sound.tl`).
//!
//! Ghost-only theorem bindings matched 1-to-1 against `machine/lean/CoreMir.lean` (`machine/lock.toml`
//! `[theorems] core_mir`), verified in Lean 4.35 under the strict two-axiom policy `{propext, Quot.sound}`:
//! 1. Canonical value embedding/projection and flat-memory cell laws;
//! 2. `SymCorr<CoreD, MirD>` core soundness laws (`sym_a_sound`, `sym_b_sound`, `repr_sound`) and
//!    canonical composition (`compose_canonical`);
//! 3. Packed `RegionFacts` O(1) bit-test loads and kill-mask stores with post-fixpoint `LiveSet`;
//! 4. In-place `SetField`/`Update` and disjoint `&mut` calls via `pcb::blk::wf::wf_tokens_disjoint`;
//! 5. `Freeze` -> `SliceOf` -> `Thaw` token discipline and frozen-write refusal;
//! 6. Callee `MachIface` footprint framing (`mir_call_footprint_frame_sound`);
//! 7. `NoTrap`-cited check dropping (`Chk` -> `Wrap`, `Index` -> `IndexU`, `Update` -> `UpdateU`)
//!    and end-to-end `mir_notrap_sim_sound`.

use crate::mir::dialect::{
    MirD, MirOp, MirRegion, MirSt, MirVal, embed_core_val, mir_op_to_sym_op, mir_step_op,
    mir_val_matches_core, mir_write_allowed, project_mir_val,
};
use crate::mir::footprint::mir_footprint_frame;
use crate::mir::sym::{
    CoreMir, check_store_live_safe, core_mir_check_pure_pair, core_mir_check_sync_pair,
    core_mir_interior, core_mir_lit_eq, kill_mask_covers_addr, mir_mem_agrees_regions,
    mir_supports_rule_b, mir_val_sym,
};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::blk::syntax::{Fun, Prog};
use pcb::blk::wf::{fn_args_tok_typed, reachable_live, wf};
use pcb::check::{Composes, DialectBoundary, MachIface, iface_rel};
use pcb::corelang::dialect::CoreD;
use pcb::corelang::ext::Exts;
use pcb::corelang::ops::{CoreOp, Tagged};
use pcb::corelang::tags::{PrimKey, SurfTag};
use pcb::corelang::tok::{OptVal, OptValRadix, Tok, val_addr, vals_disjoint};
use pcb::corelang::trace::{CoreTrace, Oracle, oracle_keeps_ext};
use pcb::corelang::types::TyIx;
use pcb::corelang::val::{Bin, Sg, Val, ValRadix, W};
use pcb::dialect::{Dialect, FunId, Step};
use pcb::model::lemmas::core_eq_safe;
use pcb::pack::{bits_diff, bits_disjoint, bits_test};
use pcb::radix::{Radix, radix_tier_for};
use pcb::refine::{calls_refine, fun_has_call_ind, list_rel2, refines_at_upto};
use pcb::sim::check::sim_check_fun;
use pcb::sim::corr_core::{core_op_to_sym_op, core_src_op_kind, core_supports_rule_a, core_val_sym};
use pcb::sim::rule::{ScalarSort, SymEnv, SymOp, rule_check, sym_eval_op, sym_op_sorts};
use pcb::sim::symcorr::{SymCorr, list_rel3, repr_law};
use pcb::sim::witness::{Loc, Placement, SimWitness, sim_cites};
use pcb::tree::Tree;
use std::iter::seq_map;

/// Kernel helper freezing initialized cells of `OptValRadix` into a `Radix<Val>` slice backing
/// (`Pcb.freezeCellsToSliceAux` in `pcb/lean/Blk.lean`).
#[kernel("Pcb.freezeCellsToSliceAux")]
pub ghost fn freeze_cells_to_slice_aux(
    cells: OptValRadix,
    tier: Nat,
    count: Nat,
    acc: Radix<Val>,
) -> Option<Radix<Val>>;

// ============================================================================
// 1. Value Embedding, Projection, and Flat-Memory Cell Laws (`CoreMir.lean`)
// ============================================================================

/// Every Core `Val` matches its MIR embedding `embed_core_val(v)` (`Machine.mirValMatchesCore_embed`).
#[kernel("Machine.mirValMatchesCore_embed")]
pub law mir_val_matches_core_embed(v: Val)
    ensures mir_val_matches_core(v, embed_core_val(v));

/// Projecting an embedded Core value recovers `v` identically (`Machine.projectMirVal_embed`).
#[kernel("Machine.projectMirVal_embed")]
pub law project_mir_val_embed(v: Val)
    ensures project_mir_val(embed_core_val(v)) == v;

/// Any `MirVal` matching Core `v_a` projects back to `v_a` (`Machine.projectMirVal_eq_of_matches`).
#[kernel("Machine.projectMirVal_eq_of_matches")]
pub law project_mir_val_eq_of_matches(v_a: Val, v_b: MirVal)
    requires mir_val_matches_core(v_a, v_b)
    ensures project_mir_val(v_b) == v_a;

/// Pointwise matching between Core and MIR value lists implies `bs.map(project_mir_val) == as_vals`
/// (`Machine.listProject_eq_of_matches`).
#[kernel("Machine.listProject_eq_of_matches")]
pub law list_project_eq_of_matches(as_vals: Seq<Val>, bs: Seq<MirVal>)
    requires list_rel2(mir_val_matches_core, as_vals, bs)
    ensures seq_map(bs, project_mir_val) == as_vals;

/// Embedding every element of `vs` preserves pointwise `mir_val_matches_core` (`Machine.listMatches_embed`).
#[kernel("Machine.listMatches_embed")]
pub law list_matches_embed(vs: Seq<Val>)
    ensures list_rel2(mir_val_matches_core, vs, seq_map(vs, embed_core_val));

/// Pointwise `mir_val_matches_core` uniquely determines the Core value sequence from `bs`
/// (`Machine.listMatches_det`).
#[kernel("Machine.listMatches_det")]
pub law list_matches_det(as1: Seq<Val>, as2: Seq<Val>, bs: Seq<MirVal>)
    requires list_rel2(mir_val_matches_core, as1, bs)
        && list_rel2(mir_val_matches_core, as2, bs)
    ensures as1 == as2;

/// Reading at `addr` immediately after `st.write_cell(addr, v)` returns `Option::Some(v)`
/// (`Machine.MirSt.writeCell_self`).
#[kernel("Machine.MirSt.writeCell_self")]
pub law mir_st_write_cell_self(st: MirSt, addr: Nat, v: Val)
    ensures (st.write_cell(addr, v).mem)(addr) == Option::Some(v);

/// Writing `addr` leaves every distinct memory address `a != addr` unchanged (`Machine.MirSt.writeCell_ne`).
#[kernel("Machine.MirSt.writeCell_ne")]
pub law mir_st_write_cell_ne(st: MirSt, addr: Nat, a: Nat, v: Val)
    requires a != addr
    ensures (st.write_cell(addr, v).mem)(a) == (st.mem)(a);

/// Structural literal equality `core_mir_lit_eq(v_a, v_b) == true` establishes `mir_val_matches_core`
/// (`Machine.coreMirLitEq_sound`).
#[kernel("Machine.coreMirLitEq_sound")]
pub law core_mir_lit_eq_sound(v_a: Val, v_b: MirVal)
    requires core_mir_lit_eq(v_a, v_b) == true
    ensures mir_val_matches_core(v_a, v_b);

// ============================================================================
// 2. `SymCorr<CoreD, MirD>` Soundness & Canonical Composition (`CoreMir.lean`)
// ============================================================================

/// **Law 1 (`sym_a_sound`):** source `CoreD` operations compute `sym_eval_op`
/// cleanly under `CoreMir::<Wo, X>` (delegated from `Machine.corr_core_mir` / `Pcb.corr_core`).
pub law core_mir_sym_a_sound<Wo: Oracle, X: Exts>(
    o_a: Tagged,
    args_a: Seq<Val>,
    s: CoreTrace,
    s_out: CoreTrace,
    v_a: Val,
    arg_sorts: Seq<ScalarSort>,
    out_sort: ScalarSort,
)
    requires core_supports_rule_a(o_a) == true
        && sym_op_sorts(&SymEnv::of_exts::<X>(W::W64), core_op_to_sym_op(o_a.op))
            == Option::Some((arg_sorts, out_sort))
        && CoreD::<Wo, X>::op(o_a, args_a, s) == Step::Next(Seq::singleton(v_a), s_out)
    ensures exists raw_args: Seq<Nat>, res_nat: Nat {
        list_rel3(core_val_sym, arg_sorts, args_a, raw_args)
            && sym_eval_op(&SymEnv::of_exts::<X>(W::W64), core_op_to_sym_op(o_a.op), raw_args)
                == Option::Some(res_nat)
            && core_val_sym(out_sort, v_a, res_nat)
    }
    by crush([CoreMir::<Wo, X>::sym_a_sound(o_a, args_a, s, s_out, v_a, arg_sorts, out_sort)]);

/// **Law 2 (`sym_b_sound`):** every rule-supported `MirOp` computes `sym_eval_op`
/// cleanly in `MirD<Wo, X>` (`Machine.mir_sym_b_sound`).
#[kernel("Machine.mir_sym_b_sound")]
pub law mir_sym_b_sound<Wo: Oracle, X: Exts>(
    o_b: MirOp,
    args_b: Seq<MirVal>,
    t: MirSt,
    arg_sorts: Seq<ScalarSort>,
    out_sort: ScalarSort,
    raw_args: Seq<Nat>,
    res_nat: Nat,
)
    requires mir_supports_rule_b(o_b) == true
        && sym_op_sorts(&SymEnv::of_exts::<X>(W::W64), mir_op_to_sym_op(o_b))
            == Option::Some((arg_sorts, out_sort))
        && list_rel3(mir_val_sym, arg_sorts, args_b, raw_args)
        && sym_eval_op(&SymEnv::of_exts::<X>(W::W64), mir_op_to_sym_op(o_b), raw_args)
            == Option::Some(res_nat)
    ensures exists v_b: MirVal {
        MirD::<Wo, X>::op(o_b, args_b, t) == Step::Next(Seq::singleton(v_b), t)
            && mir_val_sym(out_sort, v_b, res_nat)
    };

/// **Law 3 (`repr_sound`):** Core->MIR representation preservation covering pure
/// DAG ops, `NoTrap`-dropped checks (`Chk` -> `Wrap`, `Index` -> `IndexU`, `Update` -> `UpdateU`),
/// synchronized memory/token ops, and literals (`Machine.coreMir_repr_sound`).
#[kernel("Machine.coreMir_repr_sound")]
pub law core_mir_repr_sound<Wo: Oracle, X: Exts>(w: &SimWitness)
    ensures repr_law::<CoreD<Wo, X>, MirD<Wo, X>>(
        |sw: SimWitness| -> pcb::sim::symcorr::Interior<CoreD<Wo, X>, MirD<Wo, X>> {
            core_mir_interior::<Wo, X>(&sw)
        },
        core_src_op_kind,
        core_mir_check_pure_pair,
        core_mir_check_sync_pair,
        core_mir_lit_eq,
        w,
    );

/// **Canonical Composition (`compose_canonical`):**
/// Any refinement chain `A -> MirD<Wo, X> -> B` meeting at `iface_rel(i)` composes canonically to
/// `iface_rel::<A, B>(i)` (`Machine.mirComposes`).
pub law mir_compose_canonical<Wo: Oracle, X: Exts, A: DialectBoundary, B: DialectBoundary>(
    i: &MachIface,
)
    ensures iface_rel::<A, MirD<Wo, X>>(i)
        .then(&iface_rel::<MirD<Wo, X>, B>(i))
        .implies(&iface_rel::<A, B>(i))
    by crush([MirD::<Wo, X>::compose_canonical::<A, B>(i)]);

// ============================================================================
// 3. Memory Bridge Soundness Theorems (`CoreMir.lean`)
// ============================================================================

/// **Memory Bridge 1a — Loads from packed `RegionFacts` bit tests (`Machine.mir_load_region_fact_sound`):**
/// passing the O(1) bit test `bits_test(mask, r) == true` under
/// `mir_mem_agrees_regions(st, mask)` yields the exact Core value tracked for region `r` at `reg.base`.
#[kernel("Machine.mir_load_region_fact_sound")]
pub law mir_load_region_fact_sound(st: MirSt, mask: Nat, r: Nat)
    requires mir_mem_agrees_regions(st, mask) && bits_test(mask, r) == true
    ensures exists reg: MirRegion, v: Val {
        st.regions.get(r) == Option::Some(reg)
            && (st.region_val)(r) == Option::Some(v)
            && (st.mem)(reg.base) == Option::Some(v)
    };

/// **Memory Bridge 1b — `CoreMir::check_load_region` soundness (`Machine.mir_checkLoadRegion_sound`):**
/// a `Placement::Region(r)` load passing `CoreMir::check_load_region` retrieves the tracked value.
#[kernel("Machine.mir_checkLoadRegion_sound")]
pub law mir_check_load_region_sound<Wo: Oracle, X: Exts>(
    st: MirSt,
    sop: SymOp,
    src_node: Nat,
    r: Nat,
    mask: Nat,
)
    requires mir_mem_agrees_regions(st, mask)
        && CoreMir::<Wo, X>::check_load_region(
            sop,
            Loc { src_node, placement: Placement::Region(r) },
            mask,
        ) == true
    ensures exists reg: MirRegion, v: Val {
        st.regions.get(r) == Option::Some(reg)
            && (st.region_val)(r) == Option::Some(v)
            && (st.mem)(reg.base) == Option::Some(v)
    };

/// Bit-test characterization of `bits_diff(mask, kill)` (`Machine.bitsTest_bitsDiff`).
#[kernel("Machine.bitsTest_bitsDiff")]
pub law bits_test_bits_diff(mask: Nat, kill: Nat, i: Nat)
    ensures bits_test(bits_diff(mask, kill), i) == (bits_test(mask, i) && !bits_test(kill, i));

/// Bitwise disjointness `bits_disjoint(a, b) == true` implies no bit is set in both `a` and `b`
/// (`Machine.bitsDisjoint_spec`).
#[kernel("Machine.bitsDisjoint_spec")]
pub law bits_disjoint_spec(a: Nat, b: Nat, i: Nat)
    requires bits_disjoint(a, b) == true && bits_test(a, i) == true
    ensures bits_test(b, i) == false;

/// **Memory Bridge 2a — Stores clearing kill-mask overlapping facts (`Machine.mir_store_kill_mask_sound`):**
/// whenever `kill` covers every region containing `addr`, writing `new_val` at
/// `addr` preserves `mir_mem_agrees_regions` for all surviving bits `bits_diff(mask, kill)`.
#[kernel("Machine.mir_store_kill_mask_sound")]
pub law mir_store_kill_mask_sound(st: MirSt, mask: Nat, kill: Nat, addr: Nat, new_val: Val)
    requires mir_mem_agrees_regions(st, mask)
        && kill_mask_covers_addr(st, addr, kill)
        && (forall r: Nat, reg: MirRegion {
            st.regions.get(r) == Option::Some(reg) ==> 0 < reg.len
        })
    ensures mir_mem_agrees_regions(st.write_cell(addr, new_val), bits_diff(mask, kill));

/// **Memory Bridge 2b — Post-fixpoint `LiveSet` liveness check on stores (`Machine.mir_store_live_safe_sound`):**
/// when `check_store_live_safe(live_after, kill) == true`, every live region
/// fact survives `bits_diff(mask, kill)` and remains intact in memory after the store.
#[kernel("Machine.mir_store_live_safe_sound")]
pub law mir_store_live_safe_sound(
    st: MirSt,
    mask: Nat,
    live_after: Nat,
    kill: Nat,
    addr: Nat,
    new_val: Val,
    r: Nat,
)
    requires mir_mem_agrees_regions(st, mask)
        && kill_mask_covers_addr(st, addr, kill)
        && (forall r0: Nat, reg: MirRegion {
            st.regions.get(r0) == Option::Some(reg) ==> 0 < reg.len
        })
        && check_store_live_safe(live_after, kill) == true
        && bits_test(mask, r) == true
        && bits_test(live_after, r) == true
    ensures bits_test(bits_diff(mask, kill), r) == true
        && (exists reg: MirRegion, v: Val {
            st.regions.get(r) == Option::Some(reg)
                && (st.region_val)(r) == Option::Some(v)
                && (st.write_cell(addr, new_val).mem)(reg.base) == Option::Some(v)
        });

/// Uncarved cell slot `i` in `Tok::Cells(base, elem_ty, cells)` owns address `base + i`
/// (`Machine.cells_tok_contains_addr`).
#[kernel("Machine.cells_tok_contains_addr")]
pub law cells_tok_contains_addr(
    base: Nat,
    elem_ty: TyIx,
    cells: OptValRadix,
    i: Nat,
    cv: OptVal,
)
    requires cells.to_radix().get(i) == Option::Some(cv) && cv != OptVal::Carved
    ensures val_addr(Val::Tok(Tok::Cells(base, elem_ty, cells)), base + i);

/// **Memory Bridge 3a — In-place `SetField` via consumed aggregate ownership
/// (`Machine.mir_inplace_setfield_sound`).**
#[kernel("Machine.mir_inplace_setfield_sound")]
pub law mir_inplace_setfield_sound(st: MirSt, agg_addr: Nat, other_addr: Nat, new_field: Val)
    requires other_addr != agg_addr
    ensures (st.write_cell(agg_addr, new_field).mem)(agg_addr) == Option::Some(new_field)
        && (st.write_cell(agg_addr, new_field).mem)(other_addr) == (st.mem)(other_addr);

/// **Memory Bridge 3b — In-place `Update` via consumed array ownership
/// (`Machine.mir_inplace_update_sound`).**
#[kernel("Machine.mir_inplace_update_sound")]
pub law mir_inplace_update_sound(st: MirSt, arr_base: Nat, idx: Nat, j: Nat, new_elem: Val)
    requires j != idx
    ensures (st.write_cell(arr_base + idx, new_elem).mem)(arr_base + idx) == Option::Some(new_elem)
        && (st.write_cell(arr_base + idx, new_elem).mem)(arr_base + j) == (st.mem)(arr_base + j);

/// **Memory Bridge 3c — `&mut` calls and disjoint token writes via `pcb::blk::wf::wf_tokens_disjoint`
/// (`Machine.mir_mut_call_disjoint_sound`):**
/// distinct live token values at reachable points own disjoint addresses, so writing through one
/// token (`a1`) never alters any address (`a2`) owned by another live token (certifying
/// `groups[i].push(x)` in place).
#[kernel("Machine.mir_mut_call_disjoint_sound")]
pub law mir_mut_call_disjoint_sound<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    args: Seq<Val>,
    tr0: CoreTrace,
    live_vals: Seq<Val>,
    i: Nat,
    j: Nat,
    v1: Val,
    v2: Val,
    a1: Nat,
    a2: Nat,
    st: MirSt,
    new_val: Val,
)
    requires wf(p, f) == true
        && oracle_keeps_ext::<Wo>(p.externs)
        && fn_args_tok_typed(p, f, args)
        && vals_disjoint(args)
        && reachable_live(p, f, args, tr0, live_vals)
        && i < live_vals.len()
        && j < live_vals.len()
        && live_vals.index_at(i) == v1
        && live_vals.index_at(j) == v2
        && i != j
        && val_addr(v1, a1)
        && val_addr(v2, a2)
    ensures a1 != a2 && (st.write_cell(a1, new_val).mem)(a2) == (st.mem)(a2);

/// **Memory Bridge 4a — Writes to frozen regions are refused (`Machine.mir_frozen_write_refused`).**
#[kernel("Machine.mir_frozen_write_refused")]
pub law mir_frozen_write_refused(st: MirSt, r_bit: Nat)
    ensures mir_write_allowed(st.freeze_region(r_bit), r_bit) == false;

/// **Memory Bridge 4b — `Freeze` -> `SliceOf` -> `Thaw` token discipline
/// (`Machine.mir_freeze_sliceof_thaw_sound`):**
/// freezing `r_bit` blocks writes, allows zero-copy `SliceOf` matching `Val::Arr`, and thawing
/// once all derived slices are dead restores write permission while preserving memory and all
/// other frozen bits.
#[kernel("Machine.mir_freeze_sliceof_thaw_sound")]
pub law mir_freeze_sliceof_thaw_sound<X: Exts>(
    st: MirSt,
    r_bit: Nat,
    base: Nat,
    elem_ty: TyIx,
    cells: OptValRadix,
    rad: Radix<Val>,
    live_after: Nat,
    derived_slices: Nat,
)
    requires freeze_cells_to_slice_aux(cells, radix_tier_for(cells.size()), cells.size(), Radix::Empty)
            == Option::Some(rad)
        && bits_disjoint(live_after, derived_slices) == true
    ensures mir_write_allowed(st.freeze_region(r_bit), r_bit) == false
        && mir_step_op::<X>(
            MirOp::SliceOf(elem_ty),
            Seq::cons(
                MirVal::Ptr(base),
                Seq::singleton(MirVal::TokRef(Tok::Cells(base, elem_ty, cells))),
            ),
            st.freeze_region(r_bit),
        ) == Step::Next(
            Seq::cons(
                MirVal::Slice(base, ValRadix::of_radix(rad).size(), ValRadix::of_radix(rad)),
                Seq::singleton(MirVal::TokRef(Tok::Cells(base, elem_ty, cells))),
            ),
            st.freeze_region(r_bit),
        )
        && mir_val_matches_core(
            Val::Arr(ValRadix::of_radix(rad)),
            MirVal::Slice(base, ValRadix::of_radix(rad).size(), ValRadix::of_radix(rad)),
        )
        && (exists st_t: MirSt {
            st.freeze_region(r_bit).thaw_region(r_bit, live_after, derived_slices) == Option::Some(st_t)
                && mir_write_allowed(st_t, r_bit) == true
                && st_t.mem == st.mem
                && (forall r_other: Nat {
                    r_other != r_bit ==> bits_test(st_t.frozen, r_other) == bits_test(st.frozen, r_other)
                })
        });

/// **Memory Bridge 5 — Calls with `MachIface` footprint frames (`Machine.mir_call_footprint_frame_sound`,
///):** every caller region fact outside `gi.footprint` survives a callee
/// satisfying `mir_footprint_frame(gi.footprint, st0, st1)`.
#[kernel("Machine.mir_call_footprint_frame_sound")]
pub law mir_call_footprint_frame_sound(gi: &MachIface, st0: MirSt, st1: MirSt, mask: Nat)
    requires mir_mem_agrees_regions(st0, mask)
        && mir_footprint_frame(gi.footprint, st0, st1)
        && (forall r: Nat, reg: MirRegion {
            st0.regions.get(r) == Option::Some(reg) ==> 0 < reg.len
        })
        && (forall r: Nat {
            bits_test(gi.footprint, r) == false ==> (
                st1.regions.get(r) == st0.regions.get(r)
                    && (st1.region_val)(r) == (st0.region_val)(r)
            )
        })
    ensures mir_mem_agrees_regions(st1, bits_diff(mask, gi.footprint));

/// **Memory Bridge 6a — `NoTrap`-cited `Chk` -> `Wrap` check elision
/// (`Machine.mir_notrap_drop_chk_sound`).**
#[kernel("Machine.mir_notrap_drop_chk_sound")]
pub law mir_notrap_drop_chk_sound(b: Bin, sg: Sg, w: W, pk: PrimKey, tag: SurfTag)
    requires pk.is_signed() == sg.beq(Sg::S)
    ensures core_mir_check_pure_pair(Tagged { op: CoreOp::Chk(b, sg, w), tag }, MirOp::Wrap(b, w, pk))
        == true;

/// **Memory Bridge 6b — `NoTrap`-cited `Index` -> `IndexU` check elision
/// (`Machine.mir_notrap_drop_index_sound`).**
#[kernel("Machine.mir_notrap_drop_index_sound")]
pub law mir_notrap_drop_index_sound(tag: SurfTag)
    ensures core_mir_check_pure_pair(Tagged { op: CoreOp::Index, tag }, MirOp::IndexU) == true;

/// **Memory Bridge 6b — `NoTrap`-cited `Update` -> `UpdateU` check elision
/// (`Machine.mir_notrap_drop_update_sound`).**
#[kernel("Machine.mir_notrap_drop_update_sound")]
pub law mir_notrap_drop_update_sound(tag: SurfTag)
    ensures core_mir_check_pure_pair(Tagged { op: CoreOp::Update, tag }, MirOp::UpdateU) == true;

/// **Memory Bridge 6c — End-to-End `NoTrap` + `SimCoreMir` Soundness (`Machine.mir_notrap_sim_sound`):**
/// combining `pcb::model::notrap::cites_hold_prog_of_core_eq` with `pcb::sim::sound::sim_sound_prog`
/// on `CoreMir` delivers full `refines_at_upto` refinement from `CoreD` to `MirD` with all cited
/// `NoTrap` runtime checks elided.
#[kernel("Machine.mir_notrap_sim_sound")]
pub law mir_notrap_sim_sound<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    q: &Prog<MirD<Wo, X>>,
    fid: FunId,
    fa: &Fun<CoreD<Wo, X>>,
    fb: &Fun<MirD<Wo, X>>,
    fi: &MachIface,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    n: Nat,
)
    requires wf(p, fid) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(fid) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, fid)
        && (forall i: Nat {
            i < sim_cites(w).rules.len() ==> rule_check(&sim_cites(w).rules.index_at(i)) == true
        })
        && CoreD::<Wo, X>::spec_matches_iface(fa, fi)
        && MirD::<Wo, X>::spec_matches_iface(fb, fi)
        && sim_check_fun::<CoreD<Wo, X>, MirD<Wo, X>, CoreMir<Wo, X>>(fa, fb, fi, w, callees) == true
        && p.funs.get(fid) == Option::Some(*fa)
        && q.funs.get(fid) == Option::Some(*fb)
        && p.externs == q.externs
        && calls_refine(p, q, callees, n)
        && (fun_has_call_ind(fb) == true
            ==> forall g: FunId, ga: Fun<CoreD<Wo, X>> {
                p.funs.get(g) == Option::Some(ga)
                    ==> exists gi: MachIface { callees.get(g) == Option::Some(gi) }
            })
    ensures refines_at_upto(p, q, &iface_rel::<CoreD<Wo, X>, MirD<Wo, X>>(fi), fid, n);
