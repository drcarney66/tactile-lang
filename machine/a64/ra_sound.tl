//! Kernel-verified A64 register-allocation, post-fixpoint `LiveSet`, callee-saved preservation,
//! and frame-bounds soundness theorems (`machine/a64/ra_sound.tl`).
//!
//! Binds every machine-checked theorem in `machine/lean/Ra.lean` (`{propext, Quot.sound}` only,
//! 0 `sorry`, `numNested == 0`) 1-to-1 via `#[kernel("Machine...")]` (`machine/lock.toml` `[theorems] ra`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::dialect::{A64PhysD, A64PhysSt, a64_callee_saved_mask, in_stack_guard};
use crate::a64::ra::{
    A64_GUARD_MIN, A64_STACK_ALIGN, CalleeSaveRecord, RaStorage, RaWitness,
    callee_preserves_aapcs64, check_callee_saved, check_insts_frame_bounds, check_locs_valid_disjoint,
    check_ra_call_map, check_ra_head_map, is_physical_placement, placement_disjoint_all,
    placement_valid, placements_disjoint, ra_check_fun, read_locs, read_placement,
    run_with_callee_saves, write_locs, write_placement,
};
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use pcb::blk::sem::{bind_results, eval_opnd, eval_opnds};
use pcb::blk::syntax::{Block, Fun, Inst, Opnd, Term};
use pcb::check::MachIface;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::Val;
use pcb::dialect::{Dialect, FunId};
use pcb::pack::{bits_diff, bits_subset, bits_test, bits_union};
use pcb::radix::Radix;
use pcb::sim::witness::{CallMap, HeadMap, LiveSet, Loc, Placement, SimWitness};
use pcb::tree::Tree;

// ---- `Pcb` Liveness & Radix Helper Bindings Used by `Ra.lean` Theorems ------------------------------

/// Packed `Nat` operand-use bit mask (`Pcb.opndUseBit`).
#[kernel("Pcb.opndUseBit")]
pub ghost fn opnd_use_bit<D: Dialect>(np: Nat, o: Opnd<D>) -> Nat;

/// Packed `Nat` operand-list use bit mask (`Pcb.opndsUseMask`).
#[kernel("Pcb.opndsUseMask")]
pub ghost fn opnds_use_mask<D: Dialect>(np: Nat, os: Seq<Opnd<D>>) -> Nat;

/// Packed `Nat` instruction-use bit mask (`Pcb.instUseMask`).
#[kernel("Pcb.instUseMask")]
pub ghost fn inst_use_mask<D: Dialect>(np: Nat, inst: Inst<D>) -> Nat;

/// Packed `Nat` contiguous defined-slot range mask `[start, start + k)` (`Pcb.defRangeMask`).
#[kernel("Pcb.defRangeMask")]
pub ghost fn def_range_mask(start_slot: Nat, k: Nat) -> Nat;

/// Radix bounded-height predicate (`Pcb.Radix.BoundedDepth`).
#[kernel("Pcb.Radix.BoundedDepth")]
pub ghost fn radix_bounded_tier<V>(tier: Nat, r: Radix<V>) -> Prop;

/// Backward post-fixpoint liveness check across an instruction sequence (`Pcb.checkInstsLivePostFixpoint`).
#[kernel("Pcb.checkInstsLivePostFixpoint")]
pub ghost fn check_insts_live_post_fixpoint<D: Dialect>(
    np: Nat,
    cur_slot: Nat,
    cur_live: Nat,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    inst_live: Seq<Nat>,
) -> Option<Nat>;

/// Edge-argument liveness check against successor `live_in` (`Pcb.checkEdgeLiveArgs`).
#[kernel("Pcb.checkEdgeLiveArgs")]
pub ghost fn check_edge_live_args<D: Dialect>(
    np: Nat,
    cur_live_out: Nat,
    succ_live_in: Nat,
    j: Nat,
    args: Seq<Opnd<D>>,
) -> bool;

/// Per-block post-fixpoint liveness check (`Pcb.checkBlockLiveness`).
#[kernel("Pcb.checkBlockLiveness")]
pub ghost fn check_block_liveness<D: Dialect>(
    live_map: Radix<LiveSet>,
    b: Nat,
    blk: &Block<D>,
) -> bool;

// ---- Disjoint Placement Non-Interference & Round-Trip Theorems (`Ra.lean`) --------------------------

/// Symmetry of `placements_disjoint` (`Machine.placementsDisjoint_symm`).
#[kernel("Machine.placementsDisjoint_symm")]
pub law placements_disjoint_symm(p1: Placement, p2: Placement)
    ensures placements_disjoint(p1, p2) == placements_disjoint(p2, p1);

/// Reading back a value written to non-erased placement `p` recovers `Some(v)`
/// (`Machine.readPlacement_writePlacement_self`).
#[kernel("Machine.readPlacement_writePlacement_self")]
pub law read_placement_write_placement_self(st: RaStorage, p: Placement, v: Val)
    requires p != Placement::Erased
    ensures read_placement(write_placement(st, p, v), p) == Option::Some(v);

/// **Disjoint-Placement Non-Interference (`Machine.readPlacement_writePlacement_disjoint`):**
/// Writing `v` to valid physical placement `p1` never alters reading from any valid disjoint
/// physical placement `p2`.
#[kernel("Machine.readPlacement_writePlacement_disjoint")]
pub law read_placement_write_placement_disjoint(
    st: RaStorage,
    p1: Placement,
    p2: Placement,
    v: Val,
)
    requires is_physical_placement(p1) == true
    requires is_physical_placement(p2) == true
    requires placement_valid(st.frame_bytes, st.caller_arg_bytes, p1) == true
    requires placement_valid(st.frame_bytes, st.caller_arg_bytes, p2) == true
    requires placements_disjoint(p1, p2) == true
    ensures read_placement(write_placement(st, p1, v), p2) == read_placement(st, p2);

/// Writing a sequence of locations preserves stack pointer and frame geometry
/// (`Machine.writeLocs_preserves_geom`).
#[kernel("Machine.writeLocs_preserves_geom")]
pub law write_locs_preserves_geom(st: RaStorage, ls: Seq<Loc>, vs: Seq<Val>)
    ensures write_locs(st, ls, vs).sp == st.sp
        && write_locs(st, ls, vs).frame_bytes == st.frame_bytes
        && write_locs(st, ls, vs).caller_arg_bytes == st.caller_arg_bytes;

/// Disjoint placement `p` is untouched by writing `vs` into `ls` (`Machine.readPlacement_writeLocs_disjoint`).
#[kernel("Machine.readPlacement_writeLocs_disjoint")]
pub law read_placement_write_locs_disjoint(
    st: RaStorage,
    p: Placement,
    ls: Seq<Loc>,
    vs: Seq<Val>,
)
    requires is_physical_placement(p) == true
    requires placement_valid(st.frame_bytes, st.caller_arg_bytes, p) == true
    requires check_locs_valid_disjoint(st.frame_bytes, st.caller_arg_bytes, ls) == true
    requires placement_disjoint_all(p, ls) == true
    ensures read_placement(write_locs(st, ls, vs), p) == read_placement(st, p);

/// **Head-Map Roundtrip (`Machine.readLocs_writeLocs_roundtrip`):**
/// Writing `vs` into valid, pairwise-disjoint `ls` and reading back recovers `Some(vs)`.
#[kernel("Machine.readLocs_writeLocs_roundtrip")]
pub law read_locs_write_locs_roundtrip(st: RaStorage, ls: Seq<Loc>, vs: Seq<Val>)
    requires ls.len() == vs.len()
    requires check_locs_valid_disjoint(st.frame_bytes, st.caller_arg_bytes, ls) == true
    ensures read_locs(write_locs(st, ls, vs), ls) == Option::Some(vs);

/// **RA Head-Map Soundness (`Machine.ra_head_map_sound`):**
/// Every `check_ra_head_map`-accepted block head stores `vs` in non-aliasing physical placements.
#[kernel("Machine.ra_head_map_sound")]
pub law ra_head_map_sound<Wo: Oracle, X: Exts>(
    st: RaStorage,
    hm: &HeadMap,
    blk: &Block<A64PhysD<Wo, X>>,
    vs: Seq<Val>,
)
    requires check_ra_head_map(st.frame_bytes, st.caller_arg_bytes, hm, blk) == true
    requires vs.len() == blk.params.len()
    ensures read_locs(write_locs(st, hm.param_locs, vs), hm.param_locs) == Option::Some(vs);

/// **RA Call-Map Soundness (`Machine.ra_call_map_sound`):**
/// Every value live across a `check_ra_call_map`-accepted call reads identically before and after
/// any callee obeying `callee_preserves_aapcs64`.
#[kernel("Machine.ra_call_map_sound")]
pub law ra_call_map_sound(
    st0: RaStorage,
    st1: RaStorage,
    cm: &CallMap,
    callee_iface: &MachIface,
    live_across_locs: Seq<Loc>,
    l: Loc,
)
    requires check_ra_call_map(
        st0.frame_bytes,
        st0.caller_arg_bytes,
        cm,
        callee_iface,
        live_across_locs,
    ) == true
    requires callee_preserves_aapcs64(st0, st1)
    requires exists i: Nat {
        i < live_across_locs.len() && live_across_locs.index_at(i) == l
    }
    ensures read_placement(st1, l.placement) == read_placement(st0, l.placement);

// ---- Post-Fixpoint `LiveSet` Soundness (`Ra.lean`) ------------------------------------------

/// Operand evaluation depends only on slots covered by `opnd_use_bit` (`Machine.evalOpnd_of_live_mask`).
#[kernel("Machine.evalOpnd_of_live_mask")]
pub law eval_opnd_of_live_mask<D: Dialect>(
    np: Nat,
    n_r: Nat,
    live_mask: Nat,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
    o: Opnd<D>,
)
    requires forall s: Nat {
        bits_test(opnd_use_bit(np, o), s) == true ==> bits_test(live_mask, s) == true
    }
    requires forall s: Nat { bits_test(live_mask, s) == true ==> env1.get(s) == env2.get(s) }
    ensures eval_opnd(np, n_r, env1, o) == eval_opnd(np, n_r, env2, o);

/// Packed-subset form of `eval_opnd_of_live_mask` (`Machine.evalOpnd_of_live_subset`).
#[kernel("Machine.evalOpnd_of_live_subset")]
pub law eval_opnd_of_live_subset<D: Dialect>(
    np: Nat,
    n_r: Nat,
    live_mask: Nat,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
    o: Opnd<D>,
)
    requires bits_subset(opnd_use_bit(np, o), live_mask) == true
    requires forall s: Nat { bits_test(live_mask, s) == true ==> env1.get(s) == env2.get(s) }
    ensures eval_opnd(np, n_r, env1, o) == eval_opnd(np, n_r, env2, o);

/// Operand-list evaluation agrees on any two environments agreeing on `live_mask`
/// (`Machine.evalOpnds_of_live_mask`).
#[kernel("Machine.evalOpnds_of_live_mask")]
pub law eval_opnds_of_live_mask<D: Dialect>(
    np: Nat,
    n_r: Nat,
    live_mask: Nat,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
    os: Seq<Opnd<D>>,
)
    requires forall s: Nat {
        bits_test(opnds_use_mask(np, os), s) == true ==> bits_test(live_mask, s) == true
    }
    requires forall s: Nat { bits_test(live_mask, s) == true ==> env1.get(s) == env2.get(s) }
    ensures eval_opnds(np, n_r, env1, os) == eval_opnds(np, n_r, env2, os);

/// `bind_results` updates only `[slot, slot + vs.len())` and preserves agreement elsewhere
/// (`Machine.bindResults_get_agree`).
#[kernel("Machine.bindResults_get_agree")]
pub law bind_results_get_agree<D: Dialect>(
    env_tier: Nat,
    slot: Nat,
    vs: Seq<D::Val>,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
    s: Nat,
)
    requires radix_bounded_tier(env_tier, env1)
    requires radix_bounded_tier(env_tier, env2)
    requires slot + vs.len() <= 16.pow(env_tier)
    requires (slot <= s && s < slot + vs.len()) || (env1.get(s) == env2.get(s))
    ensures bind_results::<D>(env_tier, slot, vs, env1).get(s)
        == bind_results::<D>(env_tier, slot, vs, env2).get(s);

/// **Post-Fixpoint `LiveSet` Instruction-Step Soundness (`Machine.live_postfixpoint_inst_step_sound`):**
/// Operands read by `inst` agree on `cur_live`, and after binding `res_vals` at `cur_slot` the
/// resulting environments agree on `after_live`.
#[kernel("Machine.live_postfixpoint_inst_step_sound")]
pub law live_postfixpoint_inst_step_sound<D: Dialect>(
    np: Nat,
    n_r: Nat,
    cur_slot: Nat,
    cur_live: Nat,
    after_live: Nat,
    env_tier: Nat,
    inst: Inst<D>,
    res_tys: Seq<D::Ty>,
    res_vals: Seq<D::Val>,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
)
    requires bits_subset(
        bits_union(inst_use_mask(np, inst), bits_diff(after_live, def_range_mask(cur_slot, res_tys.len()))),
        cur_live,
    ) == true
    requires res_vals.len() == res_tys.len()
    requires radix_bounded_tier(env_tier, env1)
    requires radix_bounded_tier(env_tier, env2)
    requires cur_slot + res_vals.len() <= 16.pow(env_tier)
    requires forall s: Nat { bits_test(cur_live, s) == true ==> env1.get(s) == env2.get(s) }
    ensures forall s: Nat {
        bits_test(after_live, s) == true
            ==> bind_results::<D>(env_tier, cur_slot, res_vals, env1).get(s)
                == bind_results::<D>(env_tier, cur_slot, res_vals, env2).get(s)
    };

/// Edge-argument liveness agreement (`Machine.checkEdgeLiveArgs_sound`).
#[kernel("Machine.checkEdgeLiveArgs_sound")]
pub law check_edge_live_args_sound<D: Dialect>(
    np: Nat,
    n_r: Nat,
    cur_live_out: Nat,
    succ_live_in: Nat,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
    j: Nat,
    args: Seq<Opnd<D>>,
    k: Nat,
    o: Opnd<D>,
)
    requires check_edge_live_args(np, cur_live_out, succ_live_in, j, args) == true
    requires forall s: Nat { bits_test(cur_live_out, s) == true ==> env1.get(s) == env2.get(s) }
    requires k < args.len() && args.index_at(k) == o
    requires bits_test(succ_live_in, j + k) == true
    ensures eval_opnd(np, n_r, env1, o) == eval_opnd(np, n_r, env2, o);

/// **Post-Fixpoint `LiveSet` Block Terminator & Edge Soundness (
/// `Machine.live_postfixpoint_block_sound`):**
/// Every terminator operand and live-parameter edge argument evaluates identically on environments
/// agreeing on `ls.live_out`.
#[kernel("Machine.live_postfixpoint_block_sound")]
pub law live_postfixpoint_block_sound<D: Dialect>(
    live_map: Radix<LiveSet>,
    b: Nat,
    n_r: Nat,
    blk: &Block<D>,
    ls: LiveSet,
    env1: Radix<D::Val>,
    env2: Radix<D::Val>,
)
    requires live_map.get(b) == Option::Some(ls)
    requires check_block_liveness(live_map, b, blk) == true
    requires forall s: Nat { bits_test(ls.live_out, s) == true ==> env1.get(s) == env2.get(s) }
    ensures match blk.term {
        Term::Return(rets) => eval_opnds(blk.params.len(), n_r, env1, rets)
            == eval_opnds(blk.params.len(), n_r, env2, rets),
        Term::TailCall(_, args) => eval_opnds(blk.params.len(), n_r, env1, args)
            == eval_opnds(blk.params.len(), n_r, env2, args),
        _ => true,
    };

/// **Post-Fixpoint Over-Approximation Theorem (`Machine.live_postfixpoint_overapprox`):**
/// Every slot `< cur_slot` live in `end_live` is live in `cur_live`.
#[kernel("Machine.live_postfixpoint_overapprox")]
pub law live_postfixpoint_overapprox<D: Dialect>(
    np: Nat,
    cur_slot: Nat,
    cur_live: Nat,
    end_live: Nat,
    body: Seq<(Inst<D>, Seq<D::Ty>)>,
    inst_live: Seq<Nat>,
    s: Nat,
)
    requires check_insts_live_post_fixpoint(np, cur_slot, cur_live, body, inst_live)
        == Option::Some(end_live)
    requires s < cur_slot
    requires bits_test(end_live, s) == true
    ensures bits_test(cur_live, s) == true;

// ---- Callee-Saved Preservation, Frame Bounds & Guard Non-Skip (`Ra.lean`) ---------------------------

/// **Callee-Saved Preservation Soundness (`Machine.ra_callee_saved_sound`):**
/// Every AAPCS64 callee-saved register `x19..x30` keeps its entry value on return when
/// `check_callee_saved(frame_bytes, csr) == true`.
#[kernel("Machine.ra_callee_saved_sound")]
pub law ra_callee_saved_sound(
    frame_bytes: Nat,
    csr: &CalleeSaveRecord,
    entry_regs: ghost fn(Nat) -> Option<Val>,
    body_regs: ghost fn(Nat) -> Option<Val>,
    r: Nat,
)
    requires check_callee_saved(frame_bytes, csr) == true
    requires bits_test(a64_callee_saved_mask(), r) == true
    ensures run_with_callee_saves(csr, entry_regs, body_regs, r) == entry_regs(r);

/// **Mandatory Large-Frame Probe Refusal (`Machine.ra_refuses_unprobed_large_frame`):**
/// `ra_check_fun` ALWAYS refuses any function with `frame_bytes > 4096` and `has_probe == false`.
#[kernel("Machine.ra_refuses_unprobed_large_frame")]
pub law ra_refuses_unprobed_large_frame<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &RaWitness,
)
    requires A64_GUARD_MIN < fp.spec.frame_bytes
    requires fp.spec.has_probe == false
    ensures ra_check_fun(fp, w, callees, ra) == false;

/// **Frame-Bounds & Alignment Soundness (`Machine.ra_frame_bounds_sound`):**
/// Any `ra_check_fun`-accepted function has a 16-byte-aligned frame, carries stack probes whenever
/// `frame_bytes > 4096`, and keeps every SP-relative access inside `[0, frame_bytes + caller_arg_bytes)`.
#[kernel("Machine.ra_frame_bounds_sound")]
pub law ra_frame_bounds_sound<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &RaWitness,
)
    requires ra_check_fun(fp, w, callees, ra) == true
    ensures (fp.spec.frame_bytes % A64_STACK_ALIGN) == 0
        && (A64_GUARD_MIN < fp.spec.frame_bytes ==> fp.spec.has_probe == true)
        && forall b: Nat, blk: Block<A64PhysD<Wo, X>> {
            fp.blocks.get(b) == Option::Some(blk)
                ==> check_insts_frame_bounds(fp.spec.frame_bytes, ra.caller_arg_bytes, blk.body)
                    == true
        };

/// **Small-Frame Guard Non-Skip (`Machine.ra_small_frame_no_guard_skip`):**
/// An unprobed small frame (`frame_bytes <= 4096 <= st.guard_len`) never skips past the guard page.
#[kernel("Machine.ra_small_frame_no_guard_skip")]
pub law ra_small_frame_no_guard_skip(
    st: A64PhysSt,
    sp0: Nat,
    frame_bytes: Nat,
    off: Nat,
    sz: Nat,
)
    requires A64_GUARD_MIN <= st.guard_len
    requires frame_bytes <= A64_GUARD_MIN
    requires st.guard_base + st.guard_len <= sp0
    requires 0 < sz
    requires off + sz <= frame_bytes
    ensures st.guard_base <= sp0 - frame_bytes
        && (st.guard_base + st.guard_len <= (sp0 - frame_bytes) + off
            || in_stack_guard(st, (sp0 - frame_bytes) + off, sz) == true);
