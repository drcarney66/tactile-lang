//! Tail-call formation pass `TailCall` (`compiler/opt/tailcall.tl`).
//!
//! Runs as `compiler::opt::TailCall` in `[pipeline] mir`:
//! - Identifies direct calls `Inst::Call(Callee::Direct(callee), args)` sitting at the final
//!   instruction of a block immediately followed by `Term::Return(rets)` returning those exact
//!   call results in positional order;
//! - Verifies ABI and frame safety via `MachIfaces`: return arity (`callee_iface.ret_arity ==
//!   caller_iface.ret_arity`), compatible calling convention (`abi_id`), stack-argument area fit
//!   (no overflow of caller's incoming stack argument area), and zero live pointers into the
//!   caller's own local stack frame passed to the callee;
//! - Rewrites the `(Inst::Call, Term::Return)` pair into `Term::TailCall(Callee::Direct(callee), args)`
//!   and emits an updated `SimWitness` justified by `Interior::tailcall_ret_sound` (`SimMirMir`),
//!   introducing zero loops, allocations, or copies.

use crate::fold::SimMirMir;
use derive::copy::derive;
use door::types::FunId;
use ir::dialect::{Pt, tree_entries_sorted};
use ir::fun::{Block, Callee, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::{BoundaryLoc, MachIface, MachIfaces};
use ir::witness::{SimWitness, WalkEntry};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use machine::mir::dialect::{MirD, MirOpX, MirRegTyX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use tactics_api::attrs::simp;

// ---- Tail-Call Configuration & Candidate Analysis -----------------------------------

/// Tuning flags for the `TailCall` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct TailCallConfig {
    /// Allow sibling tail calls to distinct internal functions with matching ABI and return arity.
    pub allow_sibling_calls: bool,
    /// Allow tail calls to imported `Callee::Extern` symbols (default `false` for platform stubs).
    pub allow_extern_tailcalls: bool,
}

impl Default for TailCallConfig {
    open(pub) fn default() -> (cfg: TailCallConfig)
        ensures cfg.allow_sibling_calls && !cfg.allow_extern_tailcalls
    {
        TailCallConfig {
            allow_sibling_calls: true,
            allow_extern_tailcalls: false,
        }
    }
}

/// Candidate direct call at the end of block `blk_id` eligible for `Term::TailCall` formation.
#[derive(Copy, Clone, Eq)]
pub struct TailCallCandidate {
    /// Block ID containing the tail-position call.
    pub blk_id: u32,
    /// Program point `(blk_id, body.len() - 1)` of the `Inst::Call`.
    pub call_pt: Pt,
    /// Target direct callee `FunId`.
    pub callee: FunId,
    /// Number of call arguments forwarded into `Term::TailCall`.
    pub arg_count: u32,
}

// ---- `TailCall`: `Pass<MirD, MirD>` -------------------------------------------------

/// Certified MIR tail-call formation pass (`compiler::opt::TailCall` in `[pipeline] mir`) emitting
/// `SimWitness` certified by `SimMirMir` (`Interior::tailcall_ret_sound`).
#[derive(Clone, Eq)]
pub struct TailCall {
    /// Tail-call formation policy.
    pub config: TailCallConfig,
    /// Machine interface of the enclosing caller function (checked against each callee's `MachIface`).
    pub caller_iface: MachIface,
}

impl Drop for TailCall {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TailCall { config: _, caller_iface } = self;
        let _ = caller_iface;
    }
}

impl TailCall {
    /// Creates a `TailCall` pass for a function with caller interface `caller_iface`.
    pub fn new(caller_iface: MachIface) -> (p: TailCall)
        ensures p.config == TailCallConfig::default()
    {
        TailCall {
            config: TailCallConfig::default(),
            caller_iface,
        }
    }

    /// Creates a `TailCall` pass with explicit `TailCallConfig` and `caller_iface`.
    pub fn with_config(config: TailCallConfig, caller_iface: MachIface) -> (p: TailCall)
        ensures p.config == config
    {
        TailCall { config, caller_iface }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for TailCall {
    type C = SimMirMir<Wo, X>;

    /// Rewrites ABI-compatible tail-position `Inst::Call` + `Term::Return` pairs into
    /// `Term::TailCall` and returns the updated `SimWitness`. Never adds loops, allocations, or copies.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        if !tailcall_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::TailCall",
                "opt.tailcall.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }

        let mut out = f.clone();
        let base_w = SimWitness::identity(f);
        let blk_slice = f.blocks.as_slice();
        let num_blks = blk_slice.len();
        let mut new_walk: Vec<WalkEntry> = Vec::with_capacity(base_w.walk.len());
        let mut walk_cursor: usize = 0usize;

        for bi in 0usize..num_blks
            invariant tree_entries_sorted(out.blocks.view())
        {
            Steps::tick(1u64);
            let blk_id = blk_slice[bi].0;
            let blk = &blk_slice[bi].1;
            let body_len = blk.body.len();
            let mut converted = false;

            match find_tail_call_candidate(blk_id, blk, &self.caller_iface, ifaces, self.config) {
                Option::Some(cand) => {
                    if body_len > 0usize {
                        let last_at = body_len - 1usize;
                        let last_inst = &blk.body[last_at].0;
                        let call_args = last_inst.args_slice();
                        let refs_frame = args_reference_local_frame(f, blk_id, call_args);
                        match ifaces.get(cand.callee) {
                            Option::Some(callee_iface) => {
                                if abi_compatible_for_tailcall(
                                    &self.caller_iface,
                                    callee_iface,
                                    refs_frame,
                                ) {
                                    let mut trimmed_body: Vec<(Inst<MirD<Wo, X>>, Vec<MirRegTyX>)> =
                                        Vec::with_capacity(last_at);
                                    for i in 0usize..last_at
                                        invariant trimmed_body.len() == i
                                    {
                                        trimmed_body.push((
                                            blk.body[i].0.clone(),
                                            blk.body[i].1.clone(),
                                        ));
                                    }
                                    let mut tc_args: Vec<Opnd<MirD<Wo, X>>> =
                                        Vec::with_capacity(call_args.len());
                                    for ai in 0usize..call_args.len()
                                        invariant tc_args.len() == ai
                                    {
                                        tc_args.push(call_args[ai].clone());
                                    }
                                    let new_term =
                                        Term::TailCall(Callee::Direct(cand.callee), tc_args);
                                    let updated_blk =
                                        Block::new(blk.params.clone(), trimmed_body, new_term);
                                    let _ = out.insert_block(blk_id, updated_blk);
                                    converted = true;
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
                Option::None => {}
            }

            let keep_walk_len = if converted && body_len > 0usize {
                body_len - 1usize
            } else {
                body_len
            };
            for k in 0usize..keep_walk_len {
                match base_w.walk.get(walk_cursor.wrapping_add(k)) {
                    Option::Some(entry) => {
                        new_walk.push(entry.clone());
                    }
                    Option::None => {}
                }
            }
            walk_cursor = walk_cursor.wrapping_add(body_len);
        }

        let updated_w = SimWitness {
            heads: base_w.heads,
            calls: base_w.calls,
            walk: new_walk,
            facts: base_w.facts,
            regions: base_w.regions,
            live: base_w.live,
        };
        Result::Ok((out, updated_w))
    }
}

// ---- Internal Tail-Call Analysis Helpers ------------------------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn tailcall_blocks_sorted<Wo: Oracle, X: Exts>(
    entries: &[(u32, Block<MirD<Wo, X>>)],
) -> (sorted: bool)
    ensures sorted <==> tree_entries_sorted(entries.view())
{
    let n = entries.len();
    if n <= 1usize {
        return true;
    }
    for i in 1usize..n
        invariant forall a: Nat, b: Nat {
            (a < b && b < (i as Nat)) ==> entries.view().index_at(a).0 < entries.view().index_at(b).0
        }
    {
        if entries[i - 1usize].0 >= entries[i].0 {
            return false;
        }
    }
    true
}

/// Computes the incoming stacked argument byte footprint required by `iface.arg_locs`.
fn incoming_stack_arg_bytes(iface: &MachIface) -> (bytes: u64)
    ensures true
{
    let locs = iface.arg_locs.as_slice();
    let mut max_end: u64 = 0u64;
    for i in 0usize..locs.len() {
        match locs[i] {
            BoundaryLoc::StackSlot(off, sz) => {
                let end = (off as u64).saturating_add(sz as u64);
                if end > max_end {
                    max_end = end;
                }
            }
            _ => {}
        }
    }
    max_end
}

/// Returns `true` iff any register in `f.spec.reg_tys` or any block parameter/result is a frame slot.
fn fun_has_local_frame_slots<Wo: Oracle, X: Exts>(f: &FunArena<MirD<Wo, X>>) -> (has_slots: bool)
    ensures true
{
    if f.spec.stack_bytes > 0u64 {
        return true;
    }
    let reg_tys = f.spec.reg_tys.as_slice();
    for i in 0usize..reg_tys.len() {
        if reg_tys[i].is_frame_slot() {
            return true;
        }
    }
    false
}

/// Looks up the instruction index and output `MirRegTyX` defining flattened result slot `target_slot`
/// inside `blk.body`.
fn find_res_def<Wo: Oracle, X: Exts>(
    blk: &Block<MirD<Wo, X>>,
    target_slot: u32,
) -> (def: Option<(usize, MirRegTyX)>)
    ensures match def {
        Option::Some((at, _)) => at < blk.body.len(),
        Option::None => true,
    }
{
    let target = target_slot as usize;
    let mut cur: usize = 0usize;
    let n = blk.body.len();
    for i in 0usize..n {
        let tys = blk.body[i].1.as_slice();
        let len = tys.len();
        if target >= cur && (target - cur) < len {
            return Option::Some((i, tys[target - cur]));
        }
        cur = cur.saturating_add(len);
    }
    Option::None
}

/// Bounded trace determining whether `opnd` may carry a pointer or value rooted in the caller's own
/// local stack frame (`Placement::Frame`).
fn opnd_may_ref_local_frame<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    blk_id: u32,
    blk: &Block<MirD<Wo, X>>,
    opnd: &Opnd<MirD<Wo, X>>,
    fuel: usize,
) -> (refs: bool)
    decreases fuel
{
    match opnd {
        Opnd::Lit(_) => false,
        Opnd::Param(p) => match blk.params.get(*p as usize) {
            Option::Some(ty) => {
                if ty.is_frame_slot() {
                    true
                } else {
                    blk_id != f.entry && ty.is_pointer() && fun_has_local_frame_slots(f)
                }
            }
            Option::None => true,
        },
        Opnd::Res(slot) => {
            if fuel == 0usize {
                return true;
            }
            match find_res_def(blk, *slot) {
                Option::Some((at, ty)) => {
                    if ty.is_frame_slot() {
                        return true;
                    }
                    match &blk.body[at].0 {
                        Inst::Op(MirOpX::PtrAdd(_), args) | Inst::Op(MirOpX::SliceOf(_), args) => {
                            if args.len() == 0usize {
                                true
                            } else {
                                opnd_may_ref_local_frame(f, blk_id, blk, &args[0usize], fuel - 1usize)
                            }
                        }
                        Inst::Op(MirOpX::Select, args) => {
                            if args.len() != 3usize {
                                true
                            } else {
                                opnd_may_ref_local_frame(f, blk_id, blk, &args[1usize], fuel - 1usize)
                                    || opnd_may_ref_local_frame(
                                        f,
                                        blk_id,
                                        blk,
                                        &args[2usize],
                                        fuel - 1usize,
                                    )
                            }
                        }
                        Inst::Op(MirOpX::Get(_), args) | Inst::Op(MirOpX::Take(_), args) => {
                            if ty.is_pointer() && fun_has_local_frame_slots(f) {
                                if args.len() == 0usize {
                                    true
                                } else {
                                    opnd_may_ref_local_frame(
                                        f,
                                        blk_id,
                                        blk,
                                        &args[0usize],
                                        fuel - 1usize,
                                    )
                                }
                            } else {
                                false
                            }
                        }
                        _ => false,
                    }
                }
                Option::None => true,
            }
        }
    }
}

// ---- Ghost Specifications & Eligibility Checks ------------------------------------------------------

/// Normative ABI compatibility specification for tail-call formation (`pcb::sim::symcorr::Interior::tailcall_ret_sound`):
/// caller and callee MUST agree on `ret_arity`, `ret_locs`, `abi_id`, and `callee_saved`, and
/// neither may pass a live local stack-frame pointer to the callee.
pub open(pub) ghost fn tailcall_abi_compatible_spec(
    caller: &MachIface,
    callee: &MachIface,
    passes_local_frame_ptr: bool,
) -> bool {
    !passes_local_frame_ptr
        && caller.ret_arity == callee.ret_arity
        && caller.ret_locs == callee.ret_locs
        && caller.abi_id == callee.abi_id
        && caller.callee_saved == callee.callee_saved
}

/// Checks whether a caller and callee `MachIface` satisfy `tailcall_abi_compatible_spec`.
pub fn abi_compatible_for_tailcall(
    caller: &MachIface,
    callee: &MachIface,
    passes_local_frame_ptr: bool,
) -> (ok: bool)
    ensures ok == tailcall_abi_compatible_spec(caller, callee, passes_local_frame_ptr)
{
    !passes_local_frame_ptr
        && caller.ret_arity == callee.ret_arity
        && caller.ret_locs == callee.ret_locs
        && caller.abi_id == callee.abi_id
        && caller.callee_saved == callee.callee_saved
}

/// Inspects block `blk` to determine whether its last instruction is a direct `Inst::Call` whose
/// outputs are returned verbatim in positional order by `Term::Return`, returning a
/// `TailCallCandidate` if so.
pub fn find_tail_call_candidate<Wo: Oracle, X: Exts>(
    blk_id: u32,
    blk: &Block<MirD<Wo, X>>,
    caller_iface: &MachIface,
    ifaces: &MachIfaces,
    cfg: TailCallConfig,
) -> (cand: Option<TailCallCandidate>)
    ensures match cand {
        Option::Some(c) => c.blk_id == blk_id && c.call_pt.blk == blk_id,
        Option::None => true,
    }
{
    let body_len = blk.body.len();
    if body_len == 0usize {
        return Option::None;
    }
    let last_at = body_len - 1usize;

    let (callee_id, arg_count) = match &blk.body[last_at].0 {
        Inst::Call(Callee::Direct(fid), args) => (*fid, args.len()),
        _ => {
            return Option::None;
        }
    };

    let ret_tys = blk.body[last_at].1.as_slice();
    let ret_count = ret_tys.len();

    let rets = match &blk.term {
        Term::Return(vals) => vals.as_slice(),
        _ => {
            return Option::None;
        }
    };
    if rets.len() != ret_count {
        return Option::None;
    }

    let mut res_base: usize = 0usize;
    for i in 0usize..last_at {
        res_base = res_base.saturating_add(blk.body[i].1.len());
    }
    for k in 0usize..ret_count {
        let expected_slot = u32::truncate(res_base.saturating_add(k));
        match &rets[k] {
            Opnd::Res(slot) => {
                if *slot != expected_slot {
                    return Option::None;
                }
            }
            _ => {
                return Option::None;
            }
        }
    }

    let callee_iface = match ifaces.get(callee_id) {
        Option::Some(ci) => ci,
        Option::None => {
            return Option::None;
        }
    };
    if !cfg.allow_sibling_calls && caller_iface.contract_hash != callee_iface.contract_hash {
        return Option::None;
    }
    if (callee_iface.arity as usize) != arg_count || (callee_iface.ret_arity as usize) != ret_count {
        return Option::None;
    }
    if !abi_compatible_for_tailcall(caller_iface, callee_iface, false) {
        return Option::None;
    }
    if incoming_stack_arg_bytes(callee_iface) > incoming_stack_arg_bytes(caller_iface) {
        return Option::None;
    }

    Option::Some(TailCallCandidate {
        blk_id,
        call_pt: Pt::new(blk_id, u32::truncate(last_at)),
        callee: callee_id,
        arg_count: u32::truncate(arg_count),
    })
}

/// Checks whether any call argument in `args` holds an address into the caller's own stack frame
/// (`Placement::Frame`), which forbids tearing down the caller's frame before the tail call.
pub fn args_reference_local_frame<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    blk_id: u32,
    args: &[Opnd<MirD<Wo, X>>],
) -> (refs_frame: bool)
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let blk = match f.block(blk_id) {
        Option::Some(b) => b,
        Option::None => {
            return true;
        }
    };
    let fuel = blk.body.len().saturating_add(1usize);
    for i in 0usize..args.len() {
        if opnd_may_ref_local_frame(f, blk_id, blk, &args[i], fuel) {
            return true;
        }
    }
    false
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Passing a pointer to a caller-local stack frame slot always disqualifies tail-call formation.
#[simp]
pub law local_frame_ptr_forbids_tailcall(caller: MachIface, callee: MachIface)
    ensures !abi_compatible_for_tailcall(&caller, &callee, true)
    by crush([abi_compatible_for_tailcall::ensures(&caller, &callee, true), tailcall_abi_compatible_spec]);

/// Mismatched return arities always disqualify tail-call formation (required by `tailcall_ret_sound`).
#[simp]
pub law mismatched_ret_arity_forbids_tailcall(caller: MachIface, callee: MachIface)
    requires caller.ret_arity != callee.ret_arity
    ensures !abi_compatible_for_tailcall(&caller, &callee, false)
    by crush([abi_compatible_for_tailcall::ensures(&caller, &callee, false), tailcall_abi_compatible_spec]);
