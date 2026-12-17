//! Consecutive same-checker `SimWitness` composer with per-pass fallback (`compiler/passes/compose.tl`).:
//!
//! - Composes `SimWitness` records produced by consecutive passes that name the **same** checker
//!   (`CheckerGroupId`, e.g. Core->MIR + MIR optimizations under `Sim<CoreMir>`, or instruction
//!   selection + register allocation under `Sim<MirA64>` / `Sim<MirX64>`), never composing across
//!   two different checkers.
//! - Collapses per-function certification to the 4 canonical kernel checks (`inst_check`,
//!   `Sim<CoreMir>`, `Sim<MirA64>`/`Sim<MirX64>`, `layout_check`), plus 2 per-program checks
//!   (`link_check`, `data_check`).
//! - Whenever a pair of consecutive witnesses cannot be composed cleanly (e.g. incompatible cut
//!   head maps, unmapped intermediate DAG nodes, or region kill conflicts), falls back cleanly to
//!   splitting at that boundary (one kernel check per uncomposed span) and records the exact
//!   `ComposeFallbackReason` for telemetry.

use derive::copy::derive;
use door::types::{DeclHash, FunHash};
use ir::dialect::{Dialect, Pt, Radix, Tree, tree_entries_sorted};
use ir::fun::FunArena;
use ir::witness::{CallMap, FactUse, HeadMap, Loc, RegionFacts, SimWitness, WalkEntry};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::hash::Hash;

// ---- Canonical Checker Groups -----------------------------------------------------------------------

/// Content-addressed checker identity keyed on `DeclHash` plus `(src_dialect, dst_dialect)`
/// compatibility, supporting arbitrary userland `Checker<A, B>` instances without hardcoding.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct CheckerIdentity {
    /// Content hash of the `Checker<A, B>` implementation declaration.
    pub checker_decl: DeclHash,
    /// Content hash of the source dialect `A`.
    pub src_dialect: DeclHash,
    /// Content hash of the target dialect `B`.
    pub dst_dialect: DeclHash,
    /// True iff this checker is a `Sim<K>` instance supporting consecutive witness composition.
    pub is_sim: bool,
}

/// Checks whether two adjacent pass steps may have their `SimWitness`es composed strictly by
/// `DeclHash` and dialect-pair compatibility.
pub open(pub) fn can_compose_by_identity(a: &CheckerIdentity, b: &CheckerIdentity) -> (ok: bool)
    ensures ok <==> (a.is_sim && b.is_sim && a.checker_decl == b.checker_decl && a.dst_dialect == b.src_dialect)
{
    a.is_sim && b.is_sim && a.checker_decl == b.checker_decl && a.dst_dialect == b.src_dialect
}

/// Canonical checker group identity used to ensure `[pipeline]` never composes witnesses across
/// two different checkers.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum CheckerGroupId {
    /// Generic Core₀ -> mono/inlined Core checker (`pcb::inst::inst::InstChecker`).
    Inst,
    /// Core -> MIR lowering (`Sim<CoreMir>`).
    SimCoreMir,
    /// MIR -> MIR optimization passes (`Sim<MirMir>`, e.g. `ConstFold`, `MulPow2`, `Jumps`, `TailCall`).
    SimMirMir,
    /// MIR -> `a64.sel` -> `a64.phys` instruction selection + RA (`Sim<MirA64>`).
    SimMirA64,
    /// MIR -> `x64.sel` -> `x64.phys` instruction selection + RA (`Sim<MirX64>`).
    SimMirX64,
    /// AArch64 decode-and-compare layout check (`layout_check::<A64Isa>`).
    LayoutA64,
    /// x86-64 decode-and-compare layout check (`layout_check::<X64Isa>`).
    LayoutX64,
    /// Userland `Checker<A, B>` identified by its `DeclHash`.
    Custom(DeclHash),
}

impl CheckerGroupId {
    /// Whether this checker group uses `SimWitness` and therefore supports consecutive same-checker
    /// witness composition (`Sim<CoreMir>`, `Sim<MirMir>`, `Sim<MirA64>`, `Sim<MirX64>`, or custom `Sim<K>`).
    pub open(pub) fn is_sim_composable(self) -> (ok: bool)
        ensures match self {
            CheckerGroupId::SimCoreMir
            | CheckerGroupId::SimMirMir
            | CheckerGroupId::SimMirA64
            | CheckerGroupId::SimMirX64
            | CheckerGroupId::Custom(_) => ok,
            CheckerGroupId::Inst
            | CheckerGroupId::LayoutA64
            | CheckerGroupId::LayoutX64 => !ok,
        }
    {
        match self {
            CheckerGroupId::SimCoreMir
            | CheckerGroupId::SimMirMir
            | CheckerGroupId::SimMirA64
            | CheckerGroupId::SimMirX64
            | CheckerGroupId::Custom(_) => true,
            CheckerGroupId::Inst
            | CheckerGroupId::LayoutA64
            | CheckerGroupId::LayoutX64 => false,
        }
    }
}

/// Checks whether two adjacent pass steps may have their `SimWitness`es composed.
pub open(pub) fn can_compose_adjacent(a: CheckerGroupId, b: CheckerGroupId) -> (ok: bool)
    ensures ok <==> (a == b && a.is_sim_composable())
{
    a == b && a.is_sim_composable()
}

// ---- Pass Step Artifacts, Fallback Diagnostics & Composed Spans -------------------------------------

/// Uncomposed per-pass witness artifact produced by one pass execution on a single function.
#[derive(Clone, Eq)]
pub struct PassStepWitness {
    /// Canonical item path of the pass (e.g. `"compiler::opt::Jumps"`).
    pub pass_path: String,
    /// Checker group certifying this step.
    pub checker: CheckerGroupId,
    /// Content hash of the function arena entering this pass.
    pub before_hash: FunHash,
    /// Content hash of the function arena leaving this pass.
    pub after_hash: FunHash,
    /// Uncomposed `SimWitness` emitted by this pass.
    pub witness: SimWitness,
}

impl Drop for PassStepWitness {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PassStepWitness {
            pass_path,
            checker: _,
            before_hash: _,
            after_hash: _,
            witness,
        } = self;
        let _ = (pass_path, witness);
    }
}

/// Typed artifact keeping the intermediate `FunArena<D>` alongside its `SimWitness` so native
/// bisection (`precheck::bisect_sim_refusal`) can isolate an offending pass after a composed refusal.
#[derive(Clone, Eq)]
pub struct PassStepArtifact<D: Dialect> {
    /// Metadata and witness of this pass step.
    pub step: PassStepWitness,
    /// Output function arena produced by this pass step.
    pub fun_after: FunArena<D>,
}

impl<D: Dialect> Drop for PassStepArtifact<D> {
    effect E = Alloc + D::ValX::Drop + D::SpecX::Drop;

    fn drop(self) with Alloc + D::ValX::Drop + D::SpecX::Drop {
        let PassStepArtifact { step, fun_after } = self;
        let _ = (step, fun_after);
    }
}

/// Reason why two consecutive `SimWitness`es could not be composed and fell back to separate kernel
/// checks (telemetry).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ComposeFallbackReason {
    /// Adjacent steps named different checkers (never composed).
    DifferentCheckerGroup,
    /// Target block `tgt_blk`'s `HeadMap` could not be chained through the first witness's heads.
    HeadMapIncompatible {
        /// Target block ID in the second witness.
        tgt_blk: u32,
    },
    /// Walk entry `walk_idx` referenced a middle-dialect node absent from the first witness's map.
    WalkNodeUnmapped {
        /// Index inside the second witness's `walk` vector.
        walk_idx: usize,
    },
    /// Target call point `packed_pt` could not be matched to a first-witness `CallMap`.
    CallMapMismatch {
        /// Packed `(blk, at)` target call point key.
        packed_pt: u64,
    },
    /// Token `RegionFacts` kill masks conflicted across block `blk`.
    RegionKillConflict {
        /// Block index with conflicting kill masks.
        blk: u32,
    },
    /// Post-fixpoint `LiveSet` merge failed for block `blk`.
    LiveSetMergeFailed {
        /// Block index with incompatible liveness sets.
        blk: u32,
    },
    /// Deterministic composition `Steps` budget exhausted; split into separate checks.
    StepLimitExceeded,
}

/// One composed (or fallback-singleton) certification span covering `steps[start_idx..end_idx]`.
#[derive(Clone, Eq)]
pub struct ComposedSpan {
    /// Shared checker group for every pass in `[start_idx, end_idx)`.
    pub checker: CheckerGroupId,
    /// Canonical item paths of all passes collapsed into this span, in execution order.
    pub pass_paths: Vec<String>,
    /// Inclusive starting index into the stage's step list.
    pub start_idx: usize,
    /// Exclusive ending index into the stage's step list (`start_idx < end_idx`).
    pub end_idx: usize,
    /// Source function hash entering `start_idx`.
    pub src_hash: FunHash,
    /// Target function hash leaving `end_idx - 1`.
    pub tgt_hash: FunHash,
    /// Single composed `SimWitness` covering `(src_hash -> tgt_hash)`.
    pub witness: SimWitness,
    /// `true` iff two or more passes were merged into this span.
    pub was_composed: bool,
}

impl Drop for ComposedSpan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ComposedSpan {
            checker: _,
            pass_paths,
            start_idx: _,
            end_idx: _,
            src_hash: _,
            tgt_hash: _,
            witness,
            was_composed: _,
        } = self;
        let _ = (pass_paths, witness);
    }
}

/// Result of composing a contiguous stage's per-pass witnesses, with merge/fallback counts for
/// measurement.
#[derive(Clone, Eq)]
pub struct ComposePlan {
    /// Ordered non-overlapping spans partitioning `0..total_steps`.
    pub spans: Vec<ComposedSpan>,
    /// Total number of passes covered by `spans`.
    pub total_steps: usize,
    /// Number of pairwise witness merges that succeeded.
    pub composed_merges: usize,
    /// Number of boundaries where composition fell back to emitting a separate kernel check.
    pub fallback_splits: usize,
    /// Diagnostic fallback reasons keyed by the step index where each split occurred.
    pub fallback_reasons: Vec<(usize, ComposeFallbackReason)>,
}

impl Drop for ComposePlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ComposePlan {
            spans,
            total_steps: _,
            composed_merges: _,
            fallback_splits: _,
            fallback_reasons,
        } = self;
        let _ = (spans, fallback_reasons);
    }
}

impl ComposePlan {
    /// Number of kernel `Sim` checks required for this stage (`spans.len()`).
    pub open(pub) fn kernel_check_count(&self) -> (n: usize)
        ensures n == self.spans.len()
    {
        self.spans.len()
    }
}

// ---- Ghost Plan Coverage & 4-Check Budget Specifications --------------------------------------------

/// Ghost predicate asserting that `plan.spans` partitions `[0, plan.total_steps)` contiguously with
/// non-empty spans (`start_idx < end_idx`), matching hashes across span boundaries, and sorted
/// `heads`/`calls` trees inside every span's `SimWitness`.
pub open(pub) ghost fn compose_plan_valid(plan: &ComposePlan) -> Prop {
    let sp = plan.spans.view();
    if plan.total_steps == 0usize {
        sp.len() == 0
    } else {
        sp.len() > 0
            && sp.index_at(0).start_idx == 0usize
            && sp.index_at((sp.len() - 1) as Nat).end_idx == plan.total_steps
            && forall i in 0..sp.len() {
                let s = sp.index_at(i);
                s.start_idx < s.end_idx
                    && s.pass_paths.view().len() == ((s.end_idx as Nat) - (s.start_idx as Nat))
                    && tree_entries_sorted(s.witness.heads.view())
                    && tree_entries_sorted(s.witness.calls.view())
            }
            && forall i in 0..((sp.len() - 1) as Nat) {
                sp.index_at(i).end_idx == sp.index_at(i + 1).start_idx
                    && sp.index_at(i).tgt_hash == sp.index_at(i + 1).src_hash
            }
    }
}

/// Checks whether a function meets the ideal 4-kernel-check target:
/// `1` `inst_check` + `1` composed `Sim<CoreMir>` + `1` composed `Sim<MirMach>` + `1` `layout_check`.
pub open(pub) fn ideal_four_check_budget_met(
    inst_checks: usize,
    mir_plan: &ComposePlan,
    mach_plan: &ComposePlan,
    layout_checks: usize,
) -> (met: bool)
    ensures met
        <==> (inst_checks == 1usize
            && mir_plan.kernel_check_count() == 1usize
            && mach_plan.kernel_check_count() == 1usize
            && layout_checks == 1usize)
{
    inst_checks == 1usize
        && mir_plan.kernel_check_count() == 1usize
        && mach_plan.kernel_check_count() == 1usize
        && layout_checks == 1usize
}

// ---- Witness Composition Functions ------------------------------------------------------------------

/// Composes two consecutive same-checker `SimWitness`es `first` (`A -> M`) and `second` (`M -> B`)
/// into a single `SimWitness` (`A -> B`), chaining `heads`, `calls`, `walk`, `facts`, `regions`,
/// and `live`.
///
/// Returns `Result::Err(ComposeFallbackReason)` when composition cannot cover this pair so the
/// pass manager cleanly falls back to checking `first` and `second` separately.
pub fn compose_two_sim_witnesses(
    first: &SimWitness,
    second: &SimWitness,
) -> (r: Result<SimWitness, ComposeFallbackReason>) with Steps + Alloc
    requires tree_entries_sorted(first.heads.view())
    requires tree_entries_sorted(first.calls.view())
    requires tree_entries_sorted(second.heads.view())
    requires tree_entries_sorted(second.calls.view())
    ensures match r {
        Result::Ok(w) => tree_entries_sorted(w.heads.view())
            && tree_entries_sorted(w.calls.view())
            && w.fact_count() >= first.fact_count(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);

    // 1. Chain target `HeadMap` entries through `first.heads`, preserving `second.heads` key order.
    let second_heads = second.heads.as_slice();
    let mut head_entries: Vec<(u32, HeadMap)> = Vec::with_capacity(second_heads.len());
    for i in 0usize..second_heads.len()
        invariant head_entries.len() == i
        invariant forall k in 0usize..i { head_entries[k].0 == second_heads[k].0 }
    {
        Steps::tick(1u64);
        let tgt_blk = second_heads[i].0;
        let nh = &second_heads[i].1;
        let Option::Some(mh) = first.heads.get(&nh.src_blk) else {
            return Result::Err(ComposeFallbackReason::HeadMapIncompatible { tgt_blk });
        };

        let mut param_nodes: Vec<u32> = Vec::with_capacity(nh.param_nodes.len());
        for pi in 0usize..nh.param_nodes.len()
            invariant param_nodes.len() == pi
        {
            let mid_node = nh.param_nodes[pi] as usize;
            let Option::Some(src_node) = mh.param_nodes.get(mid_node) else {
                return Result::Err(ComposeFallbackReason::HeadMapIncompatible { tgt_blk });
            };
            param_nodes.push(*src_node);
        }

        let mut param_locs: Vec<Loc> = Vec::with_capacity(nh.param_locs.len());
        for li in 0usize..nh.param_locs.len()
            invariant param_locs.len() == li
        {
            let nl = nh.param_locs[li];
            let Option::Some(src_node) = mh.param_nodes.get(nl.src_node as usize) else {
                return Result::Err(ComposeFallbackReason::HeadMapIncompatible { tgt_blk });
            };
            param_locs.push(Loc::new(*src_node, nl.placement));
        }

        head_entries.push((
            tgt_blk,
            HeadMap {
                src_blk: mh.src_blk,
                param_nodes,
                param_locs,
                is_cut: nh.is_cut || mh.is_cut,
                lockstep: nh.lockstep && mh.lockstep,
            },
        ));
    }

    // 2. Chain target `CallMap` entries through `first.calls`, preserving `second.calls` key order.
    let second_calls = second.calls.as_slice();
    let mut call_entries: Vec<(u64, CallMap)> = Vec::with_capacity(second_calls.len());
    for i in 0usize..second_calls.len()
        invariant call_entries.len() == i
        invariant forall k in 0usize..i { call_entries[k].0 == second_calls[k].0 }
    {
        Steps::tick(1u64);
        let packed_pt = second_calls[i].0;
        let nc = &second_calls[i].1;
        let mid_key = Pt::new(nc.src_blk, nc.src_at).pack();
        let Option::Some(mc) = first.calls.get(&mid_key) else {
            return Result::Err(ComposeFallbackReason::CallMapMismatch { packed_pt });
        };
        if nc.arg_locs.len() != mc.arg_locs.len() || nc.ret_locs.len() != mc.ret_locs.len() {
            return Result::Err(ComposeFallbackReason::CallMapMismatch { packed_pt });
        }

        let mut arg_locs: Vec<Loc> = Vec::with_capacity(nc.arg_locs.len());
        for ai in 0usize..nc.arg_locs.len()
            invariant arg_locs.len() == ai
        {
            arg_locs.push(Loc::new(mc.arg_locs[ai].src_node, nc.arg_locs[ai].placement));
        }

        let mut ret_locs: Vec<Loc> = Vec::with_capacity(nc.ret_locs.len());
        for ri in 0usize..nc.ret_locs.len()
            invariant ret_locs.len() == ri
        {
            ret_locs.push(Loc::new(mc.ret_locs[ri].src_node, nc.ret_locs[ri].placement));
        }

        call_entries.push((
            packed_pt,
            CallMap {
                tgt_pt: nc.tgt_pt,
                src_blk: mc.src_blk,
                src_at: mc.src_at,
                arg_locs,
                ret_locs,
                saved_set: mc.saved_set.union(&nc.saved_set),
            },
        ));
    }

    // 3. Compose walk entries when aligned 1-to-1 or when one side is empty.
    let mut walk: Vec<WalkEntry> = Vec::new();
    if first.walk.len() == second.walk.len() {
        walk.reserve(second.walk.len());
        for i in 0usize..second.walk.len()
            invariant walk.len() == i
        {
            Steps::tick(1u64);
            let a = &first.walk[i];
            let b = &second.walk[i];
            if a.rule.is_some() && b.rule.is_some() {
                return Result::Err(ComposeFallbackReason::WalkNodeUnmapped { walk_idx: i });
            }
            let merged_rule = match &b.rule {
                Option::Some(r) => Option::Some(r.clone()),
                Option::None => match &a.rule {
                    Option::Some(r) => Option::Some(r.clone()),
                    Option::None => Option::None,
                },
            };
            walk.push(WalkEntry {
                op: b.op,
                args: a.args.clone(),
                loc: Loc::new(a.loc.src_node, b.loc.placement),
                rule: merged_rule,
            });
        }
    } else if first.walk.len() == 0usize {
        walk = second.walk.clone();
    } else if second.walk.len() == 0usize {
        walk = first.walk.clone();
    } else {
        return Result::Err(ComposeFallbackReason::WalkNodeUnmapped { walk_idx: 0usize });
    }

    // 4. Merge cited safety facts (preserving every `first.facts` entry first).
    let mut facts: Vec<FactUse> = Vec::with_capacity(first.facts.len());
    for i in 0usize..first.facts.len()
        invariant facts.len() == i
    {
        facts.push(first.facts[i].copy());
    }
    for i in 0usize..second.facts.len()
        invariant facts.len() >= first.facts.len()
    {
        Steps::tick(1u64);
        let fu = second.facts[i];
        let Option::Some(mh) = first.heads.get(&fu.src_pt.blk) else {
            return Result::Err(ComposeFallbackReason::HeadMapIncompatible {
                tgt_blk: fu.tgt_pt.blk,
            });
        };
        facts.push(FactUse::new(
            fu.tgt_pt,
            Pt::new(mh.src_blk, fu.src_pt.at),
            fu.site,
        ));
    }

    // 5. Merge token `RegionFacts`, rejecting conflicting non-empty store-kill masks.
    let regions = if second.regions.is_empty() {
        first.regions.clone()
    } else if first.regions.is_empty() {
        second.regions.clone()
    } else if first.regions.len() == second.regions.len() {
        let mut merged_regions: Vec<RegionFacts> = Vec::with_capacity(first.regions.len());
        for i in 0usize..first.regions.len()
            invariant merged_regions.len() == i
        {
            Steps::tick(1u64);
            let ra = &first.regions.slots[i];
            let rb = &second.regions.slots[i];
            if !ra.store_kills.is_empty() && !rb.store_kills.is_empty() {
                return Result::Err(ComposeFallbackReason::RegionKillConflict {
                    blk: u32::truncate(i),
                });
            }
            let kills = if rb.store_kills.is_empty() {
                ra.store_kills.clone()
            } else {
                rb.store_kills.clone()
            };
            merged_regions.push(RegionFacts {
                entry_mask: ra.entry_mask.union(&rb.entry_mask),
                store_kills: kills,
            });
        }
        Radix::from_vec(merged_regions)
    } else {
        return Result::Err(ComposeFallbackReason::RegionKillConflict { blk: 0u32 });
    };

    // 6. Merge backward post-fixpoint liveness sets.
    let live = if second.live.is_empty() {
        first.live.clone()
    } else if first.live.is_empty() {
        second.live.clone()
    } else if second.live.len() == head_entries.len() || second.live.len() == first.live.len() {
        second.live.clone()
    } else {
        return Result::Err(ComposeFallbackReason::LiveSetMergeFailed { blk: 0u32 });
    };

    Result::Ok(SimWitness {
        heads: Tree::from_sorted(head_entries),
        calls: Tree::from_sorted(call_entries),
        walk,
        facts,
        regions,
        live,
    })
}

/// Composes a sequence of consecutive pass witnesses into the minimum number of `ComposedSpan`s,
/// never composing across two distinct `CheckerGroupId`s and falling back to per-pass spans when
/// `compose_two_sim_witnesses` declines a pair.
pub fn compose_pass_sequence(
    steps: &[PassStepWitness],
) -> (plan: ComposePlan) with Steps + Alloc
    requires forall i in 0usize..steps.len() {
        tree_entries_sorted(steps[i].witness.heads.view())
            && tree_entries_sorted(steps[i].witness.calls.view())
    }
    requires forall i in 0usize..steps.len() {
        (i + 1usize < steps.len()) ==> steps[i].after_hash == steps[i + 1usize].before_hash
    }
    ensures plan.total_steps == steps.len()
    ensures compose_plan_valid(&plan)
    ensures plan.kernel_check_count() <= steps.len()
    ensures (steps.len() > 0usize) ==> plan.kernel_check_count() >= 1usize
{
    if steps.len() == 0usize {
        return ComposePlan {
            spans: Vec::new(),
            total_steps: 0usize,
            composed_merges: 0usize,
            fallback_splits: 0usize,
            fallback_reasons: Vec::new(),
        };
    }

    let mut spans: Vec<ComposedSpan> = Vec::new();
    let mut composed_merges: usize = 0usize;
    let mut fallback_splits: usize = 0usize;
    let mut fallback_reasons: Vec<(usize, ComposeFallbackReason)> = Vec::new();

    let mut cur_checker = steps[0usize].checker;
    let mut cur_paths: Vec<String> = Vec::new();
    cur_paths.push(steps[0usize].pass_path.clone());
    let mut cur_start: usize = 0usize;
    let mut cur_end: usize = 1usize;
    let mut cur_src_hash = steps[0usize].before_hash;
    let mut cur_tgt_hash = steps[0usize].after_hash;
    let mut cur_witness = steps[0usize].witness.clone();
    let mut cur_was_composed = false;

    for i in 1usize..steps.len()
        invariant cur_start < cur_end && cur_end == i
        invariant cur_paths.len() == cur_end - cur_start
        invariant cur_tgt_hash == steps[i - 1usize].after_hash
        invariant tree_entries_sorted(cur_witness.heads.view())
        invariant tree_entries_sorted(cur_witness.calls.view())
        invariant spans.len() + 1usize <= i
        invariant (spans.len() == 0usize) ==> (cur_start == 0usize)
        invariant (spans.len() > 0usize) ==> (
            spans[0usize].start_idx == 0usize
                && spans[spans.len() - 1usize].end_idx == cur_start
                && spans[spans.len() - 1usize].tgt_hash == cur_src_hash
        )
        invariant forall k in 0usize..spans.len() {
            spans[k].start_idx < spans[k].end_idx
                && spans[k].pass_paths.len() == spans[k].end_idx - spans[k].start_idx
                && tree_entries_sorted(spans[k].witness.heads.view())
                && tree_entries_sorted(spans[k].witness.calls.view())
        }
        invariant forall k in 0usize..spans.len() {
            (k + 1usize < spans.len()) ==> (
                spans[k].end_idx == spans[k + 1usize].start_idx
                    && spans[k].tgt_hash == spans[k + 1usize].src_hash
            )
        }
    {
        Steps::tick(1u64);
        let next = &steps[i];
        let merge_result = if can_compose_adjacent(cur_checker, next.checker) {
            compose_two_sim_witnesses(&cur_witness, &next.witness)
        } else {
            Result::Err(ComposeFallbackReason::DifferentCheckerGroup)
        };

        match merge_result {
            Result::Ok(merged_witness) => {
                cur_paths.push(next.pass_path.clone());
                cur_end = i + 1usize;
                cur_tgt_hash = next.after_hash;
                cur_witness = merged_witness;
                cur_was_composed = true;
                composed_merges += 1usize;
            }
            Result::Err(reason) => {
                spans.push(ComposedSpan {
                    checker: cur_checker,
                    pass_paths: cur_paths,
                    start_idx: cur_start,
                    end_idx: cur_end,
                    src_hash: cur_src_hash,
                    tgt_hash: cur_tgt_hash,
                    witness: cur_witness,
                    was_composed: cur_was_composed,
                });
                fallback_splits += 1usize;
                fallback_reasons.push((i, reason));

                cur_checker = next.checker;
                cur_paths = Vec::new();
                cur_paths.push(next.pass_path.clone());
                cur_start = i;
                cur_end = i + 1usize;
                cur_src_hash = next.before_hash;
                cur_tgt_hash = next.after_hash;
                cur_witness = next.witness.clone();
                cur_was_composed = false;
            }
        }
    }

    spans.push(ComposedSpan {
        checker: cur_checker,
        pass_paths: cur_paths,
        start_idx: cur_start,
        end_idx: cur_end,
        src_hash: cur_src_hash,
        tgt_hash: cur_tgt_hash,
        witness: cur_witness,
        was_composed: cur_was_composed,
    });

    ComposePlan {
        spans,
        total_steps: steps.len(),
        composed_merges,
        fallback_splits,
        fallback_reasons,
    }
}

/// Splits a composed span back into its constituent uncomposed singleton spans (used as an explicit
/// fallback when a composed check is refused or exceeds normalizer limits).
pub fn expand_span_to_singletons(
    steps: &[PassStepWitness],
    span: &ComposedSpan,
) -> (plan: ComposePlan) with Alloc
    requires span.start_idx < span.end_idx && span.end_idx <= steps.len()
    ensures plan.kernel_check_count() == span.end_idx - span.start_idx
{
    let count = span.end_idx - span.start_idx;
    let mut spans: Vec<ComposedSpan> = Vec::with_capacity(count);
    let mut fallback_reasons: Vec<(usize, ComposeFallbackReason)> = Vec::new();
    for i in span.start_idx..span.end_idx
        invariant spans.len() == i - span.start_idx
    {
        let st = &steps[i];
        let mut paths: Vec<String> = Vec::with_capacity(1usize);
        paths.push(st.pass_path.clone());
        spans.push(ComposedSpan {
            checker: st.checker,
            pass_paths: paths,
            start_idx: i,
            end_idx: i + 1usize,
            src_hash: st.before_hash,
            tgt_hash: st.after_hash,
            witness: st.witness.clone(),
            was_composed: false,
        });
        if i > span.start_idx {
            fallback_reasons.push((i, ComposeFallbackReason::StepLimitExceeded));
        }
    }
    let fallback_splits = if count > 0usize { count - 1usize } else { 0usize };
    ComposePlan {
        spans,
        total_steps: count,
        composed_merges: 0usize,
        fallback_splits,
        fallback_reasons,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Two passes naming different checkers are never eligible for witness composition.
pub law compose_never_crosses_checkers(a: CheckerGroupId, b: CheckerGroupId)
    requires a != b
    ensures !can_compose_adjacent(a, b)
    by crush([can_compose_adjacent]);

/// Non-simulation checkers (`Inst`, `LayoutA64`, `LayoutX64`) never compose with another step.
pub law non_sim_checkers_never_compose(a: CheckerGroupId)
    requires a == CheckerGroupId::Inst
        || a == CheckerGroupId::LayoutA64
        || a == CheckerGroupId::LayoutX64
    ensures !can_compose_adjacent(a, a)
    by crush([can_compose_adjacent, CheckerGroupId::is_sim_composable]);

/// When the ideal 4-check target is met, total per-function kernel checks equal exactly `4`.
pub law ideal_four_checks_equals_four(
    inst_checks: usize,
    mir_plan: ComposePlan,
    mach_plan: ComposePlan,
    layout_checks: usize,
)
    requires ideal_four_check_budget_met(inst_checks, &mir_plan, &mach_plan, layout_checks)
    ensures inst_checks
        + mir_plan.kernel_check_count()
        + mach_plan.kernel_check_count()
        + layout_checks
        == 4usize
    by crush([ideal_four_check_budget_met]);
