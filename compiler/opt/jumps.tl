//! Jump threading, constant-branch folding, and trampoline elimination pass `Jumps`
//! (`compiler/opt/jumps.tl`).
//!
//! Runs as `compiler::opt::Jumps` in `[pipeline] mir`:
//! - Threads unconditional `Term::Jump` chains through empty forwarding/trampoline blocks while
//!   substituting edge arguments positionally;
//! - Folds `Term::Branch(Opnd::Lit(MirValX::Bool(b)), t, f)` and `Term::Switch(Opnd::Lit(..), ..)`
//!   into direct `Term::Jump`s;
//! - Eliminates unreachable blocks and updates `SimWitness.heads` while strictly preserving
//!   cut-set acyclicity (`HeadMap.is_cut`) — never threading across a cut head
//!   in a way that breaks forward progress and never introducing loops, allocations, or copies.

use crate::fold::SimMirMir;
use derive::copy::derive;
use ir::dialect::{Pt, Radix, Tree, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::{CallMap, HeadMap, LiveSet, RegionFacts, SimWitness, WalkEntry};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use machine::mir::dialect::{MirD, MirValX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use tactics_api::attrs::simp;

// ---- Jump-Threading Configuration & Analysis Records --------------------------------

/// Default maximum hop count when chasing a trampoline `Jump -> Jump` chain (prevents non-termination
/// on degenerate empty self-loops).
pub const DEFAULT_MAX_THREAD_HOPS: u32 = 16u32;

/// Tuning flags for the `Jumps` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct JumpsConfig {
    /// Maximum trampoline hops followed per edge.
    pub max_thread_hops: u32,
    /// Fold `Branch` and `Switch` terminators on constant `Opnd::Lit` scrutinees.
    pub fold_const_branches: bool,
    /// Remove blocks unreachable from `f.entry` after threading.
    pub prune_unreachable: bool,
}

impl Default for JumpsConfig {
    open(pub) fn default() -> (cfg: JumpsConfig)
        ensures cfg.max_thread_hops == DEFAULT_MAX_THREAD_HOPS
            && cfg.fold_const_branches
            && cfg.prune_unreachable
    {
        JumpsConfig {
            max_thread_hops: DEFAULT_MAX_THREAD_HOPS,
            fold_const_branches: true,
            prune_unreachable: true,
        }
    }
}

/// Summary of one threaded edge rewrite performed by `Jumps`.
#[derive(Copy, Clone, Eq)]
pub struct JumpThreadStat {
    /// Source block whose terminator was rewritten.
    pub from_blk: u32,
    /// Original destination block ID before threading.
    pub orig_to: u32,
    /// Final destination block ID after threading.
    pub final_to: u32,
    /// Number of trampoline hops collapsed (`>= 1` when threaded).
    pub hops_collapsed: u32,
}

// ---- `Jumps`: `Pass<MirD, MirD>` ----------------------------------------------------

/// Certified MIR jump-threading and constant-branch folding pass (`compiler::opt::Jumps` in
/// `[pipeline] mir`) emitting `SimWitness` certified by `SimMirMir`.
#[derive(Copy, Clone, Eq)]
pub struct Jumps {
    /// Threading and pruning options.
    pub config: JumpsConfig,
}

impl Default for Jumps {
    open(pub) fn default() -> (p: Jumps)
        ensures p.config == JumpsConfig::default()
    {
        Jumps { config: JumpsConfig::default() }
    }
}

impl Jumps {
    /// Creates a `Jumps` pass with default threading, constant-branch folding, and pruning enabled.
    pub open(pub) fn new() -> (p: Jumps)
        ensures p.config == JumpsConfig::default()
    {
        Jumps::default()
    }

    /// Creates a `Jumps` pass with an explicit `JumpsConfig`.
    pub open(pub) fn with_config(config: JumpsConfig) -> (p: Jumps)
        ensures p.config == config
    {
        Jumps { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for Jumps {
    type C = SimMirMir<Wo, X>;

    /// Threads jumps, folds constant branches/switches, prunes unreachable blocks, and emits an
    /// updated `SimWitness` preserving cut-set acyclicity. Never adds loops, allocations, or copies.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        if !jumps_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::Jumps",
                "opt.jumps.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }

        let base_w = SimWitness::identity(f);
        let cut_blocks = collect_cut_blocks(f, &base_w);

        let mut out = f.clone();
        let snapshot = f.clone();
        let blk_slice = snapshot.blocks.as_slice();
        let num_blks = blk_slice.len();

        for bi in 0usize..num_blks
            invariant tree_entries_sorted(out.blocks.view())
        {
            Steps::tick(1u64);
            let blk_id = blk_slice[bi].0;
            let blk = &blk_slice[bi].1;
            let folded_term = if self.config.fold_const_branches {
                match try_fold_const_term(&blk.term) {
                    Option::Some(t) => t,
                    Option::None => blk.term.clone(),
                }
            } else {
                blk.term.clone()
            };

            let threaded_term = thread_term_edges(
                &snapshot,
                &folded_term,
                cut_blocks.as_slice(),
                self.config.max_thread_hops,
            );
            if threaded_term != blk.term {
                let updated_blk = Block::new(blk.params.clone(), blk.body.clone(), threaded_term);
                let _ = out.insert_block(blk_id, updated_blk);
            }
        }

        let mut w = base_w;
        update_head_cut_bits(&mut w, cut_blocks.as_slice());

        if self.config.prune_unreachable {
            let reachable = collect_reachable_blocks(&out);
            let (pruned_out, pruned_w) = prune_unreachable_fun_and_witness(&out, &w, reachable.as_slice());
            Result::Ok((pruned_out, pruned_w))
        } else {
            Result::Ok((out, w))
        }
    }
}

// ---- Internal CFG & Witness Helpers -----------------------------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn jumps_blocks_sorted<Wo: Oracle, X: Exts>(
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

/// Returns `true` iff `needle` appears in `haystack`.
fn slice_contains_u32(haystack: &[u32], needle: u32) -> (found: bool)
    ensures true
{
    for i in 0usize..haystack.len() {
        if haystack[i] == needle {
            return true;
        }
    }
    false
}

/// Finds the dense index of `blk_id` in sorted block slice `entries`, or `Option::None`.
fn find_block_idx<Wo: Oracle, X: Exts>(
    entries: &[(u32, Block<MirD<Wo, X>>)],
    blk_id: u32,
) -> (idx: Option<usize>)
    ensures match idx {
        Option::Some(k) => k < entries.len() && entries.view().index_at(k as Nat).0 == blk_id,
        Option::None => true,
    }
{
    for i in 0usize..entries.len() {
        if entries[i].0 == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

/// Appends all direct successor block IDs of `term` to `out`.
fn push_term_succs<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    out: &mut Vec<u32>,
) with Alloc
    ensures true
{
    match term {
        Term::Jump(e) => {
            out.push(e.to);
        }
        Term::Branch(_, t_edge, f_edge) => {
            out.push(t_edge.to);
            out.push(f_edge.to);
        }
        Term::Switch(_, cases, def_edge) => {
            let cs = cases.as_slice();
            for i in 0usize..cs.len() {
                out.push(cs[i].1.to);
            }
            out.push(def_edge.to);
        }
        Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
    }
}

/// Collects a cycle-breaking cut set covering every existing `is_cut` head and every back-edge
/// target (`to <= from`), guaranteeing `wf_cut_set_acyclic`.
fn collect_cut_blocks<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    w: &SimWitness,
) -> (cuts: Vec<u32>) with Alloc
    ensures true
{
    let mut cuts: Vec<u32> = Vec::new();
    let head_entries = w.heads.as_slice();
    for i in 0usize..head_entries.len() {
        if head_entries[i].1.is_cut && !slice_contains_u32(cuts.as_slice(), head_entries[i].0) {
            cuts.push(head_entries[i].0);
        }
    }
    let blks = f.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let from_id = blks[bi].0;
        let mut succs: Vec<u32> = Vec::new();
        push_term_succs(&blks[bi].1.term, &mut succs);
        for si in 0usize..succs.len() {
            let to_id = succs[si];
            if to_id <= from_id && !slice_contains_u32(cuts.as_slice(), to_id) {
                cuts.push(to_id);
            }
        }
    }
    cuts
}

/// Updates `HeadMap.is_cut` bits across `w.heads` to include every block in `cut_blocks`.
fn update_head_cut_bits(w: &mut SimWitness, cut_blocks: &[u32]) with Alloc
    ensures true
{
    let n = w.heads.entries.len();
    for i in 0usize..n {
        let blk_id = w.heads.entries[i].0;
        if slice_contains_u32(cut_blocks, blk_id) {
            w.heads.entries.update(i, |entry| {
                entry.1.is_cut = true;
            });
        }
    }
}

/// Threads every outgoing `Edge` of `term` through non-cut trampoline blocks in `f`.
fn thread_term_edges<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    term: &Term<MirD<Wo, X>>,
    cut_blocks: &[u32],
    max_hops: u32,
) -> (threaded: Term<MirD<Wo, X>>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    match term {
        Term::Jump(e) => {
            let (ne, _) = resolve_jump_chain(f, e, cut_blocks, max_hops);
            Term::Jump(ne)
        }
        Term::Branch(cond, t_edge, f_edge) => {
            let (nt, _) = resolve_jump_chain(f, t_edge, cut_blocks, max_hops);
            let (nf, _) = resolve_jump_chain(f, f_edge, cut_blocks, max_hops);
            Term::Branch(cond.clone(), nt, nf)
        }
        Term::Switch(scrut, cases, def_edge) => {
            let cs = cases.as_slice();
            let mut new_cases: Vec<(u64, Edge<MirD<Wo, X>>)> = Vec::with_capacity(cs.len());
            for i in 0usize..cs.len()
                invariant new_cases.len() == i
            {
                let (ne, _) = resolve_jump_chain(f, &cs[i].1, cut_blocks, max_hops);
                new_cases.push((cs[i].0, ne));
            }
            let (nd, _) = resolve_jump_chain(f, def_edge, cut_blocks, max_hops);
            Term::Switch(scrut.clone(), Tree { entries: new_cases }, nd)
        }
        Term::TailCall(callee, args) => Term::TailCall(*callee, args.clone()),
        Term::Return(vals) => Term::Return(vals.clone()),
        Term::Trap(tc) => Term::Trap(*tc),
    }
}

/// Prunes unreachable blocks from `out` and aligns `w` (`heads`, `calls`, `walk`, `regions`, `live`)
/// in ascending block order so `SimMirMir` consumes `w.walk` completely.
fn prune_unreachable_fun_and_witness<Wo: Oracle, X: Exts>(
    out: &FunArena<MirD<Wo, X>>,
    w: &SimWitness,
    reachable: &[u32],
) -> (res: (FunArena<MirD<Wo, X>>, SimWitness)) from *out, *w with Alloc
    requires tree_entries_sorted(out.blocks.view())
    ensures tree_entries_sorted(res.0.blocks.view())
{
    let blk_slice = out.blocks.as_slice();
    let num_blks = blk_slice.len();
    let mut kept_blocks: Vec<(u32, Block<MirD<Wo, X>>)> = Vec::new();
    let mut kept_heads: Vec<(u32, HeadMap)> = Vec::new();
    let mut kept_walk: Vec<WalkEntry> = Vec::new();
    let mut kept_regions: Vec<RegionFacts> = Vec::new();
    let mut kept_live: Vec<LiveSet> = Vec::new();
    let mut walk_cursor: usize = 0usize;

    for bi in 0usize..num_blks
        invariant tree_entries_sorted(kept_blocks.view())
        invariant kept_blocks.len() > 0usize ==> (
            bi > 0usize && kept_blocks.view().index_at((kept_blocks.len() - 1usize) as Nat).0
                <= blk_slice.view().index_at((bi - 1usize) as Nat).0
        )
    {
        let blk_id = blk_slice[bi].0;
        let blk = &blk_slice[bi].1;
        let body_len = blk.body.len();
        let is_reach = slice_contains_u32(reachable, blk_id);

        if is_reach {
            kept_blocks.push((blk_id, blk.clone()));
            match w.heads.as_slice().get(bi) {
                Option::Some(pair) => {
                    if pair.0 == blk_id {
                        kept_heads.push((blk_id, pair.1.clone()));
                    } else {
                        for hi in 0usize..w.heads.entries.len() {
                            if w.heads.entries[hi].0 == blk_id {
                                kept_heads.push((blk_id, w.heads.entries[hi].1.clone()));
                                break;
                            }
                        }
                    }
                }
                Option::None => {}
            }
            for k in 0usize..body_len {
                match w.walk.get(walk_cursor.wrapping_add(k)) {
                    Option::Some(entry) => {
                        kept_walk.push(entry.clone());
                    }
                    Option::None => {}
                }
            }
            match w.regions.get(bi) {
                Option::Some(rf) => {
                    kept_regions.push(rf.clone());
                }
                Option::None => {}
            }
            match w.live.get(bi) {
                Option::Some(ls) => {
                    kept_live.push(ls.clone());
                }
                Option::None => {}
            }
        }
        walk_cursor = walk_cursor.wrapping_add(body_len);
    }

    let site_slice = out.sites.as_slice();
    let mut kept_sites: Vec<(u32, Pt)> = Vec::new();
    for si in 0usize..site_slice.len() {
        if slice_contains_u32(reachable, site_slice[si].1.blk) {
            kept_sites.push(site_slice[si]);
        }
    }

    let call_slice = w.calls.as_slice();
    let mut kept_calls: Vec<(u64, CallMap)> = Vec::new();
    for ci in 0usize..call_slice.len() {
        if slice_contains_u32(reachable, call_slice[ci].1.tgt_pt.blk) {
            kept_calls.push((call_slice[ci].0, call_slice[ci].1.clone()));
        }
    }

    let mut kept_facts = Vec::new();
    for fi in 0usize..w.facts.len() {
        if slice_contains_u32(reachable, w.facts[fi].tgt_pt.blk) {
            kept_facts.push(w.facts[fi]);
        }
    }

    let pruned_fun = FunArena {
        arity: out.arity,
        blocks: Tree::from_sorted(kept_blocks),
        entry: out.entry,
        sites: Tree { entries: kept_sites },
        spec: out.spec.clone(),
    };
    let pruned_w = SimWitness {
        heads: Tree { entries: kept_heads },
        calls: Tree { entries: kept_calls },
        walk: kept_walk,
        facts: kept_facts,
        regions: Radix::from_vec(kept_regions),
        live: Radix::from_vec(kept_live),
    };
    (pruned_fun, pruned_w)
}

// ---- Ghost Predicates & CFG Threading Helpers -------------------------------------------------------

/// Ghost predicate: a block is a pure trampoline eligible for jump-through forwarding iff it has
/// zero body instructions, an unconditional `Term::Jump`, and is NOT a loop-head cut block
/// (`!is_cut`, preserving `wf_cut_set_acyclic` and forward progress).
pub open(pub) ghost fn is_trampoline_block_spec<Wo: Oracle, X: Exts>(
    blk: &Block<MirD<Wo, X>>,
    is_cut: bool,
) -> bool {
    !is_cut
        && blk.body.view().len() == 0
        && match blk.term {
            Term::Jump(_) => true,
            _ => false,
        }
}

/// Checks whether block `blk` is a non-cut empty forwarding trampoline (`body.is_empty()` + `Jump`).
pub open(pub) fn is_trampoline_block<Wo: Oracle, X: Exts>(
    blk: &Block<MirD<Wo, X>>,
    is_cut: bool,
) -> (ok: bool)
    ensures ok == is_trampoline_block_spec(blk, is_cut)
{
    if is_cut || blk.body.len() != 0usize {
        false
    } else {
        match blk.term {
            Term::Jump(_) => true,
            _ => false,
        }
    }
}

/// Resolves an outgoing `Edge` through up to `max_hops` non-cut trampoline blocks in `f`,
/// substituting `Opnd::Param(k)` arguments at each hop without ever crossing a cut head.
pub fn resolve_jump_chain<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    edge: &Edge<MirD<Wo, X>>,
    cut_blocks: &[u32],
    max_hops: u32,
) -> (threaded: (Edge<MirD<Wo, X>>, u32)) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures threaded.1 <= max_hops
{
    let mut cur = edge.clone();
    let mut hops: u32 = 0u32;
    let mut visited: Vec<u32> = Vec::new();
    visited.push(cur.to);

    while hops < max_hops
        invariant hops <= max_hops
        decreases max_hops - hops
    {
        if slice_contains_u32(cut_blocks, cur.to) {
            break;
        }
        let target_blk = match f.block(cur.to) {
            Option::Some(b) => b,
            Option::None => {
                break;
            }
        };
        if !is_trampoline_block(target_blk, false) {
            break;
        }
        match &target_blk.term {
            Term::Jump(next_edge) => {
                if next_edge.to == cur.to || slice_contains_u32(visited.as_slice(), next_edge.to) {
                    break;
                }
                let next_args_len = next_edge.args.len();
                let mut subst_args: Vec<Opnd<MirD<Wo, X>>> = Vec::with_capacity(next_args_len);
                let mut ok = true;
                for ai in 0usize..next_args_len {
                    match &next_edge.args[ai] {
                        Opnd::Param(p) => match cur.args.get(*p as usize) {
                            Option::Some(arg_val) => {
                                subst_args.push(arg_val.clone());
                            }
                            Option::None => {
                                ok = false;
                                break;
                            }
                        },
                        Opnd::Lit(v) => {
                            subst_args.push(Opnd::Lit(v.clone()));
                        }
                        Opnd::Res(_) => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok {
                    break;
                }
                cur = Edge::new(next_edge.to, subst_args);
                visited.push(cur.to);
                hops += 1u32;
            }
            _ => {
                break;
            }
        }
    }

    (cur, hops)
}

/// Simplifies a `Term::Branch` or `Term::Switch` whose condition/scrutinee is an `Opnd::Lit` into
/// an unconditional `Term::Jump` (returning `Option::None` when the scrutinee is dynamic).
pub fn try_fold_const_term<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
) -> (folded: Option<Term<MirD<Wo, X>>>) with Alloc
    ensures match folded {
        Option::Some(Term::Jump(_)) => true,
        Option::None => true,
        _ => false,
    }
{
    match term {
        Term::Branch(Opnd::Lit(MirValX::Bool(b)), t_edge, f_edge) => {
            if *b {
                Option::Some(Term::Jump(t_edge.clone()))
            } else {
                Option::Some(Term::Jump(f_edge.clone()))
            }
        }
        Term::Switch(Opnd::Lit(MirValX::Word64(_, k)), cases, default_edge) => {
            let cs = cases.as_slice();
            for i in 0usize..cs.len() {
                if cs[i].0 == *k {
                    return Option::Some(Term::Jump(cs[i].1.clone()));
                }
            }
            Option::Some(Term::Jump(default_edge.clone()))
        }
        Term::Switch(Opnd::Lit(MirValX::Agg(tg, _)), cases, default_edge) => {
            let cs = cases.as_slice();
            for i in 0usize..cs.len() {
                if cs[i].0 == *tg {
                    return Option::Some(Term::Jump(cs[i].1.clone()));
                }
            }
            Option::Some(Term::Jump(default_edge.clone()))
        }
        _ => Option::None,
    }
}

/// Computes the set of block IDs reachable from `f.entry` in deterministic BFS order.
pub fn collect_reachable_blocks<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (reachable: Vec<u32>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures reachable.len() <= f.block_count()
{
    let blk_slice = f.blocks.as_slice();
    let n = blk_slice.len();
    let entry_idx = match find_block_idx(blk_slice, f.entry) {
        Option::Some(idx) => idx,
        Option::None => {
            return Vec::new();
        }
    };

    let mut visited: Vec<bool> = Vec::filled(n, false);
    let mut reachable: Vec<u32> = Vec::with_capacity(n);
    let mut queue: Vec<usize> = Vec::with_capacity(n);

    visited.update(entry_idx, |v| {
        *v = true;
    });
    reachable.push(blk_slice[entry_idx].0);
    queue.push(entry_idx);

    let mut head: usize = 0usize;
    while head < queue.len()
        invariant visited.len() == n
        invariant queue.len() == reachable.len()
        invariant reachable.len() <= n
        invariant head <= queue.len()
        invariant forall q in 0usize..queue.len() { queue[q] < n }
        decreases n - head
    {
        let cur_idx = queue[head];
        head += 1usize;
        let mut succs: Vec<u32> = Vec::new();
        push_term_succs(&blk_slice[cur_idx].1.term, &mut succs);
        for si in 0usize..succs.len()
            invariant visited.len() == n
            invariant queue.len() == reachable.len()
            invariant reachable.len() <= n
            invariant head <= queue.len()
            invariant forall q in 0usize..queue.len() { queue[q] < n }
        {
            match find_block_idx(blk_slice, succs[si]) {
                Option::Some(next_idx) => {
                    if !visited[next_idx] && reachable.len() < n {
                        visited.update(next_idx, |v| {
                            *v = true;
                        });
                        reachable.push(blk_slice[next_idx].0);
                        queue.push(next_idx);
                    }
                }
                Option::None => {}
            }
        }
    }

    reachable
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Loop-head cut blocks are never treated as forwarding trampolines, preserving forward-progress
/// cut-set acyclicity.
#[simp]
pub law cut_block_never_trampoline<Wo: Oracle, X: Exts>(blk: Block<MirD<Wo, X>>)
    ensures !is_trampoline_block(&blk, true)
    by crush([is_trampoline_block, is_trampoline_block_spec]);
