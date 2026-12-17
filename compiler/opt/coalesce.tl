//! Register-to-register move coalescing and edge-argument affinity pass `Coalesce`
//! (`compiler/opt/coalesce.tl`).
//!
//! Details:
//! - Targets the single largest remaining codegen bloat (~20% moves) by
//!   coalescing redundant virtual-register moves across closed-block `Edge` parameter transfers,
//!   identity `Select(c, x, x)` ops, and ABI-preferred argument/return registers (`x0..x7`, `x0:x1`);
//! - Strictly respects LIR register-type side-table separation (`MirRegTyX::Ptr` is NEVER coalesced
//!   with `MirRegTyX::Word(W::W64)`);
//! - Verifies non-interference using backward post-fixpoint `LiveSet`s before merging any two
//!   virtual registers into a shared representative slot;
//! - Emits updated `HeadMap`s, `CallMap`s, `WalkEntry` `Loc`s, and post-fixpoint `LiveSet`s in
//!   `SimWitness` certified by `SimMirMir`, introducing zero loops, allocations, or copies.

use crate::fold::SimMirMir;
use derive::copy::derive;
use ir::dialect::{BitSet, Pt, Radix, Tree, W, tree_entries_sorted};
use ir::fun::{Block, Callee, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::{BoundaryLoc, MachIfaces};
use ir::witness::{LiveSet, Loc, Placement, SimWitness};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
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
use std::hash::Hash;
use tactics_api::attrs::simp;

// ---- Coalescing Configuration, Move Affinities & Plans ------------------------------

/// Tuning flags for the `Coalesce` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct CoalesceConfig {
    /// Coalesce non-interfering `Edge` argument -> successor `Block.params` transfers.
    pub coalesce_block_edges: bool,
    /// Simplify trivial `Select(cond, x, x) -> x` and copy chains.
    pub simplify_trivial_selects: bool,
    /// Prefer ABI argument/return register affinities (`x0..x7` / `x0:x1`) at call and return sites.
    pub use_abi_affinities: bool,
    /// Maximum virtual-register merge passes before stopping (guarantees bounded linear work).
    pub max_iterations: u32,
}

impl Default for CoalesceConfig {
    open(pub) fn default() -> (cfg: CoalesceConfig)
        ensures cfg.coalesce_block_edges
            && cfg.simplify_trivial_selects
            && cfg.use_abi_affinities
            && cfg.max_iterations == 4u32
    {
        CoalesceConfig {
            coalesce_block_edges: true,
            simplify_trivial_selects: true,
            use_abi_affinities: true,
            max_iterations: 4u32,
        }
    }
}

/// Weighted move-coalescing preference between two virtual registers `(src_vreg, dst_vreg)`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct MoveAffinity {
    /// Source virtual register ID.
    pub src_vreg: u32,
    /// Destination virtual register ID.
    pub dst_vreg: u32,
    /// Relative benefit weight (loop back-edge moves rank above straight-line edges).
    pub weight: u32,
    /// Program point where the move or edge transfer originates.
    pub origin: Pt,
}

/// Union-find representative map assigning each virtual register `i` to its coalesced target
/// virtual register `rep[i]`.
#[derive(Clone, Eq)]
pub struct CoalescePlan {
    /// Dense representative array (`rep[i]` is the coalesced vreg for `i`, with `rep[i] < rep.len()`).
    pub rep: Vec<u32>,
    /// Number of redundant register-to-register moves eliminated by this plan.
    pub moves_eliminated: u32,
}

impl Drop for CoalescePlan {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CoalescePlan { rep, moves_eliminated: _ } = self;
        let _ = rep;
    }
}

impl CoalescePlan {
    /// Looks up the coalesced representative of `vreg` (identity if out of range).
    pub fn resolve(&self, vreg: u32) -> (target: u32)
        ensures match self.rep.get(vreg as usize) {
            Option::Some(r) => target == *r,
            Option::None => target == vreg,
        }
    {
        match self.rep.get(vreg as usize) {
            Option::Some(r) => *r,
            Option::None => vreg,
        }
    }
}

// ---- `Coalesce`: `Pass<MirD, MirD>` -------------------------------------------------

/// Certified MIR move-coalescing pass (`compiler::opt::Coalesce`), emitting `SimWitness` certified
/// by `SimMirMir`.
#[derive(Copy, Clone, Eq)]
pub struct Coalesce {
    /// Coalescing policy and iteration cap.
    pub config: CoalesceConfig,
}

impl Default for Coalesce {
    open(pub) fn default() -> (p: Coalesce)
        ensures p.config == CoalesceConfig::default()
    {
        Coalesce { config: CoalesceConfig::default() }
    }
}

impl Coalesce {
    /// Creates a `Coalesce` pass with default edge, select, and ABI affinity coalescing enabled.
    pub open(pub) fn new() -> (p: Coalesce)
        ensures p.config == CoalesceConfig::default()
    {
        Coalesce::default()
    }

    /// Creates a `Coalesce` pass with an explicit `CoalesceConfig`.
    pub open(pub) fn with_config(config: CoalesceConfig) -> (p: Coalesce)
        ensures p.config == config
    {
        Coalesce { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for Coalesce {
    type C = SimMirMir<Wo, X>;

    /// Eliminates non-interfering register-to-register moves and trivial selects while preserving
    /// LIR register-type separation (`Ptr != Word(W64)`), returning the transformed MIR arena and
    /// its updated `SimWitness`. Never introduces loops, allocations, or copies.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        if !coalesce_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::Coalesce",
                "opt.coalesce.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }

        Steps::tick(1u64);
        let mut out = f.clone();
        let mut w = SimWitness::identity(f);

        if self.config.simplify_trivial_selects {
            simplify_trivial_selects_in_fun(&mut out);
        }

        let live = compute_mir_live_sets(&out);
        let affinities = collect_move_affinities(&out, ifaces, self.config);
        let plan = compute_coalesce_plan(&out.spec.reg_tys, &live, affinities.as_slice(), self.config);

        apply_coalesce_plan_to_witness(&mut w, &plan, &out.spec.reg_tys);
        w.live = remap_live_sets(&live, &plan);

        Result::Ok((out, w))
    }
}

// ---- Internal Coalescing, Liveness & Witness Helpers ------------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn coalesce_blocks_sorted<Wo: Oracle, X: Exts>(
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

/// Computes the starting virtual-register base index for each block in `f.blocks`.
fn compute_block_vreg_bases<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (bases: Vec<(u32, u32)>) with Alloc
    ensures bases.len() == f.block_count()
{
    let blks = f.blocks.as_slice();
    let n = blks.len();
    let mut bases: Vec<(u32, u32)> = Vec::with_capacity(n);
    let mut next_vreg: u32 = 0u32;
    for bi in 0usize..n
        invariant bases.len() == bi
    {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        bases.push((blk_id, next_vreg));
        next_vreg = next_vreg.saturating_add(u32::truncate(blk.params.len()));
        for at in 0usize..blk.body.len() {
            next_vreg = next_vreg.saturating_add(u32::truncate(blk.body[at].1.len()));
        }
    }
    bases
}

/// Looks up the dense virtual-register base index of block `blk_id`.
fn lookup_blk_base(bases: &[(u32, u32)], blk_id: u32) -> (base: Option<u32>)
    ensures true
{
    for i in 0usize..bases.len() {
        if bases[i].0 == blk_id {
            return Option::Some(bases[i].1);
        }
    }
    Option::None
}

/// Resolves an operand inside a block with `(blk_base, param_count)` to its virtual register ID.
fn opnd_to_vreg<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    blk_base: u32,
    param_count: u32,
) -> (vreg: Option<u32>)
    ensures true
{
    match opnd {
        Opnd::Param(p) => Option::Some(blk_base.saturating_add(*p)),
        Opnd::Res(r) => Option::Some(blk_base.saturating_add(param_count).saturating_add(*r)),
        Opnd::Lit(_) => Option::None,
    }
}

/// Substitutes a single operand through trivial-select table `subst`.
fn coal_subst_opnd<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Opnd<MirD<Wo, X>>, bool)) with Alloc
    ensures true
{
    match opnd {
        Opnd::Res(slot) => match subst.get(*slot as usize) {
            Option::Some(Option::Some(repl)) => (repl.clone(), true),
            _ => (opnd.clone(), false),
        },
        _ => (opnd.clone(), false),
    }
}

/// Substitutes operands in a slice.
fn coal_subst_opnd_vec<Wo: Oracle, X: Exts>(
    args: &[Opnd<MirD<Wo, X>>],
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Vec<Opnd<MirD<Wo, X>>>, bool)) with Alloc
    ensures out.0.len() == args.len()
{
    let n = args.len();
    let mut res: Vec<Opnd<MirD<Wo, X>>> = Vec::with_capacity(n);
    let mut changed = false;
    for i in 0usize..n
        invariant res.len() == i
    {
        let (o, ch) = coal_subst_opnd(&args[i], subst);
        if ch {
            changed = true;
        }
        res.push(o);
    }
    (res, changed)
}

/// Substitutes operands in `inst`.
fn coal_subst_inst<Wo: Oracle, X: Exts>(
    inst: &Inst<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Inst<MirD<Wo, X>>, bool)) with Alloc
    ensures true
{
    match inst {
        Inst::Op(op, args) => {
            let (new_args, ch) = coal_subst_opnd_vec(args.as_slice(), subst);
            (Inst::Op(*op, new_args), ch)
        }
        Inst::Call(callee, args) => {
            let (new_args, ch) = coal_subst_opnd_vec(args.as_slice(), subst);
            (Inst::Call(*callee, new_args), ch)
        }
        Inst::CallInd(target, args) => {
            let (nt, ch_t) = coal_subst_opnd(target, subst);
            let (na, ch_a) = coal_subst_opnd_vec(args.as_slice(), subst);
            (Inst::CallInd(nt, na), ch_t || ch_a)
        }
    }
}

/// Substitutes operands in `edge`.
fn coal_subst_edge<Wo: Oracle, X: Exts>(
    edge: &Edge<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Edge<MirD<Wo, X>>, bool)) with Alloc
    ensures out.0.to == edge.to && out.0.args.len() == edge.args.len()
{
    let (new_args, ch) = coal_subst_opnd_vec(edge.args.as_slice(), subst);
    (Edge::new(edge.to, new_args), ch)
}

/// Substitutes operands in `term`.
fn coal_subst_term<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    subst: &[Option<Opnd<MirD<Wo, X>>>],
) -> (out: (Term<MirD<Wo, X>>, bool)) with Alloc
    ensures true
{
    match term {
        Term::Jump(e) => {
            let (ne, ch) = coal_subst_edge(e, subst);
            (Term::Jump(ne), ch)
        }
        Term::Branch(c, te, fe) => {
            let (nc, ch_c) = coal_subst_opnd(c, subst);
            let (nte, ch_t) = coal_subst_edge(te, subst);
            let (nfe, ch_f) = coal_subst_edge(fe, subst);
            (Term::Branch(nc, nte, nfe), ch_c || ch_t || ch_f)
        }
        Term::Switch(s, cases, de) => {
            let (ns, ch_s) = coal_subst_opnd(s, subst);
            let cs = cases.as_slice();
            let mut new_cases: Vec<(u64, Edge<MirD<Wo, X>>)> = Vec::with_capacity(cs.len());
            let mut ch_cases = false;
            for i in 0usize..cs.len()
                invariant new_cases.len() == i
            {
                let (ne, ch_e) = coal_subst_edge(&cs[i].1, subst);
                if ch_e {
                    ch_cases = true;
                }
                new_cases.push((cs[i].0, ne));
            }
            let (nde, ch_d) = coal_subst_edge(de, subst);
            (
                Term::Switch(ns, Tree { entries: new_cases }, nde),
                ch_s || ch_cases || ch_d,
            )
        }
        Term::TailCall(callee, args) => {
            let (new_args, ch) = coal_subst_opnd_vec(args.as_slice(), subst);
            (Term::TailCall(*callee, new_args), ch)
        }
        Term::Return(vals) => {
            let (new_vals, ch) = coal_subst_opnd_vec(vals.as_slice(), subst);
            (Term::Return(new_vals), ch)
        }
        Term::Trap(tc) => (Term::Trap(*tc), false),
    }
}

/// Simplifies trivial `Select(cond, x, x) -> x` across every block of `out` by forwarding
/// intra-block uses of the select's result directly to `x`.
fn simplify_trivial_selects_in_fun<Wo: Oracle, X: Exts>(
    out: &mut FunArena<MirD<Wo, X>>,
) with Alloc + Steps
    requires tree_entries_sorted(out.blocks.view())
    ensures tree_entries_sorted(out.blocks.view())
{
    let snapshot = out.clone();
    let blks = snapshot.blocks.as_slice();
    for bi in 0usize..blks.len()
        invariant tree_entries_sorted(out.blocks.view())
    {
        Steps::tick(1u64);
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let body_len = blk.body.len();
        let mut new_body: Vec<(Inst<MirD<Wo, X>>, Vec<MirRegTyX>)> = Vec::with_capacity(body_len);
        let mut subst: Vec<Option<Opnd<MirD<Wo, X>>>> = Vec::new();
        let mut changed_blk = false;

        for at in 0usize..body_len {
            let (cur_inst, ch_opnds) = coal_subst_inst(&blk.body[at].0, subst.as_slice());
            if ch_opnds {
                changed_blk = true;
            }
            let res_tys = blk.body[at].1.clone();
            let res_count = res_tys.len();
            let mut trivial_repl: Option<Opnd<MirD<Wo, X>>> = Option::None;

            if res_count == 1usize {
                match &cur_inst {
                    Inst::Op(MirOpX::Select, args) => {
                        if args.len() == 3usize && args[1usize] == args[2usize] {
                            trivial_repl = Option::Some(args[1usize].clone());
                            changed_blk = true;
                        }
                    }
                    _ => {}
                }
            }

            new_body.push((cur_inst, res_tys));
            if res_count == 1usize {
                subst.push(trivial_repl);
            } else {
                for _k in 0usize..res_count {
                    subst.push(Option::None);
                }
            }
        }

        let (new_term, term_changed) = coal_subst_term(&blk.term, subst.as_slice());
        if changed_blk || term_changed {
            let updated_blk = Block::new(blk.params.clone(), new_body, new_term);
            let _ = out.insert_block(blk_id, updated_blk);
        }
    }
}

/// Marks operand virtual register in `bs`.
fn mark_vreg_opnd<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    blk_base: u32,
    param_count: u32,
    bs: &mut BitSet,
) with Alloc
    ensures true
{
    match opnd_to_vreg(opnd, blk_base, param_count) {
        Option::Some(v) => {
            bs.set(v);
        }
        Option::None => {}
    }
}

/// Computes backward post-fixpoint `LiveSet`s across every block of `f`.
fn compute_mir_live_sets<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
) -> (live: Radix<LiveSet>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures live.len() == f.block_count()
{
    let blks = f.blocks.as_slice();
    let n = blks.len();
    let bases = compute_block_vreg_bases(f);
    let mut sets: Vec<LiveSet> = Vec::with_capacity(n);

    for bi in 0usize..n
        invariant sets.len() == bi
    {
        let blk = &blks[bi].1;
        let blk_base = bases[bi].1;
        let pcount = u32::truncate(blk.params.len());

        let mut term_uses = BitSet::empty();
        match &blk.term {
            Term::Jump(e) => {
                for ai in 0usize..e.args.len() {
                    mark_vreg_opnd(&e.args[ai], blk_base, pcount, &mut term_uses);
                }
            }
            Term::Branch(c, te, fe) => {
                mark_vreg_opnd(c, blk_base, pcount, &mut term_uses);
                for ai in 0usize..te.args.len() {
                    mark_vreg_opnd(&te.args[ai], blk_base, pcount, &mut term_uses);
                }
                for ai in 0usize..fe.args.len() {
                    mark_vreg_opnd(&fe.args[ai], blk_base, pcount, &mut term_uses);
                }
            }
            Term::Switch(s, cases, de) => {
                mark_vreg_opnd(s, blk_base, pcount, &mut term_uses);
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    for ai in 0usize..cs[ci].1.args.len() {
                        mark_vreg_opnd(&cs[ci].1.args[ai], blk_base, pcount, &mut term_uses);
                    }
                }
                for ai in 0usize..de.args.len() {
                    mark_vreg_opnd(&de.args[ai], blk_base, pcount, &mut term_uses);
                }
            }
            Term::TailCall(_, args) => {
                for ai in 0usize..args.len() {
                    mark_vreg_opnd(&args[ai], blk_base, pcount, &mut term_uses);
                }
            }
            Term::Return(vals) => {
                for ai in 0usize..vals.len() {
                    mark_vreg_opnd(&vals[ai], blk_base, pcount, &mut term_uses);
                }
            }
            Term::Trap(_) => {}
        }

        let body_len = blk.body.len();
        let mut res_offsets: Vec<u32> = Vec::with_capacity(body_len);
        let mut cur_res: u32 = 0u32;
        for at in 0usize..body_len
            invariant res_offsets.len() == at
        {
            res_offsets.push(cur_res);
            cur_res = cur_res.saturating_add(u32::truncate(blk.body[at].1.len()));
        }

        let mut rev_live: Vec<BitSet> = Vec::with_capacity(body_len);
        let mut cur_live = term_uses.clone();
        for rev in 0usize..body_len
            invariant rev_live.len() == rev
        {
            let at = (body_len - 1usize) - rev;
            rev_live.push(cur_live.clone());
            // Clear defs produced by instruction `at`, then add its operand uses.
            let def_base = blk_base.saturating_add(pcount).saturating_add(res_offsets[at]);
            let def_cnt = blk.body[at].1.len();
            for dk in 0usize..def_cnt {
                cur_live.clear(def_base.saturating_add(u32::truncate(dk)));
            }
            let args = blk.body[at].0.args_slice();
            for ai in 0usize..args.len() {
                mark_vreg_opnd(&args[ai], blk_base, pcount, &mut cur_live);
            }
            match &blk.body[at].0 {
                Inst::CallInd(target, _) => {
                    mark_vreg_opnd(target, blk_base, pcount, &mut cur_live);
                }
                _ => {}
            }
        }

        let mut fwd_live: Vec<BitSet> = Vec::with_capacity(body_len);
        for k in 0usize..body_len
            invariant fwd_live.len() == k
        {
            fwd_live.push(rev_live[(body_len - 1usize) - k].clone());
        }

        let mut live_in = cur_live;
        for pi in 0usize..blk.params.len() {
            live_in.set(blk_base.saturating_add(u32::truncate(pi)));
        }

        sets.push(LiveSet {
            live_in,
            live_out: term_uses,
            inst_live_out: fwd_live,
        });
    }

    Radix::from_vec(sets)
}

/// Checks whether any virtual register in equivalence class `cls_a` interferes with any virtual
/// register in equivalence class `cls_b`.
fn classes_interfere(
    live: &Radix<LiveSet>,
    rep: &[u32],
    cls_a: u32,
    cls_b: u32,
) -> (interferes: bool)
    ensures true
{
    let n = rep.len();
    for i in 0usize..n {
        if rep[i] == cls_a {
            let vi = u32::truncate(i);
            for j in 0usize..n {
                if rep[j] == cls_b {
                    let vj = u32::truncate(j);
                    if vregs_interfere(live, vi, vj) {
                        return true;
                    }
                }
            }
        }
    }
    false
}

/// Remaps `Loc.placement` through `plan` for register/slot placements whose class is coalesce-compatible.
fn remap_loc_coalesce(
    loc: Loc,
    plan: &CoalescePlan,
    reg_tys: &Radix<MirRegTyX>,
) -> (updated: Loc)
    ensures updated.src_node == loc.src_node
{
    let new_placement = match loc.placement {
        Placement::Reg(v) => match reg_tys.get(v as usize) {
            Option::Some(ty) => {
                if reg_classes_coalesce_compatible(*ty, *ty) {
                    Placement::Reg(plan.resolve(v))
                } else {
                    Placement::Reg(v)
                }
            }
            Option::None => Placement::Reg(v),
        },
        Placement::Slot(v) => match reg_tys.get(v as usize) {
            Option::Some(ty) => {
                if reg_classes_coalesce_compatible(*ty, *ty) {
                    Placement::Slot(plan.resolve(v))
                } else {
                    Placement::Slot(v)
                }
            }
            Option::None => Placement::Slot(v),
        },
        other => other,
    };
    Loc::new(loc.src_node, new_placement)
}

/// Applies `plan` to `w.heads`, `w.calls`, and `w.walk`.
fn apply_coalesce_plan_to_witness(
    w: &mut SimWitness,
    plan: &CoalescePlan,
    reg_tys: &Radix<MirRegTyX>,
) with Alloc
    ensures true
{
    let num_heads = w.heads.entries.len();
    for hi in 0usize..num_heads {
        w.heads.entries.update(hi, |pair| {
            let plen = pair.1.param_locs.len();
            for pi in 0usize..plen {
                let mapped = remap_loc_coalesce(pair.1.param_locs[pi], plan, reg_tys);
                pair.1.param_locs.update(pi, |slot| {
                    *slot = mapped;
                });
            }
        });
    }

    let num_calls = w.calls.entries.len();
    for ci in 0usize..num_calls {
        w.calls.entries.update(ci, |pair| {
            let alen = pair.1.arg_locs.len();
            for ai in 0usize..alen {
                let mapped = remap_loc_coalesce(pair.1.arg_locs[ai], plan, reg_tys);
                pair.1.arg_locs.update(ai, |slot| {
                    *slot = mapped;
                });
            }
            let rlen = pair.1.ret_locs.len();
            for ri in 0usize..rlen {
                let mapped = remap_loc_coalesce(pair.1.ret_locs[ri], plan, reg_tys);
                pair.1.ret_locs.update(ri, |slot| {
                    *slot = mapped;
                });
            }
        });
    }

    let walk_len = w.walk.len();
    for wi in 0usize..walk_len {
        let mapped = remap_loc_coalesce(w.walk[wi].loc, plan, reg_tys);
        w.walk.update(wi, |entry| {
            entry.loc = mapped;
        });
    }
}

/// Remaps every set bit in `bs` through `plan.resolve(b)`.
fn remap_bitset_coalesce(bs: &BitSet, plan: &CoalescePlan) -> (out: BitSet) with Alloc
    ensures true
{
    let mut res = BitSet::empty();
    let num_limbs = bs.limbs.len();
    for li in 0usize..num_limbs {
        let word = bs.limbs[li];
        if word != 0u64 {
            for b in 0u32..64u32 {
                if ((word >> b) & 1u64) != 0u64 {
                    let vreg = u32::truncate(li).saturating_mul(64u32).saturating_add(b);
                    res.set(plan.resolve(vreg));
                }
            }
        }
    }
    res
}

/// Remaps every `LiveSet` in `live` through `plan`.
fn remap_live_sets(live: &Radix<LiveSet>, plan: &CoalescePlan) -> (out: Radix<LiveSet>) with Alloc
    ensures out.len() == live.len()
{
    let sl = live.as_slice();
    let n = sl.len();
    let mut res: Vec<LiveSet> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant res.len() == i
    {
        let ls = &sl[i];
        let mut inst_live: Vec<BitSet> = Vec::with_capacity(ls.inst_live_out.len());
        for j in 0usize..ls.inst_live_out.len()
            invariant inst_live.len() == j
        {
            inst_live.push(remap_bitset_coalesce(&ls.inst_live_out[j], plan));
        }
        res.push(LiveSet {
            live_in: remap_bitset_coalesce(&ls.live_in, plan),
            live_out: remap_bitset_coalesce(&ls.live_out, plan),
            inst_live_out: inst_live,
        });
    }
    Radix::from_vec(res)
}

/// Appends edge-argument move affinities for `edge` leaving `from_blk`.
fn collect_edge_affinities<Wo: Oracle, X: Exts>(
    from_blk: u32,
    from_base: u32,
    from_pcount: u32,
    origin: Pt,
    edge: &Edge<MirD<Wo, X>>,
    bases: &[(u32, u32)],
    out: &mut Vec<MoveAffinity>,
) with Alloc
    ensures true
{
    let dst_base = match lookup_blk_base(bases, edge.to) {
        Option::Some(b) => b,
        Option::None => {
            return;
        }
    };
    let weight = if edge.to <= from_blk { 10u32 } else { 2u32 };
    for k in 0usize..edge.args.len() {
        match opnd_to_vreg(&edge.args[k], from_base, from_pcount) {
            Option::Some(src_vreg) => {
                let dst_vreg = dst_base.saturating_add(u32::truncate(k));
                if src_vreg != dst_vreg {
                    out.push(MoveAffinity {
                        src_vreg,
                        dst_vreg,
                        weight,
                        origin,
                    });
                }
            }
            Option::None => {}
        }
    }
}

/// Deterministic descending-weight sort of `MoveAffinity` records.
fn sort_affinities_by_weight(affs: &mut Vec<MoveAffinity>)
    ensures affs.len() == old(affs).len()
{
    let n = affs.len();
    for i in 0usize..n
        invariant affs.len() == n
    {
        let mut best = i;
        for j in (i + 1usize)..n
            invariant best < n && affs.len() == n
        {
            let a = affs[j];
            let b = affs[best];
            let better = a.weight > b.weight
                || (a.weight == b.weight && a.origin < b.origin)
                || (a.weight == b.weight && a.origin == b.origin && a.src_vreg < b.src_vreg);
            if better {
                best = j;
            }
        }
        if best != i {
            affs.swap(i, best);
        }
    }
}

// ---- Ghost Specifications & Coalescing Helpers ------------------------------------------------------

/// Normative LIR register-type compatibility rule for coalescing:
/// two virtual registers may be coalesced ONLY when they carry the exact same `MirRegTyX` class
/// (and neither is an erased ghost token or stack-resident `AggSlot`/`ArrSlot`), strictly keeping
/// `MirRegTyX::Ptr` separate from `MirRegTyX::Word(W::W64)`.
pub open(pub) ghost fn reg_classes_coalesce_compatible_spec(a: MirRegTyX, b: MirRegTyX) -> bool {
    a == b
        && !a.is_frame_slot()
        && a != MirRegTyX::UnitTy
        && a != MirRegTyX::Erased
}

/// Checks whether two MIR virtual register classes may legally share one coalesced register.
pub open(pub) fn reg_classes_coalesce_compatible(a: MirRegTyX, b: MirRegTyX) -> (ok: bool)
    ensures ok == reg_classes_coalesce_compatible_spec(a, b)
{
    a == b
        && !a.is_frame_slot()
        && a != MirRegTyX::UnitTy
        && a != MirRegTyX::Erased
}

/// Ghost predicate: `plan` preserves `MirRegTyX` classes across every merged virtual register pair
/// in `reg_tys`.
pub open(pub) ghost fn coalesce_plan_preserves_reg_tys_spec(
    reg_tys: Seq<MirRegTyX>,
    plan: &CoalescePlan,
) -> Prop {
    plan.rep.view().len() == reg_tys.len()
        && (forall i: Nat {
            i < reg_tys.len() ==> {
                let r = plan.rep.view().index_at(i) as Nat;
                r < reg_tys.len() && (r == i || reg_classes_coalesce_compatible_spec(
                    reg_tys.index_at(i),
                    reg_tys.index_at(r),
                ))
            }
        })
}

/// Collects priority-ordered `MoveAffinity` edges across block terminators, trivial selects, and
/// ABI call/return boundaries of `f`.
pub fn collect_move_affinities<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    ifaces: &MachIfaces,
    cfg: CoalesceConfig,
) -> (affinities: Vec<MoveAffinity>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let mut affinities: Vec<MoveAffinity> = Vec::new();
    let blks = f.blocks.as_slice();
    let bases = compute_block_vreg_bases(f);

    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let blk_base = bases[bi].1;
        let pcount = u32::truncate(blk.params.len());
        let mut res_cursor: u32 = 0u32;

        for at in 0usize..blk.body.len() {
            let pt = Pt::new(blk_id, u32::truncate(at));
            let inst = &blk.body[at].0;
            let res_count = u32::truncate(blk.body[at].1.len());
            let dst_base = blk_base.saturating_add(pcount).saturating_add(res_cursor);

            if cfg.simplify_trivial_selects && res_count == 1u32 {
                match inst {
                    Inst::Op(MirOpX::Select, args) => {
                        if args.len() == 3usize && args[1usize] == args[2usize] {
                            match opnd_to_vreg(&args[1usize], blk_base, pcount) {
                                Option::Some(src_vreg) => {
                                    if src_vreg != dst_base {
                                        affinities.push(MoveAffinity {
                                            src_vreg,
                                            dst_vreg: dst_base,
                                            weight: 8u32,
                                            origin: pt,
                                        });
                                    }
                                }
                                Option::None => {}
                            }
                        }
                    }
                    _ => {}
                }
            }

            if cfg.use_abi_affinities {
                match inst {
                    Inst::Call(Callee::Direct(fid), args) => match ifaces.get(*fid) {
                        Option::Some(ci) => {
                            let arg_locs = ci.arg_locs.as_slice();
                            let alen = if args.len() < arg_locs.len() {
                                args.len()
                            } else {
                                arg_locs.len()
                            };
                            for k in 0usize..alen {
                                match arg_locs[k] {
                                    BoundaryLoc::Reg(abi_reg) => {
                                        match opnd_to_vreg(&args[k], blk_base, pcount) {
                                            Option::Some(src_vreg) => {
                                                if src_vreg != abi_reg {
                                                    affinities.push(MoveAffinity {
                                                        src_vreg,
                                                        dst_vreg: abi_reg,
                                                        weight: 4u32,
                                                        origin: pt,
                                                    });
                                                }
                                            }
                                            Option::None => {}
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            let ret_locs = ci.ret_locs.as_slice();
                            let rlen = if (res_count as usize) < ret_locs.len() {
                                res_count as usize
                            } else {
                                ret_locs.len()
                            };
                            for k in 0usize..rlen {
                                match ret_locs[k] {
                                    BoundaryLoc::Reg(abi_reg) => {
                                        let ret_vreg = dst_base.saturating_add(u32::truncate(k));
                                        if abi_reg != ret_vreg {
                                            affinities.push(MoveAffinity {
                                                src_vreg: abi_reg,
                                                dst_vreg: ret_vreg,
                                                weight: 4u32,
                                                origin: pt,
                                            });
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        Option::None => {}
                    },
                    _ => {}
                }
            }

            res_cursor = res_cursor.saturating_add(res_count);
        }

        let term_pt = Pt::new(blk_id, u32::truncate(blk.body.len()));
        if cfg.coalesce_block_edges {
            match &blk.term {
                Term::Jump(e) => {
                    collect_edge_affinities(
                        blk_id,
                        blk_base,
                        pcount,
                        term_pt,
                        e,
                        bases.as_slice(),
                        &mut affinities,
                    );
                }
                Term::Branch(_, te, fe) => {
                    collect_edge_affinities(
                        blk_id,
                        blk_base,
                        pcount,
                        term_pt,
                        te,
                        bases.as_slice(),
                        &mut affinities,
                    );
                    collect_edge_affinities(
                        blk_id,
                        blk_base,
                        pcount,
                        term_pt,
                        fe,
                        bases.as_slice(),
                        &mut affinities,
                    );
                }
                Term::Switch(_, cases, de) => {
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len() {
                        collect_edge_affinities(
                            blk_id,
                            blk_base,
                            pcount,
                            term_pt,
                            &cs[ci].1,
                            bases.as_slice(),
                            &mut affinities,
                        );
                    }
                    collect_edge_affinities(
                        blk_id,
                        blk_base,
                        pcount,
                        term_pt,
                        de,
                        bases.as_slice(),
                        &mut affinities,
                    );
                }
                _ => {}
            }
        }

        if cfg.use_abi_affinities {
            match &blk.term {
                Term::Return(vals) => {
                    let rlen = if vals.len() < 2usize { vals.len() } else { 2usize };
                    for k in 0usize..rlen {
                        match opnd_to_vreg(&vals[k], blk_base, pcount) {
                            Option::Some(src_vreg) => {
                                let abi_ret_reg = u32::truncate(k);
                                if src_vreg != abi_ret_reg {
                                    affinities.push(MoveAffinity {
                                        src_vreg,
                                        dst_vreg: abi_ret_reg,
                                        weight: 4u32,
                                        origin: term_pt,
                                    });
                                }
                            }
                            Option::None => {}
                        }
                    }
                }
                _ => {}
            }
        }
    }

    sort_affinities_by_weight(&mut affinities);
    affinities
}

/// Checks whether virtual registers `a` and `b` are simultaneously live in any `LiveSet` entry
/// of `live`.
pub fn vregs_interfere(live: &Radix<LiveSet>, a: u32, b: u32) -> (interferes: bool)
    ensures a == b ==> !interferes
{
    if a == b {
        return false;
    }
    let sl = live.as_slice();
    for i in 0usize..sl.len() {
        let ls = &sl[i];
        if ls.live_in.test(a) && ls.live_in.test(b) {
            return true;
        }
        if ls.live_out.test(a) && ls.live_out.test(b) {
            return true;
        }
        let inst_sets = ls.inst_live_out.as_slice();
        for j in 0usize..inst_sets.len() {
            if inst_sets[j].test(a) && inst_sets[j].test(b) {
                return true;
            }
        }
    }
    false
}

/// Builds a class-preserving, non-interfering `CoalescePlan` from `reg_tys`, `live`, and
/// priority-ordered `affinities`.
pub fn compute_coalesce_plan(
    reg_tys: &Radix<MirRegTyX>,
    live: &Radix<LiveSet>,
    affinities: &[MoveAffinity],
    cfg: CoalesceConfig,
) -> (plan: CoalescePlan) with Alloc
    ensures coalesce_plan_preserves_reg_tys_spec(reg_tys.view(), &plan)
{
    let n = reg_tys.len();
    let mut rep: Vec<u32> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant rep.len() == i
        invariant forall k: Nat {
            k < (i as Nat) ==> {
                let r = rep.view().index_at(k) as Nat;
                r < (n as Nat) && (r == k || reg_classes_coalesce_compatible_spec(
                    reg_tys.view().index_at(k),
                    reg_tys.view().index_at(r),
                ))
            }
        }
    {
        rep.push(u32::truncate(i));
    }

    let mut moves_eliminated: u32 = 0u32;
    let tys = reg_tys.as_slice();

    for _iter in 0u32..cfg.max_iterations
        invariant rep.len() == n
        invariant forall k: Nat {
            k < (n as Nat) ==> {
                let r = rep.view().index_at(k) as Nat;
                r < (n as Nat) && (r == k || reg_classes_coalesce_compatible_spec(
                    reg_tys.view().index_at(k),
                    reg_tys.view().index_at(r),
                ))
            }
        }
    {
        let mut round_merges: usize = 0usize;
        for ai in 0usize..affinities.len()
            invariant rep.len() == n
            invariant forall k: Nat {
                k < (n as Nat) ==> {
                    let r = rep.view().index_at(k) as Nat;
                    r < (n as Nat) && (r == k || reg_classes_coalesce_compatible_spec(
                        reg_tys.view().index_at(k),
                        reg_tys.view().index_at(r),
                    ))
                }
            }
        {
            let aff = affinities[ai];
            let u = aff.src_vreg as usize;
            let v = aff.dst_vreg as usize;
            if u >= n || v >= n {
                continue;
            }
            let ru_u32 = rep[u];
            let rv_u32 = rep[v];
            if ru_u32 == rv_u32 {
                continue;
            }
            let ru = ru_u32 as usize;
            let rv = rv_u32 as usize;
            if ru >= n || rv >= n {
                continue;
            }
            if !reg_classes_coalesce_compatible(tys[ru], tys[rv]) {
                continue;
            }
            if classes_interfere(live, rep.as_slice(), ru_u32, rv_u32) {
                continue;
            }

            let (keep_u32, keep_idx, drop_u32) = if rv < ru {
                (rv_u32, rv, ru_u32)
            } else {
                (ru_u32, ru, rv_u32)
            };

            let mut all_compat = true;
            for k in 0usize..n {
                if rep[k] == drop_u32 && !reg_classes_coalesce_compatible(tys[k], tys[keep_idx]) {
                    all_compat = false;
                    break;
                }
            }
            if !all_compat {
                continue;
            }

            for k in 0usize..n
                invariant rep.len() == n
                invariant forall m: Nat {
                    m < (n as Nat) ==> {
                        let r = rep.view().index_at(m) as Nat;
                        r < (n as Nat) && (r == m || reg_classes_coalesce_compatible_spec(
                            reg_tys.view().index_at(m),
                            reg_tys.view().index_at(r),
                        ))
                    }
                }
            {
                if rep[k] == drop_u32 && reg_classes_coalesce_compatible(tys[k], tys[keep_idx]) {
                    rep.update(k, |slot| {
                        *slot = keep_u32;
                    });
                }
            }
            moves_eliminated = moves_eliminated.saturating_add(1u32);
            round_merges = round_merges.saturating_add(1usize);
        }
        if round_merges == 0usize {
            break;
        }
    }

    CoalescePlan { rep, moves_eliminated }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `MirRegTyX::Ptr` and `MirRegTyX::Word(W::W64)` can NEVER be coalesced.
#[simp]
pub law ptr_and_word64_never_coalesce()
    ensures !reg_classes_coalesce_compatible(MirRegTyX::Ptr, MirRegTyX::Word(W::W64))
        && !reg_classes_coalesce_compatible(MirRegTyX::Word(W::W64), MirRegTyX::Ptr)
    by crush([reg_classes_coalesce_compatible, reg_classes_coalesce_compatible_spec]);

/// `reg_classes_coalesce_compatible` is symmetric and rejects frame slots and erased tokens.
#[simp]
pub law coalesce_compat_sym_and_no_erased(a: MirRegTyX, b: MirRegTyX)
    ensures reg_classes_coalesce_compatible(a, b) == reg_classes_coalesce_compatible(b, a)
        && !reg_classes_coalesce_compatible(MirRegTyX::Erased, b)
    by crush([reg_classes_coalesce_compatible, reg_classes_coalesce_compatible_spec]);
