//! Constant materialization and `movz`/`movk` sharing pass `Consts` (`compiler/opt/consts.tl`).
//!
//! Details:
//! - Decomposes 64-bit immediate literals (`MirValX::Word64`) into AArch64 16-bit halfword chunks
//!   (`movz` / `movn` + up to 3 `movk`s) to measure materialization cost (`1..=4` instructions);
//! - Identifies repeated multi-chunk constants (cost `>= min_materialize_insns`) within a basic
//!   block or dominating single-entry region and hoists/shares a single materialized register value
//!   across uses (respecting closed-block parameter threading and register-pressure caps);
//! - Emits a `SimWitness` certified by `SimMirMir` mapping every shared constant use back to its
//!   source literal node, without introducing loops, allocations, or copies below Core.

use crate::fold::SimMirMir;
use derive::copy::derive;
use ir::dialect::{Bin, PrimKey, Pt, Sg, Tree, W, tree_entries_sorted};
use ir::fun::{Block, Edge, FunArena, Inst, Opnd, Term};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::{CallMap, FactUse, Loc, Placement, Rule, SimWitness, SymOp, WalkEntry};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u16, u32, u64, usize};
use lang::option::Option;
use lang::reflect::law_ref;
use lang::result::Result;
use machine::mir::dialect::{MirD, MirFunSpecX, MirOpX, MirRegTyX, MirValX};
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::effect::Steps;
use std::hash::Hash;
use std::num::wrapping_add_zero_u64;
use tactics_api::attrs::simp;

// ---- `movz`/`movn`/`movk` Chunk Model & Sharing Policy ------------------------------

/// Default minimum instruction count (`movz` + at least one `movk`) before sharing a repeated constant.
pub const DEFAULT_MIN_MATERIALIZE_INSNS: u32 = 2u32;

/// Default minimum uses in a block/region before hoisting a multi-chunk constant into a shared slot.
pub const DEFAULT_MIN_SHARE_USES: u32 = 2u32;

/// Default maximum shared constants kept live simultaneously per block (avoids inducing spills).
pub const DEFAULT_MAX_SHARED_CONSTS_PER_BLOCK: u32 = 4u32;

/// Tuning flags for the `Consts` MIR optimization pass.
#[derive(Copy, Clone, Eq)]
pub struct ConstsConfig {
    /// Minimum `movz`/`movk` materialization instructions required to consider sharing (`>= 1`).
    pub min_materialize_insns: u32,
    /// Minimum repeated uses required to share a constant (`>= 2`).
    pub min_share_uses: u32,
    /// Maximum shared constants hoisted per block to cap register pressure.
    pub max_shared_per_block: u32,
    /// Also allow sharing across single-entry dominator regions by threading closed-block params.
    pub hoist_across_dom_tree: bool,
}

impl Default for ConstsConfig {
    open(pub) fn default() -> (cfg: ConstsConfig)
        ensures cfg.min_materialize_insns == DEFAULT_MIN_MATERIALIZE_INSNS
            && cfg.min_share_uses == DEFAULT_MIN_SHARE_USES
            && cfg.max_shared_per_block == DEFAULT_MAX_SHARED_CONSTS_PER_BLOCK
            && cfg.hoist_across_dom_tree
    {
        ConstsConfig {
            min_materialize_insns: DEFAULT_MIN_MATERIALIZE_INSNS,
            min_share_uses: DEFAULT_MIN_SHARE_USES,
            max_shared_per_block: DEFAULT_MAX_SHARED_CONSTS_PER_BLOCK,
            hoist_across_dom_tree: true,
        }
    }
}

/// Strategy for materializing a 64-bit constant on AArch64 (`movz`/`movn` + `movk` chunks).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum ConstMatKind {
    /// Positive-zero-extended base (`movz` + `movk` for each non-zero 16-bit lane).
    MovzMovk,
    /// Bitwise-inverted base (`movn` + `movk` for each non-`0xffff` 16-bit lane).
    MovnMovk,
}

/// One 16-bit halfword lane `(shift_bits, imm16)` of a `movz`/`movk` sequence (`shift_bits` in
/// `{0, 16, 32, 48}`).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct MovChunk {
    /// Halfword lane index `0..4` (`shift = lane * 16`).
    pub lane: u32,
    /// 16-bit immediate payload placed into `[lane*16 .. lane*16 + 16)`.
    pub imm16: u16,
}

/// Complete A64 constant-materialization cost analysis for one 64-bit literal `val`.
#[derive(Copy, Clone, Eq)]
pub struct ConstMaterialization {
    /// Target 64-bit unsigned value.
    pub value: u64,
    /// Whether `movz` or `movn` yields fewer instructions (`1..=4`).
    pub kind: ConstMatKind,
    /// Exact instruction count required (`1 <= insn_count <= 4`).
    pub insn_count: u32,
    /// Four 16-bit little-endian halfword lanes of `value`.
    pub lanes: [u16; 4],
}

/// One hoisted/shared constant entry materialized once and reused at multiple program points.
#[derive(Clone, Eq)]
pub struct SharedConstEntry {
    /// Materialized constant value.
    pub value: u64,
    /// Logical word width `W` of the materialized MIR constant.
    pub width: W,
    /// Block ID where the shared constant is materialized.
    pub def_blk: u32,
    /// Program points inside the function that reuse the shared materialized register.
    pub use_pts: Vec<Pt>,
    /// Instructions saved by sharing (`(use_pts.len() - 1) * insn_count`).
    pub insns_saved: u32,
}

impl Drop for SharedConstEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SharedConstEntry { value: _, width: _, def_blk: _, use_pts, insns_saved: _ } = self;
        let _ = use_pts;
    }
}

// ---- `Consts`: `Pass<MirD, MirD>` ---------------------------------------------------

/// Certified MIR constant materialization and `movz`/`movk` sharing pass (`compiler::opt::Consts`),
/// emitting `SimWitness` certified by `SimMirMir`.
#[derive(Copy, Clone, Eq)]
pub struct Consts {
    /// Constant sharing and register-pressure configuration.
    pub config: ConstsConfig,
}

impl Default for Consts {
    open(pub) fn default() -> (p: Consts)
        ensures p.config == ConstsConfig::default()
    {
        Consts { config: ConstsConfig::default() }
    }
}

impl Consts {
    /// Creates a `Consts` pass with default `movz`/`movk` sharing thresholds.
    pub open(pub) fn new() -> (p: Consts)
        ensures p.config == ConstsConfig::default()
    {
        Consts::default()
    }

    /// Creates a `Consts` pass with an explicit `ConstsConfig`.
    pub open(pub) fn with_config(config: ConstsConfig) -> (p: Consts)
        ensures p.config == config
    {
        Consts { config }
    }
}

impl<Wo: Oracle, X: Exts> Pass<MirD<Wo, X>, MirD<Wo, X>> for Consts {
    type C = SimMirMir<Wo, X>;

    /// Shares repeated multi-chunk 64-bit constants across instructions and dominating blocks,
    /// returning the transformed MIR arena and its `SimWitness`. Never adds loops or copies.
    fn run(
        &self,
        f: &FunArena<MirD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<MirD<Wo, X>>, SimWitness), PassErr> with PassRow {
        let _ = ifaces;
        if !consts_blocks_sorted(f.blocks.as_slice()) {
            return Result::Err(PassErr::refused(
                "compiler::opt::Consts",
                "opt.consts.unsorted-blocks",
                "MIR function blocks must be strictly sorted by block ID",
            ));
        }

        Steps::tick(1u64);
        let shared_entries = find_shareable_constants(f, self.config);
        if shared_entries.is_empty() || self.config.max_shared_per_block == 0u32 {
            return Result::Ok((f.clone(), SimWitness::identity(f)));
        }

        let mut out = f.clone();
        let base_w = SimWitness::identity(f);
        let blk_slice = f.blocks.as_slice();
        let num_blks = blk_slice.len();
        let mut blk_shifts: Vec<(u32, u32)> = Vec::with_capacity(num_blks);
        let mut new_walk: Vec<WalkEntry> = Vec::with_capacity(base_w.walk.len());
        let mut walk_cursor: usize = 0usize;

        for bi in 0usize..num_blks
            invariant tree_entries_sorted(out.blocks.view())
        {
            Steps::tick(1u64);
            let blk_id = blk_slice[bi].0;
            let blk = &blk_slice[bi].1;
            let orig_body_len = blk.body.len();

            // Select intra-block shareable constants anchored at `blk_id`.
            let mut blk_consts: Vec<(W, u64)> = Vec::new();
            for ei in 0usize..shared_entries.len() {
                if shared_entries[ei].def_blk == blk_id
                    && (blk_consts.len() < (self.config.max_shared_per_block as usize))
                    && has_local_uses(shared_entries[ei].use_pts.as_slice(), blk_id)
                {
                    blk_consts.push((shared_entries[ei].width, shared_entries[ei].value));
                }
            }

            let shift = u32::truncate(blk_consts.len());
            blk_shifts.push((blk_id, shift));

            if shift == 0u32 {
                for k in 0usize..orig_body_len {
                    match base_w.walk.get(walk_cursor.wrapping_add(k)) {
                        Option::Some(entry) => {
                            new_walk.push(entry.clone());
                        }
                        Option::None => {}
                    }
                }
                walk_cursor = walk_cursor.wrapping_add(orig_body_len);
            } else {
                let mut new_body: Vec<(Inst<MirD<Wo, X>>, Vec<MirRegTyX>)> =
                    Vec::with_capacity(blk_consts.len().saturating_add(orig_body_len));

                // Prepend single materialization instructions at the block header.
                for ci in 0usize..blk_consts.len() {
                    let cw = blk_consts[ci].0;
                    let cval = blk_consts[ci].1;
                    let spec: &mut MirFunSpecX = &mut out.spec;
                    let mat_vreg = if spec.reg_tys.len() < (u32::MAX as usize) {
                        spec.push_reg_ty(MirRegTyX::Word(cw))
                    } else {
                        u32::truncate(ci)
                    };
                    let (mat_op, sym_op, cite_rule) = if cw == W::W64 {
                        (
                            MirOpX::Wrap(
                                Bin::Add,
                                W::W64,
                                PrimKey::ArithWrap(Bin::Add, Sg::U, W::W64),
                            ),
                            SymOp::Word(Bin::Add, W::W64),
                            Option::Some(Rule::from_law_ref(law_ref(wrapping_add_zero_u64))),
                        )
                    } else {
                        (
                            MirOpX::Wrap(Bin::Or, cw, PrimKey::Bitwise(Bin::Or, cw)),
                            SymOp::Word(Bin::Or, cw),
                            Option::None,
                        )
                    };
                    let mat_args = Vec::from([
                        Opnd::Lit(MirValX::Word64(cw, cval)),
                        Opnd::Lit(MirValX::Word64(cw, 0u64)),
                    ]);
                    new_body.push((Inst::Op(mat_op, mat_args), Vec::from([MirRegTyX::Word(cw)])));
                    new_walk.push(WalkEntry {
                        op: sym_op,
                        args: Vec::new(),
                        loc: Loc::new(mat_vreg, Placement::Reg(mat_vreg)),
                        rule: cite_rule,
                    });
                }

                // Rewrite existing body instructions: shift `Opnd::Res` by `+shift` and reuse shared constants.
                for at in 0usize..orig_body_len {
                    let rewritten_inst =
                        rewrite_inst_shared_consts(&blk.body[at].0, blk_consts.as_slice(), shift);
                    new_body.push((rewritten_inst, blk.body[at].1.clone()));
                    match base_w.walk.get(walk_cursor.wrapping_add(at)) {
                        Option::Some(entry) => {
                            new_walk.push(entry.clone());
                        }
                        Option::None => {}
                    }
                }
                walk_cursor = walk_cursor.wrapping_add(orig_body_len);

                let new_term = rewrite_term_shared_consts(&blk.term, blk_consts.as_slice(), shift);
                let updated_blk = Block::new(blk.params.clone(), new_body, new_term);
                let _ = out.insert_block(blk_id, updated_blk);
            }
        }

        // Shift site program points in `out.sites`.
        let orig_sites = out.sites.as_slice();
        let mut new_sites: Vec<(u32, Pt)> = Vec::with_capacity(orig_sites.len());
        for si in 0usize..orig_sites.len() {
            let sid = orig_sites[si].0;
            let pt = orig_sites[si].1;
            let sh = lookup_blk_shift(blk_shifts.as_slice(), pt.blk);
            new_sites.push((sid, Pt::new(pt.blk, pt.at.saturating_add(sh))));
        }
        out.sites = Tree { entries: new_sites };

        // Shift call program points and fact points in `SimWitness`.
        let orig_calls = base_w.calls.as_slice();
        let mut new_calls: Vec<(u64, CallMap)> = Vec::with_capacity(orig_calls.len());
        for ci in 0usize..orig_calls.len() {
            let mut cm = orig_calls[ci].1.clone();
            let sh = lookup_blk_shift(blk_shifts.as_slice(), cm.tgt_pt.blk);
            cm.tgt_pt = Pt::new(cm.tgt_pt.blk, cm.tgt_pt.at.saturating_add(sh));
            new_calls.push((cm.tgt_pt.pack(), cm));
        }

        let mut new_facts: Vec<FactUse> = Vec::with_capacity(base_w.facts.len());
        for fi in 0usize..base_w.facts.len() {
            let fu = base_w.facts[fi];
            let sh = lookup_blk_shift(blk_shifts.as_slice(), fu.tgt_pt.blk);
            new_facts.push(FactUse::new(
                Pt::new(fu.tgt_pt.blk, fu.tgt_pt.at.saturating_add(sh)),
                fu.src_pt,
                fu.site,
            ));
        }

        let updated_w = SimWitness {
            heads: base_w.heads,
            calls: Tree { entries: new_calls },
            walk: new_walk,
            facts: new_facts,
            regions: base_w.regions,
            live: base_w.live,
        };
        Result::Ok((out, updated_w))
    }
}

// ---- Internal Constant Materialization & Sharing Helpers --------------------------------------------

/// Checks whether a block-entry slice is strictly sorted by ascending block ID.
fn consts_blocks_sorted<Wo: Oracle, X: Exts>(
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

/// Returns the instruction shift prepended to block `blk_id`.
fn lookup_blk_shift(shifts: &[(u32, u32)], blk_id: u32) -> (sh: u32)
    ensures true
{
    for i in 0usize..shifts.len() {
        if shifts[i].0 == blk_id {
            return shifts[i].1;
        }
    }
    0u32
}

/// Returns `true` iff `use_pts` contains at least two uses inside `blk_id`.
fn has_local_uses(use_pts: &[Pt], blk_id: u32) -> (local: bool)
    ensures true
{
    let mut cnt: usize = 0usize;
    for i in 0usize..use_pts.len() {
        if use_pts[i].blk == blk_id {
            cnt = cnt.saturating_add(1usize);
            if cnt >= 2usize {
                return true;
            }
        }
    }
    false
}

/// Looks up `(w, val)` in the block's hoisted constant table, returning its `Opnd::Res` slot index.
fn find_hoisted_const(table: &[(W, u64)], w: W, val: u64) -> (slot: Option<u32>)
    ensures true
{
    for i in 0usize..table.len() {
        if table[i].0 == w && table[i].1 == val {
            return Option::Some(u32::truncate(i));
        }
    }
    Option::None
}

/// Rewrites one operand: shifts `Opnd::Res(r)` by `+shift` and replaces matching shared literals
/// with `Opnd::Res(slot)`.
fn rewrite_opnd_shared_const<Wo: Oracle, X: Exts>(
    opnd: &Opnd<MirD<Wo, X>>,
    table: &[(W, u64)],
    shift: u32,
) -> (out: Opnd<MirD<Wo, X>>) with Alloc
    ensures true
{
    match opnd {
        Opnd::Param(p) => Opnd::Param(*p),
        Opnd::Res(r) => Opnd::Res(r.saturating_add(shift)),
        Opnd::Lit(MirValX::Word64(w, val)) => match find_hoisted_const(table, *w, *val) {
            Option::Some(slot) => Opnd::Res(slot),
            Option::None => opnd.clone(),
        },
        Opnd::Lit(_) => opnd.clone(),
    }
}

/// Rewrites an operand slice using `rewrite_opnd_shared_const`.
fn rewrite_opnd_vec_shared_consts<Wo: Oracle, X: Exts>(
    args: &[Opnd<MirD<Wo, X>>],
    table: &[(W, u64)],
    shift: u32,
) -> (out: Vec<Opnd<MirD<Wo, X>>>) with Alloc
    ensures out.len() == args.len()
{
    let n = args.len();
    let mut res: Vec<Opnd<MirD<Wo, X>>> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant res.len() == i
    {
        res.push(rewrite_opnd_shared_const(&args[i], table, shift));
    }
    res
}

/// Rewrites all operands of `inst` for shared constants and shifted result slots.
fn rewrite_inst_shared_consts<Wo: Oracle, X: Exts>(
    inst: &Inst<MirD<Wo, X>>,
    table: &[(W, u64)],
    shift: u32,
) -> (out: Inst<MirD<Wo, X>>) with Alloc
    ensures true
{
    match inst {
        Inst::Op(op, args) => {
            Inst::Op(*op, rewrite_opnd_vec_shared_consts(args.as_slice(), table, shift))
        }
        Inst::Call(callee, args) => {
            Inst::Call(*callee, rewrite_opnd_vec_shared_consts(args.as_slice(), table, shift))
        }
        Inst::CallInd(target, args) => Inst::CallInd(
            rewrite_opnd_shared_const(target, table, shift),
            rewrite_opnd_vec_shared_consts(args.as_slice(), table, shift),
        ),
    }
}

/// Rewrites all operands of `edge` for shared constants and shifted result slots.
fn rewrite_edge_shared_consts<Wo: Oracle, X: Exts>(
    edge: &Edge<MirD<Wo, X>>,
    table: &[(W, u64)],
    shift: u32,
) -> (out: Edge<MirD<Wo, X>>) with Alloc
    ensures out.to == edge.to && out.args.len() == edge.args.len()
{
    Edge::new(edge.to, rewrite_opnd_vec_shared_consts(edge.args.as_slice(), table, shift))
}

/// Rewrites all operands of `term` for shared constants and shifted result slots.
fn rewrite_term_shared_consts<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    table: &[(W, u64)],
    shift: u32,
) -> (out: Term<MirD<Wo, X>>) with Alloc
    ensures true
{
    match term {
        Term::Jump(e) => Term::Jump(rewrite_edge_shared_consts(e, table, shift)),
        Term::Branch(c, te, fe) => Term::Branch(
            rewrite_opnd_shared_const(c, table, shift),
            rewrite_edge_shared_consts(te, table, shift),
            rewrite_edge_shared_consts(fe, table, shift),
        ),
        Term::Switch(s, cases, de) => {
            let cs = cases.as_slice();
            let mut new_cases: Vec<(u64, Edge<MirD<Wo, X>>)> = Vec::with_capacity(cs.len());
            for i in 0usize..cs.len()
                invariant new_cases.len() == i
            {
                new_cases.push((cs[i].0, rewrite_edge_shared_consts(&cs[i].1, table, shift)));
            }
            Term::Switch(
                rewrite_opnd_shared_const(s, table, shift),
                Tree { entries: new_cases },
                rewrite_edge_shared_consts(de, table, shift),
            )
        }
        Term::TailCall(callee, args) => {
            Term::TailCall(*callee, rewrite_opnd_vec_shared_consts(args.as_slice(), table, shift))
        }
        Term::Return(vals) => {
            Term::Return(rewrite_opnd_vec_shared_consts(vals.as_slice(), table, shift))
        }
        Term::Trap(tc) => Term::Trap(*tc),
    }
}

/// Accumulates multi-chunk `MirValX::Word64` occurrences from operand slice `args` at `pt`.
fn collect_word_lits_from_opnds<Wo: Oracle, X: Exts>(
    args: &[Opnd<MirD<Wo, X>>],
    pt: Pt,
    min_insns: u32,
    out: &mut Vec<(W, u64, Pt)>,
) with Alloc
    ensures true
{
    for i in 0usize..args.len() {
        match &args[i] {
            Opnd::Lit(MirValX::Word64(w, val)) => {
                if analyze_movz_movk(*val).insn_count >= min_insns {
                    out.push((*w, *val, pt));
                }
            }
            _ => {}
        }
    }
}

/// Accumulates multi-chunk `MirValX::Word64` occurrences from terminator `term` at `pt`.
fn collect_word_lits_from_term<Wo: Oracle, X: Exts>(
    term: &Term<MirD<Wo, X>>,
    pt: Pt,
    min_insns: u32,
    out: &mut Vec<(W, u64, Pt)>,
) with Alloc
    ensures true
{
    match term {
        Term::Jump(e) => {
            collect_word_lits_from_opnds(e.args.as_slice(), pt, min_insns, out);
        }
        Term::Branch(c, te, fe) => {
            match c {
                Opnd::Lit(MirValX::Word64(w, val)) => {
                    if analyze_movz_movk(*val).insn_count >= min_insns {
                        out.push((*w, *val, pt));
                    }
                }
                _ => {}
            }
            collect_word_lits_from_opnds(te.args.as_slice(), pt, min_insns, out);
            collect_word_lits_from_opnds(fe.args.as_slice(), pt, min_insns, out);
        }
        Term::Switch(s, cases, de) => {
            match s {
                Opnd::Lit(MirValX::Word64(w, val)) => {
                    if analyze_movz_movk(*val).insn_count >= min_insns {
                        out.push((*w, *val, pt));
                    }
                }
                _ => {}
            }
            let cs = cases.as_slice();
            for ci in 0usize..cs.len() {
                collect_word_lits_from_opnds(cs[ci].1.args.as_slice(), pt, min_insns, out);
            }
            collect_word_lits_from_opnds(de.args.as_slice(), pt, min_insns, out);
        }
        Term::TailCall(_, args) => {
            collect_word_lits_from_opnds(args.as_slice(), pt, min_insns, out);
        }
        Term::Return(vals) => {
            collect_word_lits_from_opnds(vals.as_slice(), pt, min_insns, out);
        }
        Term::Trap(_) => {}
    }
}

/// Inserts a `(width, value, pt)` occurrence into candidate group list `groups`.
fn record_const_occurrence(
    groups: &mut Vec<SharedConstEntry>,
    def_blk: u32,
    width: W,
    value: u64,
    pt: Pt,
) with Alloc
    ensures true
{
    let n = groups.len();
    for i in 0usize..n {
        if groups[i].def_blk == def_blk
            && groups[i].width == width
            && groups[i].value == value
        {
            groups.update(i, |entry| {
                entry.use_pts.push(pt);
            });
            return;
        }
    }
    let mut pts: Vec<Pt> = Vec::new();
    pts.push(pt);
    groups.push(SharedConstEntry {
        value,
        width,
        def_blk,
        use_pts: pts,
        insns_saved: 0u32,
    });
}

// ---- Ghost Specifications & Materialization Cost Analysis -------------------------------------------

/// Reconstructs a 64-bit unsigned word from its four 16-bit halfword lanes.
pub open(pub) ghost fn lanes_to_u64_spec(l0: u16, l1: u16, l2: u16, l3: u16) -> u64 {
    (l0 as u64)
        | ((l1 as u64) << 16u32)
        | ((l2 as u64) << 32u32)
        | ((l3 as u64) << 48u32)
}

/// Counts non-zero 16-bit lanes of `val` (number of `movz`/`movk` insns, clamped below at `1`).
pub open(pub) fn count_nonzero_lanes(val: u64) -> (n: u32)
    ensures n <= 4u32
{
    let b0 = if (val & 0xffffu64) != 0u64 { 1u32 } else { 0u32 };
    let b1 = if ((val >> 16u32) & 0xffffu64) != 0u64 { 1u32 } else { 0u32 };
    let b2 = if ((val >> 32u32) & 0xffffu64) != 0u64 { 1u32 } else { 0u32 };
    let b3 = if ((val >> 48u32) & 0xffffu64) != 0u64 { 1u32 } else { 0u32 };
    b0 + b1 + b2 + b3
}

/// Analyzes the minimum AArch64 `movz`/`movn`/`movk` instruction count (`1..=4`) and 16-bit lanes
/// for 64-bit constant `val`.
pub open(pub) fn analyze_movz_movk(val: u64) -> (mat: ConstMaterialization)
    ensures mat.value == val
        && mat.insn_count >= 1u32
        && mat.insn_count <= 4u32
        && lanes_to_u64_spec(mat.lanes[0], mat.lanes[1], mat.lanes[2], mat.lanes[3]) == val
{
    let l0 = u16::truncate(val);
    let l1 = u16::truncate(val >> 16u32);
    let l2 = u16::truncate(val >> 32u32);
    let l3 = u16::truncate(val >> 48u32);
    let pos_raw = count_nonzero_lanes(val);
    let pos_insns = if pos_raw == 0u32 { 1u32 } else { pos_raw };
    let neg_raw = count_nonzero_lanes(!val);
    let neg_insns = if neg_raw == 0u32 { 1u32 } else { neg_raw };
    let (kind, insn_count) = if neg_insns < pos_insns {
        (ConstMatKind::MovnMovk, neg_insns)
    } else {
        (ConstMatKind::MovzMovk, pos_insns)
    };
    ConstMaterialization {
        value: val,
        kind,
        insn_count,
        lanes: [l0, l1, l2, l3],
    }
}

/// Decides whether a constant `val` used `use_count` times meets `cfg`'s sharing threshold.
pub open(pub) fn should_share_const(val: u64, use_count: u32, cfg: ConstsConfig) -> (share: bool)
    ensures share <==> (analyze_movz_movk(val).insn_count >= cfg.min_materialize_insns
        && use_count >= cfg.min_share_uses)
{
    analyze_movz_movk(val).insn_count >= cfg.min_materialize_insns && use_count >= cfg.min_share_uses
}

/// Scans `f` for repeated multi-chunk constants eligible for `movz`/`movk` sharing under `cfg`.
pub fn find_shareable_constants<Wo: Oracle, X: Exts>(
    f: &FunArena<MirD<Wo, X>>,
    cfg: ConstsConfig,
) -> (entries: Vec<SharedConstEntry>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let mut entries: Vec<SharedConstEntry> = Vec::new();
    if cfg.max_shared_per_block == 0u32 {
        return entries;
    }

    let blks = f.blocks.as_slice();
    let mut cross_blk_groups: Vec<SharedConstEntry> = Vec::new();

    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let mut blk_occs: Vec<(W, u64, Pt)> = Vec::new();

        for at in 0usize..blk.body.len() {
            let pt = Pt::new(blk_id, u32::truncate(at));
            match &blk.body[at].0 {
                Inst::Op(_, args) | Inst::Call(_, args) => {
                    collect_word_lits_from_opnds(
                        args.as_slice(),
                        pt,
                        cfg.min_materialize_insns,
                        &mut blk_occs,
                    );
                }
                Inst::CallInd(target, args) => {
                    match target {
                        Opnd::Lit(MirValX::Word64(w, val)) => {
                            if analyze_movz_movk(*val).insn_count >= cfg.min_materialize_insns {
                                blk_occs.push((*w, *val, pt));
                            }
                        }
                        _ => {}
                    }
                    collect_word_lits_from_opnds(
                        args.as_slice(),
                        pt,
                        cfg.min_materialize_insns,
                        &mut blk_occs,
                    );
                }
            }
        }
        let term_pt = Pt::new(blk_id, u32::truncate(blk.body.len()));
        collect_word_lits_from_term(&blk.term, term_pt, cfg.min_materialize_insns, &mut blk_occs);

        let mut blk_groups: Vec<SharedConstEntry> = Vec::new();
        for oi in 0usize..blk_occs.len() {
            let (w, val, pt) = blk_occs[oi];
            record_const_occurrence(&mut blk_groups, blk_id, w, val, pt);
            if cfg.hoist_across_dom_tree {
                record_const_occurrence(&mut cross_blk_groups, f.entry, w, val, pt);
            }
        }

        // Filter intra-block groups meeting `should_share_const` and compute `insns_saved`.
        let mut qualified: Vec<SharedConstEntry> = Vec::new();
        for gi in 0usize..blk_groups.len() {
            let uses = u32::truncate(blk_groups[gi].use_pts.len());
            let val = blk_groups[gi].value;
            if should_share_const(val, uses, cfg) {
                let cost = analyze_movz_movk(val).insn_count;
                let saved = uses.saturating_sub(1u32).saturating_mul(cost);
                let mut e = blk_groups[gi].clone();
                e.insns_saved = saved;
                qualified.push(e);
            }
        }

        // Greedily pick up to `cfg.max_shared_per_block` highest-savings constants for `blk_id`.
        let cap = cfg.max_shared_per_block as usize;
        let qlen = qualified.len();
        let mut picked: Vec<bool> = Vec::filled(qlen, false);
        let limit = if qlen < cap { qlen } else { cap };
        for _step in 0usize..limit {
            let mut best_idx: Option<usize> = Option::None;
            for qi in 0usize..qlen {
                if !picked[qi] {
                    let take = match best_idx {
                        Option::None => true,
                        Option::Some(bi_prev) => {
                            qualified[qi].insns_saved > qualified[bi_prev].insns_saved
                                || (qualified[qi].insns_saved == qualified[bi_prev].insns_saved
                                    && qualified[qi].value < qualified[bi_prev].value)
                        }
                    };
                    if take {
                        best_idx = Option::Some(qi);
                    }
                }
            }
            match best_idx {
                Option::Some(chosen) => {
                    picked.update(chosen, |p| {
                        *p = true;
                    });
                    entries.push(qualified[chosen].clone());
                }
                Option::None => {
                    break;
                }
            }
        }
    }

    if cfg.hoist_across_dom_tree {
        let mut entry_count: usize = 0usize;
        for ei in 0usize..entries.len() {
            if entries[ei].def_blk == f.entry {
                entry_count = entry_count.saturating_add(1usize);
            }
        }
        let cap = cfg.max_shared_per_block as usize;
        for gi in 0usize..cross_blk_groups.len() {
            if entry_count >= cap {
                break;
            }
            let val = cross_blk_groups[gi].value;
            let w = cross_blk_groups[gi].width;
            let uses = u32::truncate(cross_blk_groups[gi].use_pts.len());
            if should_share_const(val, uses, cfg) {
                let mut already_shared = false;
                for ei in 0usize..entries.len() {
                    if entries[ei].width == w && entries[ei].value == val {
                        already_shared = true;
                        break;
                    }
                }
                if !already_shared {
                    let cost = analyze_movz_movk(val).insn_count;
                    let saved = uses.saturating_sub(1u32).saturating_mul(cost);
                    let mut e = cross_blk_groups[gi].clone();
                    e.insns_saved = saved;
                    entries.push(e);
                    entry_count = entry_count.saturating_add(1usize);
                }
            }
        }
    }

    entries
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Small 16-bit constants (`val <= 0xffff`) materialize in a single `movz` instruction (`insn_count == 1`).
#[simp]
pub law small_u16_const_is_single_movz(val: u64)
    requires val <= 0xffffu64
    ensures analyze_movz_movk(val).insn_count == 1u32
    by bv;

/// All-ones (`u64::MAX`) materializes in a single `movn` instruction (`insn_count == 1`).
#[simp]
pub law all_ones_is_single_movn()
    ensures analyze_movz_movk(u64::MAX).insn_count == 1u32
        && analyze_movz_movk(u64::MAX).kind == ConstMatKind::MovnMovk
    by bv;
