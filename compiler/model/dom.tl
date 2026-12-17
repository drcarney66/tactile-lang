//! Dominator-tree analysis and linear-size shared context definitions `f::ctx_j` (`compiler/model/dom.tl`).
//!
//! Implements Flanagan-Saxe linear-size path contexts along the dominator tree of each acyclic
//! `RegionShape`:
//! - Computes the exact immediate-dominator tree (`DomTree`) over an acyclic region's reverse
//!   post-order blocks (`rpo_blocks`).
//! - Assigns each dominator-tree node `j` one named kernel definition
//!   `f::ctx_j(x) := f::ctx_parent(j)(x) && c_j(x)` where `c_j(x)` holds ONLY the path conditions,
//!   invariants, or framed clauses introduced at node `j`.
//! - Every obligation site dominated by `j` references the single shared constant `f::ctx_j(x)`,
//!   keeping proof statements and kernel unfolding O(size(c_k) + 1) across chains of diamonds
//!   instead of quadratically restating path prefixes per site.

use crate::shape::RegionShape;
use ir::dialect::{CoreDX, Val, tree_entries_sorted};
use ir::fun::{CoreExpr, CoreOpnd, FunArena, Opnd, SpecOp, Term as CoreTerm};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::arena::{FVarId, LevelId, TermArena, TermId};
use term::build::Build;
use term::names::{Name, NameId};

// ---- Dominator Tree over an Acyclic Region ----------------------------------------------------------

/// One node in an acyclic region's immediate-dominator tree (`rpo_idx` indexes `RegionShape.rpo_blocks`).
pub struct DomNode {
    /// Core₀ block ID represented by this dominator-tree node.
    pub block_id: u32,
    /// Reverse-post-order index inside `RegionShape.rpo_blocks` (`0` = region entry).
    pub rpo_idx: u32,
    /// Immediate dominator's RPO index (`Option::None` exclusively for the region entry `rpo_idx == 0`).
    pub idom_rpo: Option<u32>,
    /// Distance from the region entry in the dominator tree (`0` for the entry node).
    pub tree_level: u32,
    /// Direct children in the dominator tree (RPO indices strictly greater than `rpo_idx`).
    pub children: Vec<u32>,
}

impl Drop for DomNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DomNode { block_id: _, rpo_idx: _, idom_rpo: _, tree_level: _, children } = self;
        let _ = children;
    }
}

/// Immediate-dominator tree of one acyclic `RegionShape` (`nodes[0]` is always the region entry).
pub struct DomTree {
    /// Region ordinal matching `RegionShape.region_id`.
    pub region_id: u32,
    /// Dominator nodes indexed by RPO ordinal (`0..nodes.len()`).
    pub nodes: Vec<DomNode>,
}

impl Drop for DomTree {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DomTree { region_id: _, nodes } = self;
        let _ = nodes;
    }
}

/// Ghost structural well-formedness invariant of `DomTree`:
/// - `nodes` is non-empty;
/// - entry node `0` has `idom_rpo == None` and `tree_level == 0`;
/// - every non-entry node `i > 0` has `idom_rpo == Some(p)` with `p < i` (acyclic, strictly
///   decreasing parent index) and `tree_level == nodes[p].tree_level + 1`.
pub open(pub) ghost fn dom_tree_wf(nodes: Seq<DomNode>) -> Prop {
    nodes.len() >= 1
        && nodes.index_at(0).rpo_idx == 0u32
        && nodes.index_at(0).idom_rpo.is_none()
        && nodes.index_at(0).tree_level == 0u32
        && forall i: Nat {
            (1 <= i && i < nodes.len()) ==> {
                let n = nodes.index_at(i);
                (n.rpo_idx as Nat) == i
                    && match n.idom_rpo {
                        Option::Some(p) => (p as Nat) < i
                            && (n.tree_level as Nat) == (nodes.index_at(p as Nat).tree_level as Nat) + 1,
                        Option::None => false,
                    }
            }
        }
}

/// Ghost dominance relation `dominates_spec(nodes, anc, desc)`: `anc` dominates `desc` in `nodes`
/// (`anc == desc`, or `anc` dominates `desc`'s immediate dominator).
pub open(pub) ghost fn dominates_spec(nodes: Seq<DomNode>, anc: Nat, desc: Nat) -> bool
    requires dom_tree_wf(nodes) && anc < nodes.len() && desc < nodes.len()
    decreases desc
{
    if anc == desc {
        true
    } else if desc == 0 {
        false
    } else {
        match nodes.index_at(desc).idom_rpo {
            Option::Some(p) => dominates_spec(nodes, anc, p as Nat),
            Option::None => false,
        }
    }
}

impl DomTree {
    /// Number of blocks in this dominator tree.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.nodes.view().len()
    {
        self.nodes.len()
    }

    /// Returns whether node `anc_rpo` dominates `desc_rpo` by walking immediate dominators.
    pub fn dominates(&self, anc_rpo: u32, desc_rpo: u32) -> (dom: bool)
        requires dom_tree_wf(self.nodes.view())
        requires (anc_rpo as usize) < self.len() && (desc_rpo as usize) < self.len()
        ensures dom == dominates_spec(self.nodes.view(), anc_rpo as Nat, desc_rpo as Nat)
    {
        let mut cur = desc_rpo;
        while cur != anc_rpo
            invariant (cur as usize) < self.len()
            invariant dominates_spec(self.nodes.view(), anc_rpo as Nat, cur as Nat)
                == dominates_spec(self.nodes.view(), anc_rpo as Nat, desc_rpo as Nat)
            decreases cur
        {
            if cur == 0u32 {
                return false;
            }
            match self.nodes[cur as usize].idom_rpo {
                Option::Some(p) => {
                    cur = p;
                }
                Option::None => return false,
            }
        }
        true
    }

    /// Returns the immediate dominator RPO index of `node_rpo`, or `Option::None` for the entry.
    pub fn idom(&self, node_rpo: u32) -> (p: Option<u32>)
        requires dom_tree_wf(self.nodes.view()) && (node_rpo as usize) < self.len()
        ensures p == self.nodes.view().index_at(node_rpo as Nat).idom_rpo
    {
        self.nodes[node_rpo as usize].idom_rpo
    }

    /// Collects the dominator chain `[0, .., node_rpo]` from region entry down to `node_rpo`.
    pub fn dom_chain(&self, node_rpo: u32) -> (chain: Vec<u32>) with Alloc
        requires dom_tree_wf(self.nodes.view()) && (node_rpo as usize) < self.len()
        ensures chain.len() == (self.nodes.view().index_at(node_rpo as Nat).tree_level as usize) + 1usize
    {
        let target_len = (self.nodes[node_rpo as usize].tree_level as usize) + 1usize;
        let mut rev: Vec<u32> = Vec::with_capacity(target_len);
        let mut cur = node_rpo;
        loop
            invariant (cur as usize) < self.len()
            invariant rev.len() + (self.nodes[cur as usize].tree_level as usize) + 1usize == target_len
            decreases cur
        {
            rev.push(cur);
            if cur == 0u32 {
                break;
            }
            match self.nodes[cur as usize].idom_rpo {
                Option::Some(p) => {
                    cur = p;
                }
                Option::None => break,
            }
        }
        let mut chain: Vec<u32> = Vec::with_capacity(rev.len());
        let mut i = rev.len();
        while i > 0usize
            invariant i <= rev.len()
            invariant chain.len() + i == rev.len()
            decreases i
        {
            i -= 1usize;
            chain.push(rev[i]);
        }
        chain
    }
}

// ---- Named Shared Dominator Contexts `f::ctx_j` ----------------------------------------

/// Provenance of one path conjunct added at dominator-tree node `j`.
pub enum CtxConjunctKind {
    /// Entry `requires` clause on the function entry region.
    EntryRequires,
    /// Written loop `invariant` clause on a loop-head region.
    LoopInvariant,
    /// Syntactically framed outer clause (`frame`) on a loop-head region.
    FramedClause,
    /// Positive branch condition `cond == true` dominating a `then` subgraph.
    BranchTrue,
    /// Negated branch condition `cond == false` dominating an `else` (or loop-exit) subgraph.
    BranchFalse,
    /// Multi-way `switch` arm discriminant equality `key(scrut) == arm_val`.
    SwitchArm { arm_val: u64 },
    /// Multi-way `switch` fallback condition (`key(scrut)` differs from every listed arm).
    SwitchDefault,
    /// Verified inline `assert` assumption available to dominated subsequent sites.
    AssumeAssert,
    /// Callee `ensures` postcondition assumed after a dominating call instruction.
    CallPost,
}

impl Copy for CtxConjunctKind {
    open(pub) fn copy(&self) -> (r: CtxConjunctKind)
        ensures r == *self
    {
        match self {
            CtxConjunctKind::EntryRequires => CtxConjunctKind::EntryRequires,
            CtxConjunctKind::LoopInvariant => CtxConjunctKind::LoopInvariant,
            CtxConjunctKind::FramedClause => CtxConjunctKind::FramedClause,
            CtxConjunctKind::BranchTrue => CtxConjunctKind::BranchTrue,
            CtxConjunctKind::BranchFalse => CtxConjunctKind::BranchFalse,
            CtxConjunctKind::SwitchArm { arm_val } => CtxConjunctKind::SwitchArm { arm_val: *arm_val },
            CtxConjunctKind::SwitchDefault => CtxConjunctKind::SwitchDefault,
            CtxConjunctKind::AssumeAssert => CtxConjunctKind::AssumeAssert,
            CtxConjunctKind::CallPost => CtxConjunctKind::CallPost,
        }
    }
}

impl Clone for CtxConjunctKind {
    open(pub) fn clone(&self) -> (c: CtxConjunctKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CtxConjunctKind {
    open(pub) fn eq(&self, other: &CtxConjunctKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CtxConjunctKind::EntryRequires, CtxConjunctKind::EntryRequires)
            | (CtxConjunctKind::LoopInvariant, CtxConjunctKind::LoopInvariant)
            | (CtxConjunctKind::FramedClause, CtxConjunctKind::FramedClause)
            | (CtxConjunctKind::BranchTrue, CtxConjunctKind::BranchTrue)
            | (CtxConjunctKind::BranchFalse, CtxConjunctKind::BranchFalse)
            | (CtxConjunctKind::SwitchDefault, CtxConjunctKind::SwitchDefault)
            | (CtxConjunctKind::AssumeAssert, CtxConjunctKind::AssumeAssert)
            | (CtxConjunctKind::CallPost, CtxConjunctKind::CallPost) => true,
            (
                CtxConjunctKind::SwitchArm { arm_val: a },
                CtxConjunctKind::SwitchArm { arm_val: b },
            ) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CtxConjunctKind::eq]);
}

/// One individual path condition or invariant conjunct attached at dominator node `j`.
pub struct CtxConjunct {
    /// Stable zero-based conjunct index within the region's `DomCtxForest`.
    pub conjunct_id: u32,
    /// RPO index of the dominator node introducing this conjunct.
    pub owner_rpo: u32,
    /// Optional clause label (e.g. `sorted`, `bounds`, `below`) preserved for tactic hints.
    pub label: Option<Name>,
    /// Provenance of this conjunct.
    pub kind: CtxConjunctKind,
    /// Specification formula `c_j` in Core specification syntax (when derived from clauses/branches).
    pub core_expr: Option<CoreExpr>,
    /// Translated kernel proposition `TermId` in `TermArena`.
    pub prop_term: TermId,
}

impl Drop for CtxConjunct {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CtxConjunct {
            conjunct_id: _,
            owner_rpo: _,
            label,
            kind: _,
            core_expr,
            prop_term: _,
        } = self;
        let _ = (label, core_expr);
    }
}

/// Named shared context definition `f::ctx_j(x) := f::ctx_parent(j)(x) && c_j(x)` for dominator
/// node `j`.
pub struct DomCtxNode {
    /// RPO index `j` matching `DomTree.nodes[j]`.
    pub rpo_idx: u32,
    /// Structured kernel definition name (`f::ctx_<region>_<j>`).
    pub ctx_name: Name,
    /// Interned kernel `NameId` in `TermArena`.
    pub ctx_name_id: NameId,
    /// Immediate dominator's RPO index (`Option::None` for entry `j == 0`).
    pub parent_rpo: Option<u32>,
    /// Conjunct indices (`DomCtxForest.conjuncts`) introduced strictly at node `j`.
    pub added_conjuncts: Vec<u32>,
    /// Kernel `TermId` for the defining body `f::ctx_parent(j)(x) && c_j(x)`.
    pub def_body: TermId,
}

impl Drop for DomCtxNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DomCtxNode {
            rpo_idx: _,
            ctx_name,
            ctx_name_id: _,
            parent_rpo: _,
            added_conjuncts,
            def_body: _,
        } = self;
        let _ = (ctx_name, added_conjuncts);
    }
}

/// Complete linear-size dominator context forest for one acyclic `RegionShape`.
pub struct DomCtxForest {
    /// Underlying immediate-dominator tree.
    pub dom: DomTree,
    /// One `DomCtxNode` per dominator node (`ctx_nodes.len() == dom.nodes.len()`).
    pub ctx_nodes: Vec<DomCtxNode>,
    /// Flat arena of all conjuncts introduced across the region (each stored exactly once).
    pub conjuncts: Vec<CtxConjunct>,
}

impl Drop for DomCtxForest {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DomCtxForest { dom, ctx_nodes, conjuncts } = self;
        let _ = (dom, ctx_nodes, conjuncts);
    }
}

/// Ghost sum of per-node `added_conjuncts.len()` across `ctx_nodes[0..idx]` verifying O(|V| + |C|)
/// linear context representation without prefix duplication.
pub open(pub) ghost fn sum_added_conjuncts(nodes: Seq<DomCtxNode>, idx: Nat) -> Nat
    requires idx <= nodes.len()
    decreases idx
{
    if idx == 0 {
        0
    } else {
        sum_added_conjuncts(nodes, (idx - 1) as Nat)
            + nodes.index_at((idx - 1) as Nat).added_conjuncts.view().len()
    }
}

/// Ghost predicate asserting that every conjunct in `forest.conjuncts` is referenced at most once
/// across `forest.ctx_nodes` (linear sharing — zero duplicated prefixes).
pub open(pub) ghost fn dom_ctx_forest_linear(forest: &DomCtxForest) -> Prop {
    dom_tree_wf(forest.dom.nodes.view())
        && forest.ctx_nodes.view().len() == forest.dom.nodes.view().len()
        && sum_added_conjuncts(forest.ctx_nodes.view(), forest.ctx_nodes.view().len())
            == forest.conjuncts.view().len()
}

// ---- Internal Dominator & Context-Term Helpers ------------------------------------------------------

fn find_rpo_index(rpo_blocks: &[u32], blk_id: u32) -> Option<usize> {
    for i in 0usize..rpo_blocks.len() {
        if rpo_blocks[i] == blk_id {
            return Option::Some(i);
        }
    }
    Option::None
}

fn chk_intersect(idom: &[u32], mut a: u32, mut b: u32) -> (lca: u32)
    requires idom.len() >= 1usize
    requires (a as usize) < idom.len() && (b as usize) < idom.len()
    requires forall k in 1usize..idom.len() { (idom[k] as usize) < k }
    ensures (lca as usize) < idom.len() && lca <= a && lca <= b
{
    while a != b
        invariant (a as usize) < idom.len() && (b as usize) < idom.len()
        decreases (a as Nat) + (b as Nat)
    {
        if a > b {
            a = idom[a as usize];
        } else {
            b = idom[b as usize];
        }
    }
    a
}

fn intern_kernel_const(arena: &mut TermArena, segs: &[&str]) -> (out: TermId) with Alloc
    ensures arena.has_term(out)
{
    let mut name = Name::anonymous();
    for i in 0usize..segs.len() {
        name.push_str(segs[i]);
    }
    let nid = arena.intern_name(&name);
    let empty_lvls: [LevelId; 0] = [];
    arena.const_term(nid, empty_lvls.as_slice())
}

fn mk_and_term(arena: &mut TermArena, lhs: TermId, rhs: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(lhs) && arena.has_term(rhs)
    ensures arena.has_term(out)
{
    let and_c = intern_kernel_const(arena, &["And"]);
    let a1 = arena.app(and_c, lhs);
    arena.app(a1, rhs)
}

fn mk_not_term(arena: &mut TermArena, inner: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(inner)
    ensures arena.has_term(out)
{
    let not_c = intern_kernel_const(arena, &["Not"]);
    arena.app(not_c, inner)
}

fn mk_eq_term(arena: &mut TermArena, lhs: TermId, rhs: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(lhs) && arena.has_term(rhs)
    ensures arena.has_term(out)
{
    let eq_c = intern_kernel_const(arena, &["Eq"]);
    let a1 = arena.app(eq_c, lhs);
    arena.app(a1, rhs)
}

fn encode_param_fvar(slot: u32) -> FVarId {
    FVarId::from_raw(slot & 0x3fff_ffffu32)
}

fn encode_old_fvar(slot: u32) -> FVarId {
    FVarId::from_raw(0x4000_0000u32 | (slot & 0x3fff_ffffu32))
}

fn encode_res_fvar(block_id: u32, res_idx: u32) -> FVarId {
    let packed = ((block_id & 0x0000_ffffu32) << 14u32) | (res_idx & 0x0000_3fffu32);
    FVarId::from_raw(0x8000_0000u32 | (packed & 0x3fff_ffffu32))
}

fn lower_opnd_to_term(arena: &mut TermArena, block_id: u32, opnd: &Opnd<CoreDX>) -> TermId with Alloc {
    match opnd {
        Opnd::Param(k) => arena.fvar(encode_param_fvar(*k)),
        Opnd::Res(k) => arena.fvar(encode_res_fvar(block_id, *k)),
        Opnd::Lit(v) => lower_val_to_term(arena, v, 16u32),
    }
}

fn lower_val_to_term(arena: &mut TermArena, val: &Val, fuel: u32) -> TermId with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return intern_kernel_const(arena, &["PUnit", "unit"]);
    }
    match val {
        Val::Unit => intern_kernel_const(arena, &["PUnit", "unit"]),
        Val::Bool(b) => {
            if *b {
                intern_kernel_const(arena, &["Bool", "true"])
            } else {
                intern_kernel_const(arena, &["Bool", "false"])
            }
        }
        Val::Word(_, n) | Val::Ptr(n) => arena.nat_lit(*n),
        Val::Fn(fid) => arena.nat_lit(fid.raw()),
        Val::Agg(tag, _) => arena.nat_lit(*tag),
        Val::Arr(elems) => arena.nat_lit(elems.len() as u64),
        Val::Tok(_) => intern_kernel_const(arena, &["PUnit", "unit"]),
    }
}

fn lower_core_expr_to_term(
    arena: &mut TermArena,
    block_id: u32,
    expr: &CoreExpr,
    fuel: u32,
) -> TermId with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return intern_kernel_const(arena, &["True"]);
    }
    match expr {
        CoreExpr::Val(CoreOpnd::Param(k)) => arena.fvar(encode_param_fvar(*k)),
        CoreExpr::Val(CoreOpnd::Res(k)) => arena.fvar(encode_res_fvar(block_id, *k)),
        CoreExpr::Val(CoreOpnd::Lit(v)) => lower_val_to_term(arena, v, fuel - 1u32),
        CoreExpr::Old(k) => arena.fvar(encode_old_fvar(*k)),
        CoreExpr::Result(k) => arena.fvar(FVarId::from_raw(0xc000_0000u32 | (*k & 0x3fff_ffffu32))),
        CoreExpr::Op(op, args) => {
            let head = match op {
                SpecOp::IntAdd => intern_kernel_const(arena, &["Int", "add"]),
                SpecOp::IntSub => intern_kernel_const(arena, &["Int", "sub"]),
                SpecOp::IntMul => intern_kernel_const(arena, &["Int", "mul"]),
                SpecOp::IntTDiv => intern_kernel_const(arena, &["Int", "tdiv"]),
                SpecOp::IntTMod => intern_kernel_const(arena, &["Int", "tmod"]),
                SpecOp::IntEDiv => intern_kernel_const(arena, &["Int", "ediv"]),
                SpecOp::IntEMod => intern_kernel_const(arena, &["Int", "emod"]),
                SpecOp::IntNeg => intern_kernel_const(arena, &["Int", "neg"]),
                SpecOp::Eq => intern_kernel_const(arena, &["Eq"]),
                SpecOp::Ne => intern_kernel_const(arena, &["Ne"]),
                SpecOp::Lt => intern_kernel_const(arena, &["LT", "lt"]),
                SpecOp::Le => intern_kernel_const(arena, &["LE", "le"]),
                SpecOp::And => intern_kernel_const(arena, &["And"]),
                SpecOp::Or => intern_kernel_const(arena, &["Or"]),
                SpecOp::Not => intern_kernel_const(arena, &["Not"]),
                SpecOp::Implies => intern_kernel_const(arena, &["Implies"]),
                SpecOp::Iff => intern_kernel_const(arena, &["Iff"]),
                SpecOp::WordOp(_) => intern_kernel_const(arena, &["BitVec", "ofNat"]),
                SpecOp::FreshTok => intern_kernel_const(arena, &["True"]),
            };
            let mut cur = head;
            for i in 0usize..args.len() {
                let a = lower_core_expr_to_term(arena, block_id, &args[i], fuel - 1u32);
                cur = arena.app(cur, a);
            }
            cur
        }
        CoreExpr::Call(ext, args) => {
            let mut n = Name::str1("ext");
            n.push_num(ext.raw());
            let nid = arena.intern_name(&n);
            let empty_lvls: [LevelId; 0] = [];
            let mut cur = arena.const_term(nid, empty_lvls.as_slice());
            for i in 0usize..args.len() {
                let a = lower_core_expr_to_term(arena, block_id, &args[i], fuel - 1u32);
                cur = arena.app(cur, a);
            }
            cur
        }
    }
}

// ---- Analysis & Context-Definition Builders ---------------------------------------------------------

/// Computes the immediate-dominator tree of acyclic region `region` using Cooper-Harvey-Kennedy
/// over `region.rpo_blocks`.
pub fn build_dom_tree(region: &RegionShape) -> (tree: DomTree) with Alloc + Steps
    requires region.rpo_blocks.len() >= 1usize
    ensures tree.region_id == region.region_id
        && tree.len() == region.block_count()
        && dom_tree_wf(tree.nodes.view())
{
    Steps::tick(1u64);
    let rpo = region.rpo_blocks.as_slice();
    let n = rpo.len();

    // Collect forward in-region predecessors (`u_rpo < v_rpo`) per RPO node.
    let mut preds: Vec<Vec<u32>> = Vec::with_capacity(n);
    for _ in 0usize..n {
        preds.push(Vec::new());
    }
    for e in 0usize..region.dag_edges.len() {
        let (from_blk, to_blk) = region.dag_edges[e];
        if let (Option::Some(u), Option::Some(v)) = (
            find_rpo_index(rpo, from_blk),
            find_rpo_index(rpo, to_blk),
        ) {
            if u < v && v < n {
                preds.update(v, |ps| {
                    ps.push(u32::truncate(u));
                });
            }
        }
    }

    // Single-pass Cooper-Harvey-Kennedy on RPO DAG: every predecessor `p < i` is already finalized.
    let mut idom: Vec<u32> = Vec::filled(n, 0u32);
    for i in 1usize..n
        invariant idom.len() == n
        invariant forall k in 1usize..i { (idom[k] as usize) < k }
    {
        Steps::tick(1u64);
        let ps = &preds[i];
        let mut chosen: u32 = 0u32;
        if ps.len() > 0usize {
            chosen = ps[0usize];
            for k in 1usize..ps.len() {
                let p = ps[k];
                if (chosen as usize) < i && (p as usize) < i {
                    chosen = chk_intersect(idom.as_slice(), chosen, p);
                }
            }
        }
        if (chosen as usize) >= i {
            chosen = 0u32;
        }
        idom.update(i, |slot| {
            *slot = chosen;
        });
    }

    // Compute dominator-tree levels and direct children lists.
    let mut levels: Vec<u32> = Vec::filled(n, 0u32);
    let mut children: Vec<Vec<u32>> = Vec::with_capacity(n);
    for _ in 0usize..n {
        children.push(Vec::new());
    }
    for i in 1usize..n {
        let p = idom[i];
        let p_lvl = levels[p as usize];
        levels.update(i, |l| {
            *l = p_lvl + 1u32;
        });
        children.update(p as usize, |cs| {
            cs.push(u32::truncate(i));
        });
    }

    let mut nodes: Vec<DomNode> = Vec::with_capacity(n);
    for i in 0usize..n
        invariant nodes.len() == i
    {
        let idom_rpo = if i == 0usize { Option::None } else { Option::Some(idom[i]) };
        let mut child_list: Vec<u32> = Vec::with_capacity(children[i].len());
        for ci in 0usize..children[i].len() {
            child_list.push(children[i][ci]);
        }
        nodes.push(DomNode {
            block_id: rpo[i],
            rpo_idx: u32::truncate(i),
            idom_rpo,
            tree_level: levels[i],
            children: child_list,
        });
    }

    DomTree {
        region_id: region.region_id,
        nodes,
    }
}

/// Constructs linear-size named dominator-tree context definitions `f::ctx_j` for every node `j`
/// of `region`, emitting their `TermId`s into `arena`.
pub fn build_dom_ctx_forest(
    fun_name: &Name,
    fun: &FunArena<CoreDX>,
    region: &RegionShape,
    arena: &mut TermArena,
) -> (forest: DomCtxForest) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires region.rpo_blocks.len() >= 1usize
    ensures dom_ctx_forest_linear(&forest)
{
    let dom = build_dom_tree(region);
    let n = dom.len();
    let rpo = region.rpo_blocks.as_slice();

    // Count in-region predecessors for each RPO node so branch/switch conditions attach strictly
    // when uniquely dominating the successor node.
    let mut pred_counts: Vec<usize> = Vec::filled(n, 0usize);
    for e in 0usize..region.dag_edges.len() {
        let (_, to_blk) = region.dag_edges[e];
        if let Option::Some(v) = find_rpo_index(rpo, to_blk) {
            pred_counts.update(v, |c| {
                *c = (*c).saturating_add(1usize);
            });
        }
    }

    let mut ctx_nodes: Vec<DomCtxNode> = Vec::with_capacity(n);
    let mut conjuncts: Vec<CtxConjunct> = Vec::new();
    let empty_lvls: [LevelId; 0] = [];

    for j in 0usize..n
        invariant ctx_nodes.len() == j
        invariant sum_added_conjuncts(ctx_nodes.view(), j as Nat) == conjuncts.view().len()
    {
        Steps::tick(1u64);
        let cur_blk_id = dom.nodes[j].block_id;
        let parent_rpo = dom.nodes[j].idom_rpo;
        let mut added_conjuncts: Vec<u32> = Vec::new();

        let mut def_body = match parent_rpo {
            Option::Some(p) => arena.const_term(ctx_nodes[p as usize].ctx_name_id, empty_lvls.as_slice()),
            Option::None => intern_kernel_const(arena, &["True"]),
        };

        if j == 0usize {
            match &region.loop_sig {
                Option::None => {
                    for ci in 0usize..fun.spec.contract.pre.len() {
                        let cl = &fun.spec.contract.pre[ci];
                        let prop_term = lower_core_expr_to_term(arena, cur_blk_id, &cl.expr, 64u32);
                        let cid = u32::truncate(conjuncts.len());
                        let label = match cl.name {
                            Option::Some(cn) => {
                                let mut nm = Name::str1("req");
                                nm.push_num(cn.raw());
                                Option::Some(nm)
                            }
                            Option::None => Option::None,
                        };
                        conjuncts.push(CtxConjunct {
                            conjunct_id: cid,
                            owner_rpo: 0u32,
                            label,
                            kind: CtxConjunctKind::EntryRequires,
                            core_expr: Option::Some(cl.expr.clone()),
                            prop_term,
                        });
                        added_conjuncts.push(cid);
                        def_body = mk_and_term(arena, def_body, prop_term);
                    }
                }
                Option::Some(lsig) => {
                    for ci in 0usize..lsig.written_invs.len() {
                        let cl = &lsig.written_invs[ci];
                        let prop_term = lower_core_expr_to_term(arena, cur_blk_id, &cl.expr, 64u32);
                        let cid = u32::truncate(conjuncts.len());
                        let label = match cl.name {
                            Option::Some(cn) => {
                                let mut nm = Name::str1("inv");
                                nm.push_num(cn.raw());
                                Option::Some(nm)
                            }
                            Option::None => Option::None,
                        };
                        conjuncts.push(CtxConjunct {
                            conjunct_id: cid,
                            owner_rpo: 0u32,
                            label,
                            kind: CtxConjunctKind::LoopInvariant,
                            core_expr: Option::Some(cl.expr.clone()),
                            prop_term,
                        });
                        added_conjuncts.push(cid);
                        def_body = mk_and_term(arena, def_body, prop_term);
                    }
                    for ci in 0usize..lsig.framed_clauses.len() {
                        let cl = &lsig.framed_clauses[ci];
                        let prop_term = lower_core_expr_to_term(arena, cur_blk_id, &cl.expr, 64u32);
                        let cid = u32::truncate(conjuncts.len());
                        let label = match cl.name {
                            Option::Some(cn) => {
                                let mut nm = Name::str1("frame");
                                nm.push_num(cn.raw());
                                Option::Some(nm)
                            }
                            Option::None => Option::None,
                        };
                        conjuncts.push(CtxConjunct {
                            conjunct_id: cid,
                            owner_rpo: 0u32,
                            label,
                            kind: CtxConjunctKind::FramedClause,
                            core_expr: Option::Some(cl.expr.clone()),
                            prop_term,
                        });
                        added_conjuncts.push(cid);
                        def_body = mk_and_term(arena, def_body, prop_term);
                    }
                }
            }
        } else if pred_counts[j] == 1usize {
            if let Option::Some(p) = parent_rpo {
                let p_blk_id = dom.nodes[p as usize].block_id;
                if let Option::Some(p_blk) = fun.block(p_blk_id) {
                    match &p_blk.term {
                        CoreTerm::Branch(cond, t_edge, f_edge) => {
                            if t_edge.to == cur_blk_id && f_edge.to != cur_blk_id {
                                let cond_t = lower_opnd_to_term(arena, p_blk_id, cond);
                                let true_t = intern_kernel_const(arena, &["Bool", "true"]);
                                let prop_term = mk_eq_term(arena, cond_t, true_t);
                                let cid = u32::truncate(conjuncts.len());
                                conjuncts.push(CtxConjunct {
                                    conjunct_id: cid,
                                    owner_rpo: u32::truncate(j),
                                    label: Option::None,
                                    kind: CtxConjunctKind::BranchTrue,
                                    core_expr: Option::None,
                                    prop_term,
                                });
                                added_conjuncts.push(cid);
                                def_body = mk_and_term(arena, def_body, prop_term);
                            } else if f_edge.to == cur_blk_id && t_edge.to != cur_blk_id {
                                let cond_t = lower_opnd_to_term(arena, p_blk_id, cond);
                                let false_t = intern_kernel_const(arena, &["Bool", "false"]);
                                let prop_term = mk_eq_term(arena, cond_t, false_t);
                                let cid = u32::truncate(conjuncts.len());
                                conjuncts.push(CtxConjunct {
                                    conjunct_id: cid,
                                    owner_rpo: u32::truncate(j),
                                    label: Option::None,
                                    kind: CtxConjunctKind::BranchFalse,
                                    core_expr: Option::None,
                                    prop_term,
                                });
                                added_conjuncts.push(cid);
                                def_body = mk_and_term(arena, def_body, prop_term);
                            }
                        }
                        CoreTerm::Switch(scrut, cases, def_edge) => {
                            let entries = cases.as_slice();
                            let mut matched_arm: Option<u64> = Option::None;
                            let mut match_count: usize = 0usize;
                            for ei in 0usize..entries.len() {
                                if entries[ei].1.to == cur_blk_id {
                                    matched_arm = Option::Some(entries[ei].0);
                                    match_count += 1usize;
                                }
                            }
                            if match_count == 1usize && def_edge.to != cur_blk_id {
                                if let Option::Some(arm_val) = matched_arm {
                                    let scrut_t = lower_opnd_to_term(arena, p_blk_id, scrut);
                                    let val_t = arena.nat_lit(arm_val);
                                    let prop_term = mk_eq_term(arena, scrut_t, val_t);
                                    let cid = u32::truncate(conjuncts.len());
                                    conjuncts.push(CtxConjunct {
                                        conjunct_id: cid,
                                        owner_rpo: u32::truncate(j),
                                        label: Option::None,
                                        kind: CtxConjunctKind::SwitchArm { arm_val },
                                        core_expr: Option::None,
                                        prop_term,
                                    });
                                    added_conjuncts.push(cid);
                                    def_body = mk_and_term(arena, def_body, prop_term);
                                }
                            } else if match_count == 0usize && def_edge.to == cur_blk_id {
                                let scrut_t = lower_opnd_to_term(arena, p_blk_id, scrut);
                                let mut prop_term = intern_kernel_const(arena, &["True"]);
                                for ei in 0usize..entries.len() {
                                    let arm_t = arena.nat_lit(entries[ei].0);
                                    let eq_t = mk_eq_term(arena, scrut_t, arm_t);
                                    let ne_t = mk_not_term(arena, eq_t);
                                    prop_term = mk_and_term(arena, prop_term, ne_t);
                                }
                                let cid = u32::truncate(conjuncts.len());
                                conjuncts.push(CtxConjunct {
                                    conjunct_id: cid,
                                    owner_rpo: u32::truncate(j),
                                    label: Option::None,
                                    kind: CtxConjunctKind::SwitchDefault,
                                    core_expr: Option::None,
                                    prop_term,
                                });
                                added_conjuncts.push(cid);
                                def_body = mk_and_term(arena, def_body, prop_term);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        let ctx_name = fun_name
            .child_str("ctx")
            .child_num(region.region_id as u64)
            .child_num(j as u64);
        let ctx_name_id = arena.intern_name(&ctx_name);
        ctx_nodes.push(DomCtxNode {
            rpo_idx: u32::truncate(j),
            ctx_name,
            ctx_name_id,
            parent_rpo,
            added_conjuncts,
            def_body,
        });
    }

    DomCtxForest {
        dom,
        ctx_nodes,
        conjuncts,
    }
}

/// Collects every `conjunct_id` active along the dominator chain from region entry to `site_rpo`.
pub fn collect_dom_conjuncts(
    forest: &DomCtxForest,
    site_rpo: u32,
) -> (ids: Vec<u32>) with Alloc + Steps
    requires dom_ctx_forest_linear(forest)
    requires (site_rpo as usize) < forest.dom.len()
    ensures ids.len() <= forest.conjuncts.len()
{
    Steps::tick(1u64);
    let chain = forest.dom.dom_chain(site_rpo);
    let mut ids: Vec<u32> = Vec::new();
    for ci in 0usize..chain.len() {
        let rpo = chain[ci] as usize;
        if rpo < forest.ctx_nodes.len() {
            let added = &forest.ctx_nodes[rpo].added_conjuncts;
            for ai in 0usize..added.len() {
                ids.push(added[ai]);
            }
        }
    }
    ids
}

// ---- Dominator Tree & Linear-Size Laws --------------------------------------------------------------

/// Every node in a well-formed `DomTree` dominates itself (reflexivity).
#[simp]
pub law dom_reflexive(nodes: Seq<DomNode>, n: Nat)
    requires dom_tree_wf(nodes) && n < nodes.len()
    ensures dominates_spec(nodes, n, n)
    by crush([dominates_spec]);

/// The region entry (`0`) dominates every block `n` in the region.
pub law entry_dominates_all(nodes: Seq<DomNode>, n: Nat)
    requires dom_tree_wf(nodes) && n < nodes.len()
    ensures dominates_spec(nodes, 0, n)
    decreases n
{
    if n == 0 {
        by crush([dominates_spec]);
    } else {
        match nodes.index_at(n).idom_rpo {
            Option::Some(p) => {
                entry_dominates_all(nodes, p as Nat);
                by crush([dominates_spec, dom_tree_wf]);
            }
            Option::None => {
                by crush([dom_tree_wf]);
            }
        }
    }
}

/// Every non-entry node's immediate dominator has strictly smaller RPO index.
pub law dom_parent_strictly_smaller(nodes: Seq<DomNode>, n: Nat, p: u32)
    requires dom_tree_wf(nodes) && 1 <= n && n < nodes.len()
    requires nodes.index_at(n).idom_rpo == Option::Some(p)
    ensures (p as Nat) < n
    by crush([dom_tree_wf]);
