//! Simulation, rewrite-rule, and instantiation witness exec mirrors (`ir/witness.tl`).
//!
//! Hand-written executable mirrors of `pcb/sim/rule.tl` (`SymOp`, `SymPat`, `Rule`),
//! `pcb/sim/witness.tl` (`Placement`, `Loc`, `HeadMap`, `CallMap`, `FactUse`, `RegionFacts`,
//! `LiveSet`, `WalkEntry`, `SimWitness`), `pcb/check.tl` (`Cites`), and `pcb/inst/inst.tl`
//! (`InlineSite`, `InstWitness`).
//!
//! Every mirror carries `#[derive(Quote)]` + `#[quote_of(pcb::..)]` matching the exact constructor
//! and field layout of its `pcb` ghost type so `derive/quote.tl` enforces shape fidelity and emits
//! Kernel literals (`Tree`, `Radix`, unnested `SymPats`, packed `Nat` bitsets).
//! `SimWitness` exposes `SimWitness::identity(f)` and `w.rule(pt, law_ref(..))` for concise
//! userland optimization and instruction-selection passes (`MulPow2`).

use crate::dialect::{
    Bin, BitSet, CmpRel, Dialect, ExtRef, FunId, OpKey, Pt, Radix, Sg, TokPrim, Tree, TyIx, W,
    tree_entries_sorted,
};
use crate::fun::{FunArena, Inst, NoTrap, Opnd, Term};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::reflect::LawRef;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;
use tactics_api::attrs::simp;

// ---- Symbolic Operations, Patterns, and Rewrite Rules (`pcb/sim/rule.tl` Mirrors) -------------------

/// Executable mirror of `pcb::sim::rule::SymOp` (symbolic operation vocabulary shared across dialects).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::sim::rule::SymOp)]
pub enum SymOp {
    /// Unsigned/signless binary word operation (`Bin`, `W`).
    Word(Bin, W),
    /// Signed-sensitive binary word operation (`Div`, `Rem`, `Shr` with `Sg`, `W`).
    WordSg(Bin, Sg, W),
    /// Machine-word comparison (`CmpRel`, `Sg`, `W`).
    Cmp(CmpRel, Sg, W),
    /// Lossless zero or sign extension (`Sg`, `w_from`, `w_to`).
    Conv(Sg, W, W),
    /// Bitwise truncation (`w_from`, `w_to`).
    Trunc(W, W),
    /// Checked narrowing (`sg_from`, `w_from`, `sg_to`, `w_to`).
    Narrow(Sg, W, Sg, W),
    /// Bitwise word complement at width `W`.
    BitNot(W),
    /// Boolean negation.
    BoolNot,
    /// Conditional value selection.
    Select,
    /// Non-destructive aggregate field read at field index `idx`.
    Field(u32),
    /// Linear aggregate field extraction at field index `idx`.
    Take(u32),
    /// Aggregate field update at field index `idx`.
    SetField(u32),
    /// Aggregate construction `(ty_ix, discr)`.
    Make(u32, u64),
    /// Aggregate discriminant read.
    Tag,
    /// Array splat of count `n`.
    ArrSplat(u32),
    /// Array/slice element indexing (`Index` / `IndexU`).
    Elem,
    /// Array element functional update (`Update` / `UpdateU`).
    ElemUpd,
    /// Array/slice length query.
    Len,
    /// Contiguous sub-slice extraction.
    SubSlice,
    /// Memory load at element type index `ty`.
    Load(u32),
    /// Memory store at element type index `ty`.
    Store(u32),
    /// Pointer offset arithmetic at element type index `ty`.
    PtrAdd(u32),
    /// Linear permission token primitive (`TokPrim`).
    TokOp(TokPrim),
    /// Slice view construction at element type index `ty`.
    SliceOf(u32),
    /// First-class function reference literal `FunId`.
    FnRef(FunId),
    /// Userland `#[ext_op(def)]` extension operation identified by `OpKey`.
    Ext(OpKey),
}

/// Executable mirror of `pcb::sim::rule::SymPat`.
///
/// `Vec<SymPat>` in `SymPat::Op` quotes directly to unnested `pcb::sim::rule::SymPats` (`Nil`/`Cons`)
/// literals so `numNested == 0` holds in the kernel.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::sim::rule::SymPat)]
pub enum SymPat {
    /// Pattern variable index `i` looked up in the valuation radix map.
    Var(u32),
    /// Masked constant literal `c`.
    Lit(u64),
    /// Symbolic operation applied to pattern arguments.
    Op(SymOp, Vec<SymPat>),
    /// Named ghost constant calculation `Calc(ext_ref, var_indices)`.
    Calc(ExtRef, Vec<u32>),
}

impl Drop for SymPat {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            SymPat::Op(_, args) => {
                let _ = args;
            }
            SymPat::Calc(_, vars) => {
                let _ = vars;
            }
            _ => {}
        }
    }
}

/// Executable mirror of `pcb::sim::rule::Rule`.
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::sim::rule::Rule)]
pub struct Rule {
    /// Left-hand source pattern.
    pub lhs: SymPat,
    /// Right-hand rewritten or selected target pattern.
    pub rhs: SymPat,
    /// Optional ghost side-condition predicate reference (`Option::None` for unconditional rules).
    pub side: Option<ExtRef>,
}

impl Drop for Rule {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Rule { lhs, rhs, side: _ } = self;
        let _ = (lhs, rhs);
    }
}

impl Rule {
    /// Constructs a `Rule` literal from `(lhs, rhs, side)`.
    pub fn new(lhs: SymPat, rhs: SymPat, side: Option<ExtRef>) -> (r: Rule)
        ensures r.lhs == lhs && r.rhs == rhs && r.side == side
    {
        Rule { lhs, rhs, side }
    }

    /// Resolves a `#[rule] law` reference produced by `law_ref(path)` into its elaborated `Rule`
    /// literal for inline citation inside `SimWitness.walk`.
    pub fn from_law_ref(law_ref: LawRef) -> (r: Rule) with Alloc
        ensures true
    {
        let ext = ExtRef::from_raw(law_ref.sym_id());
        Rule {
            lhs: SymPat::Calc(ext, Vec::new()),
            rhs: SymPat::Calc(ext, Vec::new()),
            side: Option::Some(ext),
        }
    }
}

// ---- Simulation Witness Exec Mirrors (`pcb/sim/witness.tl`, `pcb/check.tl`) -------------------------

/// Executable mirror of `pcb::sim::witness::Placement` (target value storage placement).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::sim::witness::Placement)]
pub enum Placement {
    /// SSA / closed-block local slot index.
    Slot(u32),
    /// Physical or virtual machine register index.
    Reg(u32),
    /// Stack frame slot `(byte_offset, byte_size)`.
    Frame(u32, u32),
    /// Fat-pointer slice placement `(ptr_placement, len_placement)`.
    Slice(u32, u32),
    /// Linear token memory region bit index.
    Region(u32),
    /// Ghost token erased at runtime.
    Erased,
}

/// Executable mirror of `pcb::sim::witness::Loc` (source DAG node paired with target `Placement`).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::sim::witness::Loc)]
pub struct Loc {
    /// Source symbolic DAG node identifier within the corresponding source block.
    pub src_node: u32,
    /// Target storage placement of this value.
    pub placement: Placement,
}

impl Loc {
    /// Constructs a `Loc` pairing `src_node` with `placement`.
    pub open(pub) fn new(src_node: u32, placement: Placement) -> (loc: Loc)
        ensures loc.src_node == src_node && loc.placement == placement
    {
        Loc { src_node, placement }
    }
}

/// Executable mirror of `pcb::sim::witness::HeadMap` (per-target-block mapping to its source head).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::sim::witness::HeadMap)]
pub struct HeadMap {
    /// Corresponding source block ID in `fa.blocks`.
    pub src_blk: u32,
    /// Source parameter node IDs corresponding positionally to the target block's parameters.
    pub param_nodes: Vec<u32>,
    /// Target storage placements of the target block's parameters.
    pub param_locs: Vec<Loc>,
    /// Whether this block belongs to the cycle-breaking cut set enforced for forward progress.
    pub is_cut: bool,
    /// Whether this block uses zero-`putDepth` lockstep block certification (`Pcb.HeadMap.lockstep`).
    pub lockstep: bool,
}

impl Drop for HeadMap {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let HeadMap { src_blk: _, param_nodes, param_locs, is_cut: _, lockstep: _ } = self;
        let _ = (param_nodes, param_locs);
    }
}

/// Executable mirror of `pcb::sim::witness::CallMap` (target call point to source call correspondence).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::sim::witness::CallMap)]
pub struct CallMap {
    /// Program point `(blk, at)` of the call instruction in the target function.
    pub tgt_pt: Pt,
    /// Block ID of the corresponding source call instruction.
    pub src_blk: u32,
    /// Instruction index of the corresponding source call instruction.
    pub src_at: u32,
    /// Locations of the call arguments at the target call point.
    pub arg_locs: Vec<Loc>,
    /// Locations of the call return values after the target call point.
    pub ret_locs: Vec<Loc>,
    /// Packed bitset of caller-preserved live registers/slots across the call.
    pub saved_set: BitSet,
}

impl Drop for CallMap {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CallMap { tgt_pt: _, src_blk: _, src_at: _, arg_locs, ret_locs, saved_set } = self;
        let _ = (arg_locs, ret_locs, saved_set);
    }
}

/// Executable mirror of `pcb::sim::witness::FactUse` (cited `NoTrap` safety fact in walk order).
#[derive(Copy, Clone, Eq, Ord, Hash, Quote)]
#[quote_of(pcb::sim::witness::FactUse)]
pub struct FactUse {
    /// Program point in the target function where the unchecked op sits.
    pub tgt_pt: Pt,
    /// Program point in the source function whose check is dropped.
    pub src_pt: Pt,
    /// Numbered site ID in `fa.sites` certified by `NoTrap`.
    pub site: u32,
}

impl FactUse {
    /// Constructs a `FactUse` linking `tgt_pt` and `src_pt` to numbered site `site`.
    pub open(pub) fn new(tgt_pt: Pt, src_pt: Pt, site: u32) -> (fu: FactUse)
        ensures fu.tgt_pt == tgt_pt && fu.src_pt == src_pt && fu.site == site
    {
        FactUse { tgt_pt, src_pt, site }
    }
}

/// Executable mirror of `pcb::sim::witness::RegionFacts` (Core->MIR packed token-region facts).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::sim::witness::RegionFacts)]
pub struct RegionFacts {
    /// Packed bitset of valid memory region facts at block entry.
    pub entry_mask: BitSet,
    /// Packed kill masks consumed sequentially by stores inside the block.
    pub store_kills: Vec<BitSet>,
}

impl Drop for RegionFacts {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RegionFacts { entry_mask, store_kills } = self;
        let _ = (entry_mask, store_kills);
    }
}

/// Executable mirror of `pcb::sim::witness::LiveSet` (per-block packed backward post-fixpoint liveness).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::sim::witness::LiveSet)]
pub struct LiveSet {
    /// Packed bitset of slots/registers live on block entry.
    pub live_in: BitSet,
    /// Packed bitset of slots/registers live on block exit.
    pub live_out: BitSet,
    /// Optional per-instruction live-out bitsets in block order.
    pub inst_live_out: Vec<BitSet>,
}

impl Drop for LiveSet {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LiveSet { live_in, live_out, inst_live_out } = self;
        let _ = (live_in, live_out, inst_live_out);
    }
}

/// Executable mirror of `pcb::sim::witness::WalkEntry` (one value-numbered target instruction entry).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::sim::witness::WalkEntry)]
pub struct WalkEntry {
    /// Symbolic reading `SymOp` of the target instruction.
    pub op: SymOp,
    /// Source symbolic DAG node IDs of the instruction's operands.
    pub args: Vec<u32>,
    /// Source node ID and target placement of the instruction's output.
    pub loc: Loc,
    /// Optional inline symbolic rewrite rule justified by `rule_valid`.
    pub rule: Option<Rule>,
}

impl Drop for WalkEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let WalkEntry { op: _, args, loc: _, rule } = self;
        let _ = (args, rule);
    }
}

/// Executable mirror of `pcb::check::Cites` (cited `FactUse`s and `Rule`s of a witness).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::check::Cites)]
pub struct Cites {
    /// Cited site-safety `FactUse` records in witness walk order.
    pub facts: Vec<FactUse>,
    /// Cited symbolic rewrite `Rule` records.
    pub rules: Vec<Rule>,
}

impl Drop for Cites {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Cites { facts, rules } = self;
        let _ = (facts, rules);
    }
}

/// Executable mirror of `pcb::sim::witness::SimWitness`.
///
/// Field layout matches `pcb::sim::witness::SimWitness` 1-to-1 in exact order so `#[derive(Quote)]`
/// verifies shape fidelity and emits balanced `Tree`, 16-way `Radix`, and packed `Nat` literals.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::sim::witness::SimWitness)]
pub struct SimWitness {
    /// Per target block: its source head block, parameter node map, cut-set bit, and lockstep flag.
    pub heads: Tree<u32, HeadMap>,
    /// Packed target call point `pt.pack()` mapped to its source `CallMap`.
    pub calls: Tree<u64, CallMap>,
    /// Target instruction entries in block-walk order, consumed sequentially by `sim_check_fun`.
    pub walk: Vec<WalkEntry>,
    /// Cited `FactUse` records in walk order for elided runtime checks.
    pub facts: Vec<FactUse>,
    /// Core->MIR per-block packed token-region facts and store kill masks.
    pub regions: Radix<RegionFacts>,
    /// Per-block packed liveness sets checked to be a backward post-fixpoint.
    pub live: Radix<LiveSet>,
}

impl Drop for SimWitness {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SimWitness { heads, calls, walk, facts, regions, live } = self;
        let _ = (heads, calls, walk, facts, regions, live);
    }
}

impl SimWitness {
    /// Constructs an empty `SimWitness` without allocating.
    pub fn empty() -> (w: SimWitness)
        ensures w.walk_len() == 0usize && w.fact_count() == 0usize
    {
        SimWitness {
            heads: Tree::new(),
            calls: Tree::new(),
            walk: Vec::new(),
            facts: Vec::new(),
            regions: Radix::new(),
            live: Radix::new(),
        }
    }

    /// Constructs the identity `SimWitness` for `f`: every block maps to itself, every instruction
    /// maps to its own source node in walk order, and every call maps to itself
    /// (`let mut w = SimWitness::identity(f);`).
    pub fn identity<D: Dialect>(f: &FunArena<D>) -> (w: SimWitness) with Alloc
        requires tree_entries_sorted(f.blocks.view())
        ensures tree_entries_sorted(w.heads.view())
        ensures tree_entries_sorted(w.calls.view())
        ensures w.heads.len() == f.block_count()
        ensures w.fact_count() == 0usize
    {
        let blocks = f.blocks.as_slice();
        let mut head_entries: Vec<(u32, HeadMap)> = Vec::with_capacity(blocks.len());
        let mut call_entries: Vec<(u64, CallMap)> = Vec::new();
        let mut walk: Vec<WalkEntry> = Vec::new();
        let mut live_slots: Vec<LiveSet> = Vec::with_capacity(blocks.len());

        for bi in 0usize..blocks.len()
            invariant head_entries.len() == bi
            invariant forall i in 0usize..bi { head_entries[i].0 == blocks[i].0 }
            invariant tree_entries_sorted(call_entries.view())
        {
            let blk_id = blocks[bi].0;
            let blk = &blocks[bi].1;
            let is_cut = has_back_edge_to(blocks, blk_id);

            let raw_param_len = blk.params.len();
            let param_len = if raw_param_len <= (u32::MAX as usize) {
                raw_param_len
            } else {
                u32::MAX as usize
            };
            let param_count = u32::narrow(param_len);

            let mut param_nodes: Vec<u32> = Vec::with_capacity(param_len);
            let mut param_locs: Vec<Loc> = Vec::with_capacity(param_len);
            let mut live_in = BitSet::empty();
            for p in 0usize..param_len
                invariant param_nodes.len() == p && param_locs.len() == p
            {
                let pid = u32::narrow(p);
                param_nodes.push(pid);
                param_locs.push(Loc::new(pid, Placement::Slot(pid)));
                live_in.set(pid);
            }

            head_entries.push((
                blk_id,
                HeadMap {
                    src_blk: blk_id,
                    param_nodes,
                    param_locs,
                    is_cut,
                    lockstep: true,
                },
            ));

            let body = blk.body.as_slice();
            let body_limit = if body.len() <= (u32::MAX as usize) {
                body.len()
            } else {
                u32::MAX as usize
            };
            let mut inst_live_out: Vec<BitSet> = Vec::with_capacity(body_limit);
            let mut cur_live = live_in.clone();
            let mut next_node = param_count;

            for at_idx in 0usize..body_limit
                invariant inst_live_out.len() == at_idx
                invariant tree_entries_sorted(call_entries.view())
            {
                let at_u32 = u32::narrow(at_idx);
                let inst = &body[at_idx].0;
                let res_count = body[at_idx].1.len();

                let args_slice = inst.args_slice();
                let mut arg_nodes: Vec<u32> = Vec::with_capacity(args_slice.len());
                let mut arg_locs: Vec<Loc> = Vec::with_capacity(args_slice.len());
                for ai in 0usize..args_slice.len()
                    invariant arg_nodes.len() == ai && arg_locs.len() == ai
                {
                    let node_id = opnd_to_src_node(&args_slice[ai], param_count);
                    arg_nodes.push(node_id);
                    arg_locs.push(Loc::new(node_id, Placement::Slot(node_id)));
                }

                let first_out = next_node;
                let mut ret_locs: Vec<Loc> = Vec::with_capacity(res_count);
                for ri in 0usize..res_count
                    invariant ret_locs.len() == ri
                {
                    let out_id = next_node;
                    ret_locs.push(Loc::new(out_id, Placement::Slot(out_id)));
                    cur_live.set(out_id);
                    next_node = next_node.wrapping_add(1u32);
                }

                if inst.is_call() {
                    let pt = Pt::new(blk_id, at_u32);
                    let key = pt.pack();
                    let can_append = match call_entries.last() {
                        Option::Some(last) => last.0 < key,
                        Option::None => true,
                    };
                    if can_append {
                        call_entries.push((
                            key,
                            CallMap {
                                tgt_pt: pt,
                                src_blk: blk_id,
                                src_at: at_u32,
                                arg_locs,
                                ret_locs,
                                saved_set: cur_live.clone(),
                            },
                        ));
                    }
                }

                walk.push(WalkEntry {
                    op: SymOp::Select,
                    args: arg_nodes,
                    loc: Loc::new(first_out, Placement::Slot(first_out)),
                    rule: Option::None,
                });
                inst_live_out.push(cur_live.clone());
            }

            live_slots.push(LiveSet {
                live_in,
                live_out: cur_live,
                inst_live_out,
            });
        }

        SimWitness {
            heads: Tree::from_sorted(head_entries),
            calls: Tree::from_sorted(call_entries),
            walk,
            facts: Vec::new(),
            regions: Radix::new(),
            live: Radix::from_vec(live_slots),
        }
    }

    /// Attaches a `#[rule] law` citation (`law_ref(path)`) to the walk entry corresponding to
    /// rewritten instruction `pt` (`w.rule(pt, law_ref(std::num::mul_pow2_is_shl));`).
    pub fn rule(&mut self, pt: Pt, law_ref: LawRef) with Alloc
        ensures self.walk_len() == old(self).walk_len()
    {
        let r = Rule::from_law_ref(law_ref);
        self.set_rule_literal(pt, r);
    }

    /// Attaches an explicit `Rule` literal to the walk entry corresponding to target instruction `pt`.
    pub fn set_rule_literal(&mut self, pt: Pt, rule: Rule) with Alloc
        ensures self.walk_len() == old(self).walk_len()
    {
        let heads = self.heads.as_slice();
        let live_slots = self.live.as_slice();
        if heads.len() == live_slots.len() && heads.len() > 0usize {
            let mut offset: usize = 0usize;
            for bi in 0usize..heads.len()
                invariant bi <= heads.len()
            {
                let blk_insts = live_slots[bi].inst_live_out.len();
                if heads[bi].0 == pt.blk {
                    let at_idx = pt.at as usize;
                    if at_idx < blk_insts {
                        match offset.checked_add(at_idx) {
                            Option::Some(walk_idx) => {
                                if walk_idx < self.walk.len() {
                                    self.walk.update(walk_idx, |entry| {
                                        entry.rule = Option::Some(rule);
                                    });
                                    return;
                                }
                            }
                            Option::None => {}
                        }
                    }
                    let _ = rule;
                    return;
                }
                offset = match offset.checked_add(blk_insts) {
                    Option::Some(next) => next,
                    Option::None => usize::MAX,
                };
            }
            let _ = rule;
            return;
        }
        let fallback_idx = pt.at as usize;
        if fallback_idx < self.walk.len() {
            self.walk.update(fallback_idx, |entry| {
                entry.rule = Option::Some(rule);
            });
        } else {
            let _ = rule;
        }
    }

    /// Appends a cited `FactUse` record in walk order for an elided runtime check.
    pub fn cite_fact(&mut self, fact: FactUse) with Alloc
        ensures self.fact_count() == old(self).fact_count() + 1usize
    {
        self.facts.push(fact);
    }

    /// Records a target-to-source `CallMap` keyed by `call.tgt_pt.pack()` in `self.calls`.
    pub fn record_call(&mut self, call: CallMap) -> (prev: Option<CallMap>) with Alloc
        requires tree_entries_sorted(self.calls.view())
        ensures tree_entries_sorted(self.calls.view())
    {
        let key = call.tgt_pt.pack();
        self.calls.insert(key, call)
    }

    /// Sets the `HeadMap` for target block `tgt_blk` in `self.heads`.
    pub fn set_head(&mut self, tgt_blk: u32, head: HeadMap) -> (prev: Option<HeadMap>) with Alloc
        requires tree_entries_sorted(self.heads.view())
        ensures tree_entries_sorted(self.heads.view())
    {
        self.heads.insert(tgt_blk, head)
    }

    /// Appends per-block `RegionFacts` into `self.regions`, returning its dense block index.
    pub fn push_regions(&mut self, rf: RegionFacts) -> (idx: usize) with Alloc
        ensures idx == old(self).regions.len()
        ensures self.regions.len() == old(self).regions.len() + 1usize
    {
        self.regions.push(rf)
    }

    /// Appends per-block backward post-fixpoint `LiveSet` into `self.live`, returning its dense index.
    pub fn push_live(&mut self, ls: LiveSet) -> (idx: usize) with Alloc
        ensures idx == old(self).live.len()
        ensures self.live.len() == old(self).live.len() + 1usize
    {
        self.live.push(ls)
    }

    /// Number of instruction walk entries in `self.walk`.
    pub fn walk_len(&self) -> (n: usize)
        ensures n == self.walk.len()
    {
        self.walk.len()
    }

    /// Number of cited `FactUse` records in `self.facts`.
    pub fn fact_count(&self) -> (n: usize)
        ensures n == self.facts.len()
    {
        self.facts.len()
    }

    /// Extracts the `Cites` summary (`facts` plus all inline `Rule`s in `self.walk`).
    pub fn cites(&self) -> (c: Cites) with Alloc
        ensures c.facts.len() == self.fact_count()
    {
        let src_facts = self.facts.as_slice();
        let mut facts: Vec<FactUse> = Vec::with_capacity(src_facts.len());
        for i in 0usize..src_facts.len()
            invariant facts.len() == i
        {
            facts.push(src_facts[i].copy());
        }
        let walk = self.walk.as_slice();
        let mut rules: Vec<Rule> = Vec::new();
        for i in 0usize..walk.len()
            invariant i <= walk.len()
        {
            match &walk[i].rule {
                Option::Some(r) => rules.push(r.clone()),
                Option::None => {}
            }
        }
        Cites { facts, rules }
    }

    /// Attempts untrusted witness composition of `self` followed by `next` across two consecutive
    /// `Sim` passes, returning `Option::None` if the pass manager must fall back
    /// to certifying the passes separately.
    pub fn compose(&self, next: &SimWitness) -> (composed: Option<SimWitness>) with Alloc
        ensures true
    {
        if !tree_is_sorted_u32(&self.heads)
            || !tree_is_sorted_u64(&self.calls)
            || !tree_is_sorted_u32(&next.heads)
            || !tree_is_sorted_u64(&next.calls)
        {
            return Option::None;
        }

        // 1. Chain target head maps through `self.heads`.
        let next_heads = next.heads.as_slice();
        let mut head_entries: Vec<(u32, HeadMap)> = Vec::with_capacity(next_heads.len());
        for i in 0usize..next_heads.len()
            invariant head_entries.len() == i
            invariant forall k in 0usize..i { head_entries[k].0 == next_heads[k].0 }
        {
            let tgt_blk = next_heads[i].0;
            let nh = &next_heads[i].1;
            let Option::Some(mh) = self.heads.get(&nh.src_blk) else {
                return Option::None;
            };
            let mut param_nodes: Vec<u32> = Vec::with_capacity(nh.param_nodes.len());
            for pi in 0usize..nh.param_nodes.len()
                invariant param_nodes.len() == pi
            {
                let mid_node = nh.param_nodes[pi] as usize;
                let Option::Some(src_node) = mh.param_nodes.get(mid_node) else {
                    return Option::None;
                };
                param_nodes.push(*src_node);
            }
            let mut param_locs: Vec<Loc> = Vec::with_capacity(nh.param_locs.len());
            for li in 0usize..nh.param_locs.len()
                invariant param_locs.len() == li
            {
                let nl = nh.param_locs[li];
                let Option::Some(src_node) = mh.param_nodes.get(nl.src_node as usize) else {
                    return Option::None;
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

        // 2. Chain target call maps through `self.calls`.
        let next_calls = next.calls.as_slice();
        let mut call_entries: Vec<(u64, CallMap)> = Vec::with_capacity(next_calls.len());
        for i in 0usize..next_calls.len()
            invariant call_entries.len() == i
            invariant forall k in 0usize..i { call_entries[k].0 == next_calls[k].0 }
        {
            let packed_pt = next_calls[i].0;
            let nc = &next_calls[i].1;
            let mid_key = Pt::new(nc.src_blk, nc.src_at).pack();
            let Option::Some(mc) = self.calls.get(&mid_key) else {
                return Option::None;
            };
            if nc.arg_locs.len() != mc.arg_locs.len() || nc.ret_locs.len() != mc.ret_locs.len() {
                return Option::None;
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

        // 3. Compose walk entries when 1-to-1 or when `self.walk` is empty.
        let mut walk: Vec<WalkEntry> = Vec::new();
        if self.walk.len() == next.walk.len() {
            for i in 0usize..next.walk.len()
                invariant walk.len() == i
            {
                let a = &self.walk[i];
                let b = &next.walk[i];
                if a.rule.is_some() && b.rule.is_some() {
                    return Option::None;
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
        } else if self.walk.len() == 0usize {
            walk = next.walk.clone();
        } else {
            return Option::None;
        }

        // 4. Merge cited safety facts.
        let mut facts: Vec<FactUse> = Vec::with_capacity(self.facts.len());
        for i in 0usize..self.facts.len()
            invariant facts.len() == i
        {
            facts.push(self.facts[i].copy());
        }
        for i in 0usize..next.facts.len()
            invariant i <= next.facts.len()
        {
            let fu = next.facts[i];
            let Option::Some(mh) = self.heads.get(&fu.src_pt.blk) else {
                return Option::None;
            };
            facts.push(FactUse::new(
                fu.tgt_pt,
                Pt::new(mh.src_blk, fu.src_pt.at),
                fu.site,
            ));
        }

        // 5. Merge region facts (reject incompatible non-empty kills) and preserve target liveness.
        let regions = if next.regions.is_empty() {
            self.regions.clone()
        } else if self.regions.is_empty() {
            next.regions.clone()
        } else if self.regions.len() == next.regions.len() {
            let mut merged_regions: Vec<RegionFacts> = Vec::with_capacity(self.regions.len());
            for i in 0usize..self.regions.len()
                invariant merged_regions.len() == i
            {
                let ra = &self.regions.slots[i];
                let rb = &next.regions.slots[i];
                if !ra.store_kills.is_empty() && !rb.store_kills.is_empty() {
                    return Option::None;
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
            return Option::None;
        };

        Option::Some(SimWitness {
            heads: Tree::from_sorted(head_entries),
            calls: Tree::from_sorted(call_entries),
            walk,
            facts,
            regions,
            live: next.live.clone(),
        })
    }
}

// ---- Instantiation & Affine-Inlining Witness Mirrors (`pcb/inst/inst.tl`) ---------------------------

/// Executable mirror of `pcb::inst::inst::InlineSite` (witness record for one inlined direct call).
#[derive(Clone, Eq, Quote)]
#[quote_of(pcb::inst::inst::InlineSite)]
pub struct InlineSite {
    /// Caller block ID containing the inlined direct call.
    pub src_blk: u32,
    /// Instruction index inside `src_blk` where the call occurs.
    pub src_at: u32,
    /// Inlined callee function identifier.
    pub callee_id: FunId,
    /// Affine block-ID offset applied to callee blocks (`cb |-> blk_off + cb`).
    pub blk_off: u32,
    /// Affine value-slot offset applied to callee parameters (`Param k |-> Param (val_off + k)`).
    pub val_off: u32,
    /// Continuation block receiving `passthrough ++ call_res` when the inlined callee returns.
    pub cont_blk: u32,
    /// Affine trap-site offset applied to callee trap sites (`cs |-> site_off + cs`).
    pub site_off: u32,
    /// Substituted parameter types of the inlined callee.
    pub callee_params: Radix<TyIx>,
    /// Substituted local value types of the inlined callee.
    pub callee_tys: Radix<TyIx>,
    /// Packed bitset of already-consumed linear caller slots `< val_off`.
    pub dead_mask: BitSet,
}

impl Drop for InlineSite {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InlineSite {
            src_blk: _,
            src_at: _,
            callee_id: _,
            blk_off: _,
            val_off: _,
            cont_blk: _,
            site_off: _,
            callee_params,
            callee_tys,
            dead_mask,
        } = self;
        let _ = (callee_params, callee_tys, dead_mask);
    }
}

/// Executable mirror of `pcb::inst::inst::InstWitness`.
///
/// Field layout matches `pcb::inst::inst::InstWitness` 1-to-1 in exact order (`ty_map`, `param_map`,
/// `dict_specs`, `inlines`, `callee_facts`, `site_origins`).
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::inst::inst::InstWitness)]
pub struct InstWitness {
    /// Mapping from source `TyIx` indices into target `TyIx` indices.
    pub ty_map: Radix<TyIx>,
    /// Mapping from generic type parameter indices into instantiated target `TyIx` indices.
    pub param_map: Radix<TyIx>,
    /// `CallInd` dictionary specializations keyed by site/instruction index.
    pub dict_specs: Tree<u32, FunId>,
    /// Sequential direct-call inlining witnesses applied to this function.
    pub inlines: Vec<InlineSite>,
    /// Cited callee `NoTrap` facts required by inlined callee bodies.
    pub callee_facts: Vec<NoTrap>,
    /// Producer-emitted map from target trap sites to source `(fun, site)` origins.
    pub site_origins: Tree<u32, NoTrap>,
}

impl Drop for InstWitness {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let InstWitness { ty_map, param_map, dict_specs, inlines, callee_facts, site_origins } = self;
        let _ = (ty_map, param_map, dict_specs, inlines, callee_facts, site_origins);
    }
}

impl InstWitness {
    /// Constructs an empty `InstWitness` without allocating.
    pub fn empty() -> (w: InstWitness)
        ensures w.inline_count() == 0usize && w.callee_fact_count() == 0usize
    {
        InstWitness {
            ty_map: Radix::new(),
            param_map: Radix::new(),
            dict_specs: Tree::new(),
            inlines: Vec::new(),
            callee_facts: Vec::new(),
            site_origins: Tree::new(),
        }
    }

    /// Number of direct-call inlining records in `self.inlines`.
    pub fn inline_count(&self) -> (n: usize)
        ensures n == self.inlines.len()
    {
        self.inlines.len()
    }

    /// Number of cited callee `NoTrap` facts in `self.callee_facts`.
    pub fn callee_fact_count(&self) -> (n: usize)
        ensures n == self.callee_facts.len()
    {
        self.callee_facts.len()
    }

    /// Records a `CallInd` dictionary specialization `site_key -> callee` in `self.dict_specs`.
    pub fn add_dict_spec(&mut self, site_key: u32, callee: FunId) -> (prev: Option<FunId>)
        with Alloc
        requires tree_entries_sorted(self.dict_specs.view())
        ensures tree_entries_sorted(self.dict_specs.view())
        ensures self.dict_specs.contains_key(&site_key)
    {
        self.dict_specs.insert(site_key, callee)
    }

    /// Appends one affine direct-call inlining witness to `self.inlines`.
    pub fn add_inline(&mut self, site: InlineSite) with Alloc
        ensures self.inline_count() == old(self).inline_count() + 1usize
    {
        self.inlines.push(site);
    }

    /// Appends one cited callee `NoTrap` fact to `self.callee_facts`.
    pub fn cite_callee_fact(&mut self, fact: NoTrap) with Alloc
        ensures self.callee_fact_count() == old(self).callee_fact_count() + 1usize
    {
        self.callee_facts.push(fact);
    }

    /// Records the origin `(orig_fun, orig_site)` of target trap site `tgt_site` in `self.site_origins`.
    pub fn record_site_origin(&mut self, tgt_site: u32, origin: NoTrap) -> (prev: Option<NoTrap>)
        with Alloc
        requires tree_entries_sorted(self.site_origins.view())
        ensures tree_entries_sorted(self.site_origins.view())
        ensures self.site_origins.contains_key(&tgt_site)
    {
        self.site_origins.insert(tgt_site, origin)
    }
}

// ---- Private Witness Helpers ------------------------------------------------------------------------

/// Maps an operand `opnd` within a block with `param_count` parameters to its local source DAG node ID.
fn opnd_to_src_node<D: Dialect>(opnd: &Opnd<D>, param_count: u32) -> u32 {
    match opnd {
        Opnd::Param(k) => *k,
        Opnd::Res(k) => param_count.wrapping_add(*k),
        Opnd::Lit(_) => 0u32,
    }
}

/// Whether any block with `src_id >= target_blk` has an outgoing edge to `target_blk` (cycle-breaking cut).
fn has_back_edge_to<D: Dialect>(blocks: &[(u32, crate::fun::Block<D>)], target_blk: u32) -> bool {
    for i in 0usize..blocks.len()
        invariant i <= blocks.len()
    {
        if blocks[i].0 >= target_blk {
            match &blocks[i].1.term {
                Term::Jump(e) => {
                    if e.to == target_blk {
                        return true;
                    }
                }
                Term::Branch(_, t, f_edge) => {
                    if t.to == target_blk || f_edge.to == target_blk {
                        return true;
                    }
                }
                Term::Switch(_, cases, def) => {
                    if def.to == target_blk {
                        return true;
                    }
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len()
                        invariant ci <= cs.len()
                    {
                        if cs[ci].1.to == target_blk {
                            return true;
                        }
                    }
                }
                Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => {}
            }
        }
    }
    false
}

/// Checks whether a `Tree<u32, V>` has strictly ascending keys.
fn tree_is_sorted_u32<V>(t: &Tree<u32, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let entries = t.as_slice();
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a in 0usize..i, b in (a + 1usize)..i { entries[a].0 < entries[b].0 }
    {
        if !(entries[i - 1usize].0 < entries[i].0) {
            return false;
        }
    }
    true
}

/// Checks whether a `Tree<u64, V>` has strictly ascending keys.
fn tree_is_sorted_u64<V>(t: &Tree<u64, V>) -> (ok: bool)
    ensures ok <==> tree_entries_sorted(t.view())
{
    let entries = t.as_slice();
    if entries.len() <= 1usize {
        return true;
    }
    for i in 1usize..entries.len()
        invariant forall a in 0usize..i, b in (a + 1usize)..i { entries[a].0 < entries[b].0 }
    {
        if !(entries[i - 1usize].0 < entries[i].0) {
            return false;
        }
    }
    true
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `SimWitness::empty()` has zero walk entries and zero cited facts.
#[simp]
pub law sim_witness_empty_zero()
    ensures SimWitness::empty().walk_len() == 0usize && SimWitness::empty().fact_count() == 0usize
    by crush([SimWitness::empty::ensures()]);

/// `InstWitness::empty()` has zero inlines and zero cited callee facts.
#[simp]
pub law inst_witness_empty_zero()
    ensures InstWitness::empty().inline_count() == 0usize
        && InstWitness::empty().callee_fact_count() == 0usize
    by crush([InstWitness::empty::ensures()]);
