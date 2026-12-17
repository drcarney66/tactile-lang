//! Loop-head cutting, callable `f::'label` signatures, join-point placement, 4 partiality shapes,
//! SCC decomposition, and `main::model` shaping (`compiler/model/shape.tl`).
//!
//! Prepares Core₀ (`ir::fun::FunArena<CoreDX>`, `ir::prog::ProgArena<CoreDX>`) for linear-size,
//! readable proof-model emission and obligation construction:
//! - Cuts every function at its loop heads (`FunSpec.heads`) into acyclic **regions** (`RegionShape`).
//! - Computes deterministic callable `f::'label(fn_params, old_snapshots, live_loop_locals)`
//!   signatures for labelled loops (`find::'search`, nested `f::'outer::'inner`) and display-only
//!   nesting-path names (`find::'1`, refused in source syntax with a fix-it to label the loop).
//! - Classifies every non-head block inside a region: single-predecessor blocks inline directly
//!   into their predecessor (`JoinKind::SinglePredInline`), while multi-predecessor joins become
//!   `let`-bound local functions (`JoinKind::MultiPredLetBind`) to prevent exponential re-folding.
//! - Places loop exits in the `else` branch of the head test so the negated loop condition remains
//!   in scope.
//! - Selects the exact 4-row partiality model shape (`Total`, `TrapOnly`, `DivOnly`, `DivTrap`)
//!   and SCC `Nat.rec` recursor shape (never `WellFounded.fix`), plus `main::model` for `fn main`.

use compiler::front::hir::{
    HirArena, HirItemId, HirItemKind, HirLocalId, HirLoopId, HirTyId, HirType, IntKind,
};
use door::types::{FunId, SourceSpan};
use ir::dialect::{CoreDX, Tree, TyIx, TyShape, W, tree_entries_sorted};
use ir::fun::{
    Block, Callee, Clause, CoreExpr, FunArena, HeadSpec, Inst, Row, Term as CoreTerm,
};
use ir::prog::ProgArena;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::names::Name;

// ---- Four Partiality Model Shapes -------------------------------------------------------------------

/// Exact 4-row partiality model type classification:
/// - `Total`: `X -> T`
/// - `TrapOnly`: `X -> Outcome<T>`
/// - `DivOnly`: `Nat -> X -> Option<T>`
/// - `DivTrap`: `Nat -> X -> Option<Outcome<T>>`
pub enum PartialityKind {
    /// Neither `div` nor `trap`: total, trap-free model `X -> T`.
    Total,
    /// `with trap` (non-`div`): model `X -> Outcome<T>`, keeping trap branches at checked sites.
    TrapOnly,
    /// `with div` (trap-free): fuel-indexed model `Nat -> X -> Option<T>`.
    DivOnly,
    /// `with div + trap`: fuel-indexed trapping model `Nat -> X -> Option<Outcome<T>>`.
    DivTrap,
}

impl PartialityKind {
    /// Canonical discriminant tag (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            PartialityKind::Total => 0u8,
            PartialityKind::TrapOnly => 1u8,
            PartialityKind::DivOnly => 2u8,
            PartialityKind::DivTrap => 3u8,
        }
    }

    /// Derives the model partiality shape directly from `(has_div, has_trap)` flags.
    pub open(pub) fn from_flags(has_div: bool, has_trap: bool) -> (p: PartialityKind)
        ensures p.has_div() == has_div && p.has_trap() == has_trap
    {
        match (has_div, has_trap) {
            (false, false) => PartialityKind::Total,
            (false, true) => PartialityKind::TrapOnly,
            (true, false) => PartialityKind::DivOnly,
            (true, true) => PartialityKind::DivTrap,
        }
    }

    /// Derives the model partiality shape from a Core contract `Row`.
    pub open(pub) fn from_row(row: &Row) -> (p: PartialityKind)
        ensures p.has_div() == row.has_div && p.has_trap() == row.has_trap
    {
        PartialityKind::from_flags(row.has_div, row.has_trap)
    }

    /// Whether models of this shape take an explicit `fuel: Nat` argument and wrap in `Option`.
    pub open(pub) fn has_div(self) -> (d: bool)
        ensures d <==> (self == PartialityKind::DivOnly || self == PartialityKind::DivTrap)
    {
        match self {
            PartialityKind::DivOnly | PartialityKind::DivTrap => true,
            PartialityKind::Total | PartialityKind::TrapOnly => false,
        }
    }

    /// Whether models of this shape return `Outcome<T>` and preserve checked-site trap branches.
    pub open(pub) fn has_trap(self) -> (t: bool)
        ensures t <==> (self == PartialityKind::TrapOnly || self == PartialityKind::DivTrap)
    {
        match self {
            PartialityKind::TrapOnly | PartialityKind::DivTrap => true,
            PartialityKind::Total | PartialityKind::DivOnly => false,
        }
    }

    /// Whether checked operations inside this function generate mandatory `ObsSafe` obligations.
    pub open(pub) fn checked_ops_are_obligations(self) -> (req: bool)
        ensures req <==> !self.has_trap()
    {
        !self.has_trap()
    }
}

impl Copy for PartialityKind {
    open(pub) fn copy(&self) -> (r: PartialityKind)
        ensures r == *self
    {
        match self {
            PartialityKind::Total => PartialityKind::Total,
            PartialityKind::TrapOnly => PartialityKind::TrapOnly,
            PartialityKind::DivOnly => PartialityKind::DivOnly,
            PartialityKind::DivTrap => PartialityKind::DivTrap,
        }
    }
}

impl Clone for PartialityKind {
    open(pub) fn clone(&self) -> (c: PartialityKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for PartialityKind {
    open(pub) fn eq(&self, other: &PartialityKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([PartialityKind::eq, PartialityKind::tag]);
}

// ---- Callable `f::'label` Loop Model Signatures -----------------------------------------------------

/// Role of one explicit parameter in a deterministic `f::'label` model signature.
pub enum ModelParamRole {
    /// Original parameter of `f` (`&mut T` passed by value `T`), or live unmodified outer local.
    FnParamOrOuterLocal,
    /// `old(p)` pre-state snapshot of a `&mut` parameter referenced by the loop's invariants.
    OldSnapshot,
    /// Loop-assigned local variable (including `for`'s cursor or iterator) in declaration order.
    LoopAssignedLocal,
    /// Return component (`f`'s result or `&mut` copy-out slot).
    ReturnPart,
}

impl Copy for ModelParamRole {
    open(pub) fn copy(&self) -> (r: ModelParamRole)
        ensures r == *self
    {
        match self {
            ModelParamRole::FnParamOrOuterLocal => ModelParamRole::FnParamOrOuterLocal,
            ModelParamRole::OldSnapshot => ModelParamRole::OldSnapshot,
            ModelParamRole::LoopAssignedLocal => ModelParamRole::LoopAssignedLocal,
            ModelParamRole::ReturnPart => ModelParamRole::ReturnPart,
        }
    }
}

impl Clone for ModelParamRole {
    open(pub) fn clone(&self) -> (c: ModelParamRole)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ModelParamRole {
    open(pub) fn eq(&self, other: &ModelParamRole) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ModelParamRole::FnParamOrOuterLocal, ModelParamRole::FnParamOrOuterLocal)
            | (ModelParamRole::OldSnapshot, ModelParamRole::OldSnapshot)
            | (ModelParamRole::LoopAssignedLocal, ModelParamRole::LoopAssignedLocal)
            | (ModelParamRole::ReturnPart, ModelParamRole::ReturnPart) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ModelParamRole::eq]);
}

/// One typed parameter or return part of a function or loop-head model signature.
pub struct ModelParam {
    /// Source-syntax display name (for `tlc show --model` and callable signature inspection).
    pub display_name: String,
    /// Core₀ slot parameter index in the cut block (or return tuple index for `ReturnPart`).
    pub core_slot: u32,
    /// Core₀ slot type index in `FunSpec.types`.
    pub core_ty: TyIx,
    /// Optional originating HIR local handle (for source type & declaration-order sorting).
    pub hir_local: Option<HirLocalId>,
    /// Optional originating HIR type (preserving `Seq<T>`, `&mut T -> T`, user struct names).
    pub hir_ty: Option<HirTyId>,
    /// Signature section role (`FnParamOrOuterLocal`, `OldSnapshot`, `LoopAssignedLocal`, `ReturnPart`).
    pub role: ModelParamRole,
}

impl Drop for ModelParam {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ModelParam {
            display_name,
            core_slot: _,
            core_ty: _,
            hir_local: _,
            hir_ty: _,
            role: _,
        } = self;
        let _ = display_name;
    }
}

impl Clone for ModelParam {
    effect E = Alloc;

    fn clone(&self) -> (c: ModelParam) with Alloc
        ensures c.core_slot == self.core_slot && c.role == self.role
    {
        ModelParam {
            display_name: self.display_name.clone(),
            core_slot: self.core_slot,
            core_ty: self.core_ty,
            hir_local: self.hir_local,
            hir_ty: self.hir_ty,
            role: self.role,
        }
    }
}

/// Deterministic callable signature of a loop-head model `f::'label`.
///
/// Exact explicit parameter order printed verbatim by `tlc show --model`:
/// 1. `fn_params` (`f`'s parameters with `&mut T` by value + live outer unmodified locals in decl order);
/// 2. `old_snapshots` (`old(p)` for `&mut` parameters referenced by loop invariants, in param order);
/// 3. `loop_locals` (loop-assigned locals including `for`'s cursor/iterator, in decl order).
/// Implicit kernel arguments (`fuel`, `hinv`, `hframe`, `obs`, capabilities) stay hidden from source calls.
pub struct LoopModelSig {
    /// Core₀ block ID of this loop head (a key in `FunSpec.heads`).
    pub head_block: u32,
    /// Structured kernel & display name (`find::'search`, `f::'outer::'inner`, or display-only `find::'1`).
    pub loop_name: Name,
    /// Enclosing loop label path segments (e.g. `["'outer", "'inner"]`).
    pub label_path: Vec<String>,
    /// True iff the source loop carried an explicit label `'l:` (`false` for `f::'1`, refused in source).
    pub is_callable_in_source: bool,
    /// Section 1: `f`'s parameters + live unmodified outer locals in declaration order.
    pub fn_params: Vec<ModelParam>,
    /// Section 2: `old(p)` snapshots of invariant-referenced `&mut` parameters in parameter order.
    pub old_snapshots: Vec<ModelParam>,
    /// Section 3: loop-assigned locals (`for` cursor/iter included) in declaration order.
    pub loop_locals: Vec<ModelParam>,
    /// Result tuple (`f`'s result joined with its `&mut` copy-outs).
    pub ret_parts: Vec<ModelParam>,
    /// Framed outer clauses passed beside `hinv` (`frame` in `show --core`, `// frame` in `show --model`).
    pub framed_clauses: Vec<Clause>,
    /// Written loop `invariant` clauses.
    pub written_invs: Vec<Clause>,
    /// Optional loop `decreases` measure.
    pub decreases: Option<CoreExpr>,
    /// Inherited partiality model shape.
    pub partiality: PartialityKind,
}

impl Drop for LoopModelSig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LoopModelSig {
            head_block: _,
            loop_name,
            label_path,
            is_callable_in_source: _,
            fn_params,
            old_snapshots,
            loop_locals,
            ret_parts,
            framed_clauses,
            written_invs,
            decreases,
            partiality: _,
        } = self;
        let _ = (
            loop_name,
            label_path,
            fn_params,
            old_snapshots,
            loop_locals,
            ret_parts,
            framed_clauses,
            written_invs,
            decreases,
        );
    }
}

impl LoopModelSig {
    /// Total number of explicit source-visible parameters of `f::'label`.
    pub fn explicit_param_count(&self) -> (n: usize)
        requires self.fn_params.view().len()
            + self.old_snapshots.view().len()
            + self.loop_locals.view().len() <= (usize::MAX as Nat)
        ensures (n as Nat)
            == self.fn_params.view().len()
                + self.old_snapshots.view().len()
                + self.loop_locals.view().len()
    {
        self.fn_params.len() + self.old_snapshots.len() + self.loop_locals.len()
    }
}

// ---- Acyclic Region Cutting & Join-Point Placement --------------------------------------------------

/// Placement decision for a non-entry block inside an acyclic region.
pub enum JoinKind {
    /// Block has exactly 1 in-region predecessor: inline directly into that predecessor.
    SinglePredInline {
        /// Unique predecessor block ID inside the region.
        pred_block: u32,
    },
    /// Block has `>= 2` in-region predecessors: bind as a `let`-local function to prevent blowup.
    MultiPredLetBind {
        /// Number of distinct in-region predecessor edges (`>= 2`).
        pred_count: usize,
        /// Number of block parameters carried by the join function.
        param_count: usize,
    },
}

impl Copy for JoinKind {
    open(pub) fn copy(&self) -> (r: JoinKind)
        ensures r == *self
    {
        match self {
            JoinKind::SinglePredInline { pred_block } => JoinKind::SinglePredInline { pred_block: *pred_block },
            JoinKind::MultiPredLetBind { pred_count, param_count } => JoinKind::MultiPredLetBind {
                pred_count: *pred_count,
                param_count: *param_count,
            },
        }
    }
}

impl Clone for JoinKind {
    open(pub) fn clone(&self) -> (c: JoinKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for JoinKind {
    open(pub) fn eq(&self, other: &JoinKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                JoinKind::SinglePredInline { pred_block: a },
                JoinKind::SinglePredInline { pred_block: b },
            ) => *a == *b,
            (
                JoinKind::MultiPredLetBind { pred_count: a1, param_count: a2 },
                JoinKind::MultiPredLetBind { pred_count: b1, param_count: b2 },
            ) => *a1 == *b1 && *a2 == *b2,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([JoinKind::eq]);
}

/// Normative join-point classification rule:
/// 1 predecessor -> `SinglePredInline`; `>= 2` predecessors -> `MultiPredLetBind`.
pub open(pub) ghost fn should_let_bind_join(pred_count: Nat) -> bool {
    pred_count >= 2
}

/// Classification of a single block inside an acyclic `RegionShape`.
pub enum BlockPlacement {
    /// Entry block of the region (either the function entry or a loop-head `cut` block).
    RegionEntry,
    /// Interior block placed according to its predecessor count (`SinglePredInline` or `MultiPredLetBind`).
    Interior(JoinKind),
    /// Loop-exit block placed inside the `else` branch of the loop head's test so `!cond` is in scope.
    LoopExitInElse {
        /// Owning loop-head block ID whose negated branch guard dominates this exit.
        head_block: u32,
    },
}

impl Copy for BlockPlacement {
    open(pub) fn copy(&self) -> (r: BlockPlacement)
        ensures r == *self
    {
        match self {
            BlockPlacement::RegionEntry => BlockPlacement::RegionEntry,
            BlockPlacement::Interior(j) => BlockPlacement::Interior(j.copy()),
            BlockPlacement::LoopExitInElse { head_block } => BlockPlacement::LoopExitInElse {
                head_block: *head_block,
            },
        }
    }
}

impl Clone for BlockPlacement {
    open(pub) fn clone(&self) -> (c: BlockPlacement)
        ensures c == *self
    {
        self.copy()
    }
}

/// Acyclic control-flow region rooted at either the function entry block or one loop-head `cut`.
///
/// Outgoing edges to another cut head (or back to `entry_block`) become recursive/loop-model calls
/// rather than in-region CFG edges, guaranteeing that `blocks` forms a finite DAG.
pub struct RegionShape {
    /// Zero-based region ordinal inside the owning `FunModelShape` (`0` = function entry region).
    pub region_id: u32,
    /// Root block ID of this region in `FunArena<CoreDX>.blocks`.
    pub entry_block: u32,
    /// Loop signature when this region is rooted at a loop head (`Option::None` for function entry).
    pub loop_sig: Option<LoopModelSig>,
    /// Region block IDs in reverse post-order (topological order of the cut DAG; `blocks[0] == entry_block`).
    pub rpo_blocks: Vec<u32>,
    /// Placement classification per block in `rpo_blocks` (aligned 1-to-1 with `rpo_blocks`).
    pub placements: Vec<BlockPlacement>,
    /// In-region directed edges `(from_block, to_block)` (excludes edges targeting any cut head).
    pub dag_edges: Vec<(u32, u32)>,
    /// Cut-crossing edges `(from_block, target_head_block)` lowered as calls to `f::'label`.
    pub cut_calls: Vec<(u32, u32)>,
}

impl Drop for RegionShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RegionShape {
            region_id: _,
            entry_block: _,
            loop_sig,
            rpo_blocks,
            placements,
            dag_edges,
            cut_calls,
        } = self;
        let _ = (loop_sig, rpo_blocks, placements, dag_edges, cut_calls);
    }
}

impl RegionShape {
    /// Number of basic blocks belonging to this acyclic region.
    pub fn block_count(&self) -> (n: usize)
        ensures (n as Nat) == self.rpo_blocks.view().len()
    {
        self.rpo_blocks.len()
    }

    /// Whether this region is rooted at a loop-head `cut` block.
    pub open(pub) fn is_loop_region(&self) -> (is_loop: bool)
        ensures is_loop == self.loop_sig.is_some()
    {
        self.loop_sig.is_some()
    }
}

/// Complete model-translation structural decomposition of one Core₀ function.
pub struct FunModelShape {
    /// Stable function symbol ID in `ProgArena<CoreDX>`.
    pub fun_id: FunId,
    /// Structured source item name (e.g. `search::find`).
    pub fun_name: Name,
    /// Optional originating HIR item handle.
    pub hir_item: Option<HirItemId>,
    /// Partiality model shape (`Total`, `TrapOnly`, `DivOnly`, `DivTrap`).
    pub partiality: PartialityKind,
    /// Function-level explicit parameters in declaration order.
    pub fn_params: Vec<ModelParam>,
    /// Function-level return parts (return value joined with `&mut` copy-outs).
    pub ret_parts: Vec<ModelParam>,
    /// Acyclic regions (`regions[0]` = function entry; `regions[1..]` = loop heads in deterministic order).
    pub regions: Vec<RegionShape>,
    /// Direct callees outside this function's SCC whose bodies are closed to it (abstracted in `f.gen`).
    pub closed_external_callees: Vec<FunId>,
}

impl Drop for FunModelShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunModelShape {
            fun_id: _,
            fun_name,
            hir_item: _,
            partiality: _,
            fn_params,
            ret_parts,
            regions,
            closed_external_callees,
        } = self;
        let _ = (fun_name, fn_params, ret_parts, regions, closed_external_callees);
    }
}

// ---- SCC Decomposition & `main::model` Shape --------------------------------------------------------

/// Recursion structure of a strongly connected component in the Core₀ call graph.
pub enum SccRecKind {
    /// Acyclic singleton function (no recursive calls; no `Nat.rec` needed).
    NonRecursive,
    /// Single self-recursive function lowered with `Nat.rec` (or nested `Nat.rec` for lex measures).
    SelfRecursive,
    /// Mutually recursive SCC of `>= 2` functions lowered with one shared `Nat.rec` recursor.
    MutualRecursive,
}

impl Copy for SccRecKind {
    open(pub) fn copy(&self) -> (r: SccRecKind)
        ensures r == *self
    {
        match self {
            SccRecKind::NonRecursive => SccRecKind::NonRecursive,
            SccRecKind::SelfRecursive => SccRecKind::SelfRecursive,
            SccRecKind::MutualRecursive => SccRecKind::MutualRecursive,
        }
    }
}

impl Clone for SccRecKind {
    open(pub) fn clone(&self) -> (c: SccRecKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SccRecKind {
    open(pub) fn eq(&self, other: &SccRecKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SccRecKind::NonRecursive, SccRecKind::NonRecursive)
            | (SccRecKind::SelfRecursive, SccRecKind::SelfRecursive)
            | (SccRecKind::MutualRecursive, SccRecKind::MutualRecursive) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SccRecKind::eq]);
}

/// Strongly connected component of Core₀ functions emitted together as one `Nat.rec` unit.
pub struct SccShape {
    /// Deterministic SCC ordinal in topological bottom-up order (callees before callers).
    pub scc_id: u32,
    /// Member `FunId`s in canonical ascending order.
    pub members: Vec<FunId>,
    /// Non-recursive, self-recursive, or mutually recursive.
    pub rec_kind: SccRecKind,
    /// Shared partiality shape across the SCC (fuel-indexed if any member carries `div`).
    pub partiality: PartialityKind,
    /// Number of lexicographic components in `decreases` (`0` for non-recursive or `div` fuel recursion).
    pub measure_arity: u32,
    /// Always `false`: Tactile uses pure `Nat.rec` / nested `Nat.rec`, never `WellFounded.fix`.
    pub uses_well_founded_fix: bool,
    /// True when a recursive call's safety proof assumes the SCC's own `ensures` (so `NoTrap` needs `ObsPost` too).
    pub safety_assumes_self_ensures: bool,
}

impl Drop for SccShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SccShape {
            scc_id: _,
            members,
            rec_kind: _,
            partiality: _,
            measure_arity: _,
            uses_well_founded_fix: _,
            safety_assumes_self_ensures: _,
        } = self;
        let _ = members;
    }
}

/// Ghost predicate: an SCC's `NoTrap` extraction requires `ObsPost` in addition to `ObsSafe`
/// iff its recursive safety proofs assume the SCC's own `ensures`.
pub open(pub) ghost fn scc_notrap_requires_post(scc: &SccShape) -> bool {
    scc.safety_assumes_self_ensures
}

/// Generated `main::model` descriptor for crate-root `fn main` (`tcb::spec::top::MainModel`).
pub struct MainModelShape {
    /// Core₀ `FunId` of `fn main`.
    pub main_fun: FunId,
    /// Structured kernel name `main::model`.
    pub model_name: Name,
    /// Partiality shape of `fn main` (typically `DivTrap` or `DivOnly` with `World + Alloc`).
    pub partiality: PartialityKind,
    /// Whether `fn main` returns `u8` exit status or `()` (default exit code `0u8`).
    pub returns_exit_code: bool,
}

impl Drop for MainModelShape {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MainModelShape { main_fun: _, model_name, partiality: _, returns_exit_code: _ } = self;
        let _ = model_name;
    }
}

/// Error returned when a Core₀ function fails structural cutting preconditions.
pub enum ShapeErr {
    /// Function CFG contains a cycle not cut by any `FunSpec.heads` entry (violates `wf`).
    UncutCycle {
        fun_id: FunId,
        block_id: u32,
    },
    /// Function entry block `f.entry` is missing from `f.blocks`.
    MissingEntryBlock {
        fun_id: FunId,
        entry: u32,
    },
    /// Loop-head `cut` block referenced an edge target missing from `f.blocks`.
    MissingBlock {
        fun_id: FunId,
        block_id: u32,
    },
}

impl Copy for ShapeErr {
    open(pub) fn copy(&self) -> (r: ShapeErr)
        ensures r == *self
    {
        match self {
            ShapeErr::UncutCycle { fun_id, block_id } => ShapeErr::UncutCycle {
                fun_id: *fun_id,
                block_id: *block_id,
            },
            ShapeErr::MissingEntryBlock { fun_id, entry } => ShapeErr::MissingEntryBlock {
                fun_id: *fun_id,
                entry: *entry,
            },
            ShapeErr::MissingBlock { fun_id, block_id } => ShapeErr::MissingBlock {
                fun_id: *fun_id,
                block_id: *block_id,
            },
        }
    }
}

impl Clone for ShapeErr {
    open(pub) fn clone(&self) -> (c: ShapeErr)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Internal Shaping Helpers -----------------------------------------------------------------------

fn format_u32_decimal(mut n: u32) -> String with Alloc {
    if n == 0u32 {
        return String::from_str("0");
    }
    let mut rev: Vec<u8> = Vec::new();
    while n > 0u32
        decreases n
    {
        let digit = u8::narrow(n % 10u32);
        rev.push(b'0' + digit);
        n = n / 10u32;
    }
    let mut out = String::with_capacity(rev.len());
    let mut i = rev.len();
    while i > 0usize
        invariant i <= rev.len()
        decreases i
    {
        i -= 1usize;
        let b = rev[i];
        let c = match b {
            b'0' => '0',
            b'1' => '1',
            b'2' => '2',
            b'3' => '3',
            b'4' => '4',
            b'5' => '5',
            b'6' => '6',
            b'7' => '7',
            b'8' => '8',
            _ => '9',
        };
        out.push(c);
    }
    out
}

fn make_indexed_name(prefix: &str, idx: u32) -> String with Alloc {
    let mut s = String::from_str(prefix);
    let num = format_u32_decimal(idx);
    s.push_str(num.as_str());
    s
}

fn name_display_leaf(name: &Name, fallback_prefix: &str, idx: u32) -> String with Alloc {
    let comps = name.components();
    if comps.len() == 0usize {
        return make_indexed_name(fallback_prefix, idx);
    }
    match &comps[comps.len() - 1usize] {
        term::names::NameComponent::Str(s) => s.clone(),
        term::names::NameComponent::Num(n) => {
            let mut s = String::from_str(fallback_prefix);
            let num = format_u32_decimal(u32::truncate(*n));
            s.push_str(num.as_str());
            s
        }
    }
}

fn collect_block_succs(blk: &Block<CoreDX>) -> Vec<u32> with Alloc {
    let mut succs: Vec<u32> = Vec::new();
    match &blk.term {
        CoreTerm::Jump(e) => {
            succs.push(e.to);
        }
        CoreTerm::Branch(_, t, f) => {
            succs.push(t.to);
            succs.push(f.to);
        }
        CoreTerm::Switch(_, cases, def) => {
            let entries = cases.as_slice();
            for i in 0usize..entries.len() {
                succs.push(entries[i].1.to);
            }
            succs.push(def.to);
        }
        CoreTerm::TailCall(_, _) | CoreTerm::Return(_) | CoreTerm::Trap(_) => {}
    }
    succs
}

fn find_block_slot(fun: &FunArena<CoreDX>, blk_id: u32) -> Option<usize>
    requires tree_entries_sorted(fun.blocks.view())
{
    let blocks = fun.blocks.as_slice();
    let mut lo: usize = 0usize;
    let mut hi: usize = blocks.len();
    while lo < hi
        invariant lo <= hi && hi <= blocks.len()
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        if blocks[mid].0 < blk_id {
            lo = mid + 1usize;
        } else if blocks[mid].0 > blk_id {
            hi = mid;
        } else {
            return Option::Some(mid);
        }
    }
    Option::None
}

fn collect_old_slots_expr(expr: &CoreExpr, out: &mut Vec<u32>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    match expr {
        CoreExpr::Old(slot) => {
            let mut already_present = false;
            for i in 0usize..out.len() {
                if out[i] == *slot {
                    already_present = true;
                    break;
                }
            }
            if !already_present {
                out.push(*slot);
            }
        }
        CoreExpr::Op(_, args) | CoreExpr::Call(_, args) => {
            for i in 0usize..args.len() {
                collect_old_slots_expr(&args[i], out, fuel - 1u32);
            }
        }
        CoreExpr::Val(_) | CoreExpr::Result(_) => {}
    }
}

fn sort_u32_vec(xs: &mut Vec<u32>) {
    let n = xs.len();
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < xs.len()
            decreases j
        {
            if xs[j - 1usize] > xs[j] {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
}

fn sort_fun_ids_dedup(xs: &mut Vec<FunId>) with Alloc {
    let n = xs.len();
    for i in 1usize..n {
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < xs.len()
            decreases j
        {
            if xs[j - 1usize].raw() > xs[j].raw() {
                xs.swap(j - 1usize, j);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
    let mut out: Vec<FunId> = Vec::with_capacity(xs.len());
    for i in 0usize..xs.len() {
        if out.len() == 0usize || out[out.len() - 1usize].raw() != xs[i].raw() {
            out.push(xs[i]);
        }
    }
    *xs = out;
}

fn build_region_shape(
    fun_id: FunId,
    region_id: u32,
    entry_block: u32,
    loop_sig: Option<LoopModelSig>,
    fun: &FunArena<CoreDX>,
) -> (r: Result<RegionShape, ShapeErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires tree_entries_sorted(fun.spec.heads.view())
    ensures match r {
        Result::Ok(reg) => reg.region_id == region_id
            && reg.entry_block == entry_block
            && reg.rpo_blocks.len() >= 1usize
            && reg.rpo_blocks.len() == reg.placements.len(),
        Result::Err(_) => true,
    }
{
    let n_blocks = fun.blocks.len();
    let entry_slot = match find_block_slot(fun, entry_block) {
        Option::Some(s) => s,
        Option::None => return Result::Err(ShapeErr::MissingBlock { fun_id, block_id: entry_block }),
    };

    // 3-color DFS state: 0 = unvisited, 1 = on-stack, 2 = finished.
    let mut color: Vec<u8> = Vec::filled(n_blocks, 0u8);
    let mut post_order: Vec<u32> = Vec::new();
    let mut dag_edges: Vec<(u32, u32)> = Vec::new();
    let mut cut_calls: Vec<(u32, u32)> = Vec::new();

    // Precompute outgoing successor lists per visited block in stack frames `(blk_id, slot, succs, next_idx)`.
    let mut stack_blk: Vec<u32> = Vec::new();
    let mut stack_slot: Vec<usize> = Vec::new();
    let mut stack_succs: Vec<Vec<u32>> = Vec::new();
    let mut stack_idx: Vec<usize> = Vec::new();

    let blocks_slice = fun.blocks.as_slice();
    color.update(entry_slot, |c| {
        *c = 1u8;
    });
    stack_blk.push(entry_block);
    stack_slot.push(entry_slot);
    stack_succs.push(collect_block_succs(&blocks_slice[entry_slot].1));
    stack_idx.push(0usize);

    let mut total_edges_upper: usize = 0usize;
    for i in 0usize..n_blocks {
        let sc = collect_block_succs(&blocks_slice[i].1);
        total_edges_upper = total_edges_upper.saturating_add(sc.len());
    }
    let mut fuel: usize = n_blocks.saturating_mul(2usize).saturating_add(total_edges_upper).saturating_add(4usize);

    while stack_blk.len() > 0usize && fuel > 0usize
        invariant stack_blk.len() == stack_slot.len()
        invariant stack_blk.len() == stack_succs.len()
        invariant stack_blk.len() == stack_idx.len()
        invariant color.len() == n_blocks
        decreases fuel
    {
        fuel -= 1usize;
        Steps::tick(1u64);
        let top = stack_blk.len() - 1usize;
        let u_blk = stack_blk[top];
        let u_slot = stack_slot[top];
        let idx = stack_idx[top];
        let succ_len = stack_succs[top].len();

        if idx < succ_len {
            let v_blk = stack_succs[top][idx];
            stack_idx.update(top, |k| {
                *k = idx + 1usize;
            });
            let v_slot = match find_block_slot(fun, v_blk) {
                Option::Some(s) => s,
                Option::None => return Result::Err(ShapeErr::MissingBlock { fun_id, block_id: v_blk }),
            };
            // Any edge entering a cut head (including back-edges to `entry_block`) crosses a cut boundary.
            if fun.spec.is_cut_head(v_blk) {
                cut_calls.push((u_blk, v_blk));
            } else {
                dag_edges.push((u_blk, v_blk));
                let v_col = color[v_slot];
                if v_col == 1u8 {
                    return Result::Err(ShapeErr::UncutCycle { fun_id, block_id: v_blk });
                } else if v_col == 0u8 {
                    color.update(v_slot, |c| {
                        *c = 1u8;
                    });
                    stack_blk.push(v_blk);
                    stack_slot.push(v_slot);
                    stack_succs.push(collect_block_succs(&blocks_slice[v_slot].1));
                    stack_idx.push(0usize);
                }
            }
        } else {
            color.update(u_slot, |c| {
                *c = 2u8;
            });
            post_order.push(u_blk);
            let _ = stack_blk.pop();
            let _ = stack_slot.pop();
            let _ = stack_succs.pop();
            let _ = stack_idx.pop();
        }
    }

    // Reverse post-order (`rpo_blocks[0] == entry_block`).
    let mut rpo_blocks: Vec<u32> = Vec::with_capacity(post_order.len());
    let mut p = post_order.len();
    while p > 0usize
        invariant p <= post_order.len()
        decreases p
    {
        p -= 1usize;
        rpo_blocks.push(post_order[p]);
    }
    if rpo_blocks.len() == 0usize {
        rpo_blocks.push(entry_block);
    }

    // Identify optional loop-exit block in the `else` branch of a loop head's `Branch` terminator.
    let loop_else_exit: Option<u32> = if loop_sig.is_some() {
        match &blocks_slice[entry_slot].1.term {
            CoreTerm::Branch(_, _, else_edge) => {
                if !fun.spec.is_cut_head(else_edge.to) {
                    Option::Some(else_edge.to)
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        }
    } else {
        Option::None
    };

    // Classify every block in `rpo_blocks`.
    let mut placements: Vec<BlockPlacement> = Vec::with_capacity(rpo_blocks.len());
    for i in 0usize..rpo_blocks.len()
        invariant placements.len() == i
    {
        let blk_id = rpo_blocks[i];
        if i == 0usize {
            placements.push(BlockPlacement::RegionEntry);
        } else {
            let mut pred_count: usize = 0usize;
            let mut first_pred: u32 = entry_block;
            for e in 0usize..dag_edges.len() {
                if dag_edges[e].1 == blk_id {
                    if pred_count == 0usize {
                        first_pred = dag_edges[e].0;
                    }
                    pred_count += 1usize;
                }
            }
            let is_loop_exit = match loop_else_exit {
                Option::Some(ex) => ex == blk_id && pred_count == 1usize && first_pred == entry_block,
                Option::None => false,
            };
            if is_loop_exit {
                placements.push(BlockPlacement::LoopExitInElse { head_block: entry_block });
            } else {
                let param_count = match fun.block(blk_id) {
                    Option::Some(b) => b.params.len(),
                    Option::None => 0usize,
                };
                let eff_preds = if pred_count == 0usize { 1usize } else { pred_count };
                placements.push(BlockPlacement::Interior(classify_join(
                    eff_preds,
                    first_pred,
                    param_count,
                )));
            }
        }
    }

    Result::Ok(RegionShape {
        region_id,
        entry_block,
        loop_sig,
        rpo_blocks,
        placements,
        dag_edges,
        cut_calls,
    })
}

fn find_prog_fun_index(prog: &ProgArena<CoreDX>, target: FunId) -> Option<usize>
    requires tree_entries_sorted(prog.funs.view())
{
    let entries = prog.funs.as_slice();
    let mut lo: usize = 0usize;
    let mut hi: usize = entries.len();
    while lo < hi
        invariant lo <= hi && hi <= entries.len()
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        match entries[mid].0.cmp(&target) {
            Ordering::Less => lo = mid + 1usize,
            Ordering::Greater => hi = mid,
            Ordering::Equal => return Option::Some(mid),
        }
    }
    Option::None
}

// ---- Shaping Entry Points ---------------------------------------------------------------------------

/// Cuts `fun` at every loop head in `fun.spec.heads` into acyclic `RegionShape`s, builds
/// deterministic callable `f::'label` signatures, and classifies every interior block as
/// `SinglePredInline` or `MultiPredLetBind`.
pub fn shape_function(
    hir: &HirArena,
    fun_id: FunId,
    fun_name: Name,
    hir_item: Option<HirItemId>,
    fun: &FunArena<CoreDX>,
) -> (r: Result<FunModelShape, ShapeErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    requires tree_entries_sorted(fun.spec.heads.view())
    ensures match r {
        Result::Ok(shape) => shape.fun_id == fun_id
            && shape.partiality == PartialityKind::from_row(&fun.spec.contract.rows)
            && shape.regions.len() >= 1usize,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let entry_blk = match fun.entry_block() {
        Option::Some(b) => b,
        Option::None => return Result::Err(ShapeErr::MissingEntryBlock { fun_id, entry: fun.entry }),
    };

    let partiality = PartialityKind::from_row(&fun.spec.contract.rows);

    // Build function-level explicit parameter list from entry block params + optional HIR item metadata.
    let mut fn_params: Vec<ModelParam> = Vec::with_capacity(entry_blk.params.len());
    for i in 0usize..entry_blk.params.len() {
        let mut display_name = make_indexed_name("p", u32::truncate(i));
        let mut hir_local: Option<HirLocalId> = Option::None;
        let mut hir_ty: Option<HirTyId> = Option::None;
        if let Option::Some(item_id) = hir_item {
            if let Option::Some(it) = hir.get_item(item_id) {
                if let HirItemKind::Fn { params, .. } = &it.kind {
                    if i < params.len() {
                        let lid = params[i];
                        hir_local = Option::Some(lid);
                        if let Option::Some(loc) = hir.get_local(lid) {
                            display_name = name_display_leaf(&loc.name, "p", u32::truncate(i));
                            hir_ty = Option::Some(loc.ty);
                        }
                    }
                }
            }
        }
        fn_params.push(ModelParam {
            display_name,
            core_slot: u32::truncate(i),
            core_ty: entry_blk.params[i],
            hir_local,
            hir_ty,
            role: ModelParamRole::FnParamOrOuterLocal,
        });
    }

    // Build function-level return parts from HIR `ret_parts` or first `Return` terminator.
    let mut ret_parts: Vec<ModelParam> = Vec::new();
    let mut filled_from_hir = false;
    if let Option::Some(item_id) = hir_item {
        if let Option::Some(it) = hir.get_item(item_id) {
            if let HirItemKind::Fn { ret_parts: hrp, .. } = &it.kind {
                filled_from_hir = true;
                for i in 0usize..hrp.len() {
                    let rp = hrp[i];
                    let display_name = match rp.binder {
                        Option::Some(lid) => match hir.get_local(lid) {
                            Option::Some(loc) => name_display_leaf(&loc.name, "r", u32::truncate(i)),
                            Option::None => make_indexed_name("r", u32::truncate(i)),
                        },
                        Option::None => make_indexed_name("r", u32::truncate(i)),
                    };
                    ret_parts.push(ModelParam {
                        display_name,
                        core_slot: u32::truncate(i),
                        core_ty: TyIx::new(0u32),
                        hir_local: rp.binder,
                        hir_ty: Option::Some(rp.ty),
                        role: ModelParamRole::ReturnPart,
                    });
                }
            }
        }
    }
    if !filled_from_hir {
        let blocks = fun.blocks.as_slice();
        for bi in 0usize..blocks.len() {
            if let CoreTerm::Return(vals) = &blocks[bi].1.term {
                for ri in 0usize..vals.len() {
                    ret_parts.push(ModelParam {
                        display_name: make_indexed_name("r", u32::truncate(ri)),
                        core_slot: u32::truncate(ri),
                        core_ty: TyIx::new(0u32),
                        hir_local: Option::None,
                        hir_ty: Option::None,
                        role: ModelParamRole::ReturnPart,
                    });
                }
                break;
            }
        }
    }

    // Build region 0 (entry region) and regions 1.. (one per cut head in `fun.spec.heads`).
    let heads = fun.spec.heads.as_slice();
    let mut regions: Vec<RegionShape> = Vec::with_capacity(heads.len() + 1usize);
    let entry_region = if fun.spec.is_cut_head(fun.entry) {
        let mut rpo: Vec<u32> = Vec::with_capacity(1usize);
        rpo.push(fun.entry);
        let mut pl: Vec<BlockPlacement> = Vec::with_capacity(1usize);
        pl.push(BlockPlacement::RegionEntry);
        let mut cuts: Vec<(u32, u32)> = Vec::with_capacity(1usize);
        cuts.push((fun.entry, fun.entry));
        RegionShape {
            region_id: 0u32,
            entry_block: fun.entry,
            loop_sig: Option::None,
            rpo_blocks: rpo,
            placements: pl,
            dag_edges: Vec::new(),
            cut_calls: cuts,
        }
    } else {
        build_region_shape(fun_id, 0u32, fun.entry, Option::None, fun)?
    };
    regions.push(entry_region);

    for hi in 0usize..heads.len() {
        let head_blk = heads[hi].0;
        let head_spec = &heads[hi].1;
        let sig = build_loop_model_sig(hir, &fun_name, fun, head_blk, head_spec, Option::None);
        let reg_id = u32::truncate(hi + 1usize);
        let reg = build_region_shape(fun_id, reg_id, head_blk, Option::Some(sig), fun)?;
        regions.push(reg);
    }

    // Collect sorted unique direct external callees referenced in `fun`.
    let mut closed_external_callees: Vec<FunId> = Vec::new();
    let blocks = fun.blocks.as_slice();
    for bi in 0usize..blocks.len() {
        let blk = &blocks[bi].1;
        for ii in 0usize..blk.body.len() {
            if let Inst::Call(Callee::Direct(cid), _) = &blk.body[ii].0 {
                if !cid.eq(&fun_id) {
                    closed_external_callees.push(*cid);
                }
            }
        }
        if let CoreTerm::TailCall(Callee::Direct(cid), _) = &blk.term {
            if !cid.eq(&fun_id) {
                closed_external_callees.push(*cid);
            }
        }
    }
    sort_fun_ids_dedup(&mut closed_external_callees);

    Result::Ok(FunModelShape {
        fun_id,
        fun_name,
        hir_item,
        partiality,
        fn_params,
        ret_parts,
        regions,
        closed_external_callees,
    })
}

/// Computes the deterministic `LoopModelSig` for loop-head block `head_block`.
pub fn build_loop_model_sig(
    hir: &HirArena,
    fun_name: &Name,
    fun: &FunArena<CoreDX>,
    head_block: u32,
    head_spec: &HeadSpec,
    source_label: Option<&str>,
) -> (sig: LoopModelSig) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
    ensures sig.head_block == head_block
        && sig.is_callable_in_source == source_label.is_some()
{
    let _ = hir;
    Steps::tick(1u64);

    let is_callable_in_source = source_label.is_some();
    let mut label_path: Vec<String> = Vec::with_capacity(1usize);
    let loop_name = match source_label {
        Option::Some(lbl) => {
            label_path.push(String::from_str(lbl));
            fun_name.child_str(lbl)
        }
        Option::None => {
            // Compute 1-based deterministic source ordinal among `fun.spec.heads`.
            let heads = fun.spec.heads.as_slice();
            let mut ord: u32 = 1u32;
            for i in 0usize..heads.len() {
                if heads[i].0 == head_block {
                    ord = u32::truncate(i + 1usize);
                    break;
                }
            }
            let disp = make_indexed_name("'", ord);
            let n = fun_name.child_str(disp.as_str());
            label_path.push(disp);
            n
        }
    };

    // Section 1 & 3: partition `head_block`'s parameters into outer/fn params vs loop-assigned locals.
    let mut fn_params: Vec<ModelParam> = Vec::new();
    let mut loop_locals: Vec<ModelParam> = Vec::new();
    if let Option::Some(blk) = fun.block(head_block) {
        let fn_arity = fun.arity as usize;
        for i in 0usize..blk.params.len() {
            if i < fn_arity {
                fn_params.push(ModelParam {
                    display_name: make_indexed_name("p", u32::truncate(i)),
                    core_slot: u32::truncate(i),
                    core_ty: blk.params[i],
                    hir_local: Option::None,
                    hir_ty: Option::None,
                    role: ModelParamRole::FnParamOrOuterLocal,
                });
            } else {
                loop_locals.push(ModelParam {
                    display_name: make_indexed_name("l", u32::truncate(i - fn_arity)),
                    core_slot: u32::truncate(i),
                    core_ty: blk.params[i],
                    hir_local: Option::None,
                    hir_ty: Option::None,
                    role: ModelParamRole::LoopAssignedLocal,
                });
            }
        }
    }

    // Section 2: `old(p)` snapshots referenced across written invariants and framed clauses.
    let mut old_slots: Vec<u32> = Vec::new();
    for i in 0usize..head_spec.inv.len() {
        collect_old_slots_expr(&head_spec.inv[i].expr, &mut old_slots, 64u32);
    }
    for i in 0usize..head_spec.framed.len() {
        collect_old_slots_expr(&head_spec.framed[i].expr, &mut old_slots, 64u32);
    }
    sort_u32_vec(&mut old_slots);

    let mut old_snapshots: Vec<ModelParam> = Vec::with_capacity(old_slots.len());
    for i in 0usize..old_slots.len() {
        let slot = old_slots[i];
        let core_ty = match fun.entry_block() {
            Option::Some(eb) => match eb.params.get(slot as usize) {
                Option::Some(ty) => *ty,
                Option::None => TyIx::new(0u32),
            },
            Option::None => TyIx::new(0u32),
        };
        old_snapshots.push(ModelParam {
            display_name: make_indexed_name("old_p", slot),
            core_slot: slot,
            core_ty,
            hir_local: Option::None,
            hir_ty: Option::None,
            role: ModelParamRole::OldSnapshot,
        });
    }

    // Return parts inherited from the enclosing function.
    let mut ret_parts: Vec<ModelParam> = Vec::new();
    let blocks = fun.blocks.as_slice();
    for bi in 0usize..blocks.len() {
        if let CoreTerm::Return(vals) = &blocks[bi].1.term {
            for ri in 0usize..vals.len() {
                ret_parts.push(ModelParam {
                    display_name: make_indexed_name("r", u32::truncate(ri)),
                    core_slot: u32::truncate(ri),
                    core_ty: TyIx::new(0u32),
                    hir_local: Option::None,
                    hir_ty: Option::None,
                    role: ModelParamRole::ReturnPart,
                });
            }
            break;
        }
    }

    let mut framed_clauses: Vec<Clause> = Vec::with_capacity(head_spec.framed.len());
    for i in 0usize..head_spec.framed.len() {
        framed_clauses.push(head_spec.framed[i].clone());
    }
    let mut written_invs: Vec<Clause> = Vec::with_capacity(head_spec.inv.len());
    for i in 0usize..head_spec.inv.len() {
        written_invs.push(head_spec.inv[i].clone());
    }
    let decreases = match &head_spec.decreases {
        Option::Some(e) => Option::Some(e.clone()),
        Option::None => Option::None,
    };

    LoopModelSig {
        head_block,
        loop_name,
        label_path,
        is_callable_in_source,
        fn_params,
        old_snapshots,
        loop_locals,
        ret_parts,
        framed_clauses,
        written_invs,
        decreases,
        partiality: PartialityKind::from_row(&fun.spec.contract.rows),
    }
}

/// Classifies a single interior block's join placement from its in-region predecessor count.
pub open(pub) fn classify_join(
    pred_count: usize,
    first_pred: u32,
    param_count: usize,
) -> (jk: JoinKind)
    requires pred_count >= 1usize
    ensures match jk {
        JoinKind::SinglePredInline { pred_block } => pred_count == 1usize && pred_block == first_pred,
        JoinKind::MultiPredLetBind { pred_count: pc, param_count: pm } => {
            pred_count >= 2usize && pc == pred_count && pm == param_count
        }
    }
{
    if pred_count == 1usize {
        JoinKind::SinglePredInline { pred_block: first_pred }
    } else {
        JoinKind::MultiPredLetBind { pred_count, param_count }
    }
}

/// Decomposes the direct call graph of `prog` into bottom-up topological `SccShape`s.
pub fn compute_program_sccs(
    prog: &ProgArena<CoreDX>,
) -> (sccs: Vec<SccShape>) with Alloc + Steps
    requires tree_entries_sorted(prog.funs.view())
    ensures forall i: Nat {
        i < sccs.view().len() ==> !sccs.view().index_at(i).uses_well_founded_fix
    }
{
    Steps::tick(1u64);
    let funs = prog.funs.as_slice();
    let n = funs.len();
    if n == 0usize {
        return Vec::new();
    }

    // Build forward (caller -> callee) and transpose (callee -> caller) adjacency lists.
    let mut fwd: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut rev: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut has_self_edge: Vec<bool> = Vec::filled(n, false);
    for _ in 0usize..n {
        fwd.push(Vec::new());
        rev.push(Vec::new());
    }

    let mut total_edges: usize = 0usize;
    for u in 0usize..n {
        let f = &funs[u].1;
        let blocks = f.blocks.as_slice();
        for bi in 0usize..blocks.len() {
            let blk = &blocks[bi].1;
            for ii in 0usize..blk.body.len() {
                if let Inst::Call(Callee::Direct(cid), _) = &blk.body[ii].0 {
                    if let Option::Some(v) = find_prog_fun_index(prog, *cid) {
                        if u == v {
                            has_self_edge.update(u, |b| {
                                *b = true;
                            });
                        }
                        fwd.update(u, |adj| {
                            adj.push(v);
                        });
                        rev.update(v, |adj| {
                            adj.push(u);
                        });
                        total_edges = total_edges.saturating_add(1usize);
                    }
                }
            }
            if let CoreTerm::TailCall(Callee::Direct(cid), _) = &blk.term {
                if let Option::Some(v) = find_prog_fun_index(prog, *cid) {
                    if u == v {
                        has_self_edge.update(u, |b| {
                            *b = true;
                        });
                    }
                    fwd.update(u, |adj| {
                        adj.push(v);
                    });
                    rev.update(v, |adj| {
                        adj.push(u);
                    });
                    total_edges = total_edges.saturating_add(1usize);
                }
            }
        }
    }

    // Kosaraju Pass 1: iterative DFS on `fwd` to compute finishing order.
    let mut visited1: Vec<bool> = Vec::filled(n, false);
    let mut finish_order: Vec<usize> = Vec::with_capacity(n);
    let mut dfs_node: Vec<usize> = Vec::new();
    let mut dfs_edge: Vec<usize> = Vec::new();

    for start in 0usize..n {
        if visited1[start] {
            continue;
        }
        visited1.update(start, |b| {
            *b = true;
        });
        dfs_node.push(start);
        dfs_edge.push(0usize);
        let mut fuel: usize = n.saturating_mul(2usize).saturating_add(total_edges).saturating_add(4usize);
        while dfs_node.len() > 0usize && fuel > 0usize
            invariant dfs_node.len() == dfs_edge.len()
            decreases fuel
        {
            fuel -= 1usize;
            Steps::tick(1u64);
            let top = dfs_node.len() - 1usize;
            let u = dfs_node[top];
            let ei = dfs_edge[top];
            if ei < fwd[u].len() {
                let v = fwd[u][ei];
                dfs_edge.update(top, |k| {
                    *k = ei + 1usize;
                });
                if v < n && !visited1[v] {
                    visited1.update(v, |b| {
                        *b = true;
                    });
                    dfs_node.push(v);
                    dfs_edge.push(0usize);
                }
            } else {
                finish_order.push(u);
                let _ = dfs_node.pop();
                let _ = dfs_edge.pop();
            }
        }
    }

    // Kosaraju Pass 2: iterative DFS on `rev` in reverse finishing order -> top-down SCCs.
    let mut visited2: Vec<bool> = Vec::filled(n, false);
    let mut raw_components: Vec<Vec<usize>> = Vec::new();
    let mut fi = finish_order.len();
    while fi > 0usize
        invariant fi <= finish_order.len()
        decreases fi
    {
        fi -= 1usize;
        let root = finish_order[fi];
        if root >= n || visited2[root] {
            continue;
        }
        let mut comp: Vec<usize> = Vec::new();
        let mut work: Vec<usize> = Vec::new();
        visited2.update(root, |b| {
            *b = true;
        });
        work.push(root);
        let mut fuel: usize = n.saturating_add(total_edges).saturating_add(4usize);
        while work.len() > 0usize && fuel > 0usize
            decreases fuel
        {
            fuel -= 1usize;
            Steps::tick(1u64);
            let u = match work.pop() {
                Option::Some(v) => v,
                Option::None => break,
            };
            comp.push(u);
            for ei in 0usize..rev[u].len() {
                let prev = rev[u][ei];
                if prev < n && !visited2[prev] {
                    visited2.update(prev, |b| {
                        *b = true;
                    });
                    work.push(prev);
                }
            }
        }
        raw_components.push(comp);
    }

    // Reverse `raw_components` so callees precede callers (bottom-up topological order).
    let mut sccs: Vec<SccShape> = Vec::with_capacity(raw_components.len());
    let mut ci = raw_components.len();
    while ci > 0usize
        invariant ci <= raw_components.len()
        invariant forall i: Nat {
            i < sccs.view().len() ==> !sccs.view().index_at(i).uses_well_founded_fix
        }
        decreases ci
    {
        ci -= 1usize;
        let comp = &raw_components[ci];
        let mut members: Vec<FunId> = Vec::with_capacity(comp.len());
        let mut has_div = false;
        let mut has_trap = false;
        let mut has_post = false;
        let mut has_checked_site = false;

        for k in 0usize..comp.len() {
            let idx = comp[k];
            if idx < n {
                members.push(funs[idx].0);
                let row = &funs[idx].1.spec.contract.rows;
                if row.has_div {
                    has_div = true;
                }
                if row.has_trap {
                    has_trap = true;
                }
                if funs[idx].1.spec.contract.post.len() > 0usize {
                    has_post = true;
                }
                if funs[idx].1.sites.len() > 0usize {
                    has_checked_site = true;
                }
            }
        }
        sort_fun_ids_dedup(&mut members);

        let rec_kind = if members.len() > 1usize {
            SccRecKind::MutualRecursive
        } else if comp.len() == 1usize && comp[0usize] < n && has_self_edge[comp[0usize]] {
            SccRecKind::SelfRecursive
        } else {
            SccRecKind::NonRecursive
        };

        let partiality = PartialityKind::from_flags(has_div, has_trap);
        let measure_arity = match rec_kind {
            SccRecKind::NonRecursive => 0u32,
            SccRecKind::SelfRecursive | SccRecKind::MutualRecursive => {
                if has_div { 0u32 } else { 1u32 }
            }
        };
        let safety_assumes_self_ensures =
            (rec_kind != SccRecKind::NonRecursive) && has_post && has_checked_site;

        sccs.push(SccShape {
            scc_id: u32::truncate(sccs.len()),
            members,
            rec_kind,
            partiality,
            measure_arity,
            uses_well_founded_fix: false,
            safety_assumes_self_ensures,
        });
    }

    sccs
}

/// Builds the `MainModelShape` for `fn main` when `hir.main_item` is present.
pub fn shape_main_model(
    hir: &HirArena,
    main_fun: FunId,
    fun: &FunArena<CoreDX>,
) -> (m: MainModelShape) with Alloc
    ensures m.main_fun == main_fun
        && m.partiality == PartialityKind::from_row(&fun.spec.contract.rows)
{
    let mut returns_exit_code = false;
    if let Option::Some(mid) = hir.main_item {
        if let Option::Some(it) = hir.get_item(mid) {
            if let HirItemKind::Fn { ret_ty, .. } = &it.kind {
                if let Option::Some(HirType::Int(IntKind::U8)) = hir.get_ty(*ret_ty) {
                    returns_exit_code = true;
                }
            }
        }
    } else {
        let blocks = fun.blocks.as_slice();
        for bi in 0usize..blocks.len() {
            if let CoreTerm::Return(vals) = &blocks[bi].1.term {
                if vals.len() > 0usize {
                    returns_exit_code = true;
                }
                break;
            }
        }
    }
    MainModelShape {
        main_fun,
        model_name: Name::str2("main", "model"),
        partiality: PartialityKind::from_row(&fun.spec.contract.rows),
        returns_exit_code,
    }
}

// ---- Structural Shaping Laws ------------------------------------------------------------------------

/// The 4 partiality shapes form an exact bijection with `(has_div, has_trap)`.
#[simp]
pub law partiality_from_flags_roundtrip(has_div: bool, has_trap: bool)
    ensures PartialityKind::from_flags(has_div, has_trap).has_div() == has_div
        && PartialityKind::from_flags(has_div, has_trap).has_trap() == has_trap
    by crush([PartialityKind::from_flags, PartialityKind::has_div, PartialityKind::has_trap]);

/// Single-predecessor blocks are always inlined; multi-predecessor blocks are always `let`-bound.
#[simp]
pub law join_placement_dichotomy(pred_count: Nat)
    requires pred_count >= 1
    ensures should_let_bind_join(pred_count) <==> (pred_count != 1)
    by crush([should_let_bind_join]);

/// A non-`trap` function treats every checked operation as a mandatory safety obligation.
#[simp]
pub law non_trap_checked_ops_are_obligations(p: PartialityKind)
    ensures p.checked_ops_are_obligations() <==> !p.has_trap()
    by crush([PartialityKind::checked_ops_are_obligations]);
