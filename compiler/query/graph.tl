//! Whole-program call/type-user/SCC graph, kernel-eval reachability,
//! and the unified read-only `Queries` facade (`compiler/query/graph.tl`).
//!
//! Completes the `[api]` `compiler/query` crate:
//! - **Zero dropped calls:** builds `CallGraphView` directly
//!   over the compiler's own resolved `HirView` + `Core0View` + `ModelView` + `AttrView`, capturing
//!   every direct call, tail call, `FnRef` address-of, `#[ext_op]`, extern call, drop glue, handler
//!   dispatch, ghost call, law hint (`f::body`), and `comptime` call (`call_graph_covers_core_direct_calls_spec`).
//! - **Whole-program type-user graph (`TypeUseEdge`)** and deterministic bottom-up **SCC
//!   decomposition (`SccNode`)** (`sccs_topological_order_spec`: callees strictly precede callers).
//! - **Transitive kernel-evaluated ghost call tree (`KernelEvalRoot`, `kernel_data_reachable_items`)**:
//!   derives the exact four kernel-evaluated root sets (`Reflect::check`, `Checker::check_fun`,
//!   `#[ext_op(def)]`, `#[kernel]` definitions) for `tools/policy`'s lint.
//! - **Unified `Queries` handle**: the single read-only handle received by every
//!   `#[lint] fn(q: &Queries[, item: ItemId]) -> Vec<Diag>`, `#[metric] fn(q: &Queries) -> u64`,
//!   `tools/codedb`, `tools/lsp`, and `tools/policy`. Never exposes raw ASTs or mutable arenas.

use compiler::front::hir::{
    CalcRel, HirArena, HirByArg, HirByStep, HirClauseId, HirExprId, HirExprKind, HirGenericKind,
    HirItemId, HirItemKind, HirMode, HirQuantBinder, HirStmtKind, HirTyId, HirType, OpenScope,
};
use compiler::model::shape::SccRecKind;
use door::types::{Digest, SourceSpan};
use ir::dialect::{ExternId, OpKey, Pt};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::hash::{Hash, Hasher};
use tactics_api::attrs::simp;

pub use crate::attrs::{
    AttrView, ExtOpAttrInfo, ExternAttrInfo, KernelBindingInfo, LangKeyBinding,
    Lint, LintRow, Metric, ResolvedAttr, ResolvedAttrKind, lint, metric,
};
pub use crate::core::{
    Core0View, CoreCallSiteView, CoreCalleeKind, CoreExternView, CoreFunView, CoreSiteView,
};
pub use crate::hir::{
    Diag, DiagNote, HirItemView, HirItemViewKind, HirModView, HirView, ItemId, ItemPathBinding,
    QueryModId, StabilityTier, ViewVersion,
};
pub use crate::model::{
    BodyDepView, FunModelView, GhostUnitView, MainModelView, ModelView, ObEntry, ObPart, ObStatus,
    ObTable,
};

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `CallGraphView` (`1.0`).
pub const GRAPH_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- SCC Identifiers, Call Edges, Type-User Edges & Kernel-Eval Roots -------------------------------

/// Deterministic bottom-up topological SCC ordinal (`0` = leaf SCC with no outgoing dependencies).
pub struct SccId(pub u32);

impl SccId {
    /// Constructs an `SccId` from its raw 32-bit topological index.
    pub open(pub) fn from_raw(raw: u32) -> (id: SccId)
        ensures id.0 == raw
    {
        SccId(raw)
    }

    /// Returns the raw 32-bit SCC ordinal.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }

    /// Widens the SCC ordinal to `usize`.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.0 as usize)
    {
        self.0 as usize
    }
}

impl Copy for SccId {
    open(pub) fn copy(&self) -> (r: SccId)
        ensures r == *self
    {
        SccId(self.0)
    }
}

impl Clone for SccId {
    open(pub) fn clone(&self) -> (c: SccId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SccId {
    open(pub) fn eq(&self, other: &SccId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([SccId::eq]);
}

impl Ord for SccId {
    open(pub) fn cmp(&self, other: &SccId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([SccId::cmp]);
    law cmp_antisym(a, b) by crush([SccId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([SccId::cmp]);
}

impl Hash for SccId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

/// Semantic origin of one directed edge in `CallGraphView` (covering all HIR + Core₀ calls).
pub enum CallSiteKind {
    /// Direct exec call (`Inst::Call(Callee::Direct(_))` in Core₀).
    DirectExec,
    /// Direct exec tail call (`Term::TailCall(Callee::Direct(_))` in Core₀).
    TailCallExec,
    /// Function address materialization (`CoreOp::FnRef(_)` feeding `CallInd` or `#[dict]`).
    IndirectFnRef,
    /// Call to an imported `#[ffi]` or `#[syscall]` extern (`Callee::Extern(_)`).
    ExternCall,
    /// Call to a userland `#[ext_op(def)]` (`CoreOp::Ext(_)`, linking to its ghost `def`).
    ExtOpCall,
    /// Implicit scope-exit or unwind `Drop::drop` glue lowered by `compiler/elab/drops`.
    DropGlue,
    /// Effect operation dispatch lowered to a capability call (`compiler/elab/effects`).
    HandlerDispatch,
    /// Ghost function or spec helper call in a `ghost fn`, contract clause, or `ghost { .. }` block.
    GhostCall,
    /// Proof-hint reference from a `law` or `by` step (including explicit `f::body` dependencies).
    LawHintRef,
    /// Compile-time `const` or item-comptime `comptime f(args);` invocation.
    ComptimeCall,
}

impl CallSiteKind {
    /// Canonical single-byte discriminant (`0..=9`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 9u8
    {
        match self {
            CallSiteKind::DirectExec => 0u8,
            CallSiteKind::TailCallExec => 1u8,
            CallSiteKind::IndirectFnRef => 2u8,
            CallSiteKind::ExternCall => 3u8,
            CallSiteKind::ExtOpCall => 4u8,
            CallSiteKind::DropGlue => 5u8,
            CallSiteKind::HandlerDispatch => 6u8,
            CallSiteKind::GhostCall => 7u8,
            CallSiteKind::LawHintRef => 8u8,
            CallSiteKind::ComptimeCall => 9u8,
        }
    }

    /// Whether this call edge represents runtime executable control flow (Core₀ or lowered glue).
    pub open(pub) fn is_exec(self) -> (exec: bool)
        ensures exec <==> (self.tag() <= 6u8)
    {
        self.tag() <= 6u8
    }

    /// Whether this call edge occurs purely in erased ghost/proof code (`GhostCall` or `LawHintRef`).
    pub open(pub) fn is_ghost(self) -> (ghost_call: bool)
        ensures ghost_call <==> (self == CallSiteKind::GhostCall || self == CallSiteKind::LawHintRef)
    {
        match self {
            CallSiteKind::GhostCall | CallSiteKind::LawHintRef => true,
            _ => false,
        }
    }

    /// Whether this call edge is backed directly by a Core₀ instruction or terminator (`Core0View`).
    pub open(pub) fn is_core_backed(self) -> (core: bool)
        ensures core <==> (self.tag() <= 4u8)
    {
        self.tag() <= 4u8
    }
}

impl Copy for CallSiteKind {
    open(pub) fn copy(&self) -> (r: CallSiteKind)
        ensures r == *self
    {
        match self {
            CallSiteKind::DirectExec => CallSiteKind::DirectExec,
            CallSiteKind::TailCallExec => CallSiteKind::TailCallExec,
            CallSiteKind::IndirectFnRef => CallSiteKind::IndirectFnRef,
            CallSiteKind::ExternCall => CallSiteKind::ExternCall,
            CallSiteKind::ExtOpCall => CallSiteKind::ExtOpCall,
            CallSiteKind::DropGlue => CallSiteKind::DropGlue,
            CallSiteKind::HandlerDispatch => CallSiteKind::HandlerDispatch,
            CallSiteKind::GhostCall => CallSiteKind::GhostCall,
            CallSiteKind::LawHintRef => CallSiteKind::LawHintRef,
            CallSiteKind::ComptimeCall => CallSiteKind::ComptimeCall,
        }
    }
}

impl Clone for CallSiteKind {
    open(pub) fn clone(&self) -> (c: CallSiteKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CallSiteKind {
    open(pub) fn eq(&self, other: &CallSiteKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([CallSiteKind::eq, CallSiteKind::tag]);
}

/// One resolved directed call edge `caller -> callee` in `CallGraphView`.
pub struct CallEdge {
    /// Stable `ItemId` of the calling function, law, const, or expander.
    pub caller: ItemId,
    /// Stable `ItemId` of the called function, law, extern, or `#[ext_op]` ghost def.
    pub callee: ItemId,
    /// Semantic classification of this call edge.
    pub kind: CallSiteKind,
    /// Core₀ program point `Pt { blk, at }` when backed by `Core0View`.
    pub core_pt: Option<Pt>,
    /// Source span of the call or hint site.
    pub span: SourceSpan,
    /// True when this edge unfolds `callee`'s closed body via an explicit `f::body` hint.
    pub is_body_dep: bool,
}

impl Copy for CallEdge {
    open(pub) fn copy(&self) -> (r: CallEdge)
        ensures r == *self
    {
        CallEdge {
            caller: self.caller,
            callee: self.callee,
            kind: self.kind,
            core_pt: self.core_pt.copy(),
            span: self.span.copy(),
            is_body_dep: self.is_body_dep,
        }
    }
}

impl Clone for CallEdge {
    open(pub) fn clone(&self) -> (c: CallEdge)
        ensures c == *self
    {
        self.copy()
    }
}

/// Syntactic/semantic context in which item `user` references nominal type `used_type`.
pub enum TypeUseKind {
    /// Function or law formal parameter type.
    ParamType,
    /// Function return type (exec or ghost part).
    ReturnType,
    /// Field type inside a `struct` or `ghost struct`.
    StructField,
    /// Payload field type inside an `enum` or `ghost enum` variant.
    EnumVariantField,
    /// Self type of an inherent or trait `impl`.
    ImplSelfType,
    /// Implemented trait reference of `impl Trait for Self`.
    ImplTraitType,
    /// Generic type parameter trait bound (`T: Bound`).
    GenericBound,
    /// Typed local variable, expression, or cast inside a body.
    LocalOrExprType,
    /// Right-hand side of a `type` or `ghost type` alias.
    TypeAliasRhs,
    /// Type mentioned inside a `requires`/`ensures`/`invariant`/`exits`/`ok_if` clause.
    ContractClause,
}

impl Copy for TypeUseKind {
    open(pub) fn copy(&self) -> (r: TypeUseKind)
        ensures r == *self
    {
        match self {
            TypeUseKind::ParamType => TypeUseKind::ParamType,
            TypeUseKind::ReturnType => TypeUseKind::ReturnType,
            TypeUseKind::StructField => TypeUseKind::StructField,
            TypeUseKind::EnumVariantField => TypeUseKind::EnumVariantField,
            TypeUseKind::ImplSelfType => TypeUseKind::ImplSelfType,
            TypeUseKind::ImplTraitType => TypeUseKind::ImplTraitType,
            TypeUseKind::GenericBound => TypeUseKind::GenericBound,
            TypeUseKind::LocalOrExprType => TypeUseKind::LocalOrExprType,
            TypeUseKind::TypeAliasRhs => TypeUseKind::TypeAliasRhs,
            TypeUseKind::ContractClause => TypeUseKind::ContractClause,
        }
    }
}

impl Clone for TypeUseKind {
    open(pub) fn clone(&self) -> (c: TypeUseKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for TypeUseKind {
    open(pub) fn eq(&self, other: &TypeUseKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (TypeUseKind::ParamType, TypeUseKind::ParamType)
            | (TypeUseKind::ReturnType, TypeUseKind::ReturnType)
            | (TypeUseKind::StructField, TypeUseKind::StructField)
            | (TypeUseKind::EnumVariantField, TypeUseKind::EnumVariantField)
            | (TypeUseKind::ImplSelfType, TypeUseKind::ImplSelfType)
            | (TypeUseKind::ImplTraitType, TypeUseKind::ImplTraitType)
            | (TypeUseKind::GenericBound, TypeUseKind::GenericBound)
            | (TypeUseKind::LocalOrExprType, TypeUseKind::LocalOrExprType)
            | (TypeUseKind::TypeAliasRhs, TypeUseKind::TypeAliasRhs)
            | (TypeUseKind::ContractClause, TypeUseKind::ContractClause) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([TypeUseKind::eq]);
}

/// Directed type-reference edge `user -> used_type` powering `codedb --type-users`.
pub struct TypeUseEdge {
    /// Item that references `used_type`.
    pub user: ItemId,
    /// Nominal `struct`, `enum`, `effect`, `trait`, or `type` item referenced.
    pub used_type: ItemId,
    /// Role of this type reference.
    pub kind: TypeUseKind,
    /// Source span of the type usage.
    pub span: SourceSpan,
}

impl Copy for TypeUseEdge {
    open(pub) fn copy(&self) -> (r: TypeUseEdge)
        ensures r == *self
    {
        TypeUseEdge {
            user: self.user,
            used_type: self.used_type,
            kind: self.kind,
            span: self.span.copy(),
        }
    }
}

impl Clone for TypeUseEdge {
    open(pub) fn clone(&self) -> (c: TypeUseEdge)
        ensures c == *self
    {
        self.copy()
    }
}

/// One strongly connected component in the whole-program call graph, ordered bottom-up
/// (`dep_sccs` always contain strictly smaller `SccId` ordinals).
pub struct SccNode {
    /// Deterministic topological SCC ordinal (`0` = leaves).
    pub id: SccId,
    /// Member items in canonical ascending `ItemId` order (`members.len() >= 1`).
    pub members: Vec<ItemId>,
    /// `NonRecursive`, `SelfRecursive`, or `MutualRecursive`.
    pub rec_kind: SccRecKind,
    /// True when this SCC consists of ghost definitions (`ghost fn` / `law`); false for exec SCCs.
    pub is_ghost_scc: bool,
    /// Outgoing dependency SCCs strictly preceding `self.id` in topological order.
    pub dep_sccs: Vec<SccId>,
}

impl Drop for SccNode {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SccNode { id: _, members, rec_kind: _, is_ghost_scc: _, dep_sccs } = self;
        let _ = (members, dep_sccs);
    }
}

/// Four kernel-evaluated ghost root categories subject to the call-tree lint.
pub enum KernelEvalRootKind {
    /// `impl Reflect::check` reflective decision checker.
    ReflectCheck,
    /// `impl Checker::check_fun` proof-carrying pass checker.
    CheckerCheckFun,
    /// `open(pub) ghost fn def` targeted by `#[ext_op(def)]`.
    ExtOpDef,
    /// `#[kernel("..")]` kernel-evaluated ghost definition.
    KernelBoundDef,
}

impl Copy for KernelEvalRootKind {
    open(pub) fn copy(&self) -> (r: KernelEvalRootKind)
        ensures r == *self
    {
        match self {
            KernelEvalRootKind::ReflectCheck => KernelEvalRootKind::ReflectCheck,
            KernelEvalRootKind::CheckerCheckFun => KernelEvalRootKind::CheckerCheckFun,
            KernelEvalRootKind::ExtOpDef => KernelEvalRootKind::ExtOpDef,
            KernelEvalRootKind::KernelBoundDef => KernelEvalRootKind::KernelBoundDef,
        }
    }
}

impl Clone for KernelEvalRootKind {
    open(pub) fn clone(&self) -> (c: KernelEvalRootKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for KernelEvalRootKind {
    open(pub) fn eq(&self, other: &KernelEvalRootKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (KernelEvalRootKind::ReflectCheck, KernelEvalRootKind::ReflectCheck)
            | (KernelEvalRootKind::CheckerCheckFun, KernelEvalRootKind::CheckerCheckFun)
            | (KernelEvalRootKind::ExtOpDef, KernelEvalRootKind::ExtOpDef)
            | (KernelEvalRootKind::KernelBoundDef, KernelEvalRootKind::KernelBoundDef) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([KernelEvalRootKind::eq]);
}

/// One derived kernel-evaluated ghost root powering the transitive call-tree lint.
pub struct KernelEvalRoot {
    /// Stable `ItemId` of the root ghost definition.
    pub item: ItemId,
    /// Root classification (`ReflectCheck`, `CheckerCheckFun`, `ExtOpDef`, `KernelBoundDef`).
    pub kind: KernelEvalRootKind,
    /// Source span of the root declaration.
    pub span: SourceSpan,
}

impl Copy for KernelEvalRoot {
    open(pub) fn copy(&self) -> (r: KernelEvalRoot)
        ensures r == *self
    {
        KernelEvalRoot { item: self.item, kind: self.kind, span: self.span.copy() }
    }
}

impl Clone for KernelEvalRoot {
    open(pub) fn clone(&self) -> (c: KernelEvalRoot)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Invariants (Completeness, Topological SCCs, Closure) -----------------------

/// Ghost predicate: `sccs` are indexed `sccs[i].id == SccId(i as u32)`, non-empty, and every
/// dependency SCC in `sccs[i].dep_sccs` has strictly smaller ordinal (`< i`), guaranteeing a DAG.
pub open(pub) ghost fn sccs_topological_order_spec(sccs: Seq<SccNode>) -> Prop {
    forall i: Nat {
        i < sccs.len() ==> (
            (sccs.index_at(i).id.index() as Nat) == i
                && sccs.index_at(i).members.view().len() >= 1
                && (sccs.index_at(i).rec_kind == SccRecKind::NonRecursive
                    ==> sccs.index_at(i).members.view().len() == 1)
                && (sccs.index_at(i).rec_kind == SccRecKind::MutualRecursive
                    ==> sccs.index_at(i).members.view().len() >= 2)
                && forall d: Nat {
                    d < sccs.index_at(i).dep_sccs.view().len()
                        ==> (sccs.index_at(i).dep_sccs.view().index_at(d).index() as Nat) < i
                }
        )
    }
}

/// Ghost predicate (v1 invariant): every resolved direct internal call
/// (`CoreCalleeKind::Direct(callee_fid)`) in `core` whose caller and callee map to `ItemId`s has a
/// corresponding `CallEdge` in `edges` at the exact same `Pt`.
pub open(pub) ghost fn call_graph_covers_core_direct_calls_spec(
    core: &Core0View,
    edges: Seq<CallEdge>,
) -> Prop {
    forall fi: Nat, ci: Nat {
        (fi < core.funs().view().len()
            && ci < core.funs().view().index_at(fi).calls.view().len())
            ==> match (
                core.funs().view().index_at(fi).item_id,
                core.funs().view().index_at(fi).calls.view().index_at(ci).callee,
            ) {
                (Option::Some(caller_id), CoreCalleeKind::Direct(callee_fid)) => {
                    match core.item_for_fun(callee_fid) {
                        Option::Some(callee_id) => exists ei: Nat {
                            ei < edges.len()
                                && edges.index_at(ei).caller == caller_id
                                && edges.index_at(ei).callee == callee_id
                                && edges.index_at(ei).core_pt
                                    == Option::Some(core.funs().view().index_at(fi).calls.view().index_at(ci).pt)
                        },
                        Option::None => true,
                    }
                }
                _ => true,
            }
    }
}

/// Ghost predicate: every `KernelEvalRoot.item` belongs to the transitive `kernel_data_closure` slice.
pub open(pub) ghost fn kernel_data_closure_contains_roots_spec(
    roots: Seq<KernelEvalRoot>,
    closure: Seq<ItemId>,
) -> Prop {
    forall r: Nat {
        r < roots.len() ==> exists c: Nat {
            c < closure.len() && closure.index_at(c) == roots.index_at(r).item
        }
    }
}

// ---- `CallGraphView` (Whole-Program Call, Type-User & SCC Graph) ------------------------------------

/// Stable, versioned read-only whole-program call, type-user, and SCC graph.
///
/// Built from the compiler's resolved HIR + Core₀ views so code DB, LSP, and `tools/policy` see
/// every call the compiler sees.
pub struct CallGraphView {
    version: ViewVersion,
    call_edges: Vec<CallEdge>,
    type_use_edges: Vec<TypeUseEdge>,
    sccs: Vec<SccNode>,
    item_to_scc: Vec<(ItemId, SccId)>,
    kernel_eval_roots: Vec<KernelEvalRoot>,
    kernel_data_closure: Vec<ItemId>,
}

impl Drop for CallGraphView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CallGraphView {
            version: _,
            call_edges,
            type_use_edges,
            sccs,
            item_to_scc,
            kernel_eval_roots,
            kernel_data_closure,
        } = self;
        let _ = (call_edges, type_use_edges, sccs, item_to_scc, kernel_eval_roots, kernel_data_closure);
    }
}

impl CallGraphView {
    /// Stability tier of `CallGraphView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `CallGraphView` instance (currently `GRAPH_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Total number of directed call edges in the graph.
    pub fn call_edge_count(&self) -> (n: usize)
        ensures (n as Nat) == self.all_call_edges().view().len()
    {
        self.call_edges.len()
    }

    /// Total number of directed type-use edges in the graph.
    pub fn type_use_edge_count(&self) -> (n: usize)
        ensures (n as Nat) == self.all_type_use_edges().view().len()
    {
        self.type_use_edges.len()
    }

    /// Total number of strongly connected components in topological bottom-up order.
    pub fn scc_count(&self) -> (n: usize)
        ensures (n as Nat) == self.sccs().view().len()
    {
        self.sccs.len()
    }

    /// Read-only slice of all directed call edges in deterministic `(caller, callee, span)` order.
    pub fn all_call_edges(&self) -> (es: &[CallEdge])
        ensures true
    {
        self.call_edges.as_slice()
    }

    /// Read-only slice of all directed type-use edges in deterministic `(user, used_type, span)` order.
    pub fn all_type_use_edges(&self) -> (es: &[TypeUseEdge])
        ensures true
    {
        self.type_use_edges.as_slice()
    }

    /// All incoming call edges targeting `callee` (powers `codedb --callers`).
    pub fn callers(&self, callee: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.call_edge_count()
    {
        let mut out: Vec<CallEdge> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.call_edges.len()
            invariant i <= self.call_edges.len() && out.len() <= i
            decreases self.call_edges.len() - i
        {
            if self.call_edges[i].callee == callee {
                out.push(self.call_edges[i].copy());
            }
            i += 1usize;
        }
        out
    }

    /// All outgoing call edges originating from `caller` (powers `codedb --callees`).
    pub fn callees(&self, caller: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.call_edge_count()
    {
        let mut out: Vec<CallEdge> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.call_edges.len()
            invariant i <= self.call_edges.len() && out.len() <= i
            decreases self.call_edges.len() - i
        {
            if self.call_edges[i].caller == caller {
                out.push(self.call_edges[i].copy());
            }
            i += 1usize;
        }
        out
    }

    /// Distinct executable callee `ItemId`s directly called by `caller`.
    pub fn exec_callees(&self, caller: ItemId) -> (ids: Vec<ItemId>) with Alloc
        ensures ids.len() <= self.call_edge_count()
    {
        let mut out: Vec<ItemId> = Vec::new();
        let mut seen: HashMap<ItemId, bool> = HashMap::new();
        let mut i: usize = 0usize;
        while i < self.call_edges.len()
            invariant i <= self.call_edges.len() && out.len() <= i
            decreases self.call_edges.len() - i
        {
            let e = &self.call_edges[i];
            if e.caller == caller && e.kind.is_exec() && !seen.contains_key(&e.callee) {
                seen.insert(e.callee, true);
                out.push(e.callee);
            }
            i += 1usize;
        }
        out
    }

    /// Distinct ghost/proof callee `ItemId`s directly referenced by `caller`.
    pub fn ghost_callees(&self, caller: ItemId) -> (ids: Vec<ItemId>) with Alloc
        ensures ids.len() <= self.call_edge_count()
    {
        let mut out: Vec<ItemId> = Vec::new();
        let mut seen: HashMap<ItemId, bool> = HashMap::new();
        let mut i: usize = 0usize;
        while i < self.call_edges.len()
            invariant i <= self.call_edges.len() && out.len() <= i
            decreases self.call_edges.len() - i
        {
            let e = &self.call_edges[i];
            if e.caller == caller && e.kind.is_ghost() && !seen.contains_key(&e.callee) {
                seen.insert(e.callee, true);
                out.push(e.callee);
            }
            i += 1usize;
        }
        out
    }

    /// Shortest directed call path from `from` to `to` inclusive (powers `codedb --path`).
    pub fn shortest_call_path(&self, from: ItemId, to: ItemId) -> (path: Option<Vec<ItemId>>)
        with Alloc + Steps
        ensures match &path {
            Option::Some(p) => p.len() >= 1usize
                && p.view().index_at(0) == from
                && p.view().index_at(p.view().len() - 1) == to,
            Option::None => true,
        }
    {
        if from == to {
            let mut single: Vec<ItemId> = Vec::with_capacity(1usize);
            single.push(from);
            return Option::Some(single);
        }

        let (nodes, node_to_idx, adj) = build_edge_adjacency(self.call_edges.as_slice());
        let start_idx = match node_to_idx.get(&from) {
            Option::Some(idx) => *idx,
            Option::None => return Option::None,
        };
        let target_idx = match node_to_idx.get(&to) {
            Option::Some(idx) => *idx,
            Option::None => return Option::None,
        };

        let n = nodes.len();
        let mut visited: Vec<bool> = Vec::filled(n, false);
        let mut parent: Vec<Option<usize>> = Vec::filled(n, Option::None);
        let mut queue: Vec<usize> = Vec::with_capacity(n);
        visited.update(start_idx, |v| {
            *v = true;
        });
        queue.push(start_idx);

        let mut head: usize = 0usize;
        let mut found = false;
        while head < queue.len() && head < n
            invariant head <= queue.len() && queue.len() <= n
            decreases n - head
        {
            Steps::tick(1u64);
            let u = queue[head];
            head += 1usize;
            if u < adj.len() {
                let nbrs = &adj[u];
                let mut ni: usize = 0usize;
                while ni < nbrs.len()
                    invariant ni <= nbrs.len()
                    decreases nbrs.len() - ni
                {
                    let v = nbrs[ni];
                    if v < n && !visited[v] {
                        visited.update(v, |flag| {
                            *flag = true;
                        });
                        parent.update(v, |p| {
                            *p = Option::Some(u);
                        });
                        if v == target_idx {
                            found = true;
                            break;
                        }
                        if queue.len() < n {
                            queue.push(v);
                        }
                    }
                    ni += 1usize;
                }
            }
            if found {
                break;
            }
        }

        if !found {
            return Option::None;
        }

        // Reconstruct shortest path from target_idx back to start_idx, then reverse.
        let mut rev: Vec<ItemId> = Vec::new();
        let mut cur = target_idx;
        let mut steps: usize = 0usize;
        while steps < n
            invariant steps <= n && cur < n
            decreases n - steps
        {
            rev.push(nodes[cur]);
            if cur == start_idx {
                break;
            }
            match parent[cur] {
                Option::Some(p) => {
                    if p < n {
                        cur = p;
                    } else {
                        return Option::None;
                    }
                }
                Option::None => return Option::None,
            }
            steps += 1usize;
        }

        if rev.len() == 0usize || rev[rev.len() - 1usize] != from {
            return Option::None;
        }

        let mut out: Vec<ItemId> = Vec::with_capacity(rev.len());
        let mut k = rev.len();
        while k > 0usize
            invariant k <= rev.len() && out.len() + k == rev.len()
            decreases k
        {
            k -= 1usize;
            out.push(rev[k]);
        }
        Option::Some(out)
    }

    /// All items transitively reachable from `root` along call edges (in deterministic BFS order).
    pub fn transitive_callees(&self, root: ItemId) -> (ids: Vec<ItemId>) with Alloc + Steps
        ensures true
    {
        let (nodes, node_to_idx, adj) = build_edge_adjacency(self.call_edges.as_slice());
        let start_idx = match node_to_idx.get(&root) {
            Option::Some(idx) => *idx,
            Option::None => return Vec::new(),
        };
        let n = nodes.len();
        let mut expanded: Vec<bool> = Vec::filled(n, false);
        let mut reached: Vec<bool> = Vec::filled(n, false);
        let mut queue: Vec<usize> = Vec::with_capacity(n);
        let mut out: Vec<ItemId> = Vec::new();

        expanded.update(start_idx, |f| {
            *f = true;
        });
        queue.push(start_idx);

        let mut head: usize = 0usize;
        while head < queue.len() && head < n
            invariant head <= queue.len() && queue.len() <= n
            decreases n - head
        {
            Steps::tick(1u64);
            let u = queue[head];
            head += 1usize;
            if u < adj.len() {
                let nbrs = &adj[u];
                let mut ni: usize = 0usize;
                while ni < nbrs.len()
                    invariant ni <= nbrs.len()
                    decreases nbrs.len() - ni
                {
                    let v = nbrs[ni];
                    if v < n {
                        if !reached[v] {
                            reached.update(v, |r| {
                                *r = true;
                            });
                            out.push(nodes[v]);
                        }
                        if !expanded[v] {
                            expanded.update(v, |e| {
                                *e = true;
                            });
                            if queue.len() < n {
                                queue.push(v);
                            }
                        }
                    }
                    ni += 1usize;
                }
            }
        }
        out
    }

    /// All items referencing nominal type `ty_item` (powers `codedb --type-users`).
    pub fn type_users(&self, ty_item: ItemId) -> (es: Vec<TypeUseEdge>) with Alloc
        ensures es.len() <= self.type_use_edge_count()
    {
        let mut out: Vec<TypeUseEdge> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.type_use_edges.len()
            invariant i <= self.type_use_edges.len() && out.len() <= i
            decreases self.type_use_edges.len() - i
        {
            if self.type_use_edges[i].used_type == ty_item {
                out.push(self.type_use_edges[i].copy());
            }
            i += 1usize;
        }
        out
    }

    /// All nominal types referenced by item `user_item`.
    pub fn types_used_by(&self, user_item: ItemId) -> (es: Vec<TypeUseEdge>) with Alloc
        ensures es.len() <= self.type_use_edge_count()
    {
        let mut out: Vec<TypeUseEdge> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.type_use_edges.len()
            invariant i <= self.type_use_edges.len() && out.len() <= i
            decreases self.type_use_edges.len() - i
        {
            if self.type_use_edges[i].user == user_item {
                out.push(self.type_use_edges[i].copy());
            }
            i += 1usize;
        }
        out
    }

    /// Read-only slice of all SCCs in deterministic bottom-up topological order.
    pub fn sccs(&self) -> (xs: &[SccNode])
        ensures true
    {
        self.sccs.as_slice()
    }

    /// Borrows SCC `id`, if `id.as_usize() < self.scc_count()`.
    pub fn scc(&self, id: SccId) -> (node: Option<&SccNode>)
        ensures match node {
            Option::Some(n) => n.id == id,
            Option::None => true,
        }
    {
        let idx = id.as_usize();
        if idx < self.sccs.len() && self.sccs[idx].id == id {
            return Option::Some(&self.sccs[idx]);
        }
        let mut i: usize = 0usize;
        while i < self.sccs.len()
            invariant i <= self.sccs.len()
            decreases self.sccs.len() - i
        {
            if self.sccs[i].id == id {
                return Option::Some(&self.sccs[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Looks up the SCC containing `item`, if `item` participates in the call graph.
    pub fn scc_of(&self, item: ItemId) -> (id: Option<SccId>)
        ensures true
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.item_to_scc.len();
        while lo < hi
            invariant lo <= hi && hi <= self.item_to_scc.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.item_to_scc[mid].0.cmp(&item) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return Option::Some(self.item_to_scc[mid].1),
            }
        }
        let mut i: usize = 0usize;
        while i < self.item_to_scc.len()
            invariant i <= self.item_to_scc.len()
            decreases self.item_to_scc.len() - i
        {
            if self.item_to_scc[i].0 == item {
                return Option::Some(self.item_to_scc[i].1);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Whether `item` belongs to a self-recursive or mutually recursive SCC.
    pub fn is_recursive(&self, item: ItemId) -> (rec: bool)
        ensures true
    {
        match self.scc_of(item) {
            Option::Some(sid) => match self.scc(sid) {
                Option::Some(node) => node.rec_kind != SccRecKind::NonRecursive,
                Option::None => false,
            },
            Option::None => false,
        }
    }

    /// Derived kernel-evaluated ghost roots (`Reflect::check`, `Checker::check_fun`, `#[ext_op]`, `#[kernel]`).
    pub fn kernel_eval_roots(&self) -> (rs: &[KernelEvalRoot])
        ensures true
    {
        self.kernel_eval_roots.as_slice()
    }

    /// All ghost items transitively reachable from `kernel_eval_roots` (subject to rules).
    pub fn kernel_data_reachable_items(&self) -> (ids: &[ItemId])
        ensures true
    {
        self.kernel_data_closure.as_slice()
    }

    /// Whether `item` lies in the transitive kernel-evaluated ghost call tree.
    pub fn is_kernel_data_reachable(&self, item: ItemId) -> (yes: bool)
        ensures true
    {
        let mut lo: usize = 0usize;
        let mut hi: usize = self.kernel_data_closure.len();
        while lo < hi
            invariant lo <= hi && hi <= self.kernel_data_closure.len()
            decreases hi - lo
        {
            let mid = lo + (hi - lo) / 2usize;
            match self.kernel_data_closure[mid].cmp(&item) {
                Ordering::Less => lo = mid + 1usize,
                Ordering::Greater => hi = mid,
                Ordering::Equal => return true,
            }
        }
        let mut i: usize = 0usize;
        while i < self.kernel_data_closure.len()
            invariant i <= self.kernel_data_closure.len()
            decreases self.kernel_data_closure.len() - i
        {
            if self.kernel_data_closure[i] == item {
                return true;
            }
            i += 1usize;
        }
        false
    }

    /// Builds a complete whole-program `CallGraphView` directly from resolved HIR, Core₀, proof
    /// models, and attributes so zero calls are dropped.
    pub fn build(
        hir: &HirView,
        hir_arena: &HirArena,
        core: &Core0View,
        model: &ModelView,
        attrs: &AttrView,
    ) -> (graph: CallGraphView) with Alloc + Steps
        requires hir.item_count() == hir_arena.item_count()
        ensures graph.stability_tier().is_stable()
        ensures graph.version() == GRAPH_VIEW_VERSION
        ensures sccs_topological_order_spec(graph.sccs().view())
        ensures call_graph_covers_core_direct_calls_spec(core, graph.all_call_edges().view())
        ensures kernel_data_closure_contains_roots_spec(
            graph.kernel_eval_roots().view(),
            graph.kernel_data_reachable_items().view(),
        )
    {
        let n_items = hir_arena.items.len();

        // Dense HirItemId -> stable ItemId table for O(1) resolution.
        let mut hir_to_item: Vec<ItemId> = Vec::with_capacity(n_items);
        let mut hi: usize = 0usize;
        while hi < n_items
            invariant hi <= n_items && hir_to_item.len() == hi
            decreases n_items - hi
        {
            let sid = match hir.item_by_hir_id(hir_arena.items[hi].id) {
                Option::Some(id) => id,
                Option::None => ItemId::from_raw(hir_arena.items[hi].id.index()),
            };
            hir_to_item.push(sid);
            hi += 1usize;
        }

        // Index #[ext_op] OpKey -> ghost_def_item and ExternId -> ItemId for Core₀ edge attribution.
        let ext_ops = attrs.ext_ops();
        let mut opkey_to_def: HashMap<OpKey, ItemId> = HashMap::with_capacity(ext_ops.len());
        let mut eoi: usize = 0usize;
        while eoi < ext_ops.len()
            invariant eoi <= ext_ops.len()
            decreases ext_ops.len() - eoi
        {
            opkey_to_def.insert(ext_ops[eoi].op_key, ext_ops[eoi].ghost_def_item);
            eoi += 1usize;
        }

        let core_externs = core.externs();
        let extern_attrs = attrs.extern_attrs();
        let mut ext_id_to_item: HashMap<ExternId, ItemId> =
            HashMap::with_capacity(core_externs.len());
        let mut cei: usize = 0usize;
        while cei < core_externs.len()
            invariant cei <= core_externs.len()
            decreases core_externs.len() - cei
        {
            match core_externs[cei].item_id {
                Option::Some(iid) => {
                    ext_id_to_item.insert(core_externs[cei].extern_id, iid);
                }
                Option::None => {
                    let sym = core_externs[cei].symbol.as_str();
                    if !sym.is_empty() {
                        let mut ea_i: usize = 0usize;
                        while ea_i < extern_attrs.len()
                            invariant ea_i <= extern_attrs.len()
                            decreases extern_attrs.len() - ea_i
                        {
                            if extern_attrs[ea_i].symbol.as_str() == sym {
                                ext_id_to_item.insert(
                                    core_externs[cei].extern_id,
                                    extern_attrs[ea_i].item_id,
                                );
                                break;
                            }
                            ea_i += 1usize;
                        }
                    }
                }
            }
            cei += 1usize;
        }

        let mut call_edges: Vec<CallEdge> = Vec::new();

        // 1. Collect every Core₀ call, tail-call, FnRef, Extern, and ExtOp edge.
        let core_funs = core.funs();
        let mut fi: usize = 0usize;
        while fi < core_funs.len()
            invariant fi <= core_funs.len()
            decreases core_funs.len() - fi
        {
            Steps::tick(1u64);
            let cf = &core_funs[fi];
            if let Option::Some(caller_id) = cf.item_id {
                let fallback_span = item_span_or_zero(hir, caller_id);
                let mut ci: usize = 0usize;
                while ci < cf.calls.len()
                    invariant ci <= cf.calls.len()
                    decreases cf.calls.len() - ci
                {
                    let cs = &cf.calls[ci];
                    let span = match cs.span {
                        Option::Some(sp) => sp.copy(),
                        Option::None => fallback_span.copy(),
                    };
                    match cs.callee {
                        CoreCalleeKind::Direct(callee_fid) => {
                            if let Option::Some(callee_id) = core.item_for_fun(callee_fid) {
                                let kind = if cs.is_tailcall {
                                    CallSiteKind::TailCallExec
                                } else {
                                    CallSiteKind::DirectExec
                                };
                                call_edges.push(CallEdge {
                                    caller: caller_id,
                                    callee: callee_id,
                                    kind,
                                    core_pt: Option::Some(cs.pt),
                                    span,
                                    is_body_dep: false,
                                });
                            }
                        }
                        CoreCalleeKind::FnRef(callee_fid) => {
                            if let Option::Some(callee_id) = core.item_for_fun(callee_fid) {
                                call_edges.push(CallEdge {
                                    caller: caller_id,
                                    callee: callee_id,
                                    kind: CallSiteKind::IndirectFnRef,
                                    core_pt: Option::Some(cs.pt),
                                    span,
                                    is_body_dep: false,
                                });
                            }
                        }
                        CoreCalleeKind::Extern(callee_eid) => {
                            if let Option::Some(callee_id) = ext_id_to_item.get(&callee_eid) {
                                call_edges.push(CallEdge {
                                    caller: caller_id,
                                    callee: *callee_id,
                                    kind: CallSiteKind::ExternCall,
                                    core_pt: Option::Some(cs.pt),
                                    span,
                                    is_body_dep: false,
                                });
                            }
                        }
                        CoreCalleeKind::ExtOp(op_key) => {
                            if let Option::Some(ghost_def) = opkey_to_def.get(&op_key) {
                                call_edges.push(CallEdge {
                                    caller: caller_id,
                                    callee: *ghost_def,
                                    kind: CallSiteKind::ExtOpCall,
                                    core_pt: Option::Some(cs.pt),
                                    span,
                                    is_body_dep: false,
                                });
                            }
                        }
                        CoreCalleeKind::Indirect => {}
                    }
                    ci += 1usize;
                }
            }
            fi += 1usize;
        }

        // 2. Link every #[ext_op(def)] exec wrapper to its ghost def item.
        let mut eoi2: usize = 0usize;
        while eoi2 < ext_ops.len()
            invariant eoi2 <= ext_ops.len()
            decreases ext_ops.len() - eoi2
        {
            call_edges.push(CallEdge {
                caller: ext_ops[eoi2].exec_item,
                callee: ext_ops[eoi2].ghost_def_item,
                kind: CallSiteKind::ExtOpCall,
                core_pt: Option::None,
                span: ext_ops[eoi2].span.copy(),
                is_body_dep: false,
            });
            eoi2 += 1usize;
        }

        // 3. Collect explicit `[f::body]` law dependency edges from ModelView.
        let model_body_deps = model.body_deps();
        let mut bdi: usize = 0usize;
        while bdi < model_body_deps.len()
            invariant bdi <= model_body_deps.len()
            decreases model_body_deps.len() - bdi
        {
            let bd = &model_body_deps[bdi];
            call_edges.push(CallEdge {
                caller: bd.dependent_law,
                callee: bd.target_item,
                kind: CallSiteKind::LawHintRef,
                core_pt: Option::None,
                span: bd.span.copy(),
                is_body_dep: true,
            });
            bdi += 1usize;
        }

        // 4. Scan HIR items for ghost calls, law hints, comptime calls, handler dispatches,
        //    unelaborated exec calls, and whole-program type-use edges.
        let mut type_use_edges: Vec<TypeUseEdge> = Vec::new();
        let mut expr_stamp: Vec<u32> = Vec::filled(hir_arena.exprs.len(), 0u32);
        let mut cur_expr_stamp: u32 = 0u32;
        let mut ty_stamp: Vec<u32> = Vec::filled(hir_arena.types.len(), 0u32);
        let mut cur_ty_stamp: u32 = 0u32;

        let mut ii: usize = 0usize;
        while ii < n_items
            invariant ii <= n_items
            decreases n_items - ii
        {
            Steps::tick(1u64);
            let hir_it = &hir_arena.items[ii];
            let owner_id = hir_to_item[ii];

            // Generic parameter trait bounds and const-generic types.
            let mut gi: usize = 0usize;
            while gi < hir_it.generics.len()
                invariant gi <= hir_it.generics.len()
                decreases hir_it.generics.len() - gi
            {
                let gid = hir_it.generics[gi].index() as usize;
                if gid < hir_arena.generics.len() {
                    let gparam = &hir_arena.generics[gid];
                    match &gparam.kind {
                        HirGenericKind::Type { trait_bounds, .. } => {
                            let mut tbi: usize = 0usize;
                            while tbi < trait_bounds.len()
                                invariant tbi <= trait_bounds.len()
                                decreases trait_bounds.len() - tbi
                            {
                                if let Option::Some(bound_id) =
                                    map_hir_id(hir_to_item.as_slice(), trait_bounds[tbi])
                                {
                                    type_use_edges.push(TypeUseEdge {
                                        user: owner_id,
                                        used_type: bound_id,
                                        kind: TypeUseKind::GenericBound,
                                        span: gparam.span.copy(),
                                    });
                                }
                                tbi += 1usize;
                            }
                        }
                        HirGenericKind::Const { ty } => {
                            collect_type_uses(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                *ty,
                                TypeUseKind::ParamType,
                                gparam.span.copy(),
                                &mut ty_stamp,
                                &mut cur_ty_stamp,
                                &mut type_use_edges,
                            );
                        }
                        HirGenericKind::Effect => {}
                    }
                }
                gi += 1usize;
            }

            match &hir_it.kind {
                HirItemKind::Fn { mode, params, ret_parts, clauses, body, .. } => {
                    let mut pi: usize = 0usize;
                    while pi < params.len()
                        invariant pi <= params.len()
                        decreases params.len() - pi
                    {
                        if let Option::Some(loc) = hir_arena.get_local(params[pi]) {
                            collect_type_uses(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                loc.ty,
                                TypeUseKind::ParamType,
                                loc.span.copy(),
                                &mut ty_stamp,
                                &mut cur_ty_stamp,
                                &mut type_use_edges,
                            );
                        }
                        pi += 1usize;
                    }
                    let mut ri: usize = 0usize;
                    while ri < ret_parts.len()
                        invariant ri <= ret_parts.len()
                        decreases ret_parts.len() - ri
                    {
                        collect_type_uses(
                            hir_arena,
                            hir_to_item.as_slice(),
                            owner_id,
                            ret_parts[ri].ty,
                            TypeUseKind::ReturnType,
                            hir_it.span.copy(),
                            &mut ty_stamp,
                            &mut cur_ty_stamp,
                            &mut type_use_edges,
                        );
                        ri += 1usize;
                    }
                    let has_core_fun = core.fun_for_item(owner_id).is_some();
                    collect_hir_clause_calls(
                        hir_arena,
                        hir_to_item.as_slice(),
                        owner_id,
                        clauses.as_slice(),
                        &mut expr_stamp,
                        &mut cur_expr_stamp,
                        &mut call_edges,
                    );
                    if let Option::Some(bid) = body {
                        if let Option::Some(b) = hir_arena.get_body(*bid) {
                            collect_hir_expr_calls(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                b.root,
                                *mode == HirMode::Ghost,
                                !has_core_fun,
                                false,
                                &mut expr_stamp,
                                &mut cur_expr_stamp,
                                &mut call_edges,
                            );
                        }
                    }
                }
                HirItemKind::Law { params, clauses, body, body_dep_targets, .. } => {
                    let mut pi: usize = 0usize;
                    while pi < params.len()
                        invariant pi <= params.len()
                        decreases params.len() - pi
                    {
                        if let Option::Some(loc) = hir_arena.get_local(params[pi]) {
                            collect_type_uses(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                loc.ty,
                                TypeUseKind::ParamType,
                                loc.span.copy(),
                                &mut ty_stamp,
                                &mut cur_ty_stamp,
                                &mut type_use_edges,
                            );
                        }
                        pi += 1usize;
                    }
                    collect_hir_clause_calls(
                        hir_arena,
                        hir_to_item.as_slice(),
                        owner_id,
                        clauses.as_slice(),
                        &mut expr_stamp,
                        &mut cur_expr_stamp,
                        &mut call_edges,
                    );
                    if let Option::Some(bid) = body {
                        if let Option::Some(b) = hir_arena.get_body(*bid) {
                            collect_hir_expr_calls(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                b.root,
                                true,
                                false,
                                false,
                                &mut expr_stamp,
                                &mut cur_expr_stamp,
                                &mut call_edges,
                            );
                        }
                    }
                    let mut di: usize = 0usize;
                    while di < body_dep_targets.len()
                        invariant di <= body_dep_targets.len()
                        decreases body_dep_targets.len() - di
                    {
                        if let Option::Some(dep_id) =
                            map_hir_id(hir_to_item.as_slice(), body_dep_targets[di])
                        {
                            call_edges.push(CallEdge {
                                caller: owner_id,
                                callee: dep_id,
                                kind: CallSiteKind::LawHintRef,
                                core_pt: Option::None,
                                span: hir_it.span.copy(),
                                is_body_dep: true,
                            });
                        }
                        di += 1usize;
                    }
                }
                HirItemKind::Struct { fields, .. } => {
                    let mut sfi: usize = 0usize;
                    while sfi < fields.len()
                        invariant sfi <= fields.len()
                        decreases fields.len() - sfi
                    {
                        let fid = fields[sfi].index() as usize;
                        if fid < hir_arena.fields.len() {
                            let fld = &hir_arena.fields[fid];
                            collect_type_uses(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                fld.ty,
                                TypeUseKind::StructField,
                                fld.span.copy(),
                                &mut ty_stamp,
                                &mut cur_ty_stamp,
                                &mut type_use_edges,
                            );
                        }
                        sfi += 1usize;
                    }
                }
                HirItemKind::Enum { variants, .. } => {
                    let mut vi: usize = 0usize;
                    while vi < variants.len()
                        invariant vi <= variants.len()
                        decreases variants.len() - vi
                    {
                        let vid = variants[vi].index() as usize;
                        if vid < hir_arena.variants.len() {
                            let var = &hir_arena.variants[vid];
                            let mut vfi: usize = 0usize;
                            while vfi < var.fields.len()
                                invariant vfi <= var.fields.len()
                                decreases var.fields.len() - vfi
                            {
                                let fid = var.fields[vfi].index() as usize;
                                if fid < hir_arena.fields.len() {
                                    let fld = &hir_arena.fields[fid];
                                    collect_type_uses(
                                        hir_arena,
                                        hir_to_item.as_slice(),
                                        owner_id,
                                        fld.ty,
                                        TypeUseKind::EnumVariantField,
                                        fld.span.copy(),
                                        &mut ty_stamp,
                                        &mut cur_ty_stamp,
                                        &mut type_use_edges,
                                    );
                                }
                                vfi += 1usize;
                            }
                        }
                        vi += 1usize;
                    }
                }
                HirItemKind::Impl { trait_item, self_ty, .. } => {
                    collect_type_uses(
                        hir_arena,
                        hir_to_item.as_slice(),
                        owner_id,
                        *self_ty,
                        TypeUseKind::ImplSelfType,
                        hir_it.span.copy(),
                        &mut ty_stamp,
                        &mut cur_ty_stamp,
                        &mut type_use_edges,
                    );
                    if let Option::Some(tid) = trait_item {
                        if let Option::Some(mapped_tid) = map_hir_id(hir_to_item.as_slice(), *tid) {
                            type_use_edges.push(TypeUseEdge {
                                user: owner_id,
                                used_type: mapped_tid,
                                kind: TypeUseKind::ImplTraitType,
                                span: hir_it.span.copy(),
                            });
                        }
                    }
                }
                HirItemKind::Const { mode, ty, body } => {
                    collect_type_uses(
                        hir_arena,
                        hir_to_item.as_slice(),
                        owner_id,
                        *ty,
                        TypeUseKind::LocalOrExprType,
                        hir_it.span.copy(),
                        &mut ty_stamp,
                        &mut cur_ty_stamp,
                        &mut type_use_edges,
                    );
                    if let Option::Some(bid) = body {
                        if let Option::Some(b) = hir_arena.get_body(*bid) {
                            collect_hir_expr_calls(
                                hir_arena,
                                hir_to_item.as_slice(),
                                owner_id,
                                b.root,
                                *mode == HirMode::Ghost,
                                false,
                                true,
                                &mut expr_stamp,
                                &mut cur_expr_stamp,
                                &mut call_edges,
                            );
                        }
                    }
                }
                HirItemKind::TypeAlias { rhs, .. } => {
                    if let Option::Some(ty) = rhs {
                        collect_type_uses(
                            hir_arena,
                            hir_to_item.as_slice(),
                            owner_id,
                            *ty,
                            TypeUseKind::TypeAliasRhs,
                            hir_it.span.copy(),
                            &mut ty_stamp,
                            &mut cur_ty_stamp,
                            &mut type_use_edges,
                        );
                    }
                }
                HirItemKind::ComptimeCall { callee, args } => {
                    if let Option::Some(callee_id) = map_hir_id(hir_to_item.as_slice(), *callee) {
                        call_edges.push(CallEdge {
                            caller: owner_id,
                            callee: callee_id,
                            kind: CallSiteKind::ComptimeCall,
                            core_pt: Option::None,
                            span: hir_it.span.copy(),
                            is_body_dep: false,
                        });
                    }
                    let mut ai: usize = 0usize;
                    while ai < args.len()
                        invariant ai <= args.len()
                        decreases args.len() - ai
                    {
                        collect_hir_expr_calls(
                            hir_arena,
                            hir_to_item.as_slice(),
                            owner_id,
                            args[ai],
                            false,
                            false,
                            true,
                            &mut expr_stamp,
                            &mut cur_expr_stamp,
                            &mut call_edges,
                        );
                        ai += 1usize;
                    }
                }
                HirItemKind::Mod { .. }
                | HirItemKind::Effect { .. }
                | HirItemKind::Trait { .. }
                | HirItemKind::EffectAlias { .. } => {}
            }
            ii += 1usize;
        }

        // Deterministically sort call edges and type-use edges in O(E log E).
        sort_call_edges(&mut call_edges);
        sort_type_use_edges(&mut type_use_edges);

        // 5. Compute deterministic bottom-up Tarjan SCC decomposition.
        let (sccs, item_to_scc) = compute_tarjan_sccs(hir, call_edges.as_slice());

        // 6. Derive kernel-evaluated ghost roots strictly from attributes and kernel traits.
        let kernel_eval_roots = derive_kernel_eval_roots(
            hir,
            hir_arena,
            hir_to_item.as_slice(),
            attrs,
        );

        // 7. Compute transitive reachability closure via multi-source BFS.
        let kernel_data_closure = compute_kernel_data_closure(
            kernel_eval_roots.as_slice(),
            call_edges.as_slice(),
        );

        CallGraphView {
            version: GRAPH_VIEW_VERSION,
            call_edges,
            type_use_edges,
            sccs,
            item_to_scc,
            kernel_eval_roots,
            kernel_data_closure,
        }
    }
}

// ---- Private Graph, Tarjan SCC & Reachability Helpers -----------------------------------------------

/// Returns the declaration span of `item_id` from `hir`, or a zero span if absent.
fn item_span_or_zero(hir: &HirView, item_id: ItemId) -> SourceSpan {
    match hir.item(item_id) {
        Option::Some(iv) => iv.span.copy(),
        Option::None => SourceSpan { file: Digest::ZERO, line: 0u32, col: 0u32, len: 0u32 },
    }
}

/// Maps a dense `HirItemId` through `table`.
fn map_hir_id(table: &[ItemId], hid: HirItemId) -> Option<ItemId> {
    let idx = hid.as_usize();
    if idx < table.len() {
        Option::Some(table[idx])
    } else {
        Option::None
    }
}

/// Builds a compact indexed directed adjacency list `(nodes, node_to_idx, adj)` from `edges`.
fn build_edge_adjacency(
    edges: &[CallEdge],
) -> (Vec<ItemId>, HashMap<ItemId, usize>, Vec<Vec<usize>>) with Alloc {
    let mut nodes: Vec<ItemId> = Vec::new();
    let mut node_to_idx: HashMap<ItemId, usize> = HashMap::new();

    let mut i: usize = 0usize;
    while i < edges.len()
        invariant i <= edges.len()
        decreases edges.len() - i
    {
        let u = edges[i].caller;
        if !node_to_idx.contains_key(&u) {
            let idx = nodes.len();
            node_to_idx.insert(u, idx);
            nodes.push(u);
        }
        let v = edges[i].callee;
        if !node_to_idx.contains_key(&v) {
            let idx = nodes.len();
            node_to_idx.insert(v, idx);
            nodes.push(v);
        }
        i += 1usize;
    }

    let n = nodes.len();
    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut k: usize = 0usize;
    while k < n
        invariant k <= n && adj.len() == k
        decreases n - k
    {
        adj.push(Vec::new());
        k += 1usize;
    }

    let mut ei: usize = 0usize;
    while ei < edges.len()
        invariant ei <= edges.len()
        decreases edges.len() - ei
    {
        let u_opt = node_to_idx.get(&edges[ei].caller);
        let v_opt = node_to_idx.get(&edges[ei].callee);
        if let (Option::Some(ui), Option::Some(vi)) = (u_opt, v_opt) {
            let u_idx = *ui;
            let v_idx = *vi;
            if u_idx < adj.len() {
                adj.update(u_idx, |nbrs| {
                    let mut present = false;
                    let mut j: usize = 0usize;
                    while j < nbrs.len()
                        invariant j <= nbrs.len()
                        decreases nbrs.len() - j
                    {
                        if nbrs[j] == v_idx {
                            present = true;
                            break;
                        }
                        j += 1usize;
                    }
                    if !present {
                        nbrs.push(v_idx);
                    }
                });
            }
        }
        ei += 1usize;
    }

    (nodes, node_to_idx, adj)
}

/// Iteratively collects all nominal type references reachable from `root_ty` into `out`.
fn collect_type_uses(
    arena: &HirArena,
    hir_to_item: &[ItemId],
    user: ItemId,
    root_ty: HirTyId,
    kind: TypeUseKind,
    span: SourceSpan,
    ty_stamp: &mut Vec<u32>,
    cur_stamp: &mut u32,
    out: &mut Vec<TypeUseEdge>,
) with Alloc {
    if *cur_stamp == u32::MAX {
        let mut z: usize = 0usize;
        while z < ty_stamp.len()
            invariant z <= ty_stamp.len()
            decreases ty_stamp.len() - z
        {
            ty_stamp.update(z, |s| {
                *s = 0u32;
            });
            z += 1usize;
        }
        *cur_stamp = 1u32;
    } else {
        *cur_stamp += 1u32;
    }
    let stamp = *cur_stamp;

    let mut stack: Vec<HirTyId> = Vec::new();
    push_ty_if_unvisited(root_ty, ty_stamp, stamp, &mut stack);

    let max_iters = arena.types.len();
    let mut iters: usize = 0usize;
    while stack.len() > 0usize && iters < max_iters
        invariant iters <= max_iters
        decreases max_iters - iters
    {
        iters += 1usize;
        let tid = match stack.pop() {
            Option::Some(t) => t,
            Option::None => break,
        };
        let ty = match arena.get_ty(tid) {
            Option::Some(t) => t,
            Option::None => continue,
        };
        match ty {
            HirType::Adt { item, args } => {
                if let Option::Some(used_id) = map_hir_id(hir_to_item, *item) {
                    out.push(TypeUseEdge {
                        user,
                        used_type: used_id,
                        kind,
                        span: span.copy(),
                    });
                }
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_ty_if_unvisited(args[ai], ty_stamp, stamp, &mut stack);
                    ai += 1usize;
                }
            }
            HirType::AssocType { self_ty, trait_id, .. } => {
                if let Option::Some(used_id) = map_hir_id(hir_to_item, *trait_id) {
                    out.push(TypeUseEdge {
                        user,
                        used_type: used_id,
                        kind,
                        span: span.copy(),
                    });
                }
                push_ty_if_unvisited(*self_ty, ty_stamp, stamp, &mut stack);
            }
            HirType::Slice(inner)
            | HirType::Array { elem: inner, .. }
            | HirType::Ref { inner, .. }
            | HirType::MutRef(inner)
            | HirType::RawPtr { inner, .. } => {
                push_ty_if_unvisited(*inner, ty_stamp, stamp, &mut stack);
            }
            HirType::Tuple(elems) => {
                let mut ei: usize = 0usize;
                while ei < elems.len()
                    invariant ei <= elems.len()
                    decreases elems.len() - ei
                {
                    push_ty_if_unvisited(elems[ei], ty_stamp, stamp, &mut stack);
                    ei += 1usize;
                }
            }
            HirType::GhostFn { params, ret }
            | HirType::Closure { params, ret, .. } => {
                let mut pi: usize = 0usize;
                while pi < params.len()
                    invariant pi <= params.len()
                    decreases params.len() - pi
                {
                    push_ty_if_unvisited(params[pi], ty_stamp, stamp, &mut stack);
                    pi += 1usize;
                }
                push_ty_if_unvisited(*ret, ty_stamp, stamp, &mut stack);
            }
            _ => {}
        }
    }
}

/// Pushes a `HirTyId` onto `stack` if not stamped in the current traversal.
fn push_ty_if_unvisited(
    tid: HirTyId,
    ty_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirTyId>,
) with Alloc {
    let idx = tid.index() as usize;
    if idx < ty_stamp.len() && ty_stamp[idx] != stamp {
        ty_stamp.update(idx, |s| {
            *s = stamp;
        });
        stack.push(tid);
    }
}

/// Pushes a `HirExprId` onto `stack` if not stamped in the current traversal.
fn push_hir_expr_if_unvisited(
    eid: HirExprId,
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
) with Alloc {
    let idx = eid.index() as usize;
    if idx < expr_stamp.len() && expr_stamp[idx] != stamp {
        expr_stamp.update(idx, |s| {
            *s = stamp;
        });
        stack.push(eid);
    }
}

/// Records law/tactic/hint edges and pushes nested expressions from a `HirByStep`.
fn visit_by_step_calls(
    hir_to_item: &[ItemId],
    caller: ItemId,
    step: &HirByStep,
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
    out: &mut Vec<CallEdge>,
    depth: u32,
) with Alloc
    decreases depth
{
    if depth == 0u32 {
        return;
    }
    match step {
        HirByStep::TacticCall { head, args, span, .. } => {
            if let Option::Some(head_id) = map_hir_id(hir_to_item, *head) {
                out.push(CallEdge {
                    caller,
                    callee: head_id,
                    kind: CallSiteKind::LawHintRef,
                    core_pt: Option::None,
                    span: span.copy(),
                    is_body_dep: false,
                });
            }
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                match &args[i] {
                    HirByArg::HintArg { is_body_hint, target_item, span: hspan, .. } => {
                        if let Option::Some(tid) = target_item {
                            if let Option::Some(target_id) = map_hir_id(hir_to_item, *tid) {
                                out.push(CallEdge {
                                    caller,
                                    callee: target_id,
                                    kind: CallSiteKind::LawHintRef,
                                    core_pt: Option::None,
                                    span: hspan.copy(),
                                    is_body_dep: *is_body_hint,
                                });
                            }
                        }
                    }
                    HirByArg::TermArg(e) | HirByArg::ComptimeVal(e) => {
                        push_hir_expr_if_unvisited(*e, expr_stamp, stamp, stack);
                    }
                    HirByArg::TacArg(nested) => {
                        visit_by_step_calls(
                            hir_to_item,
                            caller,
                            nested,
                            expr_stamp,
                            stamp,
                            stack,
                            out,
                            depth - 1u32,
                        );
                    }
                }
                i += 1usize;
            }
        }
        HirByStep::LawCall { law_item, args, span, .. } => {
            if let Option::Some(law_id) = map_hir_id(hir_to_item, *law_item) {
                out.push(CallEdge {
                    caller,
                    callee: law_id,
                    kind: CallSiteKind::LawHintRef,
                    core_pt: Option::None,
                    span: span.copy(),
                    is_body_dep: false,
                });
            }
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                if let Option::Some(e) = args[i] {
                    push_hir_expr_if_unvisited(e, expr_stamp, stamp, stack);
                }
                i += 1usize;
            }
        }
        HirByStep::HypRef { args, .. } => {
            let mut i: usize = 0usize;
            while i < args.len()
                invariant i <= args.len()
                decreases args.len() - i
            {
                push_hir_expr_if_unvisited(args[i], expr_stamp, stamp, stack);
                i += 1usize;
            }
        }
        HirByStep::ProofExpr(e) => {
            push_hir_expr_if_unvisited(*e, expr_stamp, stamp, stack);
        }
    }
}

/// Collects ghost and hint calls from a list of contract/invariant clauses.
fn collect_hir_clause_calls(
    arena: &HirArena,
    hir_to_item: &[ItemId],
    caller: ItemId,
    clauses: &[HirClauseId],
    expr_stamp: &mut Vec<u32>,
    cur_stamp: &mut u32,
    out: &mut Vec<CallEdge>,
) with Alloc + Steps {
    let mut i: usize = 0usize;
    while i < clauses.len()
        invariant i <= clauses.len()
        decreases clauses.len() - i
    {
        if let Option::Some(c) = arena.get_clause(clauses[i]) {
            collect_hir_expr_calls(
                arena,
                hir_to_item,
                caller,
                c.expr,
                true,
                false,
                false,
                expr_stamp,
                cur_stamp,
                out,
            );
            if let Option::Some(bs) = &c.by_step {
                let mut stack: Vec<HirExprId> = Vec::new();
                let stamp = next_stamp(expr_stamp, cur_stamp);
                visit_by_step_calls(
                    hir_to_item,
                    caller,
                    bs,
                    expr_stamp,
                    stamp,
                    &mut stack,
                    out,
                    16u32,
                );
                drain_hir_expr_calls(
                    arena,
                    hir_to_item,
                    caller,
                    true,
                    false,
                    false,
                    expr_stamp,
                    stamp,
                    &mut stack,
                    out,
                );
            }
        }
        i += 1usize;
    }
}

/// Advances the reusable generation stamp counter, zeroing `stamps` on wraparound.
fn next_stamp(stamps: &mut Vec<u32>, cur_stamp: &mut u32) -> u32 {
    if *cur_stamp == u32::MAX {
        let mut z: usize = 0usize;
        while z < stamps.len()
            invariant z <= stamps.len()
            decreases stamps.len() - z
        {
            stamps.update(z, |s| {
                *s = 0u32;
            });
            z += 1usize;
        }
        *cur_stamp = 1u32;
    } else {
        *cur_stamp += 1u32;
    }
    *cur_stamp
}

/// Iteratively collects HIR-level call edges rooted at `root_expr`.
fn collect_hir_expr_calls(
    arena: &HirArena,
    hir_to_item: &[ItemId],
    caller: ItemId,
    root_expr: HirExprId,
    in_ghost_ctx: bool,
    emit_exec_calls: bool,
    is_comptime_ctx: bool,
    expr_stamp: &mut Vec<u32>,
    cur_stamp: &mut u32,
    out: &mut Vec<CallEdge>,
) with Alloc + Steps {
    let stamp = next_stamp(expr_stamp, cur_stamp);
    let mut stack: Vec<HirExprId> = Vec::new();
    push_hir_expr_if_unvisited(root_expr, expr_stamp, stamp, &mut stack);
    drain_hir_expr_calls(
        arena,
        hir_to_item,
        caller,
        in_ghost_ctx,
        emit_exec_calls,
        is_comptime_ctx,
        expr_stamp,
        stamp,
        &mut stack,
        out,
    );
}

/// Drains `stack` collecting call edges from all reachable HIR expressions.
fn drain_hir_expr_calls(
    arena: &HirArena,
    hir_to_item: &[ItemId],
    caller: ItemId,
    in_ghost_ctx: bool,
    emit_exec_calls: bool,
    is_comptime_ctx: bool,
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
    out: &mut Vec<CallEdge>,
) with Alloc + Steps {
    let max_iters = arena.exprs.len();
    let mut iters: usize = 0usize;
    while stack.len() > 0usize && iters < max_iters
        invariant iters <= max_iters
        decreases max_iters - iters
    {
        Steps::tick(1u64);
        iters += 1usize;
        let eid = match stack.pop() {
            Option::Some(e) => e,
            Option::None => break,
        };
        let expr = match arena.get_expr(eid) {
            Option::Some(e) => e,
            Option::None => continue,
        };
        match &expr.kind {
            HirExprKind::Call { callee, args, .. } => {
                if let Option::Some(callee_id) = map_hir_id(hir_to_item, *callee) {
                    if is_comptime_ctx {
                        out.push(CallEdge {
                            caller,
                            callee: callee_id,
                            kind: CallSiteKind::ComptimeCall,
                            core_pt: Option::None,
                            span: expr.span.copy(),
                            is_body_dep: false,
                        });
                    } else if in_ghost_ctx || expr.mode == HirMode::Ghost {
                        out.push(CallEdge {
                            caller,
                            callee: callee_id,
                            kind: CallSiteKind::GhostCall,
                            core_pt: Option::None,
                            span: expr.span.copy(),
                            is_body_dep: false,
                        });
                    } else if emit_exec_calls {
                        out.push(CallEdge {
                            caller,
                            callee: callee_id,
                            kind: CallSiteKind::DirectExec,
                            core_pt: Option::None,
                            span: expr.span.copy(),
                            is_body_dep: false,
                        });
                    }
                }
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_hir_expr_if_unvisited(args[ai].0, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Perform { effect_id, args, .. } => {
                if let Option::Some(eff_id) = map_hir_id(hir_to_item, *effect_id) {
                    out.push(CallEdge {
                        caller,
                        callee: eff_id,
                        kind: CallSiteKind::HandlerDispatch,
                        core_pt: Option::None,
                        span: expr.span.copy(),
                        is_body_dep: false,
                    });
                }
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_hir_expr_if_unvisited(args[ai].0, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::CallValue { callee_expr, args } => {
                push_hir_expr_if_unvisited(*callee_expr, expr_stamp, stamp, stack);
                let mut ai: usize = 0usize;
                while ai < args.len()
                    invariant ai <= args.len()
                    decreases args.len() - ai
                {
                    push_hir_expr_if_unvisited(args[ai].0, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::TryOp { expr: inner, .. }
            | HirExprKind::Unary { operand: inner, .. }
            | HirExprKind::Cast { expr: inner, .. }
            | HirExprKind::Narrow { expr: inner, .. }
            | HirExprKind::Field { base: inner, .. }
            | HirExprKind::Repeat { elem: inner, .. }
            | HirExprKind::GhostBlock(inner) => {
                push_hir_expr_if_unvisited(*inner, expr_stamp, stamp, stack);
            }
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::Assign { lhs, rhs, .. }
            | HirExprKind::Index { base: lhs, index: rhs }
            | HirExprKind::Returns { call: lhs, expected: rhs, .. } => {
                push_hir_expr_if_unvisited(*lhs, expr_stamp, stamp, stack);
                push_hir_expr_if_unvisited(*rhs, expr_stamp, stamp, stack);
            }
            HirExprKind::Slice { base, lo, hi, .. } => {
                push_hir_expr_if_unvisited(*base, expr_stamp, stamp, stack);
                if let Option::Some(e) = lo {
                    push_hir_expr_if_unvisited(*e, expr_stamp, stamp, stack);
                }
                if let Option::Some(e) = hi {
                    push_hir_expr_if_unvisited(*e, expr_stamp, stamp, stack);
                }
            }
            HirExprKind::StructLit { fields, .. } => {
                let mut fi: usize = 0usize;
                while fi < fields.len()
                    invariant fi <= fields.len()
                    decreases fields.len() - fi
                {
                    push_hir_expr_if_unvisited(fields[fi].1, expr_stamp, stamp, stack);
                    fi += 1usize;
                }
            }
            HirExprKind::TupleLit(es)
            | HirExprKind::ArrayLit(es)
            | HirExprKind::Quote { splices: es, .. } => {
                let mut ei: usize = 0usize;
                while ei < es.len()
                    invariant ei <= es.len()
                    decreases es.len() - ei
                {
                    push_hir_expr_if_unvisited(es[ei], expr_stamp, stamp, stack);
                    ei += 1usize;
                }
            }
            HirExprKind::Block { stmts, tail } => {
                let mut si: usize = 0usize;
                while si < stmts.len()
                    invariant si <= stmts.len()
                    decreases stmts.len() - si
                {
                    if let Option::Some(st) = arena.get_stmt(stmts[si]) {
                        match &st.kind {
                            HirStmtKind::Let { init, else_block, .. } => {
                                push_hir_expr_if_unvisited(*init, expr_stamp, stamp, stack);
                                if let Option::Some(eb) = else_block {
                                    push_hir_expr_if_unvisited(*eb, expr_stamp, stamp, stack);
                                }
                            }
                            HirStmtKind::Assert { prop, by_step, .. } => {
                                push_hir_expr_if_unvisited(*prop, expr_stamp, stamp, stack);
                                if let Option::Some(bs) = by_step {
                                    visit_by_step_calls(
                                        hir_to_item,
                                        caller,
                                        bs,
                                        expr_stamp,
                                        stamp,
                                        stack,
                                        out,
                                        16u32,
                                    );
                                }
                            }
                            HirStmtKind::GhostStmt(e)
                            | HirStmtKind::Defer(e)
                            | HirStmtKind::Expr { expr: e, .. } => {
                                push_hir_expr_if_unvisited(*e, expr_stamp, stamp, stack);
                            }
                            HirStmtKind::LocalItem(_) => {}
                        }
                    }
                    si += 1usize;
                }
                if let Option::Some(te) = tail {
                    push_hir_expr_if_unvisited(*te, expr_stamp, stamp, stack);
                }
            }
            HirExprKind::If { cond, then_branch, else_branch } => {
                push_hir_expr_if_unvisited(*cond, expr_stamp, stamp, stack);
                push_hir_expr_if_unvisited(*then_branch, expr_stamp, stamp, stack);
                if let Option::Some(eb) = else_branch {
                    push_hir_expr_if_unvisited(*eb, expr_stamp, stamp, stack);
                }
            }
            HirExprKind::Match { scrutinee, arms } => {
                push_hir_expr_if_unvisited(*scrutinee, expr_stamp, stamp, stack);
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    if let Option::Some(g) = arms[ai].guard {
                        push_hir_expr_if_unvisited(g, expr_stamp, stamp, stack);
                    }
                    push_hir_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Loop { invariants, decreases, body: b, .. } => {
                push_clause_exprs_and_by(
                    arena,
                    hir_to_item,
                    caller,
                    invariants.as_slice(),
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                );
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs_and_by(
                        arena,
                        hir_to_item,
                        caller,
                        one.as_slice(),
                        expr_stamp,
                        stamp,
                        stack,
                        out,
                    );
                }
                push_hir_expr_if_unvisited(*b, expr_stamp, stamp, stack);
            }
            HirExprKind::While { cond, invariants, decreases, body: b, .. } => {
                push_hir_expr_if_unvisited(*cond, expr_stamp, stamp, stack);
                push_clause_exprs_and_by(
                    arena,
                    hir_to_item,
                    caller,
                    invariants.as_slice(),
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                );
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs_and_by(
                        arena,
                        hir_to_item,
                        caller,
                        one.as_slice(),
                        expr_stamp,
                        stamp,
                        stack,
                        out,
                    );
                }
                push_hir_expr_if_unvisited(*b, expr_stamp, stamp, stack);
            }
            HirExprKind::For { iter_expr, invariants, decreases, body: b, .. } => {
                push_hir_expr_if_unvisited(*iter_expr, expr_stamp, stamp, stack);
                push_clause_exprs_and_by(
                    arena,
                    hir_to_item,
                    caller,
                    invariants.as_slice(),
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                );
                if let Option::Some(dc) = decreases {
                    let one: [HirClauseId; 1] = [*dc];
                    push_clause_exprs_and_by(
                        arena,
                        hir_to_item,
                        caller,
                        one.as_slice(),
                        expr_stamp,
                        stamp,
                        stack,
                        out,
                    );
                }
                push_hir_expr_if_unvisited(*b, expr_stamp, stamp, stack);
            }
            HirExprKind::Handle { scrutinee, invariants, arms, .. } => {
                push_hir_expr_if_unvisited(*scrutinee, expr_stamp, stamp, stack);
                push_clause_exprs_and_by(
                    arena,
                    hir_to_item,
                    caller,
                    invariants.as_slice(),
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                );
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    push_hir_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::Resume { value }
            | HirExprKind::Return { value }
            | HirExprKind::Break { value, .. } => {
                if let Option::Some(v) = value {
                    push_hir_expr_if_unvisited(*v, expr_stamp, stamp, stack);
                }
            }
            HirExprKind::Closure { body: cb, clauses, .. } => {
                push_clause_exprs_and_by(
                    arena,
                    hir_to_item,
                    caller,
                    clauses.as_slice(),
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                );
                if let Option::Some(b) = arena.get_body(*cb) {
                    push_hir_expr_if_unvisited(b.root, expr_stamp, stamp, stack);
                }
            }
            HirExprKind::Quant { binders, body: qb, .. } => {
                let mut bi: usize = 0usize;
                while bi < binders.len()
                    invariant bi <= binders.len()
                    decreases binders.len() - bi
                {
                    if let HirQuantBinder::Bounded { domain, .. } = &binders[bi] {
                        push_hir_expr_if_unvisited(*domain, expr_stamp, stamp, stack);
                    }
                    bi += 1usize;
                }
                push_hir_expr_if_unvisited(*qb, expr_stamp, stamp, stack);
            }
            HirExprKind::Calc { start, steps } => {
                push_hir_expr_if_unvisited(*start, expr_stamp, stamp, stack);
                let mut si: usize = 0usize;
                while si < steps.len()
                    invariant si <= steps.len()
                    decreases steps.len() - si
                {
                    if let CalcRel::Method { method_item, .. } = &steps[si].rel {
                        if let Option::Some(mid) = map_hir_id(hir_to_item, *method_item) {
                            out.push(CallEdge {
                                caller,
                                callee: mid,
                                kind: CallSiteKind::GhostCall,
                                core_pt: Option::None,
                                span: steps[si].span.copy(),
                                is_body_dep: false,
                            });
                        }
                    }
                    push_hir_expr_if_unvisited(steps[si].rhs, expr_stamp, stamp, stack);
                    if let Option::Some(bs) = &steps[si].by_step {
                        visit_by_step_calls(
                            hir_to_item,
                            caller,
                            bs,
                            expr_stamp,
                            stamp,
                            stack,
                            out,
                            16u32,
                        );
                    }
                    si += 1usize;
                }
            }
            HirExprKind::Induction { principle, arms, .. } => {
                if let Option::Some(pid) = map_hir_id(hir_to_item, *principle) {
                    out.push(CallEdge {
                        caller,
                        callee: pid,
                        kind: CallSiteKind::LawHintRef,
                        core_pt: Option::None,
                        span: expr.span.copy(),
                        is_body_dep: false,
                    });
                }
                let mut ai: usize = 0usize;
                while ai < arms.len()
                    invariant ai <= arms.len()
                    decreases arms.len() - ai
                {
                    push_hir_expr_if_unvisited(arms[ai].body, expr_stamp, stamp, stack);
                    ai += 1usize;
                }
            }
            HirExprKind::ByExpr(bs) => {
                visit_by_step_calls(
                    hir_to_item,
                    caller,
                    bs,
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                    16u32,
                );
            }
            HirExprKind::LitInt { .. }
            | HirExprKind::LitBool(_)
            | HirExprKind::LitChar(_)
            | HirExprKind::LitStr(_)
            | HirExprKind::Local(_)
            | HirExprKind::Old(_)
            | HirExprKind::ItemRef { .. }
            | HirExprKind::Continue { .. }
            | HirExprKind::Trap(_)
            | HirExprKind::Unreachable
            | HirExprKind::Todo
            | HirExprKind::Error => {}
        }
    }
}

/// Pushes clause expressions and visits attached `by` steps during HIR expression traversal.
fn push_clause_exprs_and_by(
    arena: &HirArena,
    hir_to_item: &[ItemId],
    caller: ItemId,
    clauses: &[HirClauseId],
    expr_stamp: &mut Vec<u32>,
    stamp: u32,
    stack: &mut Vec<HirExprId>,
    out: &mut Vec<CallEdge>,
) with Alloc {
    let mut i: usize = 0usize;
    while i < clauses.len()
        invariant i <= clauses.len()
        decreases clauses.len() - i
    {
        if let Option::Some(c) = arena.get_clause(clauses[i]) {
            push_hir_expr_if_unvisited(c.expr, expr_stamp, stamp, stack);
            if let Option::Some(bs) = &c.by_step {
                visit_by_step_calls(
                    hir_to_item,
                    caller,
                    bs,
                    expr_stamp,
                    stamp,
                    stack,
                    out,
                    16u32,
                );
            }
        }
        i += 1usize;
    }
}

/// Computes iterative O(|V| + |E|) Tarjan SCC decomposition in deterministic bottom-up topological
/// order (callees strictly precede callers), returning `(sccs, sorted_item_to_scc)`.
fn compute_tarjan_sccs(
    hir: &HirView,
    edges: &[CallEdge],
) -> (res: (Vec<SccNode>, Vec<(ItemId, SccId)>)) with Alloc + Steps
    ensures sccs_topological_order_spec(res.0.view())
{
    let mut nodes: Vec<ItemId> = Vec::new();
    let mut seen_node: HashMap<ItemId, bool> = HashMap::new();

    let all_items = hir.all_items();
    let mut i: usize = 0usize;
    while i < all_items.len()
        invariant i <= all_items.len()
        decreases all_items.len() - i
    {
        let id = all_items[i].id;
        if !seen_node.contains_key(&id) {
            seen_node.insert(id, true);
            nodes.push(id);
        }
        i += 1usize;
    }

    let mut ei: usize = 0usize;
    while ei < edges.len()
        invariant ei <= edges.len()
        decreases edges.len() - ei
    {
        let u = edges[ei].caller;
        if !seen_node.contains_key(&u) {
            seen_node.insert(u, true);
            nodes.push(u);
        }
        let v = edges[ei].callee;
        if !seen_node.contains_key(&v) {
            seen_node.insert(v, true);
            nodes.push(v);
        }
        ei += 1usize;
    }

    // Sort vertex list by ascending ItemId for canonical deterministic traversal.
    sort_item_ids(&mut nodes);

    let n = nodes.len();
    let mut node_to_idx: HashMap<ItemId, usize> = HashMap::with_capacity(n);
    let mut ni: usize = 0usize;
    while ni < n
        invariant ni <= n
        decreases n - ni
    {
        node_to_idx.insert(nodes[ni], ni);
        ni += 1usize;
    }

    let mut adj: Vec<Vec<usize>> = Vec::with_capacity(n);
    let mut has_self_loop: Vec<bool> = Vec::filled(n, false);
    let mut k: usize = 0usize;
    while k < n
        invariant k <= n && adj.len() == k
        decreases n - k
    {
        adj.push(Vec::new());
        k += 1usize;
    }

    let mut total_adj_edges: usize = 0usize;
    let mut e2: usize = 0usize;
    while e2 < edges.len()
        invariant e2 <= edges.len()
        decreases edges.len() - e2
    {
        let u_opt = node_to_idx.get(&edges[e2].caller);
        let v_opt = node_to_idx.get(&edges[e2].callee);
        if let (Option::Some(ui), Option::Some(vi)) = (u_opt, v_opt) {
            let u_idx = *ui;
            let v_idx = *vi;
            if u_idx == v_idx && u_idx < n {
                has_self_loop.update(u_idx, |f| {
                    *f = true;
                });
            }
            if u_idx < adj.len() {
                let mut added = false;
                adj.update(u_idx, |nbrs| {
                    let mut present = false;
                    let mut j: usize = 0usize;
                    while j < nbrs.len()
                        invariant j <= nbrs.len()
                        decreases nbrs.len() - j
                    {
                        if nbrs[j] == v_idx {
                            present = true;
                            break;
                        }
                        j += 1usize;
                    }
                    if !present {
                        nbrs.push(v_idx);
                        added = true;
                    }
                });
                if added && total_adj_edges < usize::MAX {
                    total_adj_edges += 1usize;
                }
            }
        }
        e2 += 1usize;
    }

    // Iterative Tarjan SCC algorithm.
    let mut disc: Vec<u32> = Vec::filled(n, 0u32);
    let mut low: Vec<u32> = Vec::filled(n, 0u32);
    let mut on_stack: Vec<bool> = Vec::filled(n, false);
    let mut node_scc: Vec<u32> = Vec::filled(n, u32::MAX);
    let mut tarjan_stack: Vec<usize> = Vec::with_capacity(n);
    let mut dfs_stack: Vec<(usize, usize)> = Vec::with_capacity(n);
    let mut sccs: Vec<SccNode> = Vec::new();
    let mut next_disc: u32 = 1u32;

    let max_dfs_steps = match n.checked_add(n) {
        Option::Some(n2) => match n2.checked_add(total_adj_edges) {
            Option::Some(tot) => match tot.checked_add(1usize) {
                Option::Some(fin) => fin,
                Option::None => usize::MAX,
            },
            Option::None => usize::MAX,
        },
        Option::None => usize::MAX,
    };

    let mut start: usize = 0usize;
    while start < n
        invariant start <= n
        invariant sccs_topological_order_spec(sccs.view())
        decreases n - start
    {
        if disc[start] != 0u32 {
            start += 1usize;
            continue;
        }
        disc.update(start, |d| {
            *d = next_disc;
        });
        low.update(start, |l| {
            *l = next_disc;
        });
        if next_disc < u32::MAX {
            next_disc += 1u32;
        }
        on_stack.update(start, |f| {
            *f = true;
        });
        tarjan_stack.push(start);
        dfs_stack.push((start, 0usize));

        let mut dfs_steps: usize = 0usize;
        while dfs_stack.len() > 0usize && dfs_steps < max_dfs_steps
            invariant dfs_steps <= max_dfs_steps
            invariant sccs_topological_order_spec(sccs.view())
            decreases max_dfs_steps - dfs_steps
        {
            Steps::tick(1u64);
            dfs_steps += 1usize;
            let top_idx = dfs_stack.len() - 1usize;
            let u = dfs_stack[top_idx].0;
            let ei_cur = dfs_stack[top_idx].1;
            let u_deg = if u < adj.len() { adj[u].len() } else { 0usize };

            if ei_cur < u_deg {
                dfs_stack.update(top_idx, |frame| {
                    frame.1 = ei_cur + 1usize;
                });
                let v = adj[u][ei_cur];
                if v < n {
                    if disc[v] == 0u32 {
                        disc.update(v, |d| {
                            *d = next_disc;
                        });
                        low.update(v, |l| {
                            *l = next_disc;
                        });
                        if next_disc < u32::MAX {
                            next_disc += 1u32;
                        }
                        on_stack.update(v, |f| {
                            *f = true;
                        });
                        tarjan_stack.push(v);
                        dfs_stack.push((v, 0usize));
                    } else if on_stack[v] {
                        let dv = disc[v];
                        if dv < low[u] {
                            low.update(u, |l| {
                                *l = dv;
                            });
                        }
                    }
                }
            } else {
                let _ = dfs_stack.pop();
                if dfs_stack.len() > 0usize {
                    let parent_u = dfs_stack[dfs_stack.len() - 1usize].0;
                    if parent_u < n && u < n {
                        let lu = low[u];
                        if lu < low[parent_u] {
                            low.update(parent_u, |l| {
                                *l = lu;
                            });
                        }
                    }
                }
                if u < n && low[u] == disc[u] {
                    let cur_scc_raw = u32::truncate(sccs.len());
                    let cur_scc_id = SccId::from_raw(cur_scc_raw);
                    let mut comp_indices: Vec<usize> = Vec::new();
                    let mut pop_steps: usize = 0usize;
                    while tarjan_stack.len() > 0usize && pop_steps < n
                        invariant pop_steps <= n
                        decreases n - pop_steps
                    {
                        pop_steps += 1usize;
                        let w = match tarjan_stack.pop() {
                            Option::Some(v) => v,
                            Option::None => break,
                        };
                        if w < n {
                            on_stack.update(w, |f| {
                                *f = false;
                            });
                            node_scc.update(w, |s| {
                                *s = cur_scc_raw;
                            });
                            comp_indices.push(w);
                        }
                        if w == u {
                            break;
                        }
                    }

                    if comp_indices.len() == 0usize {
                        comp_indices.push(u);
                        node_scc.update(u, |s| {
                            *s = cur_scc_raw;
                        });
                    }

                    let mut members: Vec<ItemId> = Vec::with_capacity(comp_indices.len());
                    let mut ci: usize = 0usize;
                    while ci < comp_indices.len()
                        invariant ci <= comp_indices.len() && members.len() == ci
                        decreases comp_indices.len() - ci
                    {
                        members.push(nodes[comp_indices[ci]]);
                        ci += 1usize;
                    }
                    sort_item_ids(&mut members);

                    let rec_kind = if members.len() >= 2usize {
                        SccRecKind::MutualRecursive
                    } else if has_self_loop[comp_indices[0usize]] {
                        SccRecKind::SelfRecursive
                    } else {
                        SccRecKind::NonRecursive
                    };

                    let mut is_ghost_scc = true;
                    let mut gi: usize = 0usize;
                    while gi < members.len()
                        invariant gi <= members.len()
                        decreases members.len() - gi
                    {
                        match hir.item(members[gi]) {
                            Option::Some(iv) => {
                                if iv.mode != HirMode::Ghost {
                                    is_ghost_scc = false;
                                    break;
                                }
                            }
                            Option::None => {
                                is_ghost_scc = false;
                                break;
                            }
                        }
                        gi += 1usize;
                    }

                    let mut dep_sccs: Vec<SccId> = Vec::new();
                    let mut di: usize = 0usize;
                    while di < comp_indices.len()
                        invariant di <= comp_indices.len()
                        decreases comp_indices.len() - di
                    {
                        let w = comp_indices[di];
                        if w < adj.len() {
                            let nbrs = &adj[w];
                            let mut nji: usize = 0usize;
                            while nji < nbrs.len()
                                invariant nji <= nbrs.len()
                                decreases nbrs.len() - nji
                            {
                                let v = nbrs[nji];
                                if v < n {
                                    let dep_raw = node_scc[v];
                                    if dep_raw < cur_scc_raw {
                                        let dep_id = SccId::from_raw(dep_raw);
                                        if !scc_id_in_slice(dep_sccs.as_slice(), dep_id) {
                                            dep_sccs.push(dep_id);
                                        }
                                    }
                                }
                                nji += 1usize;
                            }
                        }
                        di += 1usize;
                    }
                    sort_scc_ids(&mut dep_sccs);

                    sccs.push(SccNode {
                        id: cur_scc_id,
                        members,
                        rec_kind,
                        is_ghost_scc,
                        dep_sccs,
                    });
                }
            }
        }
        start += 1usize;
    }

    // Build sorted item_to_scc table (already sorted because `nodes` is sorted by ItemId).
    let mut item_to_scc: Vec<(ItemId, SccId)> = Vec::with_capacity(n);
    let mut mi: usize = 0usize;
    while mi < n
        invariant mi <= n
        decreases n - mi
    {
        if node_scc[mi] != u32::MAX {
            item_to_scc.push((nodes[mi], SccId::from_raw(node_scc[mi])));
        }
        mi += 1usize;
    }

    (sccs, item_to_scc)
}

/// Checks whether `target` already appears in `xs`.
fn scc_id_in_slice(xs: &[SccId], target: SccId) -> bool {
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len()
        decreases xs.len() - i
    {
        if xs[i] == target {
            return true;
        }
        i += 1usize;
    }
    false
}

/// Derives the four kernel-evaluated ghost root sets strictly from attributes and kernel-bound traits
/// (zero spelled library magic).
fn derive_kernel_eval_roots(
    hir: &HirView,
    hir_arena: &HirArena,
    hir_to_item: &[ItemId],
    attrs: &AttrView,
) -> Vec<KernelEvalRoot> with Alloc {
    let mut roots: Vec<KernelEvalRoot> = Vec::new();
    let mut seen: HashMap<ItemId, bool> = HashMap::new();

    // 1. #[ext_op(def)] ghost targets.
    let ext_ops = attrs.ext_ops();
    let mut i: usize = 0usize;
    while i < ext_ops.len()
        invariant i <= ext_ops.len()
        decreases ext_ops.len() - i
    {
        let item = ext_ops[i].ghost_def_item;
        if !seen.contains_key(&item) {
            seen.insert(item, true);
            roots.push(KernelEvalRoot {
                item,
                kind: KernelEvalRootKind::ExtOpDef,
                span: ext_ops[i].span.copy(),
            });
        }
        i += 1usize;
    }

    // 2. #[kernel("..")] bound ghost definitions, and discover kernel-bound Checker/Reflect traits.
    let kernel_bindings = attrs.kernel_bindings();
    let mut checker_trait: Option<ItemId> = Option::None;
    let mut reflect_trait: Option<ItemId> = attrs.item_for_lang_key("reflect");
    let mut ki: usize = 0usize;
    while ki < kernel_bindings.len()
        invariant ki <= kernel_bindings.len()
        decreases kernel_bindings.len() - ki
    {
        let kb = &kernel_bindings[ki];
        if kb.kernel_symbol.as_str() == "Pcb.Checker" {
            checker_trait = Option::Some(kb.item_id);
        } else if kb.kernel_symbol.as_str() == "Door.Reflect" && reflect_trait.is_none() {
            reflect_trait = Option::Some(kb.item_id);
        }
        if !seen.contains_key(&kb.item_id) {
            seen.insert(kb.item_id, true);
            roots.push(KernelEvalRoot {
                item: kb.item_id,
                kind: KernelEvalRootKind::KernelBoundDef,
                span: kb.span.copy(),
            });
        }
        ki += 1usize;
    }

    // 3. impl Checker::check_fun and impl Reflect::check (keyed strictly on trait ItemId & signature).
    let mut ii: usize = 0usize;
    while ii < hir_arena.items.len()
        invariant ii <= hir_arena.items.len()
        decreases hir_arena.items.len() - ii
    {
        if let HirItemKind::Impl { trait_item: Option::Some(tid_hir), members, .. } =
            &hir_arena.items[ii].kind
        {
            if let Option::Some(tid) = map_hir_id(hir_to_item, *tid_hir) {
                let root_kind_opt = if checker_trait == Option::Some(tid) {
                    Option::Some(KernelEvalRootKind::CheckerCheckFun)
                } else if reflect_trait == Option::Some(tid) {
                    Option::Some(KernelEvalRootKind::ReflectCheck)
                } else {
                    Option::None
                };
                if let Option::Some(rk) = root_kind_opt {
                    let mut mi: usize = 0usize;
                    while mi < members.len()
                        invariant mi <= members.len()
                        decreases members.len() - mi
                    {
                        if let Option::Some(mem) = hir_arena.get_item(members[mi]) {
                            if let HirItemKind::Fn { mode, open_scope, ret_ty, .. } = &mem.kind {
                                let is_bool_ret = match hir_arena.get_ty(*ret_ty) {
                                    Option::Some(HirType::Bool) => true,
                                    _ => false,
                                };
                                let matches_root = *mode == HirMode::Ghost
                                    && is_bool_ret
                                    && (rk == KernelEvalRootKind::CheckerCheckFun
                                        || *open_scope == OpenScope::Pub);
                                if matches_root {
                                    if let Option::Some(mem_id) = map_hir_id(hir_to_item, mem.id) {
                                        if !seen.contains_key(&mem_id) {
                                            seen.insert(mem_id, true);
                                            roots.push(KernelEvalRoot {
                                                item: mem_id,
                                                kind: rk,
                                                span: mem.span.copy(),
                                            });
                                        }
                                    }
                                }
                            }
                        }
                        mi += 1usize;
                    }
                }
            }
        }
        ii += 1usize;
    }

    let _ = hir;
    roots
}

/// Computes the sorted transitive closure starting from `roots` over `edges`.
fn compute_kernel_data_closure(
    roots: &[KernelEvalRoot],
    edges: &[CallEdge],
) -> (closure: Vec<ItemId>) with Alloc + Steps
    ensures kernel_data_closure_contains_roots_spec(roots.view(), closure.view())
{
    let (nodes, node_to_idx, adj) = build_edge_adjacency(edges);
    let n = nodes.len();
    let mut visited: Vec<bool> = Vec::filled(n, false);
    let mut queue: Vec<usize> = Vec::with_capacity(n);
    let mut closure: Vec<ItemId> = Vec::with_capacity(roots.len());
    let mut in_closure: HashMap<ItemId, bool> = HashMap::with_capacity(roots.len());

    let mut ri: usize = 0usize;
    while ri < roots.len()
        invariant ri <= roots.len()
        decreases roots.len() - ri
    {
        let root_item = roots[ri].item;
        if !in_closure.contains_key(&root_item) {
            in_closure.insert(root_item, true);
            closure.push(root_item);
        }
        if let Option::Some(idx) = node_to_idx.get(&root_item) {
            let u = *idx;
            if u < n && !visited[u] {
                visited.update(u, |f| {
                    *f = true;
                });
                queue.push(u);
            }
        }
        ri += 1usize;
    }

    let mut head: usize = 0usize;
    while head < queue.len() && head < n
        invariant head <= queue.len() && queue.len() <= n
        decreases n - head
    {
        Steps::tick(1u64);
        let u = queue[head];
        head += 1usize;
        if u < adj.len() {
            let nbrs = &adj[u];
            let mut ni: usize = 0usize;
            while ni < nbrs.len()
                invariant ni <= nbrs.len()
                decreases nbrs.len() - ni
            {
                let v = nbrs[ni];
                if v < n && !visited[v] {
                    visited.update(v, |f| {
                        *f = true;
                    });
                    let item = nodes[v];
                    if !in_closure.contains_key(&item) {
                        in_closure.insert(item, true);
                        closure.push(item);
                    }
                    if queue.len() < n {
                        queue.push(v);
                    }
                }
                ni += 1usize;
            }
        }
    }

    sort_item_ids(&mut closure);
    closure
}

// ---- Deterministic In-Place O(N log N) Heapsorts ----------------------------------------------------

fn cmp_call_edge(a: &CallEdge, b: &CallEdge) -> Ordering {
    match a.caller.cmp(&b.caller) {
        Ordering::Equal => match a.callee.cmp(&b.callee) {
            Ordering::Equal => match a.span.line.cmp(&b.span.line) {
                Ordering::Equal => match a.span.col.cmp(&b.span.col) {
                    Ordering::Equal => a.kind.tag().cmp(&b.kind.tag()),
                    ord => ord,
                },
                ord => ord,
            },
            ord => ord,
        },
        ord => ord,
    }
}

fn sift_down_call_edges(xs: &mut Vec<CallEdge>, start: usize, heap_len: usize)
    requires heap_len <= xs.len() && start < heap_len
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    let mut steps: usize = 0usize;
    while steps < heap_len
        invariant root < heap_len && heap_len <= xs.len() && steps <= heap_len
        decreases heap_len - steps
    {
        if root > (usize::MAX - 1usize) / 2usize {
            break;
        }
        let left = root * 2usize + 1usize;
        if left >= heap_len {
            break;
        }
        let mut largest = root;
        if cmp_call_edge(&xs[largest], &xs[left]) == Ordering::Less {
            largest = left;
        }
        if left + 1usize < heap_len {
            let right = left + 1usize;
            if cmp_call_edge(&xs[largest], &xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
        steps += 1usize;
    }
}

fn sort_call_edges(xs: &mut Vec<CallEdge>) with Steps
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        invariant start <= n / 2usize && xs.len() == n
        decreases start
    {
        Steps::tick(1u64);
        start -= 1usize;
        sift_down_call_edges(xs, start, n);
    }
    let mut end = n;
    while end > 1usize
        invariant end <= n && xs.len() == n
        decreases end
    {
        Steps::tick(1u64);
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_call_edges(xs, 0usize, end);
    }
}

fn cmp_type_use_edge(a: &TypeUseEdge, b: &TypeUseEdge) -> Ordering {
    match a.user.cmp(&b.user) {
        Ordering::Equal => match a.used_type.cmp(&b.used_type) {
            Ordering::Equal => match a.span.line.cmp(&b.span.line) {
                Ordering::Equal => a.span.col.cmp(&b.span.col),
                ord => ord,
            },
            ord => ord,
        },
        ord => ord,
    }
}

fn sift_down_type_use_edges(xs: &mut Vec<TypeUseEdge>, start: usize, heap_len: usize)
    requires heap_len <= xs.len() && start < heap_len
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    let mut steps: usize = 0usize;
    while steps < heap_len
        invariant root < heap_len && heap_len <= xs.len() && steps <= heap_len
        decreases heap_len - steps
    {
        if root > (usize::MAX - 1usize) / 2usize {
            break;
        }
        let left = root * 2usize + 1usize;
        if left >= heap_len {
            break;
        }
        let mut largest = root;
        if cmp_type_use_edge(&xs[largest], &xs[left]) == Ordering::Less {
            largest = left;
        }
        if left + 1usize < heap_len {
            let right = left + 1usize;
            if cmp_type_use_edge(&xs[largest], &xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
        steps += 1usize;
    }
}

fn sort_type_use_edges(xs: &mut Vec<TypeUseEdge>) with Steps
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        invariant start <= n / 2usize && xs.len() == n
        decreases start
    {
        Steps::tick(1u64);
        start -= 1usize;
        sift_down_type_use_edges(xs, start, n);
    }
    let mut end = n;
    while end > 1usize
        invariant end <= n && xs.len() == n
        decreases end
    {
        Steps::tick(1u64);
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_type_use_edges(xs, 0usize, end);
    }
}

fn sift_down_item_ids(xs: &mut Vec<ItemId>, start: usize, heap_len: usize)
    requires heap_len <= xs.len() && start < heap_len
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    let mut steps: usize = 0usize;
    while steps < heap_len
        invariant root < heap_len && heap_len <= xs.len() && steps <= heap_len
        decreases heap_len - steps
    {
        if root > (usize::MAX - 1usize) / 2usize {
            break;
        }
        let left = root * 2usize + 1usize;
        if left >= heap_len {
            break;
        }
        let mut largest = root;
        if xs[largest].cmp(&xs[left]) == Ordering::Less {
            largest = left;
        }
        if left + 1usize < heap_len {
            let right = left + 1usize;
            if xs[largest].cmp(&xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
        steps += 1usize;
    }
}

fn sort_item_ids(xs: &mut Vec<ItemId>)
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        invariant start <= n / 2usize && xs.len() == n
        decreases start
    {
        start -= 1usize;
        sift_down_item_ids(xs, start, n);
    }
    let mut end = n;
    while end > 1usize
        invariant end <= n && xs.len() == n
        decreases end
    {
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_item_ids(xs, 0usize, end);
    }
}

fn sift_down_scc_ids(xs: &mut Vec<SccId>, start: usize, heap_len: usize)
    requires heap_len <= xs.len() && start < heap_len
    ensures xs.len() == old(xs).len()
{
    let mut root = start;
    let mut steps: usize = 0usize;
    while steps < heap_len
        invariant root < heap_len && heap_len <= xs.len() && steps <= heap_len
        decreases heap_len - steps
    {
        if root > (usize::MAX - 1usize) / 2usize {
            break;
        }
        let left = root * 2usize + 1usize;
        if left >= heap_len {
            break;
        }
        let mut largest = root;
        if xs[largest].cmp(&xs[left]) == Ordering::Less {
            largest = left;
        }
        if left + 1usize < heap_len {
            let right = left + 1usize;
            if xs[largest].cmp(&xs[right]) == Ordering::Less {
                largest = right;
            }
        }
        if largest == root {
            break;
        }
        xs.swap(root, largest);
        root = largest;
        steps += 1usize;
    }
}

fn sort_scc_ids(xs: &mut Vec<SccId>)
    ensures xs.len() == old(xs).len()
{
    let n = xs.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        invariant start <= n / 2usize && xs.len() == n
        decreases start
    {
        start -= 1usize;
        sift_down_scc_ids(xs, start, n);
    }
    let mut end = n;
    while end > 1usize
        invariant end <= n && xs.len() == n
        decreases end
    {
        end -= 1usize;
        xs.swap(0usize, end);
        sift_down_scc_ids(xs, 0usize, end);
    }
}

// ---- Unified `Queries` Read-Only Handle -------------------------------------------------------------

/// Unified read-only query handle passed to every `#[lint] fn(q: &Queries[, item: ItemId]) ->
/// Vec<Diag>`, `#[metric] fn(q: &Queries) -> u64`, `tools/codedb`, `tools/lsp`, and `tools/policy`.
///
/// Bundles all five tiered read-only views (`HirView` unstable; `Core0View`, `ModelView`,
/// `CallGraphView`, and `AttrView` stable and versioned) behind strictly read-only borrows;
/// lints and metrics can never mutate compiler state or reach raw ASTs.
pub struct Queries {
    hir: HirView,
    core: Core0View,
    model: ModelView,
    graph: CallGraphView,
    attrs: AttrView,
}

impl Drop for Queries {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let Queries { hir, core, model, graph, attrs } = self;
        let _ = (hir, core, model, graph, attrs);
    }
}

impl Queries {
    /// Assembles a read-only `Queries` handle from its five tiered views (invoked by `compiler/driver/queries`).
    pub fn new(
        hir: HirView,
        core: Core0View,
        model: ModelView,
        graph: CallGraphView,
        attrs: AttrView,
    ) -> (q: Queries)
        ensures !q.hir().stability_tier().is_stable()
            && q.core().stability_tier().is_stable()
            && q.model().stability_tier().is_stable()
            && q.graph().stability_tier().is_stable()
            && q.attrs().stability_tier().is_stable()
    {
        Queries { hir, core, model, graph, attrs }
    }

    /// Borrows the unstable compiler-tier `HirView` (rebuilt with the compiler).
    pub fn hir(&self) -> (v: &HirView)
        ensures !v.stability_tier().is_stable()
    {
        &self.hir
    }

    /// Borrows the stable, versioned `Core0View`.
    pub fn core(&self) -> (v: &Core0View)
        ensures v.stability_tier().is_stable()
    {
        &self.core
    }

    /// Borrows the stable, versioned `ModelView` and its `ObTable`.
    pub fn model(&self) -> (v: &ModelView)
        ensures v.stability_tier().is_stable()
    {
        &self.model
    }

    /// Borrows the stable, versioned whole-program `CallGraphView` (calls, type users, SCCs).
    pub fn graph(&self) -> (v: &CallGraphView)
        ensures v.stability_tier().is_stable()
    {
        &self.graph
    }

    /// Borrows the stable, versioned resolved `AttrView`.
    pub fn attrs(&self) -> (v: &AttrView)
        ensures v.stability_tier().is_stable()
    {
        &self.attrs
    }

    /// Name of the active crate.
    pub fn crate_name(&self) -> (name: &str)
        ensures name.view() == self.hir().crate_name().view()
    {
        self.hir.crate_name()
    }

    /// Content-addressed BLAKE3 source digest of the active crate (including comptime expansions).
    pub fn crate_source_hash(&self) -> (h: Digest)
        ensures h == self.hir().crate_source_hash()
    {
        self.hir.crate_source_hash()
    }

    /// Read-only slice of all resolved items in the crate (`HirView::all_items`).
    pub fn all_items(&self) -> (xs: &[HirItemView])
        ensures xs.view().len() == self.hir().all_items().view().len()
    {
        self.hir.all_items()
    }

    /// Looks up the read-only `HirItemView` for stable `ItemId`.
    pub fn item(&self, id: ItemId) -> (it: Option<&HirItemView>)
        ensures match it {
            Option::Some(v) => v.id == id,
            Option::None => true,
        }
    {
        self.hir.item(id)
    }

    /// Resolves a canonical path digest to its stable `ItemId`.
    pub fn item_by_path_digest(&self, path_digest: Digest) -> (id: Option<ItemId>)
        ensures true
    {
        self.hir.item_by_path_digest(path_digest)
    }

    /// Looks up the stable Core₀ view of `item`, if `item` elaborates to a Core₀ function.
    pub fn core_fun(&self, item: ItemId) -> (f: Option<&CoreFunView>)
        ensures match f {
            Option::Some(v) => v.item_id == Option::Some(item),
            Option::None => true,
        }
    {
        self.core.fun_for_item(item)
    }

    /// Looks up the emitted proof-model view of `item`, if `item` has a Core₀ proof model.
    pub fn fun_model(&self, item: ItemId) -> (m: Option<&FunModelView>)
        ensures match m {
            Option::Some(v) => v.item_id == item,
            Option::None => true,
        }
    {
        self.model.fun_model_for_item(item)
    }

    /// Borrows the complete location-sorted, `#k`-free `ObTable` for the crate.
    pub fn obligations(&self) -> (t: &ObTable)
        ensures t.len() == self.model().obligations().len()
    {
        self.model.obligations()
    }

    /// Convenience shortcut for `self.graph().callers(item)`.
    pub fn callers(&self, item: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.graph().call_edge_count()
    {
        self.graph.callers(item)
    }

    /// Convenience shortcut for `self.graph().callees(item)`.
    pub fn callees(&self, item: ItemId) -> (es: Vec<CallEdge>) with Alloc
        ensures es.len() <= self.graph().call_edge_count()
    {
        self.graph.callees(item)
    }

    /// Convenience shortcut for `self.graph().type_users(ty_item)`.
    pub fn type_users(&self, ty_item: ItemId) -> (es: Vec<TypeUseEdge>) with Alloc
        ensures es.len() <= self.graph().type_use_edge_count()
    {
        self.graph.type_users(ty_item)
    }

    /// Convenience shortcut checking whether `item` carries resolved library attribute `attr_item`
    /// (generic query used for `tactics_api::attrs::rule` etc. with zero compiler-magic paths).
    pub fn has_library_attr(&self, item: ItemId, attr_item: ItemId) -> (yes: bool)
        ensures true
    {
        self.attrs.has_library_attr(item, attr_item)
    }

    /// Convenience shortcut checking whether `item` lies in the kernel-evaluated ghost closure.
    pub fn is_kernel_data_reachable(&self, item: ItemId) -> (yes: bool)
        ensures true
    {
        self.graph.is_kernel_data_reachable(item)
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `CallGraphView` always advertises the stable, versioned tier.
#[simp]
pub law graph_view_is_stable(v: &CallGraphView)
    ensures v.stability_tier().is_stable()
    by crush([CallGraphView::stability_tier::ensures(v)]);

/// Every `CallSiteKind` is never simultaneously exec and ghost.
#[simp]
pub law call_site_kind_exec_ghost_disjoint(k: CallSiteKind)
    ensures !(k.is_exec() && k.is_ghost())
    by crush([CallSiteKind::is_exec, CallSiteKind::is_ghost, CallSiteKind::tag]);

/// Every Core₀-backed call edge (`DirectExec`, `TailCallExec`, `IndirectFnRef`, `ExternCall`, `ExtOpCall`)
/// is classified as exec.
#[simp]
pub law core_backed_call_is_exec(k: CallSiteKind)
    requires k.is_core_backed()
    ensures k.is_exec()
    by crush([CallSiteKind::is_core_backed, CallSiteKind::is_exec, CallSiteKind::tag]);

/// In any topologically ordered SCC array, SCC 0 has zero outgoing dependency SCCs.
pub law scc_zero_has_no_deps(sccs: Seq<SccNode>)
    requires sccs_topological_order_spec(sccs) && sccs.len() >= 1
    ensures sccs.index_at(0).dep_sccs.view().len() == 0
    by crush([sccs_topological_order_spec]);

/// `Queries` enforces the two stability tiers: `HirView` is unstable while `Core0View`, `ModelView`,
/// `CallGraphView`, and `AttrView` are all stable and versioned.
pub law queries_stability_tiers(q: &Queries)
    ensures !q.hir().stability_tier().is_stable()
        && q.core().stability_tier().is_stable()
        && q.model().stability_tier().is_stable()
        && q.graph().stability_tier().is_stable()
        && q.attrs().stability_tier().is_stable()
    by crush([
        Queries::hir::ensures(q),
        Queries::core::ensures(q),
        Queries::model::ensures(q),
        Queries::graph::ensures(q),
        Queries::attrs::ensures(q),
    ]);
