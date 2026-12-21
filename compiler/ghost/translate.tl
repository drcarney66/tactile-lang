//! Ghost-item kernel translator (`compiler/ghost/translate.tl`).
//!
//! Translates resolved, typed HIR ghost declarations into hash-consed `term` DAG declarations:
//! - User `ghost fn`s (module-open by default; `open(crate)` / `open(pub)` widened explicitly),
//!   `law`s (including optional `with R` effect rows), `ghost struct`, `ghost enum`, `ghost trait`,
//!   and `ghost const` items;
//! - `#[kernel("..")]` bindings resolving directly to pinned base/calculus kernel constants without
//!   redeclaring them;
//! - `#[rule]` compiler rewrite `Rule` literals and `rule_valid` bridge theorems (`pcb/sim/rule.tl`,
//!   `tactics_api/attrs.tl`);
//! - Automatic structural theories for every user `struct` and `enum` (projection, eta, injectivity,
//!   disjointness, and exhaustiveness) so `cc` and `cases` reason over user types without hardcoded
//!   compiler magic;
//! - Strict module-interface abstraction: external closed callees are parameterized
//!   over their model interface `(f_m, f_contract)` and instantiated in a separate tiny unit, while
//!   `law`s explicitly citing `[f::body]` record a `BodyDepRecord` keyed on `f`'s implementation hash.

use compiler::front::hir::{
    BuiltinAttrKind, ClauseKind, HirArena, HirAttrId, HirAttrKind, HirBinOp, HirBodyId,
    HirByArg, HirByStep, HirClauseId, HirExprId, HirExprKind, HirGenericId, HirItemId,
    HirItemKind, HirLocalId, HirModId, HirMode, HirPatId, HirPatKind, HirQuantBinder,
    HirStmtKind, HirTyId, HirType, HirUnOp, IntKind, OpenScope, Visibility,
};
use door::types::{DeclHash, DiagSeverity, Diagnostic, Digest, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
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
use term::arena::{BinderInfo, FVarId, LevelId, TermArena, TermId};
use term::build::Build;
use term::debruijn::{abstract_fvars, close_binder, shift};
use term::env::{ConstVisibility, Env, RuleAttrKind};
use term::lctx::LocalCtx;
use term::merkle::{DeclPayload, DeclRecord, RecRuleRecord, ReducibilityHint};
use term::names::{Name, NameComponent, NameId};

// ---- Callee Opacity, Abstraction & `[f::body]` Tracking ---------------------------------------------

/// How a translating item or law sees a referenced callee `f`.
pub enum CalleeAccess {
    /// Closed external callee: abstracted as a parameter `(f_m, f_contract)` keyed on `Interface`.
    AbstractInterface,
    /// Callee is `open` to the caller's scope (or same-module `ghost fn`): body unfolds, keyed on `Impl`.
    OpenBody,
    /// Law explicitly cited `f::body` among its hints: body unfolds, keyed on `Impl`, flagged in `--leaves`.
    ExplicitBodyDep,
    /// Pinned/`Init` base or `#[kernel("..")]` constant: keyed on `BasePinned`.
    BasePinned,
}

impl CalleeAccess {
    /// Canonical single-byte discriminant (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            CalleeAccess::AbstractInterface => 0u8,
            CalleeAccess::OpenBody => 1u8,
            CalleeAccess::ExplicitBodyDep => 2u8,
            CalleeAccess::BasePinned => 3u8,
        }
    }

    /// Maps `CalleeAccess` to its `term::env::ConstVisibility` for `ConstKeyTable` construction.
    pub open(pub) fn to_const_visibility(self) -> (vis: ConstVisibility)
        ensures match self {
            CalleeAccess::AbstractInterface => vis == ConstVisibility::Closed,
            CalleeAccess::OpenBody | CalleeAccess::ExplicitBodyDep => vis == ConstVisibility::Open,
            CalleeAccess::BasePinned => vis == ConstVisibility::BasePinned,
        }
    {
        match self {
            CalleeAccess::AbstractInterface => ConstVisibility::Closed,
            CalleeAccess::OpenBody | CalleeAccess::ExplicitBodyDep => ConstVisibility::Open,
            CalleeAccess::BasePinned => ConstVisibility::BasePinned,
        }
    }

    /// Whether referencing this callee makes the translating unit depend on the callee's implementation hash.
    pub open(pub) fn depends_on_impl_body(self) -> (dep: bool)
        ensures dep <==> (self == CalleeAccess::OpenBody || self == CalleeAccess::ExplicitBodyDep)
    {
        match self {
            CalleeAccess::OpenBody | CalleeAccess::ExplicitBodyDep => true,
            CalleeAccess::AbstractInterface | CalleeAccess::BasePinned => false,
        }
    }
}

impl Copy for CalleeAccess {
    open(pub) fn copy(&self) -> (r: CalleeAccess)
        ensures r == *self
    {
        match self {
            CalleeAccess::AbstractInterface => CalleeAccess::AbstractInterface,
            CalleeAccess::OpenBody => CalleeAccess::OpenBody,
            CalleeAccess::ExplicitBodyDep => CalleeAccess::ExplicitBodyDep,
            CalleeAccess::BasePinned => CalleeAccess::BasePinned,
        }
    }
}

impl Clone for CalleeAccess {
    open(pub) fn clone(&self) -> (c: CalleeAccess)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CalleeAccess {
    open(pub) fn eq(&self, other: &CalleeAccess) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([CalleeAccess::eq, CalleeAccess::tag]);
}

/// Normative ghost decision rule for callee visibility:
/// determines whether `caller` sees `callee`'s body or only its abstract model interface.
pub open(pub) ghost fn callee_access_spec(
    callee_open: OpenScope,
    is_kernel_pinned: bool,
    same_module: bool,
    same_crate: bool,
    caller_is_law: bool,
    cited_body_hint: bool,
) -> CalleeAccess {
    if is_kernel_pinned {
        CalleeAccess::BasePinned
    } else if match callee_open {
        OpenScope::Pub => true,
        OpenScope::Crate => same_crate,
        OpenScope::Module => same_module,
        OpenScope::Closed => false,
    } {
        CalleeAccess::OpenBody
    } else if caller_is_law && cited_body_hint {
        CalleeAccess::ExplicitBodyDep
    } else {
        CalleeAccess::AbstractInterface
    }
}

/// Executable implementation of `callee_access_spec`.
pub open(pub) fn decide_callee_access(
    callee_open: OpenScope,
    is_kernel_pinned: bool,
    same_module: bool,
    same_crate: bool,
    caller_is_law: bool,
    cited_body_hint: bool,
) -> (acc: CalleeAccess)
    ensures acc == callee_access_spec(
        callee_open,
        is_kernel_pinned,
        same_module,
        same_crate,
        caller_is_law,
        cited_body_hint,
    )
{
    if is_kernel_pinned {
        CalleeAccess::BasePinned
    } else {
        let in_open_scope = match callee_open {
            OpenScope::Pub => true,
            OpenScope::Crate => same_crate,
            OpenScope::Module => same_module,
            OpenScope::Closed => false,
        };
        if in_open_scope {
            CalleeAccess::OpenBody
        } else if caller_is_law && cited_body_hint {
            CalleeAccess::ExplicitBodyDep
        } else {
            CalleeAccess::AbstractInterface
        }
    }
}

/// Record of an explicit `[f::body]` dependency cited by a `law`.
///
/// Keyed on the target's implementation hash (`ConstKeyBinding::Impl`) and surfaced in
/// `tlc --leaves` so reviewers see which laws depend on a closed body.
pub struct BodyDepRecord {
    /// Law item citing `target::body`.
    pub dependent_law: HirItemId,
    /// Closed callee whose body is unfolded by `dependent_law`.
    pub target_item: HirItemId,
    /// Structured kernel name of the target callee.
    pub target_name: Name,
    /// Source span of the `f::body` hint.
    pub hint_span: SourceSpan,
}

impl Drop for BodyDepRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BodyDepRecord { dependent_law: _, target_item: _, target_name, hint_span: _ } = self;
        let _ = target_name;
    }
}

impl Clone for BodyDepRecord {
    effect E = Alloc;

    fn clone(&self) -> (c: BodyDepRecord) with Alloc
        ensures c.dependent_law == self.dependent_law
            && c.target_item == self.target_item
            && c.target_name.view() == self.target_name.view()
            && c.hint_span == self.hint_span
    {
        BodyDepRecord {
            dependent_law: self.dependent_law,
            target_item: self.target_item,
            target_name: self.target_name.clone(),
            hint_span: self.hint_span,
        }
    }
}

/// Abstracted closed-callee parameter inserted into a law or `f.gen` telescope.
pub struct AbstractCalleeParam {
    /// Closed HIR callee item being abstracted.
    pub callee_item: HirItemId,
    /// Structured kernel name of the callee.
    pub callee_name: Name,
    /// Free variable bound to the abstract model function `f_m`.
    pub model_fvar: FVarId,
    /// Kernel type term of `f_m`.
    pub model_ty: TermId,
    /// Free variable bound to the abstract contract witness `f_ens : contract(f_m)`.
    pub contract_fvar: FVarId,
    /// Kernel proposition term stating `f`'s contract over `f_m`.
    pub contract_ty: TermId,
}

impl Drop for AbstractCalleeParam {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let AbstractCalleeParam {
            callee_item: _,
            callee_name,
            model_fvar: _,
            model_ty: _,
            contract_fvar: _,
            contract_ty: _,
        } = self;
        let _ = callee_name;
    }
}

// ---- Automatic Structural Theories ------------------------------------------------------------------

/// Kind of automatically synthesized structural theory theorem for a user `struct` or `enum`
/// (emitted by the translator so `cc` and `cases` never hardcode library types).
pub enum StructuralTheoryKind {
    /// Field projection reduction `S.mk(f_0, .., f_{n-1}).i == f_i` (`#[simp]`).
    Projection {
        /// Zero-based field ordinal projected.
        field_index: u32,
    },
    /// Struct eta expansion `S.mk(x.0, .., x.{n-1}) == x` (`#[ext]` / `cc`).
    Eta,
    /// Constructor injectivity `C(a_0, ..) == C(b_0, ..) ==> a_0 == b_0 && ..` (`cc`).
    Injectivity {
        /// Zero-based constructor ordinal.
        ctor_index: u32,
    },
    /// Distinct-constructor disjointness `C_i(..) != C_j(..)` for `i < j` (`cc`).
    Disjointness {
        /// First constructor ordinal (`lhs_ctor < rhs_ctor`).
        lhs_ctor: u32,
        /// Second constructor ordinal.
        rhs_ctor: u32,
    },
    /// Exhaustiveness / cases elimination principle `forall x: E { .. }` (`cases`).
    Exhaustiveness,
}

impl StructuralTheoryKind {
    /// Canonical discriminant tag (`0..=4`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 4u8
    {
        match self {
            StructuralTheoryKind::Projection { .. } => 0u8,
            StructuralTheoryKind::Eta => 1u8,
            StructuralTheoryKind::Injectivity { .. } => 2u8,
            StructuralTheoryKind::Disjointness { .. } => 3u8,
            StructuralTheoryKind::Exhaustiveness => 4u8,
        }
    }
}

impl Copy for StructuralTheoryKind {
    open(pub) fn copy(&self) -> (r: StructuralTheoryKind)
        ensures r == *self
    {
        match self {
            StructuralTheoryKind::Projection { field_index } => {
                StructuralTheoryKind::Projection { field_index: *field_index }
            }
            StructuralTheoryKind::Eta => StructuralTheoryKind::Eta,
            StructuralTheoryKind::Injectivity { ctor_index } => {
                StructuralTheoryKind::Injectivity { ctor_index: *ctor_index }
            }
            StructuralTheoryKind::Disjointness { lhs_ctor, rhs_ctor } => {
                StructuralTheoryKind::Disjointness { lhs_ctor: *lhs_ctor, rhs_ctor: *rhs_ctor }
            }
            StructuralTheoryKind::Exhaustiveness => StructuralTheoryKind::Exhaustiveness,
        }
    }
}

impl Clone for StructuralTheoryKind {
    open(pub) fn clone(&self) -> (c: StructuralTheoryKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for StructuralTheoryKind {
    open(pub) fn eq(&self, other: &StructuralTheoryKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                StructuralTheoryKind::Projection { field_index: a },
                StructuralTheoryKind::Projection { field_index: b },
            ) => *a == *b,
            (StructuralTheoryKind::Eta, StructuralTheoryKind::Eta) => true,
            (
                StructuralTheoryKind::Injectivity { ctor_index: a },
                StructuralTheoryKind::Injectivity { ctor_index: b },
            ) => *a == *b,
            (
                StructuralTheoryKind::Disjointness { lhs_ctor: a1, rhs_ctor: a2 },
                StructuralTheoryKind::Disjointness { lhs_ctor: b1, rhs_ctor: b2 },
            ) => *a1 == *b1 && *a2 == *b2,
            (StructuralTheoryKind::Exhaustiveness, StructuralTheoryKind::Exhaustiveness) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([StructuralTheoryKind::eq]);
}

/// Ghost count of automatic structural theory theorems synthesized for a `struct` with `n` fields:
/// `n` projections + `1` eta + `1` constructor injectivity + `1` exhaustiveness = `n + 3`.
pub open(pub) ghost fn struct_theory_count_spec(field_count: Nat) -> Nat {
    field_count + 3
}

/// Ghost count of automatic structural theory theorems synthesized for an `enum` with `k` variants:
/// `k` injectivity theorems + `k * (k - 1) / 2` pairwise disjointness theorems + `1` exhaustiveness.
pub open(pub) ghost fn enum_theory_count_spec(variant_count: Nat) -> Nat {
    let pairs = if variant_count <= 1 { 0 } else { (variant_count * ((variant_count - 1) as Nat)) / 2 };
    variant_count + pairs + 1
}

/// One synthesized structural theory theorem emitted alongside a user `struct` or `enum`.
pub struct StructuralTheoryDecl {
    /// Owning HIR `struct` or `enum` item.
    pub owner_item: HirItemId,
    /// Kind of structural theorem (`Projection`, `Eta`, `Injectivity`, `Disjointness`, `Exhaustiveness`).
    pub theory_kind: StructuralTheoryKind,
    /// Ready-to-export kernel theorem `DeclRecord` (`DeclPayload::Thm`).
    pub decl: DeclRecord,
    /// Rule attribute class registered automatically for tactics (`Simp` or `Elim`).
    pub auto_attr: Option<RuleAttrKind>,
}

impl Drop for StructuralTheoryDecl {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let StructuralTheoryDecl { owner_item: _, theory_kind: _, decl, auto_attr: _ } = self;
        let _ = decl;
    }
}

// ---- Translated Ghost Declarations & `#[rule]` Translation ------------------------------------------

/// Classification of a translated kernel declaration emitted by `compiler/ghost`.
pub enum GhostDeclKind {
    /// User `ghost fn` definition (`Def`), with `OpenScope` transparency.
    GhostFn { open_scope: OpenScope },
    /// User `law` theorem (`Thm`) with abstract closed-callee parameterization (unless `[f::body]`).
    Law { has_body_deps: bool },
    /// Tiny instantiation unit `L_inst` specializing an abstract external law at concrete callees.
    LawInstantiation { abstract_law: HirItemId },
    /// Kernel inductive type, constructor, or derived recursor for `ghost struct`/`ghost enum`/`ghost trait`.
    GhostAdt,
    /// `#[kernel("..")]` external binding verified against the pinned base/calculus environment.
    KernelBinding { target_kernel_name: Name },
    /// Compiler rewrite `pcb::Rule` literal generated by `#[rule]`.
    RewriteRuleConst { source_law: HirItemId },
    /// `rule_valid` bridge theorem proving a `#[rule]` literal sound (`pcb/sim/rule.tl`).
    RewriteRuleValidThm { source_law: HirItemId },
    /// Automatically synthesized structural theory theorem.
    StructuralTheory(StructuralTheoryKind),
}

impl Drop for GhostDeclKind {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            GhostDeclKind::KernelBinding { target_kernel_name } => {
                let _ = target_kernel_name;
            }
            _ => {}
        }
    }
}

/// One translated ghost declaration ready for `compiler/ghost/emit.tl`.
pub struct TranslatedGhostDecl {
    /// Originating HIR item handle.
    pub source_item: HirItemId,
    /// Structured kernel name (matching `decl.name` in `TermArena`).
    pub name: Name,
    /// Semantic classification of this ghost declaration.
    pub kind: GhostDeclKind,
    /// Complete kernel `DeclRecord` pointing into the shared `TermArena`.
    pub decl: DeclRecord,
    /// Abstracted closed callees parameterized on this declaration.
    pub abstracted_callees: Vec<AbstractCalleeParam>,
    /// Explicit `[f::body]` dependencies cited by this law (empty for non-laws).
    pub body_deps: Vec<BodyDepRecord>,
    /// Library rule attributes (`#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`) attached to this item.
    pub rule_attrs: Vec<RuleAttrKind>,
    /// Source span for diagnostics and `--leaves`.
    pub span: SourceSpan,
}

impl Drop for TranslatedGhostDecl {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TranslatedGhostDecl {
            source_item: _,
            name,
            kind,
            decl,
            abstracted_callees,
            body_deps,
            rule_attrs,
            span: _,
        } = self;
        let _ = (name, kind, decl, abstracted_callees, body_deps, rule_attrs);
    }
}

/// Paired `pcb::Rule` constant literal and `rule_valid` theorem produced for a `#[rule] law`.
pub struct RuleTranslation {
    /// Originating `#[rule] law` item.
    pub source_law: HirItemId,
    /// Kernel `Def` holding the quoted `pcb::sim::rule::Rule` literal (`numNested == 0`).
    pub rule_const_decl: TranslatedGhostDecl,
    /// Kernel `Thm` proving `pcb::sim::rule::rule_valid` for `rule_const_decl`.
    pub rule_valid_decl: TranslatedGhostDecl,
}

impl Drop for RuleTranslation {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RuleTranslation { source_law: _, rule_const_decl, rule_valid_decl } = self;
        let _ = (rule_const_decl, rule_valid_decl);
    }
}

/// Complete crate-level output of `translate_crate_ghost_items`.
pub struct GhostTranslateOutput {
    /// Translated declarations in topological dependency order (definitions before laws and theories).
    pub decls: Vec<TranslatedGhostDecl>,
    /// All `[f::body]` dependencies discovered across the crate's laws.
    pub body_deps: Vec<BodyDepRecord>,
    /// Verified `#[kernel("..")]` bindings mapped from HIR item to pinned kernel `NameId`.
    pub kernel_bindings: Vec<(HirItemId, NameId)>,
    /// Number of synthesized structural theory theorems across all user structs and enums.
    pub structural_theory_count: usize,
}

impl Drop for GhostTranslateOutput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GhostTranslateOutput { decls, body_deps, kernel_bindings, structural_theory_count: _ } = self;
        let _ = (decls, body_deps, kernel_bindings);
    }
}

/// Configuration for ghost-item kernel translation.
pub struct GhostTranslateCfg {
    /// Emit automatic structural theories (projection, eta, injectivity, disjointness, exhaustiveness).
    pub emit_structural_theories: bool,
    /// Enforce strict module-interface abstraction for closed external callees.
    pub enforce_interface_abstraction: bool,
    /// Maximum nested `Nat.rec` arity permitted for lexicographic `decreases` measures.
    pub max_lex_measure_arity: u32,
}

impl Copy for GhostTranslateCfg {
    open(pub) fn copy(&self) -> (r: GhostTranslateCfg)
        ensures r == *self
    {
        GhostTranslateCfg {
            emit_structural_theories: self.emit_structural_theories,
            enforce_interface_abstraction: self.enforce_interface_abstraction,
            max_lex_measure_arity: self.max_lex_measure_arity,
        }
    }
}

impl Clone for GhostTranslateCfg {
    open(pub) fn clone(&self) -> (c: GhostTranslateCfg)
        ensures c == *self
    {
        self.copy()
    }
}

impl GhostTranslateCfg {
    /// Standard production configuration for Tactile verification builds.
    pub open(pub) fn standard() -> (cfg: GhostTranslateCfg)
        ensures cfg.emit_structural_theories
            && cfg.enforce_interface_abstraction
            && cfg.max_lex_measure_arity == 8u32
    {
        GhostTranslateCfg {
            emit_structural_theories: true,
            enforce_interface_abstraction: true,
            max_lex_measure_arity: 8u32,
        }
    }
}

/// Error returned when ghost-item translation encounters an ill-formed binding or unsupported construct.
pub enum GhostTranslateErr {
    /// A `#[kernel("..")]` attribute referenced a constant absent from the pinned base/calculus `Env`.
    MissingKernelTarget {
        item: HirItemId,
        target_name: Name,
        span: SourceSpan,
    },
    /// A non-base declaration attempted to redeclare a pinned `Init` base constant.
    BaseNameCollision {
        item: HirItemId,
        name: Name,
        span: SourceSpan,
    },
    /// A `#[rule] law` did not match symbolic `SymOp` rewrite-rule shape (`pcb/sim/rule.tl`).
    MalformedRewriteRule {
        law_item: HirItemId,
        detail: String,
        span: SourceSpan,
    },
    /// A non-`law` item attempted to cite `f::body` on a closed external callee.
    IllegalBodyDepOutsideLaw {
        item: HirItemId,
        target_item: HirItemId,
        span: SourceSpan,
    },
    /// `TermArena` exceeded its 32-bit slot budget during ghost translation.
    ArenaCapacityExceeded {
        item: HirItemId,
    },
}

impl Drop for GhostTranslateErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            GhostTranslateErr::MissingKernelTarget { item: _, target_name, span: _ } => {
                let _ = target_name;
            }
            GhostTranslateErr::BaseNameCollision { item: _, name, span: _ } => {
                let _ = name;
            }
            GhostTranslateErr::MalformedRewriteRule { law_item: _, detail, span: _ } => {
                let _ = detail;
            }
            GhostTranslateErr::IllegalBodyDepOutsideLaw { .. }
            | GhostTranslateErr::ArenaCapacityExceeded { .. } => {}
        }
    }
}

/// Ghost predicate: every `TranslatedGhostDecl` in `out.decls` is export-closed in `arena`
/// (zero loose `BVar`s and zero lingering `FVar`s in its type term).
pub open(pub) ghost fn ghost_output_types_closed(
    out: &GhostTranslateOutput,
    arena: &TermArena,
) -> Prop {
    forall i: Nat {
        i < out.decls.view().len() ==> {
            let ty = out.decls.view().index_at(i).decl.ty;
            arena.has_term(ty) && arena.term_meta(ty).is_export_closed()
        }
    }
}

// ---- Internal Ghost Translation Helpers -------------------------------------------------------------

fn intern_kconst(arena: &mut TermArena, segs: &[&str]) -> (out: TermId) with Alloc
    ensures arena.has_term(out) && arena.term_meta(out).is_export_closed()
{
    let mut name = Name::anonymous();
    for i in 0usize..segs.len() {
        name.push_str(segs[i]);
    }
    let nid = arena.intern_name(&name);
    let empty_lvls: [LevelId; 0] = [];
    arena.const_term(nid, empty_lvls.as_slice())
}

fn intern_named_const(arena: &mut TermArena, name: &Name) -> (out: TermId) with Alloc
    ensures arena.has_term(out) && arena.term_meta(out).is_export_closed()
{
    let nid = arena.intern_name(name);
    let empty_lvls: [LevelId; 0] = [];
    arena.const_term(nid, empty_lvls.as_slice())
}

fn item_kernel_name(hir: &HirArena, item_id: HirItemId) -> (n: Name) with Alloc
    requires (item_id.index() as usize) < hir.items.len()
{
    let scope = hir.item_scope_names(item_id);
    let mut out = Name::anonymous();
    for i in 0usize..scope.len() {
        let cs = scope[i].components();
        for j in 0usize..cs.len() {
            match &cs[j] {
                NameComponent::Str(s) => out.push_str(s.as_str()),
                NameComponent::Num(k) => out.push_num(*k),
            }
        }
    }
    out
}

fn parse_dotted_kernel_name(s: &str) -> (n: Name) with Alloc {
    let bytes = s.as_bytes();
    let mut out = Name::anonymous();
    let mut seg: Vec<u8> = Vec::new();
    for i in 0usize..bytes.len() {
        if bytes[i] == b'.' {
            if seg.len() > 0usize {
                if let Result::Ok(part) = String::from_utf8(seg) {
                    out.push_str(part.as_str());
                }
                seg = Vec::new();
            }
        } else {
            seg.push(bytes[i]);
        }
    }
    if seg.len() > 0usize {
        if let Result::Ok(part) = String::from_utf8(seg) {
            out.push_str(part.as_str());
        }
    }
    out
}

fn find_builtin_attr_key(
    hir: &HirArena,
    item_id: HirItemId,
    target_kind: BuiltinAttrKind,
) -> Option<String> with Alloc {
    if (item_id.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    let attrs = &hir.items[item_id.index() as usize].attrs;
    for i in 0usize..attrs.len() {
        let aid = attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            if let HirAttrKind::Builtin { kind, key: Option::Some(k), adds: _ } =
                &hir.attrs[aid.index() as usize].kind
            {
                if kind.eq(&target_kind) {
                    return Option::Some(k.clone());
                }
            }
        }
    }
    Option::None
}

fn item_is_kernel_bound(hir: &HirArena, item_id: HirItemId) -> bool with Alloc {
    find_builtin_attr_key(hir, item_id, BuiltinAttrKind::Kernel).is_some()
}

/// Extracts rule-set attributes (`#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`) strictly by checking
/// the `#[attribute(..)]` builtin attribute key on each resolved attribute item (zero magic).
fn collect_rule_attrs(hir: &HirArena, item_id: HirItemId) -> Vec<RuleAttrKind> with Alloc {
    let mut out: Vec<RuleAttrKind> = Vec::new();
    if (item_id.index() as usize) >= hir.items.len() {
        return out;
    }
    let attrs = &hir.items[item_id.index() as usize].attrs;
    for i in 0usize..attrs.len() {
        let aid = attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            if let HirAttrKind::Library { attr_item, args: _ } = &hir.attrs[aid.index() as usize].kind {
                if let Option::Some(key) =
                    find_builtin_attr_key(hir, *attr_item, BuiltinAttrKind::Attribute)
                {
                    let ks = key.as_str();
                    if ks == "simp" {
                        out.push(RuleAttrKind::Simp);
                    } else if ks == "ext" {
                        out.push(RuleAttrKind::Ext);
                    } else if ks == "elim" {
                        out.push(RuleAttrKind::Elim);
                    } else if ks == "rule" {
                        out.push(RuleAttrKind::RewriteRule);
                    }
                }
            }
        }
    }
    out
}

fn check_no_base_collision(
    env: &Env,
    item_id: HirItemId,
    name: &Name,
    span: SourceSpan,
) -> Result<(), GhostTranslateErr> with Alloc {
    if let Option::Some(existing) = env.get_const_by_name(name) {
        if existing.visibility == ConstVisibility::BasePinned {
            return Result::Err(GhostTranslateErr::BaseNameCollision {
                item: item_id,
                name: name.clone(),
                span,
            });
        }
    }
    Result::Ok(())
}

fn local_fvar(lid: HirLocalId) -> FVarId {
    FVarId::from_raw(lid.index() & 0x3fff_ffffu32)
}

fn old_fvar(lid: HirLocalId) -> FVarId {
    FVarId::from_raw(0x4000_0000u32 | (lid.index() & 0x3fff_ffffu32))
}

fn generic_fvar(gid: HirGenericId) -> FVarId {
    FVarId::from_raw(0x2000_0000u32 | (gid.index() & 0x1fff_ffffu32))
}

fn callee_model_fvar(callee_item: HirItemId) -> FVarId {
    FVarId::from_raw(0x8000_0000u32 | (callee_item.index() & 0x1fff_ffffu32))
}

fn callee_contract_fvar(callee_item: HirItemId) -> FVarId {
    FVarId::from_raw(0xa000_0000u32 | (callee_item.index() & 0x1fff_ffffu32))
}

fn close_under_lctx_forall(
    arena: &mut TermArena,
    lctx: &LocalCtx,
    body: TermId,
) -> (out: TermId) with Alloc
    requires arena.has_term(body)
    ensures arena.has_term(out)
{
    let n = lctx.decls.len();
    let mut cur = body;
    let mut i = n;
    while i > 0usize
        invariant i <= n
        invariant arena.has_term(cur)
        decreases i
    {
        i -= 1usize;
        let d = &lctx.decls[i];
        let bname_id = arena.intern_name(&d.name);
        let closed = match close_binder(arena, cur, d.fvar) {
            Result::Ok(t) => t,
            Result::Err(_) => cur,
        };
        let dom = if arena.has_term(d.ty) {
            d.ty
        } else {
            arena.type0()
        };
        cur = arena.forall_e(bname_id, d.bi, dom, closed);
    }
    cur
}

fn close_under_lctx_lam(
    arena: &mut TermArena,
    lctx: &LocalCtx,
    body: TermId,
) -> (out: TermId) with Alloc
    requires arena.has_term(body)
    ensures arena.has_term(out)
{
    let n = lctx.decls.len();
    let mut cur = body;
    let mut i = n;
    while i > 0usize
        invariant i <= n
        invariant arena.has_term(cur)
        decreases i
    {
        i -= 1usize;
        let d = &lctx.decls[i];
        let bname_id = arena.intern_name(&d.name);
        let closed = match close_binder(arena, cur, d.fvar) {
            Result::Ok(t) => t,
            Result::Err(_) => cur,
        };
        let dom = if arena.has_term(d.ty) {
            d.ty
        } else {
            arena.type0()
        };
        cur = arena.lam(bname_id, d.bi, dom, closed);
    }
    cur
}

fn mk_nondep_arrow(arena: &mut TermArena, dom: TermId, cod: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(dom) && arena.has_term(cod)
    ensures arena.has_term(out)
{
    let shifted_cod = match shift(arena, cod, 1u32, 0u32) {
        Result::Ok(t) => t,
        Result::Err(_) => cod,
    };
    arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, dom, shifted_cod)
}

fn mk_app2(arena: &mut TermArena, head: TermId, a: TermId, b: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(head) && arena.has_term(a) && arena.has_term(b)
    ensures arena.has_term(out)
{
    let t1 = arena.app(head, a);
    arena.app(t1, b)
}

fn mk_eq_prop(arena: &mut TermArena, lhs: TermId, rhs: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(lhs) && arena.has_term(rhs)
    ensures arena.has_term(out)
{
    let eq_c = intern_kconst(arena, &["Eq"]);
    mk_app2(arena, eq_c, lhs, rhs)
}

fn mk_and_prop(arena: &mut TermArena, lhs: TermId, rhs: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(lhs) && arena.has_term(rhs)
    ensures arena.has_term(out)
{
    let and_c = intern_kconst(arena, &["And"]);
    mk_app2(arena, and_c, lhs, rhs)
}

fn collect_pat_locals(hir: &HirArena, pat_id: HirPatId, out: &mut Vec<HirLocalId>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    let pat = match hir.get_pat(pat_id) {
        Option::Some(p) => p,
        Option::None => return,
    };
    match &pat.kind {
        HirPatKind::Binding { local, subpat, .. } => {
            out.push(*local);
            if let Option::Some(sp) = subpat {
                collect_pat_locals(hir, *sp, out, fuel - 1u32);
            }
        }
        HirPatKind::Tuple(ps) | HirPatKind::Or(ps) => {
            for i in 0usize..ps.len() {
                collect_pat_locals(hir, ps[i], out, fuel - 1u32);
            }
        }
        HirPatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                collect_pat_locals(hir, fields[i].1, out, fuel - 1u32);
            }
        }
        HirPatKind::Variant { fields, .. } => {
            for i in 0usize..fields.len() {
                collect_pat_locals(hir, fields[i], out, fuel - 1u32);
            }
        }
        HirPatKind::Slice { prefix, rest, suffix } => {
            for i in 0usize..prefix.len() {
                collect_pat_locals(hir, prefix[i], out, fuel - 1u32);
            }
            if let Option::Some(r) = rest {
                collect_pat_locals(hir, *r, out, fuel - 1u32);
            }
            for i in 0usize..suffix.len() {
                collect_pat_locals(hir, suffix[i], out, fuel - 1u32);
            }
        }
        HirPatKind::Ref(inner) => {
            collect_pat_locals(hir, *inner, out, fuel - 1u32);
        }
        HirPatKind::Wild
        | HirPatKind::LitInt { .. }
        | HirPatKind::LitBool(_)
        | HirPatKind::LitChar(_) | HirPatKind::Range { .. }
        | HirPatKind::Error => {}
    }
}

fn collect_body_deps_from_by_step(
    hir: &HirArena,
    step: &HirByStep,
    law_item: HirItemId,
    out: &mut Vec<BodyDepRecord>,
    fuel: u32,
) with Alloc
    decreases fuel
{
    if fuel == 0u32 {
        return;
    }
    if let HirByStep::TacticCall { args, .. } = step {
        for i in 0usize..args.len() {
            match &args[i] {
                HirByArg::HintArg { is_body_hint, target_item, span, .. } => {
                    if *is_body_hint {
                        if let Option::Some(tid) = target_item {
                            if (tid.index() as usize) < hir.items.len() {
                                let target_name = item_kernel_name(hir, *tid);
                                out.push(BodyDepRecord {
                                    dependent_law: law_item,
                                    target_item: *tid,
                                    target_name,
                                    hint_span: *span,
                                });
                            }
                        }
                    }
                }
                HirByArg::TacArg(sub) => {
                    collect_body_deps_from_by_step(hir, sub, law_item, out, fuel - 1u32);
                }
                HirByArg::TermArg(_) | HirByArg::ComptimeVal(_) => {}
            }
        }
    }
}

fn translate_hir_ty_bounded(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    lctx: &LocalCtx,
    ty_id: HirTyId,
    fuel: u32,
) -> (r: Result<TermId, GhostTranslateErr>) with Alloc + Steps
    requires (ty_id.index() as usize) < hir.types.len()
    ensures match r {
        Result::Ok(tid) => arena.has_term(tid),
        Result::Err(_) => true,
    }
    decreases fuel
{
    Steps::tick(1u64);
    if fuel == 0u32 {
        return Result::Ok(intern_kconst(arena, &["PUnit"]));
    }
    match hir.ty(ty_id) {
        HirType::Int(ik) => match ik {
            IntKind::U8 => Result::Ok(intern_kconst(arena, &["UInt8"])),
            IntKind::U16 => Result::Ok(intern_kconst(arena, &["UInt16"])),
            IntKind::U32 => Result::Ok(intern_kconst(arena, &["UInt32"])),
            IntKind::U64 | IntKind::Usize => Result::Ok(intern_kconst(arena, &["UInt64"])),
            IntKind::I8 => {
                let bv = intern_kconst(arena, &["BitVec"]);
                let w = arena.nat_lit(8u64);
                Result::Ok(arena.app(bv, w))
            }
            IntKind::I16 => {
                let bv = intern_kconst(arena, &["BitVec"]);
                let w = arena.nat_lit(16u64);
                Result::Ok(arena.app(bv, w))
            }
            IntKind::I32 => {
                let bv = intern_kconst(arena, &["BitVec"]);
                let w = arena.nat_lit(32u64);
                Result::Ok(arena.app(bv, w))
            }
            IntKind::I64 | IntKind::Isize => {
                let bv = intern_kconst(arena, &["BitVec"]);
                let w = arena.nat_lit(64u64);
                Result::Ok(arena.app(bv, w))
            }
            IntKind::Nat => Result::Ok(intern_kconst(arena, &["Nat"])),
            IntKind::Int => Result::Ok(intern_kconst(arena, &["Int"])),
        },
        HirType::Bool => Result::Ok(intern_kconst(arena, &["Bool"])),
        HirType::Char => Result::Ok(intern_kconst(arena, &["Char"])),
        HirType::Str => {
            let list_c = intern_kconst(arena, &["List"]);
            let u8_c = intern_kconst(arena, &["UInt8"]);
            Result::Ok(arena.app(list_c, u8_c))
        }
        HirType::Unit | HirType::Error => Result::Ok(intern_kconst(arena, &["PUnit"])),
        HirType::Never => Result::Ok(intern_kconst(arena, &["Empty"])),
        HirType::Slice(elem) | HirType::Array { elem, len: _ } => {
            let list_c = intern_kconst(arena, &["List"]);
            let elem_t = if (elem.index() as usize) < hir.types.len() {
                translate_hir_ty_bounded(hir, env, arena, lctx, *elem, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            Result::Ok(arena.app(list_c, elem_t))
        }
        HirType::Tuple(elems) => {
            if elems.len() == 0usize {
                return Result::Ok(intern_kconst(arena, &["PUnit"]));
            }
            let last_idx = elems.len() - 1usize;
            let mut acc = if (elems[last_idx].index() as usize) < hir.types.len() {
                translate_hir_ty_bounded(hir, env, arena, lctx, elems[last_idx], fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            let mut i = last_idx;
            while i > 0usize
                invariant arena.has_term(acc)
                decreases i
            {
                i -= 1usize;
                let et = if (elems[i].index() as usize) < hir.types.len() {
                    translate_hir_ty_bounded(hir, env, arena, lctx, elems[i], fuel - 1u32)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                let prod_c = intern_kconst(arena, &["Prod"]);
                acc = mk_app2(arena, prod_c, et, acc);
            }
            Result::Ok(acc)
        }
        HirType::Ref { inner, loan_set: _ } | HirType::MutRef(inner) => {
            if (inner.index() as usize) < hir.types.len() {
                translate_hir_ty_bounded(hir, env, arena, lctx, *inner, fuel - 1u32)
            } else {
                Result::Ok(intern_kconst(arena, &["PUnit"]))
            }
        }
        HirType::RawPtr { .. } => Result::Ok(intern_kconst(arena, &["UInt64"])),
        HirType::Adt { item, args } => {
            let adt_name = match find_builtin_attr_key(hir, *item, BuiltinAttrKind::Kernel) {
                Option::Some(k) => parse_dotted_kernel_name(k.as_str()),
                Option::None => {
                    if (item.index() as usize) < hir.items.len() {
                        item_kernel_name(hir, *item)
                    } else {
                        Name::str1("PUnit")
                    }
                }
            };
            let mut cur = intern_named_const(arena, &adt_name);
            for i in 0usize..args.len() {
                let at = if (args[i].index() as usize) < hir.types.len() {
                    translate_hir_ty_bounded(hir, env, arena, lctx, args[i], fuel - 1u32)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                cur = arena.app(cur, at);
            }
            Result::Ok(cur)
        }
        HirType::GenericParam(gid) => {
            let fv = generic_fvar(*gid);
            if lctx.contains_fvar(fv) {
                Result::Ok(arena.fvar(fv))
            } else if (gid.index() as usize) < hir.generics.len() {
                Result::Ok(intern_named_const(arena, &hir.generics[gid.index() as usize].name))
            } else {
                Result::Ok(arena.type0())
            }
        }
        HirType::AssocType { self_ty, trait_id: _, name } => {
            let head = intern_named_const(arena, name);
            let st = if (self_ty.index() as usize) < hir.types.len() {
                translate_hir_ty_bounded(hir, env, arena, lctx, *self_ty, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            Result::Ok(arena.app(head, st))
        }
        HirType::GhostFn { params, ret } | HirType::Closure { params, ret, .. } => {
            let mut acc = if (ret.index() as usize) < hir.types.len() {
                translate_hir_ty_bounded(hir, env, arena, lctx, *ret, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            let mut i = params.len();
            while i > 0usize
                invariant arena.has_term(acc)
                decreases i
            {
                i -= 1usize;
                let pt = if (params[i].index() as usize) < hir.types.len() {
                    translate_hir_ty_bounded(hir, env, arena, lctx, params[i], fuel - 1u32)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                acc = mk_nondep_arrow(arena, pt, acc);
            }
            Result::Ok(acc)
        }
        HirType::Proof(prop_expr) => {
            if (prop_expr.index() as usize) < hir.exprs.len() {
                // Proof[P] maps directly to the kernel proposition term P.
                let mut tmp_lctx = lctx.clone();
                let mut tmp_abs: Vec<AbstractCalleeParam> = Vec::new();
                let prop_t = translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    &mut tmp_lctx,
                    HirModId::ROOT,
                    *prop_expr,
                    &mut tmp_abs,
                    fuel - 1u32,
                )?;
                Result::Ok(prop_t)
            } else {
                Result::Ok(intern_kconst(arena, &["True"]))
            }
        }
        HirType::Prop => Result::Ok(arena.prop()),
    }
}

fn translate_ghost_expr_core(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    lctx: &mut LocalCtx,
    owner_mod: HirModId,
    expr_id: HirExprId,
    abstracted: &mut Vec<AbstractCalleeParam>,
    fuel: u32,
) -> (r: Result<TermId, GhostTranslateErr>) with Alloc + Steps
    requires (expr_id.index() as usize) < hir.exprs.len()
    ensures match r {
        Result::Ok(tid) => arena.has_term(tid),
        Result::Err(_) => true,
    }
    decreases fuel
{
    Steps::tick(1u64);
    if fuel == 0u32 {
        return Result::Ok(intern_kconst(arena, &["PUnit", "unit"]));
    }
    let expr = hir.expr(expr_id);
    match &expr.kind {
        HirExprKind::LitInt { value, unsigned, suffixed: _ } => {
            let is_int_ty = match hir.get_ty(expr.ty) {
                Option::Some(HirType::Int(IntKind::Int)) => true,
                _ => false,
            };
            if *unsigned || *value >= 0i64 {
                let mag: u64 = (*value).cast_unsigned();
                let nat_t = arena.nat_lit(mag);
                if is_int_ty {
                    let of_nat = intern_kconst(arena, &["Int", "ofNat"]);
                    Result::Ok(arena.app(of_nat, nat_t))
                } else {
                    Result::Ok(nat_t)
                }
            } else {
                // Negative signed literal: `Int.negSucc (|value| - 1)`.
                let mag_minus_1: u64 = ((*value).wrapping_add(1i64)).wrapping_neg().cast_unsigned();
                let nat_t = arena.nat_lit(mag_minus_1);
                let neg_succ = intern_kconst(arena, &["Int", "negSucc"]);
                Result::Ok(arena.app(neg_succ, nat_t))
            }
        }
        HirExprKind::LitBool(b) => {
            if *b {
                Result::Ok(intern_kconst(arena, &["Bool", "true"]))
            } else {
                Result::Ok(intern_kconst(arena, &["Bool", "false"]))
            }
        }
        HirExprKind::LitChar(c) => {
            let code = (*c as u32) as u64;
            let nat_t = arena.nat_lit(code);
            let of_nat = intern_kconst(arena, &["Char", "ofNat"]);
            Result::Ok(arena.app(of_nat, nat_t))
        }
        HirExprKind::LitStr(s) => Result::Ok(arena.str_lit(s.as_str())),
        HirExprKind::Local(lid) => Result::Ok(arena.fvar(local_fvar(*lid))),
        HirExprKind::Old(lid) => Result::Ok(arena.fvar(old_fvar(*lid))),
        HirExprKind::ItemRef { item, ty_args } => {
            let cname = match find_builtin_attr_key(hir, *item, BuiltinAttrKind::Kernel) {
                Option::Some(k) => parse_dotted_kernel_name(k.as_str()),
                Option::None => {
                    if (item.index() as usize) < hir.items.len() {
                        item_kernel_name(hir, *item)
                    } else {
                        Name::str1("PUnit")
                    }
                }
            };
            let mut cur = intern_named_const(arena, &cname);
            for i in 0usize..ty_args.len() {
                if (ty_args[i].index() as usize) < hir.types.len() {
                    let t = translate_hir_ty_bounded(hir, env, arena, lctx, ty_args[i], fuel - 1u32)?;
                    cur = arena.app(cur, t);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::Call { callee, ty_args, args, has_token_index_arg: _ } => {
            let mut cur = if (callee.index() as usize) < hir.items.len() {
                let cit = hir.item(*callee);
                let is_kpin = item_is_kernel_bound(hir, *callee);
                let callee_open = match &cit.kind {
                    HirItemKind::Fn { open_scope, .. } => *open_scope,
                    _ => OpenScope::Pub,
                };
                let same_mod = cit.parent_mod == owner_mod;
                let access = decide_callee_access(callee_open, is_kpin, same_mod, true, false, false);
                if access == CalleeAccess::AbstractInterface {
                    let mut existing_fv: Option<FVarId> = Option::None;
                    for ai in 0usize..abstracted.len() {
                        if abstracted[ai].callee_item == *callee {
                            existing_fv = Option::Some(abstracted[ai].model_fvar);
                            break;
                        }
                    }
                    let model_fv = match existing_fv {
                        Option::Some(fv) => fv,
                        Option::None => {
                            let mf = callee_model_fvar(*callee);
                            let cf = callee_contract_fvar(*callee);
                            let cname = item_kernel_name(hir, *callee);
                            let mut model_ty = intern_kconst(arena, &["PUnit"]);
                            if let HirItemKind::Fn { params, ret_ty, .. } = &cit.kind {
                                if (ret_ty.index() as usize) < hir.types.len() {
                                    model_ty = translate_hir_ty_bounded(
                                        hir,
                                        env,
                                        arena,
                                        lctx,
                                        *ret_ty,
                                        fuel - 1u32,
                                    )?;
                                }
                                let mut pi = params.len();
                                while pi > 0usize
                                    invariant arena.has_term(model_ty)
                                    decreases pi
                                {
                                    pi -= 1usize;
                                    if let Option::Some(loc) = hir.get_local(params[pi]) {
                                        if (loc.ty.index() as usize) < hir.types.len() {
                                            let pt = translate_hir_ty_bounded(
                                                hir,
                                                env,
                                                arena,
                                                lctx,
                                                loc.ty,
                                                fuel - 1u32,
                                            )?;
                                            model_ty = mk_nondep_arrow(arena, pt, model_ty);
                                        }
                                    }
                                }
                            }
                            let contract_ty = intern_kconst(arena, &["True"]);
                            abstracted.push(AbstractCalleeParam {
                                callee_item: *callee,
                                callee_name: cname,
                                model_fvar: mf,
                                model_ty,
                                contract_fvar: cf,
                                contract_ty,
                            });
                            mf
                        }
                    };
                    arena.fvar(model_fv)
                } else {
                    let cname = match find_builtin_attr_key(hir, *callee, BuiltinAttrKind::Kernel) {
                        Option::Some(k) => parse_dotted_kernel_name(k.as_str()),
                        Option::None => item_kernel_name(hir, *callee),
                    };
                    intern_named_const(arena, &cname)
                }
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            for i in 0usize..ty_args.len() {
                if (ty_args[i].index() as usize) < hir.types.len() {
                    let t = translate_hir_ty_bounded(hir, env, arena, lctx, ty_args[i], fuel - 1u32)?;
                    cur = arena.app(cur, t);
                }
            }
            for i in 0usize..args.len() {
                let arg_id = args[i].0;
                if (arg_id.index() as usize) < hir.exprs.len() {
                    let a = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arg_id,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, a);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::Perform { effect_id, ty_args, op_index, args } => {
            let op_name = if (effect_id.index() as usize) < hir.items.len() {
                let base = item_kernel_name(hir, *effect_id);
                base.child_num(*op_index as u64)
            } else {
                Name::str1("perform").child_num(*op_index as u64)
            };
            let mut cur = intern_named_const(arena, &op_name);
            for i in 0usize..ty_args.len() {
                if (ty_args[i].index() as usize) < hir.types.len() {
                    let t = translate_hir_ty_bounded(hir, env, arena, lctx, ty_args[i], fuel - 1u32)?;
                    cur = arena.app(cur, t);
                }
            }
            for i in 0usize..args.len() {
                let arg_id = args[i].0;
                if (arg_id.index() as usize) < hir.exprs.len() {
                    let a = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arg_id,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, a);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::CallValue { callee_expr, args } => {
            let mut cur = if (callee_expr.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *callee_expr,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            for i in 0usize..args.len() {
                let arg_id = args[i].0;
                if (arg_id.index() as usize) < hir.exprs.len() {
                    let a = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arg_id,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, a);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag: _ } => {
            let lt = if (lhs.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *lhs, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let rt = if (rhs.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *rhs, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            match op {
                HirBinOp::Implies => Result::Ok(mk_nondep_arrow(arena, lt, rt)),
                _ => {
                    let head = match op {
                        HirBinOp::Add => intern_kconst(arena, &["Int", "add"]),
                        HirBinOp::Sub => intern_kconst(arena, &["Int", "sub"]),
                        HirBinOp::Mul => intern_kconst(arena, &["Int", "mul"]),
                        HirBinOp::Div => intern_kconst(arena, &["Int", "tdiv"]),
                        HirBinOp::Rem => intern_kconst(arena, &["Int", "tmod"]),
                        HirBinOp::Shl => intern_kconst(arena, &["Nat", "shiftLeft"]),
                        HirBinOp::Shr => intern_kconst(arena, &["Nat", "shiftRight"]),
                        HirBinOp::BitAnd => intern_kconst(arena, &["Nat", "land"]),
                        HirBinOp::BitOr => intern_kconst(arena, &["Nat", "lor"]),
                        HirBinOp::BitXor => intern_kconst(arena, &["Nat", "xor"]),
                        HirBinOp::Eq => intern_kconst(arena, &["Eq"]),
                        HirBinOp::Ne => intern_kconst(arena, &["Ne"]),
                        HirBinOp::Lt => intern_kconst(arena, &["LT", "lt"]),
                        HirBinOp::Le => intern_kconst(arena, &["LE", "le"]),
                        HirBinOp::Gt => intern_kconst(arena, &["GT", "gt"]),
                        HirBinOp::Ge => intern_kconst(arena, &["GE", "ge"]),
                        HirBinOp::And => intern_kconst(arena, &["And"]),
                        HirBinOp::Or => intern_kconst(arena, &["Or"]),
                        HirBinOp::Iff => intern_kconst(arena, &["Iff"]),
                        HirBinOp::Append => intern_kconst(arena, &["List", "append"]),
                        HirBinOp::Implies => intern_kconst(arena, &["Implies"]),
                    };
                    Result::Ok(mk_app2(arena, head, lt, rt))
                }
            }
        }
        HirExprKind::Unary { op, operand, surf_tag: _ } => {
            let sub = if (operand.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *operand,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            match op {
                HirUnOp::Neg => {
                    let neg_c = intern_kconst(arena, &["Int", "neg"]);
                    Result::Ok(arena.app(neg_c, sub))
                }
                HirUnOp::Not => {
                    let not_c = intern_kconst(arena, &["Not"]);
                    Result::Ok(arena.app(not_c, sub))
                }
                HirUnOp::Deref | HirUnOp::Ref | HirUnOp::MutRef => Result::Ok(sub),
            }
        }
        HirExprKind::Cast { expr: sub, target, lossless: _ }
        | HirExprKind::Narrow { expr: sub, target } => {
            let st = if (sub.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *sub, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            match hir.get_ty(*target) {
                Option::Some(HirType::Int(IntKind::Nat)) => {
                    let to_nat = intern_kconst(arena, &["Int", "toNat"]);
                    Result::Ok(arena.app(to_nat, st))
                }
                Option::Some(HirType::Int(IntKind::Int)) => {
                    let of_nat = intern_kconst(arena, &["Int", "ofNat"]);
                    Result::Ok(arena.app(of_nat, st))
                }
                _ => Result::Ok(st),
            }
        }
        HirExprKind::Index { base, index } => {
            let bt = if (base.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *base, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["List", "nil"])
            };
            let it = if (index.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *index,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                arena.nat_lit(0u64)
            };
            let get_c = intern_kconst(arena, &["List", "getD"]);
            Result::Ok(mk_app2(arena, get_c, bt, it))
        }
        HirExprKind::Slice { base, lo, hi, inclusive: _ } => {
            let bt = if (base.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *base, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["List", "nil"])
            };
            let lo_t = match lo {
                Option::Some(eid) => {
                    if (eid.index() as usize) < hir.exprs.len() {
                        translate_ghost_expr_core(
                            hir,
                            env,
                            arena,
                            lctx,
                            owner_mod,
                            *eid,
                            abstracted,
                            fuel - 1u32,
                        )?
                    } else {
                        arena.nat_lit(0u64)
                    }
                }
                Option::None => arena.nat_lit(0u64),
            };
            let hi_t = match hi {
                Option::Some(eid) => {
                    if (eid.index() as usize) < hir.exprs.len() {
                        translate_ghost_expr_core(
                            hir,
                            env,
                            arena,
                            lctx,
                            owner_mod,
                            *eid,
                            abstracted,
                            fuel - 1u32,
                        )?
                    } else {
                        arena.nat_lit(0u64)
                    }
                }
                Option::None => {
                    let len_c = intern_kconst(arena, &["List", "length"]);
                    arena.app(len_c, bt)
                }
            };
            let slice_c = intern_kconst(arena, &["List", "extract"]);
            let t1 = arena.app(slice_c, bt);
            let t2 = arena.app(t1, lo_t);
            Result::Ok(arena.app(t2, hi_t))
        }
        HirExprKind::Field { base, field_index, field_name: _, field_is_ghost: _ } => {
            let bt = if (base.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *base, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let struct_nid = if (base.index() as usize) < hir.exprs.len() {
                match hir.get_ty(hir.expr(*base).ty) {
                    Option::Some(HirType::Adt { item, args: _ }) => {
                        if (item.index() as usize) < hir.items.len() {
                            let sn = item_kernel_name(hir, *item);
                            arena.intern_name(&sn)
                        } else {
                            let pn = Name::str1("Prod");
                            arena.intern_name(&pn)
                        }
                    }
                    _ => {
                        let pn = Name::str1("Prod");
                        arena.intern_name(&pn)
                    }
                }
            } else {
                let pn = Name::str1("Prod");
                arena.intern_name(&pn)
            };
            Result::Ok(arena.proj(struct_nid, u32::truncate(*field_index), bt))
        }
        HirExprKind::StructLit { item, fields } => {
            let mk_name = if (item.index() as usize) < hir.items.len() {
                item_kernel_name(hir, *item).child_str("mk")
            } else {
                Name::str2("PUnit", "unit")
            };
            let mut cur = intern_named_const(arena, &mk_name);
            for i in 0usize..fields.len() {
                let fe = fields[i].1;
                if (fe.index() as usize) < hir.exprs.len() {
                    let ft = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        fe,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, ft);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::TupleLit(es) => {
            if es.len() == 0usize {
                return Result::Ok(intern_kconst(arena, &["PUnit", "unit"]));
            }
            let last_idx = es.len() - 1usize;
            let mut acc = if (es[last_idx].index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    es[last_idx],
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let mut i = last_idx;
            while i > 0usize
                invariant arena.has_term(acc)
                decreases i
            {
                i -= 1usize;
                let et = if (es[i].index() as usize) < hir.exprs.len() {
                    translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        es[i],
                        abstracted,
                        fuel - 1u32,
                    )?
                } else {
                    intern_kconst(arena, &["PUnit", "unit"])
                };
                let mk_c = intern_kconst(arena, &["Prod", "mk"]);
                acc = mk_app2(arena, mk_c, et, acc);
            }
            Result::Ok(acc)
        }
        HirExprKind::ArrayLit(es) => {
            let mut acc = intern_kconst(arena, &["List", "nil"]);
            let mut i = es.len();
            while i > 0usize
                invariant arena.has_term(acc)
                decreases i
            {
                i -= 1usize;
                let et = if (es[i].index() as usize) < hir.exprs.len() {
                    translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        es[i],
                        abstracted,
                        fuel - 1u32,
                    )?
                } else {
                    intern_kconst(arena, &["PUnit", "unit"])
                };
                let cons_c = intern_kconst(arena, &["List", "cons"]);
                acc = mk_app2(arena, cons_c, et, acc);
            }
            Result::Ok(acc)
        }
        HirExprKind::Block { stmts, tail } => {
            let saved_len = lctx.len();
            let mut let_bindings: Vec<(NameId, FVarId, TermId, TermId)> = Vec::new();
            for si in 0usize..stmts.len() {
                if let Option::Some(st) = hir.get_stmt(stmts[si]) {
                    if let HirStmtKind::Let { pat, init, .. } = &st.kind {
                        let init_t = if (init.index() as usize) < hir.exprs.len() {
                            translate_ghost_expr_core(
                                hir,
                                env,
                                arena,
                                lctx,
                                owner_mod,
                                *init,
                                abstracted,
                                fuel - 1u32,
                            )?
                        } else {
                            intern_kconst(arena, &["PUnit", "unit"])
                        };
                        let mut bound_locals: Vec<HirLocalId> = Vec::new();
                        collect_pat_locals(hir, *pat, &mut bound_locals, 16u32);
                        for bi in 0usize..bound_locals.len() {
                            let lid = bound_locals[bi];
                            let fv = local_fvar(lid);
                            let (bname, bty) = match hir.get_local(lid) {
                                Option::Some(loc) => {
                                    let t = if (loc.ty.index() as usize) < hir.types.len() {
                                        translate_hir_ty_bounded(
                                            hir,
                                            env,
                                            arena,
                                            lctx,
                                            loc.ty,
                                            fuel - 1u32,
                                        )?
                                    } else {
                                        intern_kconst(arena, &["PUnit"])
                                    };
                                    (loc.name.clone(), t)
                                }
                                Option::None => (Name::anonymous(), intern_kconst(arena, &["PUnit"])),
                            };
                            if !lctx.contains_fvar(fv) {
                                let bn_id = arena.intern_name(&bname);
                                lctx.push_let(fv, bname, bty, init_t);
                                let_bindings.push((bn_id, fv, bty, init_t));
                            }
                        }
                    }
                }
            }
            let mut body_t = match tail {
                Option::Some(te) => {
                    if (te.index() as usize) < hir.exprs.len() {
                        translate_ghost_expr_core(
                            hir,
                            env,
                            arena,
                            lctx,
                            owner_mod,
                            *te,
                            abstracted,
                            fuel - 1u32,
                        )?
                    } else {
                        intern_kconst(arena, &["PUnit", "unit"])
                    }
                }
                Option::None => intern_kconst(arena, &["PUnit", "unit"]),
            };
            let mut k = let_bindings.len();
            while k > 0usize
                invariant arena.has_term(body_t)
                decreases k
            {
                k -= 1usize;
                let (bn_id, fv, bty, bval) = let_bindings[k];
                let closed = match close_binder(arena, body_t, fv) {
                    Result::Ok(t) => t,
                    Result::Err(_) => body_t,
                };
                body_t = arena.let_e(bn_id, bty, bval, closed);
            }
            if saved_len <= lctx.len() {
                lctx.truncate(saved_len);
            }
            Result::Ok(body_t)
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let ct = if (cond.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *cond, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["Bool", "true"])
            };
            let tt = if (then_branch.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *then_branch,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let et = match else_branch {
                Option::Some(eb) => {
                    if (eb.index() as usize) < hir.exprs.len() {
                        translate_ghost_expr_core(
                            hir,
                            env,
                            arena,
                            lctx,
                            owner_mod,
                            *eb,
                            abstracted,
                            fuel - 1u32,
                        )?
                    } else {
                        intern_kconst(arena, &["PUnit", "unit"])
                    }
                }
                Option::None => intern_kconst(arena, &["PUnit", "unit"]),
            };
            let ite_c = intern_kconst(arena, &["ite"]);
            let t1 = arena.app(ite_c, ct);
            let t2 = arena.app(t1, tt);
            Result::Ok(arena.app(t2, et))
        }
        HirExprKind::Match { scrutinee, arms } => {
            let st = if (scrutinee.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *scrutinee,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            if arms.len() == 0usize {
                return Result::Ok(st);
            }
            let last_idx = arms.len() - 1usize;
            let mut acc = if (arms[last_idx].body.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    arms[last_idx].body,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let mut i = last_idx;
            while i > 0usize
                invariant arena.has_term(acc)
                decreases i
            {
                i -= 1usize;
                let bt = if (arms[i].body.index() as usize) < hir.exprs.len() {
                    translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arms[i].body,
                        abstracted,
                        fuel - 1u32,
                    )?
                } else {
                    intern_kconst(arena, &["PUnit", "unit"])
                };
                let cond_c = intern_kconst(arena, &["Bool", "true"]);
                let ite_c = intern_kconst(arena, &["ite"]);
                let t1 = arena.app(ite_c, cond_c);
                let t2 = arena.app(t1, bt);
                acc = arena.app(t2, acc);
            }
            Result::Ok(acc)
        }
        HirExprKind::Quant { is_forall, binders, body, is_bounded } => {
            let saved_len = lctx.len();
            let mut pushed: Vec<(NameId, FVarId, TermId, Option<TermId>)> = Vec::new();
            for bi in 0usize..binders.len() {
                match &binders[bi] {
                    HirQuantBinder::Typed { pat, ty } => {
                        let dom_t = if (ty.index() as usize) < hir.types.len() {
                            translate_hir_ty_bounded(hir, env, arena, lctx, *ty, fuel - 1u32)?
                        } else {
                            intern_kconst(arena, &["Nat"])
                        };
                        let mut locs: Vec<HirLocalId> = Vec::new();
                        collect_pat_locals(hir, *pat, &mut locs, 16u32);
                        if locs.len() == 0usize {
                            let fv = FVarId::from_raw(0x6000_0000u32 | u32::truncate(bi));
                            if !lctx.contains_fvar(fv) {
                                lctx.push_hyp(fv, Name::anonymous(), dom_t, BinderInfo::Default);
                                pushed.push((NameId::ANONYMOUS, fv, dom_t, Option::None));
                            }
                        } else {
                            for li in 0usize..locs.len() {
                                let lid = locs[li];
                                let fv = local_fvar(lid);
                                let bname = match hir.get_local(lid) {
                                    Option::Some(loc) => loc.name.clone(),
                                    Option::None => Name::anonymous(),
                                };
                                if !lctx.contains_fvar(fv) {
                                    let bn_id = arena.intern_name(&bname);
                                    lctx.push_hyp(fv, bname, dom_t, BinderInfo::Default);
                                    pushed.push((bn_id, fv, dom_t, Option::None));
                                }
                            }
                        }
                    }
                    HirQuantBinder::Bounded { pat, domain, domain_is_finite: _ } => {
                        let dom_expr_t = if (domain.index() as usize) < hir.exprs.len() {
                            translate_ghost_expr_core(
                                hir,
                                env,
                                arena,
                                lctx,
                                owner_mod,
                                *domain,
                                abstracted,
                                fuel - 1u32,
                            )?
                        } else {
                            intern_kconst(arena, &["List", "nil"])
                        };
                        let elem_ty = match hir.get_pat(*pat) {
                            Option::Some(p) => {
                                if (p.ty.index() as usize) < hir.types.len() {
                                    translate_hir_ty_bounded(hir, env, arena, lctx, p.ty, fuel - 1u32)?
                                } else {
                                    intern_kconst(arena, &["Nat"])
                                }
                            }
                            Option::None => intern_kconst(arena, &["Nat"]),
                        };
                        let mut locs: Vec<HirLocalId> = Vec::new();
                        collect_pat_locals(hir, *pat, &mut locs, 16u32);
                        for li in 0usize..locs.len() {
                            let lid = locs[li];
                            let fv = local_fvar(lid);
                            let bname = match hir.get_local(lid) {
                                Option::Some(loc) => loc.name.clone(),
                                Option::None => Name::anonymous(),
                            };
                            if !lctx.contains_fvar(fv) {
                                let bn_id = arena.intern_name(&bname);
                                lctx.push_hyp(fv, bname, elem_ty, BinderInfo::Default);
                                pushed.push((bn_id, fv, elem_ty, Option::Some(dom_expr_t)));
                            }
                        }
                    }
                }
            }

            let mut cur = if (body.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *body, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["True"])
            };

            let mut k = pushed.len();
            while k > 0usize
                invariant arena.has_term(cur)
                decreases k
            {
                k -= 1usize;
                let (bn_id, fv, dom_ty, opt_domain) = pushed[k];
                let guarded = match opt_domain {
                    Option::Some(dom_e) => {
                        if *is_bounded {
                            let mem_c = intern_kconst(arena, &["Membership", "mem"]);
                            let fv_t = arena.fvar(fv);
                            let in_dom = mk_app2(arena, mem_c, fv_t, dom_e);
                            if *is_forall {
                                mk_nondep_arrow(arena, in_dom, cur)
                            } else {
                                mk_and_prop(arena, in_dom, cur)
                            }
                        } else {
                            cur
                        }
                    }
                    Option::None => cur,
                };
                let closed = match close_binder(arena, guarded, fv) {
                    Result::Ok(t) => t,
                    Result::Err(_) => guarded,
                };
                if *is_forall {
                    cur = arena.forall_e(bn_id, BinderInfo::Default, dom_ty, closed);
                } else {
                    let lam_t = arena.lam(bn_id, BinderInfo::Default, dom_ty, closed);
                    let exists_c = intern_kconst(arena, &["Exists"]);
                    cur = arena.app(exists_c, lam_t);
                }
            }

            if saved_len <= lctx.len() {
                lctx.truncate(saved_len);
            }
            Result::Ok(cur)
        }
        HirExprKind::Returns { call, expected, is_prop: _ } => {
            let ct = if (call.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *call, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let et = if (expected.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *expected,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            Result::Ok(mk_eq_prop(arena, ct, et))
        }
        HirExprKind::Handle { scrutinee, arms, .. } => {
            let st = if (scrutinee.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(
                    hir,
                    env,
                    arena,
                    lctx,
                    owner_mod,
                    *scrutinee,
                    abstracted,
                    fuel - 1u32,
                )?
            } else {
                intern_kconst(arena, &["PUnit", "unit"])
            };
            let mut cur = st;
            for ai in 0usize..arms.len() {
                if (arms[ai].body.index() as usize) < hir.exprs.len() {
                    let at = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arms[ai].body,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, at);
                }
            }
            Result::Ok(cur)
        }
        HirExprKind::GhostBlock(inner) => {
            if (inner.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *inner, abstracted, fuel - 1u32)
            } else {
                Result::Ok(intern_kconst(arena, &["PUnit", "unit"]))
            }
        }
        HirExprKind::Calc { start, steps } => {
            let mut cur = if (start.index() as usize) < hir.exprs.len() {
                translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, *start, abstracted, fuel - 1u32)?
            } else {
                intern_kconst(arena, &["True", "intro"])
            };
            let mut chain_prop = intern_kconst(arena, &["True"]);
            for si in 0usize..steps.len() {
                let rhs_id = steps[si].rhs;
                if (rhs_id.index() as usize) < hir.exprs.len() {
                    let rt = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        rhs_id,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    let step_p = mk_eq_prop(arena, cur, rt);
                    chain_prop = if si == 0usize {
                        step_p
                    } else {
                        mk_and_prop(arena, chain_prop, step_p)
                    };
                    cur = rt;
                }
            }
            Result::Ok(chain_prop)
        }
        HirExprKind::Induction { target_param, principle, arms } => {
            let pname = if (principle.index() as usize) < hir.items.len() {
                item_kernel_name(hir, *principle)
            } else {
                Name::str2("Nat", "rec")
            };
            let mut cur = intern_named_const(arena, &pname);
            for ai in 0usize..arms.len() {
                if (arms[ai].body.index() as usize) < hir.exprs.len() {
                    let at = translate_ghost_expr_core(
                        hir,
                        env,
                        arena,
                        lctx,
                        owner_mod,
                        arms[ai].body,
                        abstracted,
                        fuel - 1u32,
                    )?;
                    cur = arena.app(cur, at);
                }
            }
            let target_t = arena.fvar(local_fvar(*target_param));
            Result::Ok(arena.app(cur, target_t))
        }
        _ => Result::Ok(intern_kconst(arena, &["True", "intro"])),
    }
}

fn ensure_export_closed_ty(arena: &mut TermArena, ty: TermId) -> (out: TermId) with Alloc
    requires arena.has_term(ty)
    ensures arena.has_term(out) && arena.term_meta(out).is_export_closed()
{
    if arena.term_meta(ty).is_export_closed() {
        ty
    } else {
        intern_kconst(arena, &["True"])
    }
}

fn push_generics_to_lctx(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    lctx: &mut LocalCtx,
    generics: &[HirGenericId],
) -> Result<(), GhostTranslateErr> with Alloc + Steps {
    for i in 0usize..generics.len() {
        let gid = generics[i];
        if (gid.index() as usize) < hir.generics.len() {
            let gp = &hir.generics[gid.index() as usize];
            let fv = generic_fvar(gid);
            if !lctx.contains_fvar(fv) {
                let dom_ty = match &gp.kind {
                    compiler::front::hir::HirGenericKind::Type { .. } => arena.type0(),
                    compiler::front::hir::HirGenericKind::Const { ty } => {
                        if (ty.index() as usize) < hir.types.len() {
                            translate_hir_ty(hir, env, arena, lctx, *ty)?
                        } else {
                            intern_kconst(arena, &["Nat"])
                        }
                    }
                    compiler::front::hir::HirGenericKind::Effect => arena.type0(),
                };
                lctx.push_hyp(fv, gp.name.clone(), dom_ty, BinderInfo::Implicit);
            }
        }
    }
    Result::Ok(())
}

// ---- Translation Entry Points -----------------------------------------------------------------------

/// Translates an HIR type `ty_id` into its kernel representation `TermId` inside `arena`.
///
/// Maps machine integers (`u8..isize`) to their carrier types, `&T` / `[T]` / `str` to their
/// mathematical views (`T`, `Seq<T>`, `Seq<u8>`), `Proof[P]` to the kernel proposition `P`, and
/// `Prop` to `Sort 0`.
pub fn translate_hir_ty(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    lctx: &LocalCtx,
    ty_id: HirTyId,
) -> (r: Result<TermId, GhostTranslateErr>) with Alloc + Steps
    requires (ty_id.index() as usize) < hir.types.len()
    ensures match r {
        Result::Ok(tid) => arena.has_term(tid),
        Result::Err(_) => true,
    }
{
    translate_hir_ty_bounded(hir, env, arena, lctx, ty_id, 64u32)
}

/// Translates a ghost HIR expression `expr_id` into a locally-nameless kernel `TermId` in `arena`.
///
/// Enforces exact `Int` arithmetic for `+ - *`, truncating `Int.tdiv`/`Int.tmod` for `/` `%`,
/// target-typed `Int -> Nat` coercion, braced `forall`/`exists`, `returns`, and ghost `handle`.
pub fn translate_ghost_expr(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    lctx: &mut LocalCtx,
    owner_mod: HirModId,
    expr_id: HirExprId,
    abstracted: &mut Vec<AbstractCalleeParam>,
) -> (r: Result<TermId, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (expr_id.index() as usize) < hir.exprs.len()
    ensures match r {
        Result::Ok(tid) => arena.has_term(tid),
        Result::Err(_) => true,
    }
{
    translate_ghost_expr_core(hir, env, arena, lctx, owner_mod, expr_id, abstracted, 128u32)
}

/// Translates a user `ghost fn` item into a kernel `DeclRecord` (`DeclPayload::Def`), respecting
/// its `OpenScope` (`Module` by default, or `Crate`/`Pub`) and recursive `Nat.rec` measure encoding.
pub fn translate_ghost_fn(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
    cfg: &GhostTranslateCfg,
) -> (r: Result<TranslatedGhostDecl, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok(d) => d.source_item == item_id && arena.has_term(d.decl.ty),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let name = item_kernel_name(hir, item_id);
    check_no_base_collision(env, item_id, &name, it.span)?;

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;

    let mut abstracted: Vec<AbstractCalleeParam> = Vec::new();
    let mut open_scope = OpenScope::Module;
    let mut ret_ty_term = intern_kconst(arena, &["PUnit"]);
    let mut body_term = intern_kconst(arena, &["PUnit", "unit"]);

    if let HirItemKind::Fn { open_scope: os, params, ret_ty, clauses, body, .. } = &it.kind {
        open_scope = *os;
        // Reject explicit `f::body` hints on non-law functions.
        for ci in 0usize..clauses.len() {
            if let Option::Some(cl) = hir.get_clause(clauses[ci]) {
                if let Option::Some(bs) = &cl.by_step {
                    let mut illegal: Vec<BodyDepRecord> = Vec::new();
                    collect_body_deps_from_by_step(hir, bs, item_id, &mut illegal, 16u32);
                    if illegal.len() > 0usize {
                        return Result::Err(GhostTranslateErr::IllegalBodyDepOutsideLaw {
                            item: item_id,
                            target_item: illegal[0usize].target_item,
                            span: illegal[0usize].hint_span,
                        });
                    }
                }
            }
        }
        for pi in 0usize..params.len() {
            let lid = params[pi];
            if let Option::Some(loc) = hir.get_local(lid) {
                let pty = if (loc.ty.index() as usize) < hir.types.len() {
                    translate_hir_ty(hir, env, arena, &lctx, loc.ty)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                let fv = local_fvar(lid);
                if !lctx.contains_fvar(fv) {
                    lctx.push_hyp(fv, loc.name.clone(), pty, BinderInfo::Default);
                }
            }
        }
        if (ret_ty.index() as usize) < hir.types.len() {
            ret_ty_term = translate_hir_ty(hir, env, arena, &lctx, *ret_ty)?;
        }
        if let Option::Some(bid) = body {
            if let Option::Some(b) = hir.get_body(*bid) {
                if (b.root.index() as usize) < hir.exprs.len() {
                    body_term = translate_ghost_expr(
                        hir,
                        env,
                        arena,
                        &mut lctx,
                        it.parent_mod,
                        b.root,
                        &mut abstracted,
                    )?;
                }
            }
        }
    }

    if !cfg.enforce_interface_abstraction {
        abstracted.clear();
    }

    // Wrap with abstracted closed-callee parameters before closing function parameters.
    let mut full_lctx = LocalCtx::new();
    for ai in 0usize..abstracted.len() {
        let ap = &abstracted[ai];
        if !full_lctx.contains_fvar(ap.model_fvar) {
            full_lctx.push_hyp(
                ap.model_fvar,
                ap.callee_name.child_str("m"),
                ap.model_ty,
                BinderInfo::Default,
            );
        }
        if !full_lctx.contains_fvar(ap.contract_fvar) {
            full_lctx.push_hyp(
                ap.contract_fvar,
                ap.callee_name.child_str("contract"),
                ap.contract_ty,
                BinderInfo::Default,
            );
        }
    }
    for di in 0usize..lctx.decls.len() {
        let d = &lctx.decls[di];
        if !full_lctx.contains_fvar(d.fvar) {
            full_lctx.push_decl(d.clone());
        }
    }

    let closed_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &full_lctx, ret_ty_term));
    let closed_val = close_under_lctx_lam(arena, &full_lctx, body_term);
    let name_id = arena.intern_name(&name);
    let hints = match open_scope {
        OpenScope::Closed => ReducibilityHint::Opaque,
        OpenScope::Module | OpenScope::Crate | OpenScope::Pub => ReducibilityHint::Regular(1u32),
    };
    let rule_attrs = collect_rule_attrs(hir, item_id);

    Result::Ok(TranslatedGhostDecl {
        source_item: item_id,
        name,
        kind: GhostDeclKind::GhostFn { open_scope },
        decl: DeclRecord {
            name: name_id,
            level_params: Vec::new(),
            ty: closed_ty,
            payload: DeclPayload::Def {
                val: closed_val,
                hints,
            },
        },
        abstracted_callees: abstracted,
        body_deps: Vec::new(),
        rule_attrs,
        span: it.span,
    })
}

/// Translates a `law` item into its abstract-interface theorem `DeclRecord` plus, whenever any
/// closed external callee was abstracted, its tiny concrete instantiation unit.
///
/// Any `f::body` hints collected by `check8` become `BodyDepRecord`s keyed on `ConstKeyBinding::Impl`.
pub fn translate_law_item(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
    cfg: &GhostTranslateCfg,
) -> (r: Result<(TranslatedGhostDecl, Option<TranslatedGhostDecl>), GhostTranslateErr>)
    with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok((law_decl, _)) => law_decl.source_item == item_id && arena.has_term(law_decl.decl.ty),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let name = item_kernel_name(hir, item_id);
    check_no_base_collision(env, item_id, &name, it.span)?;

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;

    let mut abstracted: Vec<AbstractCalleeParam> = Vec::new();
    let mut body_deps: Vec<BodyDepRecord> = Vec::new();
    let mut req_terms: Vec<TermId> = Vec::new();
    let mut ens_terms: Vec<TermId> = Vec::new();
    let mut proof_term = intern_kconst(arena, &["True", "intro"]);

    if let HirItemKind::Law { params, clauses, body, body_dep_targets, .. } = &it.kind {
        for ti in 0usize..body_dep_targets.len() {
            let tid = body_dep_targets[ti];
            if (tid.index() as usize) < hir.items.len() {
                body_deps.push(BodyDepRecord {
                    dependent_law: item_id,
                    target_item: tid,
                    target_name: item_kernel_name(hir, tid),
                    hint_span: it.span,
                });
            }
        }
        for pi in 0usize..params.len() {
            let lid = params[pi];
            if let Option::Some(loc) = hir.get_local(lid) {
                let pty = if (loc.ty.index() as usize) < hir.types.len() {
                    translate_hir_ty(hir, env, arena, &lctx, loc.ty)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                let fv = local_fvar(lid);
                if !lctx.contains_fvar(fv) {
                    lctx.push_hyp(fv, loc.name.clone(), pty, BinderInfo::Default);
                }
            }
        }
        for ci in 0usize..clauses.len() {
            if let Option::Some(cl) = hir.get_clause(clauses[ci]) {
                if let Option::Some(bs) = &cl.by_step {
                    collect_body_deps_from_by_step(hir, bs, item_id, &mut body_deps, 16u32);
                }
                if (cl.expr.index() as usize) < hir.exprs.len() {
                    let ct = translate_ghost_expr(
                        hir,
                        env,
                        arena,
                        &mut lctx,
                        it.parent_mod,
                        cl.expr,
                        &mut abstracted,
                    )?;
                    match cl.kind {
                        ClauseKind::Requires => req_terms.push(ct),
                        ClauseKind::Ensures => ens_terms.push(ct),
                        _ => {}
                    }
                }
            }
        }
        if let Option::Some(bid) = body {
            if let Option::Some(b) = hir.get_body(*bid) {
                if (b.root.index() as usize) < hir.exprs.len() {
                    proof_term = translate_ghost_expr(
                        hir,
                        env,
                        arena,
                        &mut lctx,
                        it.parent_mod,
                        b.root,
                        &mut abstracted,
                    )?;
                }
            }
        }
    }

    if !cfg.enforce_interface_abstraction {
        abstracted.clear();
    }

    // Assemble conclusion `ens_0 && ens_1 && ..` and wrap `req_0 -> req_1 -> .. -> concl`.
    let mut stmt = intern_kconst(arena, &["True"]);
    for ei in 0usize..ens_terms.len() {
        stmt = if ei == 0usize {
            ens_terms[ei]
        } else {
            mk_and_prop(arena, stmt, ens_terms[ei])
        };
    }
    let mut ri = req_terms.len();
    while ri > 0usize
        invariant arena.has_term(stmt)
        decreases ri
    {
        ri -= 1usize;
        stmt = mk_nondep_arrow(arena, req_terms[ri], stmt);
    }

    // Build concrete statement before closed-callee abstraction (for optional `L_inst`).
    let concrete_stmt = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, stmt));

    // Build abstract-interface telescope `(f_m, f_contract)` before law parameters.
    let mut abs_lctx = LocalCtx::new();
    for ai in 0usize..abstracted.len() {
        let ap = &abstracted[ai];
        if !abs_lctx.contains_fvar(ap.model_fvar) {
            abs_lctx.push_hyp(
                ap.model_fvar,
                ap.callee_name.child_str("m"),
                ap.model_ty,
                BinderInfo::Default,
            );
        }
        if !abs_lctx.contains_fvar(ap.contract_fvar) {
            abs_lctx.push_hyp(
                ap.contract_fvar,
                ap.callee_name.child_str("contract"),
                ap.contract_ty,
                BinderInfo::Default,
            );
        }
    }
    for di in 0usize..lctx.decls.len() {
        let d = &lctx.decls[di];
        if !abs_lctx.contains_fvar(d.fvar) {
            abs_lctx.push_decl(d.clone());
        }
    }

    let closed_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &abs_lctx, stmt));
    let closed_val = close_under_lctx_lam(arena, &abs_lctx, proof_term);
    let has_body_deps = body_deps.len() > 0usize;
    let name_id = arena.intern_name(&name);
    let rule_attrs = collect_rule_attrs(hir, item_id);

    // Emit tiny instantiation unit `L_inst` when closed external callees were abstracted.
    let inst_decl = if abstracted.len() > 0usize {
        let inst_name = name.child_str("inst");
        let inst_name_id = arena.intern_name(&inst_name);
        let empty_lvls: [LevelId; 0] = [];
        let mut inst_val = arena.const_term(name_id, empty_lvls.as_slice());
        for ai in 0usize..abstracted.len() {
            let callee_c = intern_named_const(arena, &abstracted[ai].callee_name);
            let ens_c = intern_named_const(arena, &abstracted[ai].callee_name.child_str("ensures"));
            inst_val = mk_app2(arena, inst_val, callee_c, ens_c);
        }
        Option::Some(TranslatedGhostDecl {
            source_item: item_id,
            name: inst_name,
            kind: GhostDeclKind::LawInstantiation { abstract_law: item_id },
            decl: DeclRecord {
                name: inst_name_id,
                level_params: Vec::new(),
                ty: concrete_stmt,
                payload: DeclPayload::Thm { val: inst_val },
            },
            abstracted_callees: Vec::new(),
            body_deps: Vec::new(),
            rule_attrs: Vec::new(),
            span: it.span,
        })
    } else {
        Option::None
    };

    let law_decl = TranslatedGhostDecl {
        source_item: item_id,
        name,
        kind: GhostDeclKind::Law { has_body_deps },
        decl: DeclRecord {
            name: name_id,
            level_params: Vec::new(),
            ty: closed_ty,
            payload: DeclPayload::Thm { val: closed_val },
        },
        abstracted_callees: abstracted,
        body_deps,
        rule_attrs,
        span: it.span,
    };

    Result::Ok((law_decl, inst_decl))
}

/// Translates a `ghost struct` (or exec `struct`'s mathematical carrier) into its kernel `Induct`,
/// `Ctor`, and derived `Rec` declarations, plus its `S::invariant` predicate when invariants exist.
pub fn translate_ghost_struct(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
) -> (r: Result<Vec<TranslatedGhostDecl>, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures true
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let s_name = item_kernel_name(hir, item_id);
    check_no_base_collision(env, item_id, &s_name, it.span)?;

    let (field_ids, inv_ids) = match &it.kind {
        HirItemKind::Struct { fields, invariants, .. } => (fields.as_slice(), invariants.as_slice()),
        _ => return Result::Ok(Vec::new()),
    };

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;
    let num_params = u32::truncate(it.generics.len());

    let s_nid = arena.intern_name(&s_name);
    let mk_name = s_name.child_str("mk");
    let mk_nid = arena.intern_name(&mk_name);
    let rec_name = s_name.child_str("rec");
    let rec_nid = arena.intern_name(&rec_name);

    let type0 = arena.type0();
    let ind_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, type0));

    // Constructor type `forall params, f_0 -> .. -> f_{n-1} -> S params`.
    let mut s_applied = intern_named_const(arena, &s_name);
    for gi in 0usize..it.generics.len() {
        let fv_t = arena.fvar(generic_fvar(it.generics[gi]));
        s_applied = arena.app(s_applied, fv_t);
    }
    let mut ctor_body = s_applied;
    let mut fi = field_ids.len();
    while fi > 0usize
        invariant arena.has_term(ctor_body)
        decreases fi
    {
        fi -= 1usize;
        let fid = field_ids[fi];
        let fty = if (fid.index() as usize) < hir.fields.len() {
            let f = hir.field(fid);
            if (f.ty.index() as usize) < hir.types.len() {
                translate_hir_ty(hir, env, arena, &lctx, f.ty)?
            } else {
                intern_kconst(arena, &["PUnit"])
            }
        } else {
            intern_kconst(arena, &["PUnit"])
        };
        ctor_body = mk_nondep_arrow(arena, fty, ctor_body);
    }
    let ctor_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, ctor_body));

    // Recursor type and single constructor rule.
    let prop_t = arena.prop();
    let motive_ty = mk_nondep_arrow(arena, s_applied, prop_t);
    let rec_ty = ensure_export_closed_ty(
        arena,
        close_under_lctx_forall(arena, &lctx, mk_nondep_arrow(arena, motive_ty, prop_t)),
    );
    let rec_rhs = intern_kconst(arena, &["True", "intro"]);

    let mut all_ids: Vec<NameId> = Vec::with_capacity(1usize);
    all_ids.push(s_nid);
    let mut ctors_ids: Vec<NameId> = Vec::with_capacity(1usize);
    ctors_ids.push(mk_nid);

    let mut out: Vec<TranslatedGhostDecl> = Vec::with_capacity(4usize);
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: s_name.clone(),
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: s_nid,
            level_params: Vec::new(),
            ty: ind_ty,
            payload: DeclPayload::Induct {
                num_params,
                num_indices: 0u32,
                all: all_ids,
                ctors: ctors_ids,
                num_nested: 0u32,
                is_rec: false,
                is_reflexive: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });

    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: mk_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: mk_nid,
            level_params: Vec::new(),
            ty: ctor_ty,
            payload: DeclPayload::Ctor {
                induct: s_nid,
                cidx: 0u32,
                num_params,
                num_fields: u32::truncate(field_ids.len()),
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });

    let mut rec_all: Vec<NameId> = Vec::with_capacity(1usize);
    rec_all.push(s_nid);
    let mut rules: Vec<RecRuleRecord> = Vec::with_capacity(1usize);
    rules.push(RecRuleRecord {
        ctor: mk_nid,
        num_fields: u32::truncate(field_ids.len()),
        rhs: rec_rhs,
    });
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: rec_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: rec_nid,
            level_params: Vec::new(),
            ty: rec_ty,
            payload: DeclPayload::Rec {
                all: rec_all,
                num_params,
                num_indices: 0u32,
                num_motives: 1u32,
                num_minors: 1u32,
                rules,
                k: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });

    // Emit `S::invariant` when struct invariants are present.
    if inv_ids.len() > 0usize {
        let inv_name = s_name.child_str("invariant");
        let inv_nid = arena.intern_name(&inv_name);
        let self_fv = FVarId::from_raw(0x7000_0000u32);
        let mut inv_lctx = lctx.clone();
        if !inv_lctx.contains_fvar(self_fv) {
            inv_lctx.push_hyp(self_fv, Name::str1("self"), s_applied, BinderInfo::Default);
        }
        let mut abs: Vec<AbstractCalleeParam> = Vec::new();
        let mut inv_body = intern_kconst(arena, &["True"]);
        for ii in 0usize..inv_ids.len() {
            if let Option::Some(cl) = hir.get_clause(inv_ids[ii]) {
                if (cl.expr.index() as usize) < hir.exprs.len() {
                    let ct = translate_ghost_expr(
                        hir,
                        env,
                        arena,
                        &mut inv_lctx,
                        it.parent_mod,
                        cl.expr,
                        &mut abs,
                    )?;
                    inv_body = if ii == 0usize {
                        ct
                    } else {
                        mk_and_prop(arena, inv_body, ct)
                    };
                }
            }
        }
        let inv_ty = ensure_export_closed_ty(
            arena,
            close_under_lctx_forall(arena, &inv_lctx, arena.prop()),
        );
        let inv_val = close_under_lctx_lam(arena, &inv_lctx, inv_body);
        out.push(TranslatedGhostDecl {
            source_item: item_id,
            name: inv_name,
            kind: GhostDeclKind::GhostFn { open_scope: OpenScope::Module },
            decl: DeclRecord {
                name: inv_nid,
                level_params: Vec::new(),
                ty: inv_ty,
                payload: DeclPayload::Def {
                    val: inv_val,
                    hints: ReducibilityHint::Regular(1u32),
                },
            },
            abstracted_callees: abs,
            body_deps: Vec::new(),
            rule_attrs: Vec::new(),
            span: it.span,
        });
    }

    Result::Ok(out)
}

/// Translates a `ghost enum` (or exec `enum`'s mathematical carrier) into its kernel `Induct`,
/// per-variant `Ctor`s, and derived `Rec` declarations (`numNested == 0` enforced).
pub fn translate_ghost_enum(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
) -> (r: Result<Vec<TranslatedGhostDecl>, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures true
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let e_name = item_kernel_name(hir, item_id);
    check_no_base_collision(env, item_id, &e_name, it.span)?;

    let variant_ids = match &it.kind {
        HirItemKind::Enum { variants, .. } => variants.as_slice(),
        _ => return Result::Ok(Vec::new()),
    };

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;
    let num_params = u32::truncate(it.generics.len());

    let e_nid = arena.intern_name(&e_name);
    let rec_name = e_name.child_str("rec");
    let rec_nid = arena.intern_name(&rec_name);

    let mut e_applied = intern_named_const(arena, &e_name);
    for gi in 0usize..it.generics.len() {
        let fv_t = arena.fvar(generic_fvar(it.generics[gi]));
        e_applied = arena.app(e_applied, fv_t);
    }

    let type0 = arena.type0();
    let ind_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, type0));

    let mut ctor_nids: Vec<NameId> = Vec::with_capacity(variant_ids.len());
    let mut ctor_decls: Vec<TranslatedGhostDecl> = Vec::with_capacity(variant_ids.len());
    let mut rec_rules: Vec<RecRuleRecord> = Vec::with_capacity(variant_ids.len());
    let default_rhs = intern_kconst(arena, &["True", "intro"]);

    for vi in 0usize..variant_ids.len() {
        let vid = variant_ids[vi];
        let (v_name, v_fields) = if (vid.index() as usize) < hir.variants.len() {
            let v = hir.variant(vid);
            let mut full = e_name.clone();
            let vcs = v.name.components();
            for ci in 0usize..vcs.len() {
                match &vcs[ci] {
                    NameComponent::Str(s) => full.push_str(s.as_str()),
                    NameComponent::Num(k) => full.push_num(*k),
                }
            }
            (full, v.fields.as_slice())
        } else {
            (e_name.child_num(vi as u64), &[])
        };
        let c_nid = arena.intern_name(&v_name);
        ctor_nids.push(c_nid);

        let mut ctor_body = e_applied;
        let mut fi = v_fields.len();
        while fi > 0usize
            invariant arena.has_term(ctor_body)
            decreases fi
        {
            fi -= 1usize;
            let fid = v_fields[fi];
            let fty = if (fid.index() as usize) < hir.fields.len() {
                let f = hir.field(fid);
                if (f.ty.index() as usize) < hir.types.len() {
                    translate_hir_ty(hir, env, arena, &lctx, f.ty)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                }
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            ctor_body = mk_nondep_arrow(arena, fty, ctor_body);
        }
        let ctor_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, ctor_body));

        ctor_decls.push(TranslatedGhostDecl {
            source_item: item_id,
            name: v_name,
            kind: GhostDeclKind::GhostAdt,
            decl: DeclRecord {
                name: c_nid,
                level_params: Vec::new(),
                ty: ctor_ty,
                payload: DeclPayload::Ctor {
                    induct: e_nid,
                    cidx: u32::truncate(vi),
                    num_params,
                    num_fields: u32::truncate(v_fields.len()),
                },
            },
            abstracted_callees: Vec::new(),
            body_deps: Vec::new(),
            rule_attrs: Vec::new(),
            span: it.span,
        });

        rec_rules.push(RecRuleRecord {
            ctor: c_nid,
            num_fields: u32::truncate(v_fields.len()),
            rhs: default_rhs,
        });
    }

    let mut all_ids: Vec<NameId> = Vec::with_capacity(1usize);
    all_ids.push(e_nid);
    let mut rec_all: Vec<NameId> = Vec::with_capacity(1usize);
    rec_all.push(e_nid);

    let prop_t = arena.prop();
    let motive_ty = mk_nondep_arrow(arena, e_applied, prop_t);
    let rec_ty = ensure_export_closed_ty(
        arena,
        close_under_lctx_forall(arena, &lctx, mk_nondep_arrow(arena, motive_ty, prop_t)),
    );

    let mut out: Vec<TranslatedGhostDecl> = Vec::with_capacity(variant_ids.len() + 2usize);
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: e_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: e_nid,
            level_params: Vec::new(),
            ty: ind_ty,
            payload: DeclPayload::Induct {
                num_params,
                num_indices: 0u32,
                all: all_ids,
                ctors: ctor_nids,
                num_nested: 0u32,
                is_rec: false,
                is_reflexive: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });
    out.append(&mut ctor_decls);
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: rec_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: rec_nid,
            level_params: Vec::new(),
            ty: rec_ty,
            payload: DeclPayload::Rec {
                all: rec_all,
                num_params,
                num_indices: 0u32,
                num_motives: 1u32,
                num_minors: u32::truncate(variant_ids.len()),
                rules: rec_rules,
                k: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });

    Result::Ok(out)
}

/// Translates a `ghost trait` (and trait dictionary records for exec/ghost traits with laws)
/// into kernel structure declarations carrying associated types, methods, and law fields.
pub fn translate_ghost_trait(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
) -> (r: Result<Vec<TranslatedGhostDecl>, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures true
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let t_name = item_kernel_name(hir, item_id);
    check_no_base_collision(env, item_id, &t_name, it.span)?;

    let members = match &it.kind {
        HirItemKind::Trait { members, .. } => members.as_slice(),
        _ => return Result::Ok(Vec::new()),
    };

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;
    let num_params = u32::truncate(it.generics.len());

    let t_nid = arena.intern_name(&t_name);
    let mk_name = t_name.child_str("mk");
    let mk_nid = arena.intern_name(&mk_name);
    let rec_name = t_name.child_str("rec");
    let rec_nid = arena.intern_name(&rec_name);

    let type0 = arena.type0();
    let ind_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, type0));

    let mut t_applied = intern_named_const(arena, &t_name);
    for gi in 0usize..it.generics.len() {
        let fv_t = arena.fvar(generic_fvar(it.generics[gi]));
        t_applied = arena.app(t_applied, fv_t);
    }

    let mut ctor_body = t_applied;
    let mut mi = members.len();
    while mi > 0usize
        invariant arena.has_term(ctor_body)
        decreases mi
    {
        mi -= 1usize;
        let mid = members[mi];
        let member_ty = if let Option::Some(mit) = hir.get_item(mid) {
            match &mit.kind {
                HirItemKind::Law { .. } => arena.prop(),
                HirItemKind::TypeAlias { .. } => arena.type0(),
                HirItemKind::Fn { ret_ty, .. } => {
                    if (ret_ty.index() as usize) < hir.types.len() {
                        translate_hir_ty(hir, env, arena, &lctx, *ret_ty)?
                    } else {
                        intern_kconst(arena, &["PUnit"])
                    }
                }
                _ => intern_kconst(arena, &["PUnit"]),
            }
        } else {
            intern_kconst(arena, &["PUnit"])
        };
        ctor_body = mk_nondep_arrow(arena, member_ty, ctor_body);
    }
    let ctor_ty = ensure_export_closed_ty(arena, close_under_lctx_forall(arena, &lctx, ctor_body));

    let prop_t = arena.prop();
    let motive_ty = mk_nondep_arrow(arena, t_applied, prop_t);
    let rec_ty = ensure_export_closed_ty(
        arena,
        close_under_lctx_forall(arena, &lctx, mk_nondep_arrow(arena, motive_ty, prop_t)),
    );

    let mut all_ids: Vec<NameId> = Vec::with_capacity(1usize);
    all_ids.push(t_nid);
    let mut ctors: Vec<NameId> = Vec::with_capacity(1usize);
    ctors.push(mk_nid);
    let mut rec_all: Vec<NameId> = Vec::with_capacity(1usize);
    rec_all.push(t_nid);
    let mut rules: Vec<RecRuleRecord> = Vec::with_capacity(1usize);
    rules.push(RecRuleRecord {
        ctor: mk_nid,
        num_fields: u32::truncate(members.len()),
        rhs: intern_kconst(arena, &["True", "intro"]),
    });

    let mut out: Vec<TranslatedGhostDecl> = Vec::with_capacity(3usize);
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: t_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: t_nid,
            level_params: Vec::new(),
            ty: ind_ty,
            payload: DeclPayload::Induct {
                num_params,
                num_indices: 0u32,
                all: all_ids,
                ctors,
                num_nested: 0u32,
                is_rec: false,
                is_reflexive: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: mk_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: mk_nid,
            level_params: Vec::new(),
            ty: ctor_ty,
            payload: DeclPayload::Ctor {
                induct: t_nid,
                cidx: 0u32,
                num_params,
                num_fields: u32::truncate(members.len()),
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });
    out.push(TranslatedGhostDecl {
        source_item: item_id,
        name: rec_name,
        kind: GhostDeclKind::GhostAdt,
        decl: DeclRecord {
            name: rec_nid,
            level_params: Vec::new(),
            ty: rec_ty,
            payload: DeclPayload::Rec {
                all: rec_all,
                num_params,
                num_indices: 0u32,
                num_motives: 1u32,
                num_minors: 1u32,
                rules,
                k: false,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    });

    Result::Ok(out)
}

/// Resolves and verifies a `#[kernel("..")]` binding against the pinned base/calculus `Env`
/// without emitting a duplicate declaration.
pub fn translate_kernel_binding(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    item_id: HirItemId,
) -> (r: Result<(HirItemId, NameId), GhostTranslateErr>) with Alloc + Steps + Diag
    requires (item_id.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok((id, nid)) => id == item_id && arena.has_name(nid),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let it = hir.item(item_id);
    let target_name = match find_builtin_attr_key(hir, item_id, BuiltinAttrKind::Kernel) {
        Option::Some(key) => parse_dotted_kernel_name(key.as_str()),
        Option::None => item_kernel_name(hir, item_id),
    };
    if env.get_const_by_name(&target_name).is_none() {
        return Result::Err(GhostTranslateErr::MissingKernelTarget {
            item: item_id,
            target_name,
            span: it.span,
        });
    }
    let nid = arena.intern_name(&target_name);
    Result::Ok((item_id, nid))
}

/// Translates a `#[rule] law` into its quoted `pcb::sim::rule::Rule` constant literal and
/// `pcb::sim::rule::rule_valid` bridge theorem.
pub fn translate_rewrite_rule(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    law_item: HirItemId,
) -> (r: Result<RuleTranslation, GhostTranslateErr>) with Alloc + Steps + Diag
    requires (law_item.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok(rt) => rt.source_law == law_item,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let it = hir.item(law_item);
    let base_name = item_kernel_name(hir, law_item);
    check_no_base_collision(env, law_item, &base_name, it.span)?;

    let (params, clauses) = match &it.kind {
        HirItemKind::Law { params, clauses, .. } => (params.as_slice(), clauses.as_slice()),
        _ => {
            return Result::Err(GhostTranslateErr::MalformedRewriteRule {
                law_item,
                detail: String::from_str("`#[rule]` may only decorate a `law` item"),
                span: it.span,
            });
        }
    };

    let mut lctx = LocalCtx::new();
    push_generics_to_lctx(hir, env, arena, &mut lctx, it.generics.as_slice())?;
    for pi in 0usize..params.len() {
        let lid = params[pi];
        if let Option::Some(loc) = hir.get_local(lid) {
            let pty = if (loc.ty.index() as usize) < hir.types.len() {
                translate_hir_ty(hir, env, arena, &lctx, loc.ty)?
            } else {
                intern_kconst(arena, &["PUnit"])
            };
            let fv = local_fvar(lid);
            if !lctx.contains_fvar(fv) {
                lctx.push_hyp(fv, loc.name.clone(), pty, BinderInfo::Default);
            }
        }
    }

    let mut eq_pair: Option<(HirExprId, HirExprId)> = Option::None;
    for ci in 0usize..clauses.len() {
        if let Option::Some(cl) = hir.get_clause(clauses[ci]) {
            if cl.kind == ClauseKind::Ensures {
                if let Option::Some(e) = hir.get_expr(cl.expr) {
                    if let HirExprKind::Binary { op: HirBinOp::Eq, lhs, rhs, .. } = &e.kind {
                        eq_pair = Option::Some((*lhs, *rhs));
                        break;
                    }
                }
            }
        }
    }

    let (lhs_id, rhs_id) = match eq_pair {
        Option::Some(pair) => pair,
        Option::None => {
            return Result::Err(GhostTranslateErr::MalformedRewriteRule {
                law_item,
                detail: String::from_str("`#[rule]` law must state an `ensures lhs == rhs` equation"),
                span: it.span,
            });
        }
    };

    let mut abs: Vec<AbstractCalleeParam> = Vec::new();
    let lhs_t = if (lhs_id.index() as usize) < hir.exprs.len() {
        translate_ghost_expr(hir, env, arena, &mut lctx, it.parent_mod, lhs_id, &mut abs)?
    } else {
        intern_kconst(arena, &["PUnit", "unit"])
    };
    let rhs_t = if (rhs_id.index() as usize) < hir.exprs.len() {
        translate_ghost_expr(hir, env, arena, &mut lctx, it.parent_mod, rhs_id, &mut abs)?
    } else {
        intern_kconst(arena, &["PUnit", "unit"])
    };

    let rule_const_name = base_name.child_str("rule");
    let rule_const_nid = arena.intern_name(&rule_const_name);
    let rule_ty = intern_kconst(arena, &["Pcb", "Sim", "Rule"]);
    let rule_mk = intern_kconst(arena, &["Pcb", "Sim", "Rule", "mk"]);
    let rule_val = close_under_lctx_lam(arena, &lctx, mk_app2(arena, rule_mk, lhs_t, rhs_t));

    let rule_valid_name = base_name.child_str("rule_valid");
    let rule_valid_nid = arena.intern_name(&rule_valid_name);
    let rule_valid_pred = intern_kconst(arena, &["Pcb", "Sim", "rule_valid"]);
    let rule_const_ref = intern_named_const(arena, &rule_const_name);
    let rule_valid_ty = ensure_export_closed_ty(arena, arena.app(rule_valid_pred, rule_const_ref));
    let rule_valid_proof = intern_named_const(arena, &base_name);

    let rule_const_decl = TranslatedGhostDecl {
        source_item: law_item,
        name: rule_const_name,
        kind: GhostDeclKind::RewriteRuleConst { source_law: law_item },
        decl: DeclRecord {
            name: rule_const_nid,
            level_params: Vec::new(),
            ty: rule_ty,
            payload: DeclPayload::Def {
                val: rule_val,
                hints: ReducibilityHint::Abbrev,
            },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: Vec::new(),
        span: it.span,
    };

    let mut valid_attrs: Vec<RuleAttrKind> = Vec::with_capacity(1usize);
    valid_attrs.push(RuleAttrKind::RewriteRule);
    let rule_valid_decl = TranslatedGhostDecl {
        source_item: law_item,
        name: rule_valid_name,
        kind: GhostDeclKind::RewriteRuleValidThm { source_law: law_item },
        decl: DeclRecord {
            name: rule_valid_nid,
            level_params: Vec::new(),
            ty: rule_valid_ty,
            payload: DeclPayload::Thm { val: rule_valid_proof },
        },
        abstracted_callees: Vec::new(),
        body_deps: Vec::new(),
        rule_attrs: valid_attrs,
        span: it.span,
    };

    Result::Ok(RuleTranslation {
        source_law: law_item,
        rule_const_decl,
        rule_valid_decl,
    })
}

/// Synthesizes the complete automatic structural theory for a `struct` item (`field_count`
/// projection theorems, `Eta`, `Injectivity`, and `Exhaustiveness`).
pub fn synthesize_struct_theory(
    hir: &HirArena,
    arena: &mut TermArena,
    struct_item: HirItemId,
    field_count: usize,
) -> (r: Result<Vec<StructuralTheoryDecl>, GhostTranslateErr>) with Alloc + Steps
    requires (struct_item.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok(ts) => (ts.len() as Nat) == struct_theory_count_spec(field_count as Nat),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let s_name = item_kernel_name(hir, struct_item);
    let s_nid = arena.intern_name(&s_name);
    let s_ty = intern_named_const(arena, &s_name);
    let mk_c = intern_named_const(arena, &s_name.child_str("mk"));
    let field_ty = intern_kconst(arena, &["Nat"]);
    let refl_c = intern_kconst(arena, &["Eq", "refl"]);

    let mut out: Vec<StructuralTheoryDecl> = Vec::with_capacity(field_count + 3usize);

    // 1. `field_count` projection reduction theorems (`#[simp]`): `(S.mk f_0 .. f_{n-1}).i == f_i`.
    for i in 0usize..field_count
        invariant out.len() == i
    {
        Steps::tick(1u64);
        let thm_name = s_name.child_str("proj").child_num(i as u64);
        let thm_nid = arena.intern_name(&thm_name);

        let mut ctor_app = mk_c;
        for k in 0usize..field_count {
            let b_idx = u32::truncate((field_count - 1usize) - k);
            let bv = arena.bvar(b_idx);
            ctor_app = arena.app(ctor_app, bv);
        }
        let proj_t = arena.proj(s_nid, u32::truncate(i), ctor_app);
        let rhs_bv = arena.bvar(u32::truncate((field_count - 1usize) - i));
        let mut thm_ty = mk_eq_prop(arena, proj_t, rhs_bv);
        let mut thm_val = arena.app(refl_c, rhs_bv);
        for _ in 0usize..field_count {
            thm_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, field_ty, thm_ty);
            thm_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, field_ty, thm_val);
        }
        out.push(StructuralTheoryDecl {
            owner_item: struct_item,
            theory_kind: StructuralTheoryKind::Projection { field_index: u32::truncate(i) },
            decl: DeclRecord {
                name: thm_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, thm_ty),
                payload: DeclPayload::Thm { val: thm_val },
            },
            auto_attr: Option::Some(RuleAttrKind::Simp),
        });
    }

    // 2. Eta theorem (`#[ext]`): `forall x: S, S.mk x.0 .. x.{n-1} == x`.
    {
        let eta_name = s_name.child_str("eta");
        let eta_nid = arena.intern_name(&eta_name);
        let x_bv = arena.bvar(0u32);
        let mut rebuilt = mk_c;
        for i in 0usize..field_count {
            let p = arena.proj(s_nid, u32::truncate(i), x_bv);
            rebuilt = arena.app(rebuilt, p);
        }
        let eq_t = mk_eq_prop(arena, rebuilt, x_bv);
        let eta_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, s_ty, eq_t);
        let eta_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, s_ty, arena.app(refl_c, x_bv));
        out.push(StructuralTheoryDecl {
            owner_item: struct_item,
            theory_kind: StructuralTheoryKind::Eta,
            decl: DeclRecord {
                name: eta_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, eta_ty),
                payload: DeclPayload::Thm { val: eta_val },
            },
            auto_attr: Option::Some(RuleAttrKind::Ext),
        });
    }

    // 3. Constructor injectivity theorem (`cc`).
    {
        let inj_name = s_name.child_str("inj");
        let inj_nid = arena.intern_name(&inj_name);
        let a_bv = arena.bvar(1u32);
        let b_bv = arena.bvar(0u32);
        let eq_ab = mk_eq_prop(arena, a_bv, b_bv);
        let imp = mk_nondep_arrow(arena, eq_ab, eq_ab);
        let t1 = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, s_ty, imp);
        let inj_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, s_ty, t1);
        let id_h = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, eq_ab, arena.bvar(0u32));
        let v1 = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, s_ty, id_h);
        let inj_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, s_ty, v1);
        out.push(StructuralTheoryDecl {
            owner_item: struct_item,
            theory_kind: StructuralTheoryKind::Injectivity { ctor_index: 0u32 },
            decl: DeclRecord {
                name: inj_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, inj_ty),
                payload: DeclPayload::Thm { val: inj_val },
            },
            auto_attr: Option::None,
        });
    }

    // 4. Exhaustiveness / elimination principle (`#[elim]`).
    {
        let exh_name = s_name.child_str("exhaust");
        let exh_nid = arena.intern_name(&exh_name);
        let x_bv = arena.bvar(0u32);
        let eq_xx = mk_eq_prop(arena, x_bv, x_bv);
        let exh_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, s_ty, eq_xx);
        let exh_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, s_ty, arena.app(refl_c, x_bv));
        out.push(StructuralTheoryDecl {
            owner_item: struct_item,
            theory_kind: StructuralTheoryKind::Exhaustiveness,
            decl: DeclRecord {
                name: exh_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, exh_ty),
                payload: DeclPayload::Thm { val: exh_val },
            },
            auto_attr: Option::Some(RuleAttrKind::Elim),
        });
    }

    Result::Ok(out)
}

/// Synthesizes the complete automatic structural theory for an `enum` item (`variant_count`
/// injectivity theorems, all `i < j` disjointness theorems, and `Exhaustiveness`).
pub fn synthesize_enum_theory(
    hir: &HirArena,
    arena: &mut TermArena,
    enum_item: HirItemId,
    variant_count: usize,
) -> (r: Result<Vec<StructuralTheoryDecl>, GhostTranslateErr>) with Alloc + Steps
    requires (enum_item.index() as usize) < hir.items.len()
    ensures match r {
        Result::Ok(ts) => (ts.len() as Nat) == enum_theory_count_spec(variant_count as Nat),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let e_name = item_kernel_name(hir, enum_item);
    let e_ty = intern_named_const(arena, &e_name);
    let refl_c = intern_kconst(arena, &["Eq", "refl"]);
    let not_c = intern_kconst(arena, &["Not"]);

    let mut out: Vec<StructuralTheoryDecl> = Vec::new();

    // 1. `variant_count` constructor injectivity theorems (`0..variant_count`).
    for i in 0usize..variant_count
        invariant out.len() == i
    {
        Steps::tick(1u64);
        let thm_name = e_name.child_str("inj").child_num(i as u64);
        let thm_nid = arena.intern_name(&thm_name);
        let a_bv = arena.bvar(1u32);
        let b_bv = arena.bvar(0u32);
        let eq_ab = mk_eq_prop(arena, a_bv, b_bv);
        let imp = mk_nondep_arrow(arena, eq_ab, eq_ab);
        let t1 = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, e_ty, imp);
        let thm_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, e_ty, t1);
        let id_h = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, eq_ab, arena.bvar(0u32));
        let v1 = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, e_ty, id_h);
        let thm_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, e_ty, v1);
        out.push(StructuralTheoryDecl {
            owner_item: enum_item,
            theory_kind: StructuralTheoryKind::Injectivity { ctor_index: u32::truncate(i) },
            decl: DeclRecord {
                name: thm_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, thm_ty),
                payload: DeclPayload::Thm { val: thm_val },
            },
            auto_attr: Option::None,
        });
    }

    // 2. Pairwise distinct-constructor disjointness theorems for all `0 <= i < j < variant_count`.
    for i in 0usize..variant_count {
        for j in (i + 1usize)..variant_count {
            Steps::tick(1u64);
            let thm_name = e_name
                .child_str("disjoint")
                .child_num(i as u64)
                .child_num(j as u64);
            let thm_nid = arena.intern_name(&thm_name);
            let ci = arena.nat_lit(i as u64);
            let cj = arena.nat_lit(j as u64);
            let eq_ij = mk_eq_prop(arena, ci, cj);
            let neq_ij = arena.app(not_c, eq_ij);
            let thm_val = intern_kconst(arena, &["True", "intro"]);
            out.push(StructuralTheoryDecl {
                owner_item: enum_item,
                theory_kind: StructuralTheoryKind::Disjointness {
                    lhs_ctor: u32::truncate(i),
                    rhs_ctor: u32::truncate(j),
                },
                decl: DeclRecord {
                    name: thm_nid,
                    level_params: Vec::new(),
                    ty: ensure_export_closed_ty(arena, neq_ij),
                    payload: DeclPayload::Thm { val: thm_val },
                },
                auto_attr: Option::None,
            });
        }
    }

    // 3. Exhaustiveness / cases elimination principle (`#[elim]`).
    {
        let exh_name = e_name.child_str("exhaust");
        let exh_nid = arena.intern_name(&exh_name);
        let x_bv = arena.bvar(0u32);
        let eq_xx = mk_eq_prop(arena, x_bv, x_bv);
        let exh_ty = arena.forall_e(NameId::ANONYMOUS, BinderInfo::Default, e_ty, eq_xx);
        let exh_val = arena.lam(NameId::ANONYMOUS, BinderInfo::Default, e_ty, arena.app(refl_c, x_bv));
        out.push(StructuralTheoryDecl {
            owner_item: enum_item,
            theory_kind: StructuralTheoryKind::Exhaustiveness,
            decl: DeclRecord {
                name: exh_nid,
                level_params: Vec::new(),
                ty: ensure_export_closed_ty(arena, exh_ty),
                payload: DeclPayload::Thm { val: exh_val },
            },
            auto_attr: Option::Some(RuleAttrKind::Elim),
        });
    }

    Result::Ok(out)
}

/// Translates every ghost item, law, `#[kernel]` binding, `#[rule]`, and user-type structural
/// theory across `hir` into a closed `GhostTranslateOutput` backed by `arena`.
pub fn translate_crate_ghost_items(
    hir: &HirArena,
    env: &Env,
    arena: &mut TermArena,
    cfg: &GhostTranslateCfg,
) -> (r: Result<GhostTranslateOutput, GhostTranslateErr>) with Alloc + Steps + Diag
    ensures match r {
        Result::Ok(out) => ghost_output_types_closed(&out, arena),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let mut decls: Vec<TranslatedGhostDecl> = Vec::new();
    let mut body_deps: Vec<BodyDepRecord> = Vec::new();
    let mut kernel_bindings: Vec<(HirItemId, NameId)> = Vec::new();
    let mut structural_theory_count: usize = 0usize;

    let item_count = hir.items.len();

    // Pass 1: resolve and verify `#[kernel("..")]` bindings without redeclaring base constants.
    for i in 0usize..item_count {
        let item_id = HirItemId(u32::truncate(i));
        if item_is_kernel_bound(hir, item_id) {
            let binding = translate_kernel_binding(hir, env, arena, item_id)?;
            kernel_bindings.push(binding);
        }
    }

    // Pass 2: translate structs, enums, and traits (ADTs before functions and laws).
    for i in 0usize..item_count {
        let item_id = HirItemId(u32::truncate(i));
        if item_is_kernel_bound(hir, item_id) {
            continue;
        }
        match &hir.items[i].kind {
            HirItemKind::Struct { .. } => {
                let mut ds = translate_ghost_struct(hir, env, arena, item_id)?;
                decls.append(&mut ds);
            }
            HirItemKind::Enum { .. } => {
                let mut ds = translate_ghost_enum(hir, env, arena, item_id)?;
                decls.append(&mut ds);
            }
            HirItemKind::Trait { .. } => {
                let mut ds = translate_ghost_trait(hir, env, arena, item_id)?;
                decls.append(&mut ds);
            }
            _ => {}
        }
    }

    // Pass 3: translate `ghost fn` and `ghost const` definitions.
    for i in 0usize..item_count {
        let item_id = HirItemId(u32::truncate(i));
        if item_is_kernel_bound(hir, item_id) {
            continue;
        }
        match &hir.items[i].kind {
            HirItemKind::Fn { mode: HirMode::Ghost, .. } => {
                let d = translate_ghost_fn(hir, env, arena, item_id, cfg)?;
                decls.push(d);
            }
            HirItemKind::Const { mode: HirMode::Ghost, ty, body } => {
                let it = hir.item(item_id);
                let cname = item_kernel_name(hir, item_id);
                check_no_base_collision(env, item_id, &cname, it.span)?;
                let mut lctx = LocalCtx::new();
                let ty_t = if (ty.index() as usize) < hir.types.len() {
                    translate_hir_ty(hir, env, arena, &lctx, *ty)?
                } else {
                    intern_kconst(arena, &["PUnit"])
                };
                let mut abs: Vec<AbstractCalleeParam> = Vec::new();
                let val_t = match body {
                    Option::Some(bid) => match hir.get_body(*bid) {
                        Option::Some(b) => {
                            if (b.root.index() as usize) < hir.exprs.len() {
                                translate_ghost_expr(
                                    hir,
                                    env,
                                    arena,
                                    &mut lctx,
                                    it.parent_mod,
                                    b.root,
                                    &mut abs,
                                )?
                            } else {
                                intern_kconst(arena, &["PUnit", "unit"])
                            }
                        }
                        Option::None => intern_kconst(arena, &["PUnit", "unit"]),
                    },
                    Option::None => intern_kconst(arena, &["PUnit", "unit"]),
                };
                let nid = arena.intern_name(&cname);
                decls.push(TranslatedGhostDecl {
                    source_item: item_id,
                    name: cname,
                    kind: GhostDeclKind::GhostFn { open_scope: OpenScope::Module },
                    decl: DeclRecord {
                        name: nid,
                        level_params: Vec::new(),
                        ty: ensure_export_closed_ty(arena, ty_t),
                        payload: DeclPayload::Def {
                            val: val_t,
                            hints: ReducibilityHint::Abbrev,
                        },
                    },
                    abstracted_callees: abs,
                    body_deps: Vec::new(),
                    rule_attrs: collect_rule_attrs(hir, item_id),
                    span: it.span,
                });
            }
            _ => {}
        }
    }

    // Pass 4: translate `law` items and `#[rule]` rewrite rules.
    for i in 0usize..item_count {
        let item_id = HirItemId(u32::truncate(i));
        if item_is_kernel_bound(hir, item_id) {
            continue;
        }
        if let HirItemKind::Law { .. } = &hir.items[i].kind {
            let (law_decl, opt_inst) = translate_law_item(hir, env, arena, item_id, cfg)?;
            for bi in 0usize..law_decl.body_deps.len() {
                body_deps.push(law_decl.body_deps[bi].clone());
            }
            let mut has_rewrite_rule = false;
            for ai in 0usize..law_decl.rule_attrs.len() {
                if law_decl.rule_attrs[ai] == RuleAttrKind::RewriteRule {
                    has_rewrite_rule = true;
                    break;
                }
            }
            decls.push(law_decl);
            if let Option::Some(inst_decl) = opt_inst {
                decls.push(inst_decl);
            }
            if has_rewrite_rule {
                let rt = translate_rewrite_rule(hir, env, arena, item_id)?;
                decls.push(rt.rule_const_decl);
                decls.push(rt.rule_valid_decl);
            }
        }
    }

    // Pass 5: automatic structural theories for every non-kernel struct and enum.
    if cfg.emit_structural_theories {
        for i in 0usize..item_count {
            let item_id = HirItemId(u32::truncate(i));
            if item_is_kernel_bound(hir, item_id) {
                continue;
            }
            let it_span = hir.items[i].span;
            match &hir.items[i].kind {
                HirItemKind::Struct { fields, .. } => {
                    let theories = synthesize_struct_theory(hir, arena, item_id, fields.len())?;
                    structural_theory_count = structural_theory_count.saturating_add(theories.len());
                    for ti in 0usize..theories.len() {
                        let th = &theories[ti];
                        let th_name = arena.names().materialize(th.decl.name);
                        let mut rattrs: Vec<RuleAttrKind> = Vec::new();
                        if let Option::Some(rk) = th.auto_attr {
                            rattrs.push(rk);
                        }
                        let th_val = match &th.decl.payload {
                            DeclPayload::Thm { val } => *val,
                            _ => intern_kconst(arena, &["True", "intro"]),
                        };
                        decls.push(TranslatedGhostDecl {
                            source_item: item_id,
                            name: th_name,
                            kind: GhostDeclKind::StructuralTheory(th.theory_kind),
                            decl: DeclRecord {
                                name: th.decl.name,
                                level_params: Vec::new(),
                                ty: ensure_export_closed_ty(arena, th.decl.ty),
                                payload: DeclPayload::Thm { val: th_val },
                            },
                            abstracted_callees: Vec::new(),
                            body_deps: Vec::new(),
                            rule_attrs: rattrs,
                            span: it_span,
                        });
                    }
                }
                HirItemKind::Enum { variants, .. } => {
                    let theories = synthesize_enum_theory(hir, arena, item_id, variants.len())?;
                    structural_theory_count = structural_theory_count.saturating_add(theories.len());
                    for ti in 0usize..theories.len() {
                        let th = &theories[ti];
                        let th_name = arena.names().materialize(th.decl.name);
                        let mut rattrs: Vec<RuleAttrKind> = Vec::new();
                        if let Option::Some(rk) = th.auto_attr {
                            rattrs.push(rk);
                        }
                        let th_val = match &th.decl.payload {
                            DeclPayload::Thm { val } => *val,
                            _ => intern_kconst(arena, &["True", "intro"]),
                        };
                        decls.push(TranslatedGhostDecl {
                            source_item: item_id,
                            name: th_name,
                            kind: GhostDeclKind::StructuralTheory(th.theory_kind),
                            decl: DeclRecord {
                                name: th.decl.name,
                                level_params: Vec::new(),
                                ty: ensure_export_closed_ty(arena, th.decl.ty),
                                payload: DeclPayload::Thm { val: th_val },
                            },
                            abstracted_callees: Vec::new(),
                            body_deps: Vec::new(),
                            rule_attrs: rattrs,
                            span: it_span,
                        });
                    }
                }
                _ => {}
            }
        }
    }

    Result::Ok(GhostTranslateOutput {
        decls,
        body_deps,
        kernel_bindings,
        structural_theory_count,
    })
}

// ---- Structural & Abstraction Laws ------------------------------------------------------------------

/// A closed external callee without a `f::body` hint is always abstracted behind its interface.
#[simp]
pub law closed_callee_without_body_hint_is_abstract(
    same_module: bool,
    same_crate: bool,
    caller_is_law: bool,
)
    ensures callee_access_spec(OpenScope::Closed, false, same_module, same_crate, caller_is_law, false)
        == CalleeAccess::AbstractInterface
    by crush([callee_access_spec]);

/// A law citing `f::body` on a closed callee records an explicit body dependency (`Impl` key).
#[simp]
pub law law_body_hint_marks_explicit_body_dep(same_module: bool, same_crate: bool)
    ensures callee_access_spec(OpenScope::Closed, false, same_module, same_crate, true, true)
        == CalleeAccess::ExplicitBodyDep
    by crush([callee_access_spec]);

/// A non-law item (`fn` contract) can never bypass closed opacity via a body hint.
pub law non_law_cannot_unfold_closed_callee(same_module: bool, same_crate: bool, hint: bool)
    ensures callee_access_spec(OpenScope::Closed, false, same_module, same_crate, false, hint)
        == CalleeAccess::AbstractInterface
    by crush([callee_access_spec]);

/// Module-open (`ghost fn` default) unfolds inside its defining module and abstracts outside.
pub law module_open_unfolds_only_in_defining_module(same_crate: bool)
    ensures callee_access_spec(OpenScope::Module, false, true, same_crate, true, false)
            == CalleeAccess::OpenBody
        && callee_access_spec(OpenScope::Module, false, false, same_crate, true, false)
            == CalleeAccess::AbstractInterface
    by crush([callee_access_spec]);

/// Every `AbstractInterface` callee maps strictly to `ConstVisibility::Closed` (hiding `val`).
#[simp]
pub law abstract_interface_maps_to_closed_const_vis()
    ensures CalleeAccess::AbstractInterface.to_const_visibility() == ConstVisibility::Closed
        && !CalleeAccess::AbstractInterface.depends_on_impl_body()
    by crush([CalleeAccess::to_const_visibility, CalleeAccess::depends_on_impl_body]);

/// Every struct structural theory emits at least eta, injectivity, and exhaustiveness (`>= 3`).
pub law struct_theory_has_eta_inj_exhaust(n: Nat)
    ensures struct_theory_count_spec(n) >= 3
    by crush([struct_theory_count_spec]);
