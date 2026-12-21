//! Tactile recursive-descent + Pratt parser and AST (`compiler/front/parse.tl`).
//!
//! Implements the complete LL(2) + Pratt grammar of the grammar with zero
//! backtracking:
//! - every branch is decided on at most two tokens plus the five
//!   parser-side token splits (`>>`/`>=`/`>>=` closing `<..>`, `<<` opening a `QualPath`
//!   generic argument, `&&` in prefix/pattern/type position, and `||` opening a 0-param closure);
//! - arena-allocated AST nodes (`Arena<T>`, `Id<T>`, `IdRange<T>`) covering items, traits,
//!   impls, effects, `asm fn`, `comptime`, contracts (`requires`, `ok_if`, `ensures`, `exits`,
//!   `decreases`, `invariant`), handlers, quantifiers, `calc`, `induction`, `quote`/`$`, and
//!   outer/inner attributes;
//! - exact Pratt binding powers and all 8 mandatory-parenthesis rules (`& ^ |` vs shifts,
//!   arithmetic, comparisons; `&&` vs `||`; non-associative comparisons/`returns`/`<==>`/ranges;
//!   `-1.abs()`; unparenthesized prefix range operands);
//! - structured recovery and synchronization, including bare-block
//!   clause reattachment (`error[clause-missing-expr]`) and `†` wider parses for
//!   downstream `--check` fix-its.

use crate::lex::{
    ContextKw, CostLineAst, FileId, IntLitData, IntRadix, IntSuffix, Keyword, LexOutput, Punct,
    ReservedKw, Span, TokKind, Token, is_member_token,
};
use derive::copy::derive;
use door::types::{Diagnostic, DoorDiag, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::fail::Fail;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Arena, Id, IdRange};
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;

// ---- Parser Limits & Fatal Errors -------------------------------------------------------------------

/// Hard nesting limit preventing stack overflow on pathological inputs.
pub const MAX_PARSE_NESTING: u32 = 256u32;

/// Fatal parser limit error (all syntax errors recover via `Diag` and `Error` AST nodes).
#[derive(Copy, Eq)]
pub enum ParseErr {
    /// Nesting exceeded `MAX_PARSE_NESTING` at `span`.
    TooDeep(Span),
}

// ---- AST Handle Type Aliases ------------------------------------------------------------------------

/// Handle to a parsed top-level or local `Item`.
pub type ItemId = Id<Item>;
/// Handle to a parsed expression `Expr`.
pub type ExprId = Id<Expr>;
/// Handle to a parsed type expression `TypeAst`.
pub type TypeId = Id<TypeAst>;
/// Handle to a parsed pattern `Pat`.
pub type PatId = Id<Pat>;
/// Handle to a parsed statement `Stmt`.
pub type StmtId = Id<Stmt>;
/// Handle to a parsed block `Block`.
pub type BlockId = Id<Block>;
/// Handle to a parsed `match` arm `MatchArm`.
pub type ArmId = Id<MatchArm>;
/// Handle to a parsed `handle` arm `HandlerArm`.
pub type HandlerArmId = Id<HandlerArm>;
/// Handle to a parsed `induction` arm `IndArm`.
pub type IndArmId = Id<IndArm>;
/// Handle to a parsed contract or loop `Clause`.
pub type ClauseId = Id<Clause>;
/// Handle to a parsed outer or inner `AttrAst`.
pub type AttrId = Id<AttrAst>;

// ---- Identifiers, Paths, Quotes & Splices -----------------------------------------------------------

/// Declaration identifier: either an `IDENT` span or a `$x` / `$(e)` splice inside `quote`.
#[derive(Copy, Eq)]
pub enum DeclIdent {
    /// Source identifier span (raw or unescaped).
    Ident(Span),
    /// Quote splice standing in declaration-name position.
    Splice(SpliceAst),
}

/// Splice `$IDENT` or `$(Expr)` valid inside `quote` forms.
#[derive(Copy, Eq)]
pub enum SpliceAst {
    /// Shorthand `$ident`.
    Ident(Span),
    /// General `$(expr)`.
    Expr(ExprId, Span),
}

/// Syntactic category tag of a `quote` expression.
#[derive(Copy, Eq)]
pub enum QuoteKind {
    /// `quote { Item* }` (refused unparenthesized in `ExprNS`).
    Items,
    /// `quote expr(Expr)`.
    Expr,
    /// `quote type(Type)`.
    Type,
    /// `quote arm(Arm)`.
    Arm,
    /// `quote pat(Pattern)`.
    Pat,
}

/// One segment of a `use` or attribute path (the grammar `UsePath`).
#[derive(Copy, Eq)]
pub enum PathSegKind {
    Ident(Span),
    SelfLower(Span),
    SelfUpper(Span),
    Super(Span),
    Crate(Span),
    /// Loop model segment `f::'search` in `ExprPath`.
    Label(Span),
}

/// Path without generic arguments used in `use`, attributes, `as TypePathBare`, and `pub(in ..)`.
pub struct UsePath {
    /// Non-empty path segments.
    pub segs: Vec<PathSegKind>,
    /// Full span covering all segments.
    pub span: Span,
}

/// One segment of a `TypePath` or `ExprPath` with optional generic arguments (`<..>` or `::<..>`).
pub struct GenericPathSeg {
    /// Segment identifier or root keyword or loop label.
    pub kind: PathSegKind,
    /// Optional generic arguments attached to this segment.
    pub args: Option<Vec<GenericArgAst>>,
    /// Span of this segment including generic arguments.
    pub span: Span,
}

/// Type path `TypeHead ('::' TypeAfter )*`.
pub struct TypePathAst {
    /// Non-empty sequence of segments.
    pub segs: Vec<GenericPathSeg>,
    /// Full path span.
    pub span: Span,
}

/// Qualified path `<Type (as TypePath)?> :: seg+`.
pub struct QualPathAst {
    /// Self type inside `< .. >`.
    pub self_ty: TypeId,
    /// Optional trait path after `as`.
    pub as_trait: Option<TypePathAst>,
    /// Trailing member segments after `>`.
    pub segs: Vec<GenericPathSeg>,
    /// Full qualified path span.
    pub span: Span,
}

// ---- Attributes & Modifiers -------------------------------------------------------------------------

/// Single argument inside `#[attr(..)]` or `#![attr(..)]` (the grammar `AttrArg`).
pub enum AttrArgAst {
    /// Positional argument `Expr`.
    Pos(ExprId),
    /// Named field argument `IDENT = Expr`.
    Named {
        /// Field identifier span.
        name: Span,
        /// Value expression.
        value: ExprId,
        /// Full `name = value` span.
        span: Span,
    },
}

/// Outer `#[..]` or inner `#![..]` attribute.
pub struct AttrAst {
    /// `true` for `#![..]` inner attributes, `false` for `#[..]` outer attributes.
    pub is_inner: bool,
    /// Attribute path (`simp`, `derive`, `std::repr`, ..).
    pub path: UsePath,
    /// Optional parenthesized argument list (`Option::None` for bare `#[simp]`).
    pub args: Option<Vec<AttrArgAst>>,
    /// Full span from `#` through `]`.
    pub span: Span,
}

/// Attached outer doc comments and outer attributes preceding an item, field, variant, or arm.
pub struct MetaHeader {
    /// Indices into `LexOutput::docs` for ordinary `///` outer docs.
    pub docs: Vec<u32>,
    /// Indices into `LexOutput::cost_lines` for tool-owned `/// cost:` lines.
    pub cost_docs: Vec<u32>,
    /// Attached `#[..]` outer attributes in source order.
    pub attrs: IdRange<AttrAst>,
}

/// Parsed visibility modifier (the grammar `Vis`).
pub enum VisAst {
    /// Module-private (no visibility keyword).
    Private,
    /// Public across crates (`pub`).
    Pub(Span),
    /// Crate-visible (`pub(crate)`).
    PubCrate(Span),
    /// Refused `†` form `pub(super)` (emits fix-it in `--check`).
    PubSuper(Span),
    /// Refused `†` form `pub(in path)` (emits fix-it in `--check`).
    PubIn(UsePath, Span),
}

/// Parsed `open` transparency modifier (the grammar `OpenMod`).
#[derive(Copy, Eq)]
pub enum OpenAst {
    /// No `open` modifier written.
    None,
    /// Bare `open` (valid on exec `fn`, refused `†` on `ghost fn`).
    Bare(Span),
    /// `open(crate)`.
    Crate(Span),
    /// `open(pub)`.
    Pub(Span),
}

/// Collected item modifiers (the grammar `ItemMods`).
///
/// Canonical order is `Vis? OpenMod? linear? ghost?`. Out-of-order or duplicate modifiers parse
/// via `†` and set `order_error = true` so `--check` reports one pointed fix-it without losing the tree.
pub struct ItemMods {
    /// Visibility modifier.
    pub vis: VisAst,
    /// Transparency modifier.
    pub open_mod: OpenAst,
    /// Optional `linear` keyword span.
    pub linear_span: Option<Span>,
    /// Optional `ghost` keyword span.
    pub ghost_span: Option<Span>,
    /// `true` if modifiers appeared out of canonical order or were duplicated (`†`).
    pub order_error: bool,
    /// Full span covering all written modifiers.
    pub span: Span,
    /// Set on the items a `ghost enum NAME(..) -> Prop` family expands to, not written.
    pub family: bool,
}

// ---- Generics, Bounds, Effects & Types --------------------------------------------------------------

/// Constant generic argument (the grammar `ConstArg`).
#[derive(Copy, Eq)]
pub enum ConstArgAst {
    /// Integer literal (with optional unary `-`).
    Int { neg: bool, lit: IntLitData, span: Span },
    /// Character literal.
    Char(char, Span),
    /// Byte literal.
    Byte(u8, Span),
    /// Boolean literal.
    Bool(bool, Span),
    /// Braced constant expression `{ Expr }`.
    Block(ExprId, Span),
}

/// Generic argument inside `< .. >` (the grammar `GenericArg`).
pub enum GenericArgAst {
    /// Associated type or effect binding `IDENT = Plus1<Type>` (`Item = u8`, `E = ()`, `E = A + B`).
    Assoc {
        /// Associated item identifier span.
        name: Span,
        /// One or more `+`-joined type/effect entries (`()` represented as empty tuple type).
        rhs: Vec<TypeId>,
        /// Full binding span.
        span: Span,
    },
    /// Literal or braced constant argument.
    Const(ConstArgAst),
    /// Explicit lifetime label (only `'static`, or named `'r` under the named-lifetime fallback).
    Label(Span),
    /// Single type, empty row `()`, `+`-joined effect row `A + B`, or bare const path.
    TypeOrRow(Vec<TypeId>, Span),
}

/// Optional `Fn*` bound sugar `(T1, ..) [-> Ret] [with Row]` (the grammar `FnSugar`).
pub struct FnSugarAst {
    /// Parameter types inside `( .. )`.
    pub params: Vec<TypeId>,
    /// Optional return type after `->`.
    pub ret: Option<TypeId>,
    /// Optional effect row after `with` (runs to end of bound).
    pub row: Option<RowAst>,
    /// Span of the `FnSugar` suffix.
    pub span: Span,
}

/// Single trait or marker bound (the grammar `Bound`).
pub enum BoundAst {
    /// Relaxed implicit bound `?Sized` or `?Discard` (other `?Trait` refused `†`).
    Relaxed(TypePathAst, Span),
    /// Trait bound `Path` with optional `FnSugar`, optionally parenthesized `(FnOnce() -> T with E)`.
    Trait {
        /// Trait path.
        path: TypePathAst,
        /// Optional `Fn*` callable sugar.
        fn_sugar: Option<FnSugarAst>,
        /// `true` when wrapped in parentheses `( .. )`.
        parenthesized: bool,
        /// Full bound span.
        span: Span,
    },
    /// Lifetime label bound (named-lifetime fallback or `'static`).
    Label(Span),
}

/// Generic parameter inside `< .. >` (the grammar `GenericParam`).
pub enum GenericParamAst {
    /// Type parameter `T [: Bounds] [= Default]`.
    Type {
        /// Parameter name span.
        name: Span,
        /// Inline bounds.
        bounds: Vec<BoundAst>,
        /// Optional default type.
        default_ty: Option<TypeId>,
        /// Full parameter span.
        span: Span,
    },
    /// Constant parameter `const N: Type [= Default]`.
    Const {
        /// Constant parameter name span.
        name: Span,
        /// Constant type.
        ty: TypeId,
        /// Optional default constant argument.
        default_val: Option<ConstArgAst>,
        /// Full parameter span.
        span: Span,
    },
    /// Effect row parameter `effect E` (ranges over rows without `div`/`trap`).
    Effect {
        /// Effect parameter name span.
        name: Span,
        /// Full parameter span.
        span: Span,
    },
    /// Named lifetime parameter `'r` (named-lifetime fallback representation).
    Label(Span),
    /// Generic-parameter list splice `$g` inside `quote`.
    Splice(SpliceAst),
}

/// Single `where` predicate (the grammar `WherePred`).
pub enum WherePredAst {
    /// Subject type with `+`-separated bounds (must not be a bare generic parameter `†`).
    Bound {
        /// Subject type (e.g. `I::Item`).
        subject: TypeId,
        /// Required bounds.
        bounds: Vec<BoundAst>,
        /// Full predicate span.
        span: Span,
    },
    /// `where`-predicate list splice `$w` inside `quote`.
    Splice(SpliceAst),
}

/// Effect reference inside a `Row` (the grammar `EffectRef`).
pub enum EffectRefAst {
    /// Path form (`Diag`, `Fail<ParseErr>`, `Self::E`, `T::Drop`, `div`, `trap`).
    Path(TypePathAst),
    /// Qualified form (`<T as Drop>::E`).
    QualPath(QualPathAst),
}

/// Explicit effect row `with ()` or `with E1 + .. + En` (the grammar `Row`).
pub struct RowAst {
    /// Empty vector represents `with ()` (pinned empty row); non-empty is `Plus1<EffectRef>`.
    pub effects: Vec<EffectRefAst>,
    /// `true` when written explicitly as `with ()`.
    pub explicit_empty: bool,
    /// Full span starting at `with`.
    pub span: Span,
}

/// Syntactic type expression (the grammar `Type`).
pub struct TypeAst {
    /// Type variant payload.
    pub kind: TypeKind,
    /// Source span of this type.
    pub span: Span,
}

/// Variant payloads for `TypeAst`.
pub enum TypeKind {
    /// Named type path with optional proof index `[Expr]` (`Proof[P]`).
    Path {
        /// Type path with optional generic arguments.
        path: TypePathAst,
        /// Optional term index `[Expr]` for `Proof[P]`.
        index_expr: Option<ExprId>,
    },
    /// Associated type qualified path `<T as Tr>::Assoc`.
    QualPath(QualPathAst),
    /// Borrow reference `&['label] [mut] T`.
    Ref {
        /// Optional `'static` or fallback lifetime label.
        label: Option<Span>,
        /// `true` for second-class `&mut T`.
        is_mut: bool,
        /// Referent type.
        inner: TypeId,
    },
    /// Raw pointer `*const T` or `*mut T`.
    RawPtr {
        /// `true` for `*mut T`, `false` for `*const T`.
        is_mut: bool,
        /// Pointee type.
        inner: TypeId,
    },
    /// Tuple type `()`, `(T,)`, `(T1, T2, ..)` (length `0` is unit `()`).
    Tuple(Vec<TypeId>),
    /// Unsized slice type `[T]`.
    Slice(TypeId),
    /// Fixed-length array type `[T; Expr]`.
    Array(TypeId, ExprId),
    /// Never type `!`.
    Never,
    /// Inferred wildcard type `_`.
    Infer,
    /// Result-position opaque `impl Bounds`.
    ImplTrait(Vec<BoundAst>),
    /// Pure mathematical function type `ghost fn(A, ..) -> B` (the only fn type in Tactile).
    GhostFn {
        /// Parameter types.
        params: Vec<TypeId>,
        /// Return type.
        ret: TypeId,
    },
    /// Quote type splice `$ty`.
    Splice(SpliceAst),
    /// Error recovery placeholder.
    Error,
}

// ---- Contracts, Clauses & Justifications ------------------------------------------------------------

/// Kind of contract or loop/handler clause.
#[derive(Copy, Eq)]
pub enum ClauseKind {
    Requires,
    OkIf,
    Ensures,
    Exits,
    Decreases,
    Invariant,
}

/// Single argument in a `CallJ` proof justification (the grammar `JArg`).
#[derive(Copy, Eq)]
pub enum JArgAst {
    /// Partial-instance hole `_` (`G::assoc(_, a, _)`).
    Hole(Span),
    /// Ordinary expression argument.
    Expr(ExprId),
}

/// Chained projection or method step on a `CallJ` (`f::ensures(x).len`, `L(a).0`).
pub enum CallJStep {
    /// `.member` or `.member(args)`.
    Member {
        /// Member token span.
        name: Span,
        /// Optional call arguments (`Option::Some(vec)` with empty `vec` refused `†` for `by lia()`).
        args: Option<Vec<JArgAst>>,
        /// Step span.
        span: Span,
    },
    /// `.DEC` tuple field projection.
    TupleIndex(u32, Span),
}

/// Proof justification call expression after `by` (the grammar `CallJ`).
pub struct CallJ {
    /// Head path (`crush`, `simp`, `G::assoc`, `f::ensures`, local label `same`).
    pub head: TypePathAst,
    /// Optional call arguments (`Option::Some(empty)` parses `†` for the `by lia()` fix-it).
    pub args: Option<Vec<JArgAst>>,
    /// Zero or more `.member(..)` / `.DEC` projections.
    pub steps: Vec<CallJStep>,
    /// Full justification span.
    pub span: Span,
}

/// One contract, loop, or handler clause.
pub struct Clause {
    /// Clause keyword kind.
    pub kind: ClauseKind,
    /// Optional lexical `name:` label span (refused on `decreases`).
    pub label: Option<Span>,
    /// Clause expression (`ExprNS`).
    pub expr: ExprId,
    /// Optional `by CallJ` justification (refused `†` on `requires`, effect ops, closures).
    pub by_call: Option<CallJ>,
    /// Full clause span.
    pub span: Span,
}

// ---- Functions, Loans, Items ------------------------------------------------------------------------

/// Named result part `[ghost] IDENT: Type` (the grammar `ResultName`).
#[derive(Copy, Eq)]
pub struct ResultNameAst {
    /// Whether this result part is `ghost`.
    pub is_ghost: bool,
    /// Binder identifier span.
    pub name: Span,
    /// Part type.
    pub ty: TypeId,
    /// Full part span.
    pub span: Span,
}

/// Return type specification after `->` (the grammar `RetType`).
pub enum RetTypeAst {
    /// Unnamed return type `-> T`.
    Unnamed(TypeId),
    /// Named result or named tuple result `-> (r: T)` or `-> (found: bool, ghost at: usize)`.
    Named(Vec<ResultNameAst>, Span),
}

/// Single entry in a `from` loan override (the grammar `LoanSource`).
#[derive(Copy, Eq)]
pub struct LoanSourceAst {
    /// `true` for `*p` (carried loans of `*p` only, without borrowing `p`'s referent).
    pub deref: bool,
    /// `true` when naming `self`, `false` when naming a parameter identifier.
    pub is_self: bool,
    /// Span of `self` or parameter identifier.
    pub target: Span,
    /// Full source span.
    pub span: Span,
}

/// Optional `from` loan-set override on a function signature (the grammar `LoanList`).
pub enum LoanListAst {
    /// `from 'static` (empty loan set; non-`'static` label refused `†`).
    Label(Span),
    /// `from s1, *s2, ..`.
    Sources(Vec<LoanSourceAst>, Span),
}

/// Receiver parameter (the grammar `SelfParam`).
#[derive(Copy, Eq)]
pub struct SelfParamAst {
    /// Whether `ghost` precedes `self`.
    pub is_ghost: bool,
    /// `true` for `&self` / `&mut self`, `false` for by-value `self` / `mut self`.
    pub is_ref: bool,
    /// Optional `'static` or fallback lifetime label on `&'r self`.
    pub label: Option<Span>,
    /// Whether `mut` is present.
    pub is_mut: bool,
    /// Full receiver parameter span.
    pub span: Span,
}

/// Non-receiver value parameter (the grammar `ValueParam`).
pub struct ValueParamAst {
    /// Attached outer docs and attributes.
    pub meta: MetaHeader,
    /// Whether `ghost` precedes the parameter pattern.
    pub is_ghost: bool,
    /// Parameter pattern (`PatternNoTop`).
    pub pat: PatId,
    /// Parameter type.
    pub ty: TypeId,
    /// Full parameter span.
    pub span: Span,
}

/// Complete parameter list of a function, law, or effect operation.
pub struct ParamsAst {
    /// Optional leading `self` parameter.
    pub self_param: Option<SelfParamAst>,
    /// Remaining value parameters.
    pub params: Vec<ValueParamAst>,
    /// Span covering `( .. )`.
    pub span: Span,
}

/// Signature tail shared by `fn`, `ghost fn`, `asm fn`, and `EffectGhostFn`.
pub struct FnTail {
    /// Optional return type `-> RetType`.
    pub ret: Option<RetTypeAst>,
    /// Optional `from` loan-set override.
    pub loans: Option<LoanListAst>,
    /// Optional explicit effect row `with ..`.
    pub row: Option<RowAst>,
    /// Optional `where` predicates.
    pub where_preds: Vec<WherePredAst>,
    /// Attached clauses (`requires`, `ok_if`, `ensures`, `exits`, `decreases`).
    pub clauses: IdRange<Clause>,
    /// `true` if clauses appeared out of canonical order (`error[clause-order]` in `--check`).
    pub clause_order_error: bool,
}

/// Function item (the grammar `FnItem`).
pub struct FnItem {
    /// Function identifier or quote splice.
    pub name: DeclIdent,
    /// Optional generic parameters `< .. >`.
    pub generics: Vec<GenericParamAst>,
    /// Parameter list.
    pub params: ParamsAst,
    /// Return type, loans, effect row, `where`, and contract clauses.
    pub tail: FnTail,
    /// Optional body block (`Option::None` for bodiless `;` declarations).
    pub body: Option<BlockId>,
}

/// Target-dialect `asm fn` item (the grammar `AsmFn`).
pub struct AsmFnItem {
    /// Function identifier or quote splice.
    pub name: DeclIdent,
    /// Parameter list (no generics on `asm fn`).
    pub params: ParamsAst,
    /// Return type, loans, effect row, `where`, and contract clauses.
    pub tail: FnTail,
    /// One or more template string literal token spans inside `{ .. }`.
    pub templates: Vec<Span>,
}

/// Proof body of a `law` or `ImplLaw`.
pub enum LawBody {
    /// Bodiless `;` (trait law, `#[kernel("..")]`, or single-`ensures` law with `ensures P by J;`).
    None,
    /// Explicit proof block `{ .. }`.
    Block(BlockId),
    /// Collapsed `by CallJ;` (valid on `ImplLaw`, parsed `†` on free `law`).
    ByCall(CallJ),
}

/// Proof item `law` (the grammar `LawItem`).
pub struct LawItem {
    /// Law identifier or quote splice.
    pub name: DeclIdent,
    /// Optional generic parameters.
    pub generics: Vec<GenericParamAst>,
    /// Parameter list.
    pub params: ParamsAst,
    /// Optional effect row (`Alloc`, `World`, tail-resumptive effects).
    pub row: Option<RowAst>,
    /// Optional `where` predicates.
    pub where_preds: Vec<WherePredAst>,
    /// Law clauses (`requires`, `ensures`, `decreases`).
    pub clauses: IdRange<Clause>,
    /// Proof body.
    pub body: LawBody,
    /// `true` when parsed as a trait-impl `ImplLaw` (`law l(a, b) by J;`).
    pub is_impl_law: bool,
}

/// Named struct or enum-variant field declaration (the grammar `FieldDecl`).
pub enum FieldDeclAst {
    /// Ordinary field `[meta] [vis] [ghost] name: Type`.
    Field {
        meta: MetaHeader,
        vis: VisAst,
        is_ghost: bool,
        name: DeclIdent,
        ty: TypeId,
        span: Span,
    },
    /// Field-list splice inside `quote`.
    Splice(SpliceAst),
}

/// Tuple struct or enum-variant field declaration (the grammar `TupleField`).
pub struct TupleFieldAst {
    pub meta: MetaHeader,
    pub vis: VisAst,
    pub is_ghost: bool,
    pub ty: TypeId,
    pub span: Span,
}

/// Struct body shape.
pub enum StructBodyAst {
    /// Braced fields `{ f: T, .. }`.
    Record(Vec<FieldDeclAst>),
    /// Tuple fields `(T1, ..)`.
    Tuple(Vec<TupleFieldAst>),
    /// Unit struct `struct S;`.
    Unit,
}

/// Trailing struct invariant block `invariant [name:] { P }` (the grammar `StructInv`).
pub struct StructInvAst {
    /// Optional clause label generating `S::invariant::name`.
    pub label: Option<Span>,
    /// Invariant body block.
    pub body: BlockId,
    /// Full span from `invariant` through `}`.
    pub span: Span,
}

/// Struct item (the grammar `StructItem`).
pub struct StructItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    pub where_preds: Vec<WherePredAst>,
    pub body: StructBodyAst,
    pub invariants: Vec<StructInvAst>,
}

/// Enum variant declaration (the grammar `Variant`).
pub struct VariantAst {
    pub meta: MetaHeader,
    pub name: DeclIdent,
    pub body: StructBodyAst,
    /// Optional explicit discriminant `= Expr`.
    pub discr: Option<ExprId>,
    pub span: Span,
}

/// Enum item (the grammar `EnumItem`).
pub struct EnumItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    pub where_preds: Vec<WherePredAst>,
    pub variants: Vec<VariantAst>,
}

/// Type alias or bodiless primitive/kernel type (the grammar `TypeItem`).
pub struct TypeItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    /// `Option::None` for bodiless `#[prim]` / `#[kernel]` types.
    pub aliased: Option<TypeId>,
}

/// Member inside a `trait` declaration (the grammar `TraitMember`).
pub struct TraitMember {
    pub meta: MetaHeader,
    pub mods: ItemMods,
    pub kind: TraitMemberKind,
    pub span: Span,
}

/// Variant payloads for `TraitMember`.
pub enum TraitMemberKind {
    Fn(FnItem),
    Law(LawItem),
    AssocType {
        name: DeclIdent,
        bounds: Vec<BoundAst>,
        default_ty: Option<TypeId>,
    },
    AssocConst {
        name: DeclIdent,
        ty: TypeId,
        default_val: Option<ExprId>,
    },
    AssocEffect {
        name: DeclIdent,
    },
}

/// Trait declaration (the grammar `TraitItem`).
pub struct TraitItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    pub supertraits: Vec<BoundAst>,
    pub where_preds: Vec<WherePredAst>,
    pub members: Vec<TraitMember>,
}

/// Member inside an `impl` block (the grammar `ImplMember`).
pub struct ImplMember {
    pub meta: MetaHeader,
    pub mods: ItemMods,
    pub kind: ImplMemberKind,
    pub span: Span,
}

/// Variant payloads for `ImplMember`.
pub enum ImplMemberKind {
    Fn(FnItem),
    Law(LawItem),
    AssocTyDef {
        name: DeclIdent,
        ty: TypeId,
    },
    AssocConstDef {
        name: DeclIdent,
        ty: TypeId,
        value: ExprId,
    },
    AssocEffDef {
        name: DeclIdent,
        effects: Vec<EffectRefAst>,
        explicit_empty: bool,
    },
}

/// Inherent or trait `impl` block (the grammar `ImplItem`).
pub struct ImplItem {
    pub generics: Vec<GenericParamAst>,
    /// `Option::Some(trait_ty)` for `impl Trait for SelfTy`, `Option::None` for inherent `impl`.
    pub trait_ty: Option<TypeId>,
    pub self_ty: TypeId,
    pub where_preds: Vec<WherePredAst>,
    pub members: Vec<ImplMember>,
}

/// Effect operation declaration inside `effect E { .. }` (the grammar `OpDecl`).
pub struct OpDeclAst {
    pub vis: VisAst,
    /// `true` for `ctl fn`, `false` for tail-resumptive `fn`.
    pub is_ctl: bool,
    pub name: DeclIdent,
    /// Refused `†` (`error[generic-effect-op]`) if non-empty.
    pub generics: Vec<GenericParamAst>,
    pub params: ParamsAst,
    pub ret: Option<RetTypeAst>,
    pub clauses: IdRange<Clause>,
    pub span: Span,
}

/// Member inside an `effect` body (the grammar `EffectMember`).
pub struct EffectMember {
    pub meta: MetaHeader,
    pub kind: EffectMemberKind,
    pub span: Span,
}

/// Variant payloads for `EffectMember`.
pub enum EffectMemberKind {
    /// Operation declaration `[ctl] fn op(..) [-> Ret] clauses;`.
    Op(OpDeclAst),
    /// Ghost helper function inside `effect E { .. }`.
    GhostFn {
        vis: VisAst,
        open_mod: OpenAst,
        func: FnItem,
    },
}

/// Effect declaration (the grammar `EffectItem`).
pub struct EffectItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    pub members: Vec<EffectMember>,
}

/// Concrete effect row alias `effect Name<..> = () | E1 + ..;` (the grammar `EffectAlias`).
pub struct EffectAliasItem {
    pub name: DeclIdent,
    pub generics: Vec<GenericParamAst>,
    pub effects: Vec<EffectRefAst>,
    pub explicit_empty: bool,
}

/// Module item `mod m;` (loads `m.tl`, children in `m/`, never `m/mod.tl`) or inline `mod m { .. }`.
pub struct ModItem {
    pub name: DeclIdent,
    /// `Option::None` for out-of-line `mod m;`, `Option::Some(..)` for inline `mod m { .. }`.
    pub inline_body: Option<InlineModBody>,
}

/// Body of an inline `mod m { .. }` block.
pub struct InlineModBody {
    pub inner_docs: Vec<u32>,
    pub inner_attrs: IdRange<AttrAst>,
    pub items: IdRange<Item>,
}

/// Recursive import tree (the grammar `UseTree`).
pub struct UseTree {
    pub prefix: UsePath,
    pub kind: UseTreeKind,
    pub span: Span,
}

/// Suffix of a `UseTree`.
pub enum UseTreeKind {
    /// Simple path import `use a::b::c;`.
    Simple,
    /// Renamed import `use a::b as alias;` or `use a::b as _;`.
    Alias { alias: Span, is_underscore: bool },
    /// Glob import `use a::b::*;`.
    Glob,
    /// Grouped imports `use a::b::{c, d as e};`.
    Group(Vec<UseTree>),
}

/// Constant item `[ghost] const NAME: Type = Expr;` (the grammar `ConstItem`).
pub struct ConstItem {
    pub name: DeclIdent,
    pub ty: TypeId,
    pub value: ExprId,
}

/// Item-level comptime invocation `comptime path(args);` (the grammar `ComptimeItem`).
pub struct ComptimeItem {
    pub callee: TypePathAst,
    pub args: Vec<ExprId>,
}

/// Top-level or local item (the grammar `Item`).
pub struct Item {
    pub meta: MetaHeader,
    pub mods: ItemMods,
    pub kind: ItemKind,
    pub span: Span,
}

/// Variant payloads for `Item`.
pub enum ItemKind {
    Fn(FnItem),
    AsmFn(AsmFnItem),
    Law(LawItem),
    Struct(StructItem),
    Enum(EnumItem),
    TypeAlias(TypeItem),
    Trait(TraitItem),
    Impl(ImplItem),
    Effect(EffectItem),
    EffectAlias(EffectAliasItem),
    Mod(ModItem),
    Use(UseTree),
    Const(ConstItem),
    Comptime(ComptimeItem),
    Splice(SpliceAst),
    Error,
}

// ---- Patterns ---------------------------------------------------------------------------------------

/// Pattern element inside tuple, slice, or tuple-struct patterns (the grammar `PatternElem`).
pub enum PatElem {
    /// `[ghost] Pattern`.
    Pat { is_ghost: bool, pat: PatId },
    /// Rest pattern `..` or `xs @ ..`.
    Rest { binding: Option<Span>, span: Span },
}

/// Field pattern inside `StructPat` (the grammar `FieldPat`).
pub enum FieldPatAst {
    /// Shorthand `[ghost] [mut] IDENT` or explicit `[ghost] (IDENT | DEC): Pattern`.
    Field {
        meta: MetaHeader,
        is_ghost: bool,
        is_mut: bool,
        field_name: Span,
        /// `Option::Some(idx)` for tuple-field index `0: p`.
        tuple_index: Option<u32>,
        /// `Option::None` for shorthand `f` / `mut f`.
        pat: Option<PatId>,
        span: Span,
    },
    /// Field-pattern list splice inside `quote`.
    Splice(SpliceAst),
}

/// Range pattern endpoint (the grammar `RangeEnd`).
pub enum RangeEndAst {
    Int { neg: bool, lit: IntLitData, span: Span },
    Char(char, Span),
    Byte(u8, Span),
    Path(TypePathAst),
    QualPath(QualPathAst),
}

/// Syntactic pattern node.
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

/// Variant payloads for `Pat`.
pub enum PatKind {
    Wild,
    Lit(LitAst),
    Range {
        lo: Option<RangeEndAst>,
        hi: Option<RangeEndAst>,
        inclusive: bool,
    },
    Ident {
        is_mut: bool,
        name: Span,
        subpat: Option<PatId>,
    },
    Ref {
        is_mut: bool,
        inner: PatId,
    },
    Tuple(Vec<PatElem>),
    Slice(Vec<PatElem>),
    Struct {
        path: ExprPathOrQual,
        fields: Vec<FieldPatAst>,
        has_rest: bool,
    },
    TupleStruct {
        path: ExprPathOrQual,
        elems: Vec<PatElem>,
    },
    Path(ExprPathOrQual),
    Or(Vec<PatId>),
    Splice(SpliceAst),
    Error,
}

/// Path head shared by `StructPat`, `TupleStructPat`, `PathPat`, and `StructLit`.
pub enum ExprPathOrQual {
    Path(TypePathAst),
    Qual(QualPathAst),
}

// ---- Statements, Blocks & Expressions ---------------------------------------------------------------

/// Assignment operator (the grammar `AssignOp`).
#[derive(Copy, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    RemAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
}

/// Prefix unary operator.
#[derive(Copy, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Deref,
    Ref,
    RefMut,
}

/// Infix binary operator.
#[derive(Copy, Eq)]
pub enum BinOp {
    Mul,
    Div,
    Rem,
    Add,
    Sub,
    Append,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Returns,
    And,
    Or,
    Implies,
    Iff,
}

/// Operator associativity class.
#[derive(Copy, Eq)]
pub enum Assoc {
    Left,
    Right,
    None,
}

/// Literal expression or pattern payload.
#[derive(Copy, Eq)]
pub enum LitAst {
    Int { neg: bool, data: IntLitData },
    Char(char),
    Byte(u8),
    Str(Span),
    RawStr { hashes: u8, span: Span },
    ByteStr(Span),
    FStr(u32),
    Bool(bool),
}

/// Block `{ Stmt* Expr? }` (the grammar `Block`).
pub struct Block {
    pub stmts: IdRange<Stmt>,
    pub tail: Option<ExprId>,
    pub span: Span,
}

/// Proof justification form allowed after `assert P by ..` (the grammar `AssertStmt`).
pub enum AssertBy {
    Call(CallJ),
    Block(BlockId),
    Calc(ExprId),
    Quant(ExprId),
}

/// Statement node (the grammar `Stmt`).
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

/// Variant payloads for `Stmt`.
pub enum StmtKind {
    Empty,
    LocalItem(ItemId),
    Let {
        is_ghost: bool,
        pat: PatId,
        ty: Option<TypeId>,
        init: ExprId,
        else_block: Option<BlockId>,
    },
    GhostBlock(ExprId),
    GhostAssign {
        lhs: ExprId,
        op: AssignOp,
        rhs: ExprId,
    },
    GhostExpr {
        expr: ExprId,
        by_just: Option<GhostBy>,
    },
    Assert {
        label: Option<Span>,
        pred: ExprId,
        by_just: Option<AssertBy>,
    },
    Defer(BlockId),
    Assign {
        lhs: ExprId,
        op: AssignOp,
        rhs: ExprId,
    },
    Expr {
        expr: ExprId,
        has_semi: bool,
        /// Allowed only inside proof blocks (`†` checked in `--check`).
        by_just: Option<GhostBy>,
    },
}

/// Justification attached to a `ghost e by ..;` or proof-block statement.
pub enum GhostBy {
    Call(CallJ),
    Block(BlockId),
}

/// Call or tuple argument `[ghost] Expr` (the grammar `Arg`).
#[derive(Copy, Eq)]
pub struct ArgAst {
    pub is_ghost: bool,
    pub expr: ExprId,
    pub span: Span,
}

/// Field initializer in a `StructLit` (the grammar `FieldInit`).
pub enum FieldInitAst {
    Field {
        meta: MetaHeader,
        is_ghost: bool,
        name: Span,
        tuple_index: Option<u32>,
        value: Option<ExprId>,
        span: Span,
    },
    Splice(SpliceAst),
}

/// Closure parameter (the grammar `ClosureParam`).
pub struct ClosureParamAst {
    pub meta: MetaHeader,
    pub is_ghost: bool,
    pub pat: PatId,
    pub ty: Option<TypeId>,
    pub span: Span,
}

/// Closure body (the grammar `ClosureRest`).
pub enum ClosureBody {
    /// Typed / contracted block closure `-> RetType [with Row] clauses { .. }`.
    TypedBlock {
        ret: RetTypeAst,
        row: Option<RowAst>,
        clauses: IdRange<Clause>,
        body: BlockId,
    },
    /// Inferred expression closure.
    Expr(ExprId),
    /// Assignment closure body `|q| *q = t`.
    Assign { lhs: ExprId, op: AssignOp, rhs: ExprId },
}

/// Match arm body (the grammar `ArmBody`).
pub enum ArmBody {
    Expr(ExprId),
    Assign { lhs: ExprId, op: AssignOp, rhs: ExprId },
}

/// Match arm (the grammar `Arm`).
pub enum MatchArm {
    Arm {
        meta: MetaHeader,
        pat: PatId,
        guard: Option<ExprId>,
        body: ArmBody,
        span: Span,
    },
    Splice(SpliceAst),
}

/// Handler arm `E::op(p1, ..) => body` (the grammar `HandlerArm`).
pub struct HandlerArm {
    pub meta: MetaHeader,
    pub op_path: TypePathAst,
    pub params: Vec<PatId>,
    pub body: ArmBody,
    pub span: Span,
}

/// Quantifier binder (the grammar `Binder`).
pub enum QuantBinder {
    /// Bounded finite domain `pat in ExprNS` (`bool` when body is `bool`).
    Bounded { pat: PatId, domain: ExprId, span: Span },
    /// Typed binder `pat: Type` (`Prop` or `Proof[..]` introducer).
    Typed { pat: PatId, ty: TypeId, span: Span },
}

/// Step inside `calc { t0; step* }` (the grammar `CalcStep`).
pub struct CalcStep {
    /// Relation operator or `.member(rhs)` method relation.
    pub rel: CalcRel,
    /// Target term of this step.
    pub rhs: ExprId,
    /// Optional `by CallJ` or `by ProofBlock`.
    pub by_just: Option<GhostBy>,
    pub span: Span,
}

/// Relation head of a `calc` step.
#[derive(Copy, Eq)]
pub enum CalcRel {
    Op(BinOp),
    Method(Span),
}

/// Induction arm `case(p1, ..) => body` (the grammar `IndArm`).
pub struct IndArm {
    pub case_name: Span,
    pub params: Vec<PatId>,
    pub body: ArmBody,
    pub span: Span,
}

/// Quoted payload inside `QuoteExpr`.
pub enum QuotePayload {
    Items(IdRange<Item>),
    Expr(ExprId),
    Type(TypeId),
    Arm(ArmId),
    Pat(PatId),
}

/// Syntactic expression node.
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

/// Variant payloads for `Expr`.
pub enum ExprKind {
    Lit(LitAst),
    Path(TypePathAst),
    QualPath(QualPathAst),
    Tuple(Vec<ArgAst>),
    Array(Vec<ExprId>),
    Repeat { elem: ExprId, count: ExprId },
    StructLit {
        path: TypePathAst,
        fields: Vec<FieldInitAst>,
        base: Option<ExprId>,
    },
    Field { base: ExprId, member: Span, is_splice: bool, splice: Option<SpliceAst> },
    TupleIndex { base: ExprId, index: u32, idx_span: Span },
    Call { callee: ExprId, args: Vec<ArgAst> },
    MethodCall {
        receiver: ExprId,
        method: Span,
        method_splice: Option<SpliceAst>,
        turbofish: Option<Vec<GenericArgAst>>,
        args: Vec<ArgAst>,
    },
    Index { base: ExprId, index: ExprId },
    Try(ExprId),
    Unary { op: UnOp, operand: ExprId },
    Binary { op: BinOp, lhs: ExprId, rhs: ExprId },
    Cast { expr: ExprId, target: UsePath },
    Range { lo: Option<ExprId>, hi: Option<ExprId>, inclusive: bool },
    Return(Option<ExprId>),
    Break { label: Option<Span>, value: Option<ExprId> },
    Continue { label: Option<Span> },
    Resume(Option<ExprId>),
    Closure {
        is_move: bool,
        params: Vec<ClosureParamAst>,
        body: ClosureBody,
    },
    Block(BlockId),
    Labeled { label: Span, body: ExprId },
    If {
        cond: ExprId,
        then_block: BlockId,
        else_expr: Option<ExprId>,
    },
    CondLet { pat: PatId, scrutinee: ExprId },
    Match { scrutinee: ExprId, arms: IdRange<MatchArm> },
    Loop { clauses: IdRange<Clause>, body: BlockId },
    While { cond: ExprId, clauses: IdRange<Clause>, body: BlockId },
    For {
        pat: PatId,
        iter_name: Option<Span>,
        iter_expr: ExprId,
        clauses: IdRange<Clause>,
        body: BlockId,
    },
    Handle {
        scrutinee: ExprId,
        invariants: IdRange<Clause>,
        arms: IdRange<HandlerArm>,
    },
    Quant {
        is_forall: bool,
        binders: Vec<QuantBinder>,
        body: BlockId,
    },
    Calc { start: ExprId, steps: Vec<CalcStep> },
    Induction {
        target: Span,
        principle: TypePathAst,
        arms: IdRange<IndArm>,
    },
    Quote { kind: QuoteKind, payload: QuotePayload },
    Splice(SpliceAst),
    ByExpr(CallJ),
    Error,
}

// ---- Source File & AST Arena ------------------------------------------------------------------------

/// Complete parsed source file (the grammar `SourceFile`).
pub struct AstFile {
    pub file: FileId,
    pub inner_docs: Vec<u32>,
    pub inner_attrs: IdRange<AttrAst>,
    pub items: IdRange<Item>,
}

/// Typed arena owning every AST node produced for one or more parsed files.
pub struct AstArena {
    pub items: Arena<Item>,
    pub exprs: Arena<Expr>,
    pub types: Arena<TypeAst>,
    pub pats: Arena<Pat>,
    pub stmts: Arena<Stmt>,
    pub blocks: Arena<Block>,
    pub arms: Arena<MatchArm>,
    pub handler_arms: Arena<HandlerArm>,
    pub ind_arms: Arena<IndArm>,
    pub clauses: Arena<Clause>,
    pub attrs: Arena<AttrAst>,
    /// Items a family expanded to, until the item loop appends them.
    pub family_items: Vec<Item>,
    /// Refused attributes and `cfg` predicates found while parsing; the resolver reports them.
    pub meta_errors: Vec<MetaError>,
}

/// An attribute or `#[cfg(..)]` predicate that would be silently ignored, and why.
pub struct MetaError {
    pub span: Span,
    pub code: String,
    pub msg: String,
}

impl AstArena {
    /// Records that the attribute at `span` is refused.
    pub fn refuse_meta(&mut self, span: Span, code: &str, msg: &str) with Alloc {
        self.meta_errors.push(MetaError { span, code: String::from_str(code), msg: String::from_str(msg) });
    }

    /// Creates an empty `AstArena`.
    pub fn new() -> (a: AstArena) with Alloc
        ensures a.items.len() == 0usize && a.exprs.len() == 0usize
    {
        AstArena {
            items: Arena::with_capacity(256usize),
            exprs: Arena::with_capacity(2048usize),
            types: Arena::with_capacity(1024usize),
            pats: Arena::with_capacity(512usize),
            stmts: Arena::with_capacity(1024usize),
            blocks: Arena::with_capacity(512usize),
            arms: Arena::with_capacity(256usize),
            handler_arms: Arena::new(),
            ind_arms: Arena::new(),
            clauses: Arena::with_capacity(256usize),
            attrs: Arena::with_capacity(256usize),
            family_items: Vec::new(),
            meta_errors: Vec::new(),
        }
    }

    /// More than the length of any path through one of these trees, which left-nested operator and
    /// method chains make far deeper than `MAX_PARSE_NESTING`: a walk given this many steps reaches
    /// every node.
    pub fn depth_bound(&self) -> u32 {
        u32::truncate(
            self.items.len() + self.exprs.len() + self.types.len() + self.pats.len() + self.stmts.len()
                + self.blocks.len() + self.arms.len() + self.handler_arms.len() + self.ind_arms.len() + 8usize,
        )
    }
}

// ---- Exact Pratt Binding Powers & Mandatory-Parenthesis Rules ---------------------------------------

/// Prefix unary operator binding power (`-`, `!`, `*`, `&`, `&mut`).
pub const BP_PREFIX: u8 = 140u8;
/// Cast `as` binding power.
pub const BP_AS: u8 = 130u8;
/// Range `..` / `..=` binding power.
pub const BP_RANGE: u8 = 10u8;
/// `&&` binding power (used as `CondLet` stop level `ExprNS(50)`).
pub const BP_AND: u8 = 50u8;

/// Returns `(lbp, rbp, assoc)` for every binary operator.
///
/// For left-associative levels `lbp == rbp == level`; for right-associative `==>` `rbp == lbp - 1`;
/// non-associative levels refuse a second operator of the same level.
pub open(pub) fn bp(op: BinOp) -> (res: (u8, u8, Assoc))
    ensures res.0 >= 20u8 && res.0 <= 120u8 && res.1 <= res.0
{
    match op {
        BinOp::Mul | BinOp::Div | BinOp::Rem => (120u8, 120u8, Assoc::Left),
        BinOp::Add | BinOp::Sub | BinOp::Append => (110u8, 110u8, Assoc::Left),
        BinOp::Shl | BinOp::Shr => (100u8, 100u8, Assoc::Left),
        BinOp::BitAnd => (90u8, 90u8, Assoc::Left),
        BinOp::BitXor => (80u8, 80u8, Assoc::Left),
        BinOp::BitOr => (70u8, 70u8, Assoc::Left),
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Returns => {
            (60u8, 60u8, Assoc::None)
        }
        BinOp::And => (50u8, 50u8, Assoc::Left),
        BinOp::Or => (40u8, 40u8, Assoc::Left),
        BinOp::Implies => (30u8, 29u8, Assoc::Right),
        BinOp::Iff => (20u8, 20u8, Assoc::None),
    }
}

/// Operator family classification used by the 8 mandatory-parenthesis rules.
#[derive(Copy, Eq)]
pub enum OpGroup {
    Arith,
    Shift,
    BitAnd,
    BitXor,
    BitOr,
    Cmp,
    LogAnd,
    LogOr,
    Implies,
    Iff,
}

/// Classifies `op` into its parenthesization family.
pub open(pub) fn op_group(op: BinOp) -> OpGroup {
    match op {
        BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Add | BinOp::Sub | BinOp::Append => OpGroup::Arith,
        BinOp::Shl | BinOp::Shr => OpGroup::Shift,
        BinOp::BitAnd => OpGroup::BitAnd,
        BinOp::BitXor => OpGroup::BitXor,
        BinOp::BitOr => OpGroup::BitOr,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Returns => OpGroup::Cmp,
        BinOp::And => OpGroup::LogAnd,
        BinOp::Or => OpGroup::LogOr,
        BinOp::Implies => OpGroup::Implies,
        BinOp::Iff => OpGroup::Iff,
    }
}

/// Returns `true` when nesting `inner` unparenthesized directly under `outer` is refused by
/// the grammar (each refusal emits a fix-it inserting Rust's reading in parentheses):
/// 1. `Arith` mixed with `Shift` or `BitAnd`/`BitXor`/`BitOr`;
/// 2. `Shift` mixed with `BitAnd`/`BitXor`/`BitOr`;
/// 3. two distinct operators among `BitAnd`, `BitXor`, `BitOr`;
/// 4. `BitAnd`/`BitXor`/`BitOr` mixed with `Cmp`;
/// 5. `LogAnd` (`&&`) mixed with `LogOr` (`||`);
/// 6. two non-associative operators at the same level (`Cmp` with `Cmp`, `Iff` with `Iff`).
pub open(pub) fn parentheses_required(outer: BinOp, inner: BinOp) -> bool {
    let og = op_group(outer);
    let ig = op_group(inner);
    match (og, ig) {
        // Rule 1: arith <-> shift/bitwise
        (OpGroup::Arith, OpGroup::Shift | OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr)
        | (OpGroup::Shift | OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr, OpGroup::Arith) => true,
        // Rule 2: shift <-> bitwise
        (OpGroup::Shift, OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr)
        | (OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr, OpGroup::Shift) => true,
        // Rule 3: distinct bitwise operators
        (OpGroup::BitAnd, OpGroup::BitXor | OpGroup::BitOr)
        | (OpGroup::BitXor, OpGroup::BitAnd | OpGroup::BitOr)
        | (OpGroup::BitOr, OpGroup::BitAnd | OpGroup::BitXor) => true,
        // Rule 4: bitwise <-> comparison
        (OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr, OpGroup::Cmp)
        | (OpGroup::Cmp, OpGroup::BitAnd | OpGroup::BitXor | OpGroup::BitOr) => true,
        // Rule 5: && <-> ||
        (OpGroup::LogAnd, OpGroup::LogOr) | (OpGroup::LogOr, OpGroup::LogAnd) => true,
        // Rule 6: non-associative chaining
        (OpGroup::Cmp, OpGroup::Cmp) | (OpGroup::Iff, OpGroup::Iff) => true,
        _ => false,
    }
}

// ---- Parser State, LL(2) Lookahead & Entry Points ---------------------------------------------------

/// Expression parsing mode flags controlling `ExprNS`, `CondLet`, `quote`, and clause boundaries.
#[derive(Copy, Eq)]
pub struct ExprMode {
    /// `false` inside `ExprNS` (refuses top-level `StructLit` and `quote { .. }`).
    pub allow_struct_lit: bool,
    /// `true` inside an `if`/`while` condition (admits `CondLet` in top-level `&&` chain).
    pub in_cond: bool,
    /// `true` inside a `quote` body (admits `$` splices).
    pub in_quote: bool,
    /// `true` inside a clause expression (ends open ranges before enclosing clause words).
    pub in_clause: bool,
}

impl ExprMode {
    /// Default unconstrained expression mode.
    pub const NORMAL: ExprMode = ExprMode {
        allow_struct_lit: true,
        in_cond: false,
        in_quote: false,
        in_clause: false,
    };

    /// No-struct-literal mode (`ExprNS`) for `match`/`handle`/`for` heads and clauses.
    pub const NO_STRUCT: ExprMode = ExprMode {
        allow_struct_lit: false,
        in_cond: false,
        in_quote: false,
        in_clause: false,
    };

    /// Condition mode (`if` / `while` head: `ExprNS` + `CondLet`).
    pub const COND: ExprMode = ExprMode {
        allow_struct_lit: false,
        in_cond: true,
        in_quote: false,
        in_clause: false,
    };

    /// Clause expression mode (`ExprNS` + clause-word termination).
    pub const CLAUSE: ExprMode = ExprMode {
        allow_struct_lit: false,
        in_cond: false,
        in_quote: false,
        in_clause: true,
    };
}

/// Pending split half-token for the five parser-side splits
/// (`>>`, `>=`, `>>=` closing `<..>`, `<<` opening `QualPath` generic arg, `&&` in ref/pat/type).
#[derive(Copy, Eq)]
pub enum SplitPending {
    None,
    /// Remaining half token with its adjusted span.
    Half(Token),
}

/// Bounded-lookahead LL(2) + Pratt parser over a `LexOutput` token stream.
pub struct Parser {
    file: FileId,
    toks: &[Token],
    pos: usize,
    pending: SplitPending,
    nesting: u32,
    /// Source bytes read by `#[cfg(..)]`; empty keeps every item (the formatter).
    cfg_src: Vec<u8>,
} invariant {
    self.toks.len() > 0usize
        && self.pos < self.toks.len()
        && self.toks[self.toks.len() - 1usize].kind == TokKind::Eof
        && self.nesting <= MAX_PARSE_NESTING
}

impl Parser {
    /// Ghost view of the source file identifier being parsed (for `pub` contracts over private fields).
    pub ghost fn file_id(&self) -> FileId {
        self.file
    }

    /// Ghost view of the current token cursor index (for `pub` contracts over private fields).
    pub ghost fn pos(&self) -> usize {
        self.pos
    }

    /// Ghost predicate capturing monotonic cursor progress preserving `Parser::invariant`.
    pub ghost fn advanced(&self, before: Parser) -> bool {
        self.toks == before.toks && self.file == before.file && before.pos <= self.pos
    }

    /// Ghost termination measure: remaining token and split-token steps to `Eof`.
    pub ghost fn remaining_steps(&self) -> usize {
        let extra: usize = match self.pending {
            SplitPending::None => 0usize,
            SplitPending::Half(_) => 1usize,
        };
        ((self.toks.len() - self.pos) * 2usize) + extra
    }

    /// Ghost termination measure: remaining nesting depth below `MAX_PARSE_NESTING`.
    pub ghost fn remaining_nesting(&self) -> u32 {
        MAX_PARSE_NESTING - self.nesting
    }

    /// Creates a new `Parser` positioned at token `0` of `lex_out`.
    pub fn new(lex_out: &LexOutput) -> (p: Parser)
        requires lex_out.is_well_formed()
        ensures p.file_id() == lex_out.file && p.pos() == 0usize && !p.has_pending_split()
    {
        Parser {
            file: lex_out.file,
            toks: lex_out.tokens.as_slice(),
            pos: 0usize,
            pending: SplitPending::None,
            nesting: 0u32,
            cfg_src: Vec::new(),
        }
    }

    /// Whether a parser-side split token currently holds a buffered second half.
    pub open fn has_pending_split(&self) -> bool {
        match self.pending {
            SplitPending::None => false,
            SplitPending::Half(_) => true,
        }
    }

    /// Whether the parser has reached `TokKind::Eof`.
    pub open fn at_eof(&self) -> bool {
        match self.pending {
            SplitPending::Half(_) => false,
            SplitPending::None => self.toks[self.pos].kind == TokKind::Eof,
        }
    }

    /// Current lookahead token (token 1 of LL(2)).
    pub open fn peek(&self) -> Token {
        match self.pending {
            SplitPending::Half(t) => t,
            SplitPending::None => self.toks[self.pos],
        }
    }

    /// Second lookahead token (token 2 of LL(2); returns `Eof` at stream end).
    pub open fn peek2(&self) -> Token {
        match self.pending {
            SplitPending::Half(_) => self.toks[self.pos],
            SplitPending::None => {
                if self.pos + 1usize < self.toks.len() {
                    self.toks[self.pos + 1usize]
                } else {
                    self.toks[self.toks.len() - 1usize]
                }
            }
        }
    }

    /// Tests whether token 1 is unescaped contextual keyword `kw` (`RAW_IDENT` never matches).
    pub open fn at_ctx(&self, kw: ContextKw) -> bool {
        self.peek().kind == TokKind::Ident(Option::Some(kw))
    }

    /// Tests whether token 1 + token 2 start a `LocalItem` at statement start.
    ///
    /// `open(..)` is always a call expression; `open` starts a `LocalItem` (`†`) only before
    /// `fn` or `ghost`; `ghost` starts a `LocalItem` only before `fn`, `struct`, `enum`, `type`,
    /// `const`, or `linear` (any other `ghost` starts a `GhostStmt`).
    pub open fn at_local_item_start(&self) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        match t1 {
            TokKind::Kw(Keyword::Pub)
            | TokKind::Kw(Keyword::Fn)
            | TokKind::Kw(Keyword::Struct)
            | TokKind::Kw(Keyword::Enum)
            | TokKind::Kw(Keyword::Type)
            | TokKind::Kw(Keyword::Const)
            | TokKind::Kw(Keyword::Use) => true,
            TokKind::Ident(Option::Some(ContextKw::Open)) => {
                t2 == TokKind::Kw(Keyword::Fn) || t2 == TokKind::Kw(Keyword::Ghost)
            }
            TokKind::Ident(Option::Some(ContextKw::Linear)) => {
                t2 == TokKind::Kw(Keyword::Struct)
                    || t2 == TokKind::Kw(Keyword::Enum)
                    || t2 == TokKind::Kw(Keyword::Type)
                    || t2 == TokKind::Kw(Keyword::Ghost)
            }
            TokKind::Kw(Keyword::Ghost) => {
                t2 == TokKind::Kw(Keyword::Fn)
                    || t2 == TokKind::Kw(Keyword::Struct)
                    || t2 == TokKind::Kw(Keyword::Enum)
                    || t2 == TokKind::Kw(Keyword::Type)
                    || t2 == TokKind::Kw(Keyword::Const)
                    || t2 == TokKind::Ident(Option::Some(ContextKw::Linear))
            }
            _ => false,
        }
    }

    /// Tests whether token 1 + token 2 open a `QuoteExpr` under `mode`:
    /// `quote expr(`, `quote type(`, `quote arm(`, `quote pat(`, or `quote {` outside `ExprNS`.
    pub open fn at_quote_start(&self, mode: ExprMode) -> bool {
        if self.peek().kind != TokKind::Ident(Option::Some(ContextKw::Quote)) {
            return false;
        }
        match self.peek2().kind {
            TokKind::Ident(Option::Some(ContextKw::Expr))
            | TokKind::Kw(Keyword::Type)
            | TokKind::Ident(Option::Some(ContextKw::Arm))
            | TokKind::Ident(Option::Some(ContextKw::Pat)) => true,
            TokKind::Punct(Punct::LBrace) => mode.allow_struct_lit,
            _ => false,
        }
    }

    /// Tests whether token 1 + token 2 inside `-> (` open a named result list `ResultName`
    /// (`IDENT :` or `ghost IDENT`; `ghost fn` is the `ghost fn(..)` type).
    pub open fn at_named_result_start(&self) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        match (t1, t2) {
            (TokKind::Ident(_) | TokKind::RawIdent, TokKind::Punct(Punct::Colon)) => true,
            (TokKind::Kw(Keyword::Ghost), TokKind::Ident(_) | TokKind::RawIdent) => true,
            _ => false,
        }
    }

    /// Tests whether a `BlockLike` closing `}` continues into postfix/infix parsing:
    /// single `.` (never `..`/`..=`) or `?`.
    pub open fn at_block_like_continues(&self) -> bool {
        match self.peek().kind {
            TokKind::Punct(Punct::Dot) | TokKind::Punct(Punct::Question) => true,
            _ => false,
        }
    }

    /// Parses one complete source file `src` into `AstFile`, populating `arena` with the items its
    /// `cfg`s keep.
    ///
    /// Recovers at item boundaries and consumes the stream to `Eof`.
    pub fn parse_source_file(
        &mut self,
        arena: &mut AstArena,
        src: &[u8],
    ) -> (file_ast: AstFile) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self)) && self.at_eof() && file_ast.file == self.file_id()
        exits self.advanced(old(self))
    {
        self.cfg_src.clear();
        self.cfg_src.extend_from_slice(src);
        self.parse_whole_file(arena)
    }

    fn parse_whole_file(
        &mut self,
        arena: &mut AstArena,
    ) -> (file_ast: AstFile) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self)) && self.at_eof() && file_ast.file == self.file_id()
        exits self.advanced(old(self))
    {
        let (inner_docs, inner_attrs) = self.parse_inner_meta(arena, false);
        let mut local_items: Vec<Item> = Vec::new();
        while !self.at_eof()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let before_pending = self.pending;
            if let Option::Some(item) = self.parse_item_val(arena, false, false) {
                local_items.push(item);
            }
            take_family_items(arena, &mut local_items);
            if self.pos == before_pos && self.pending == before_pending && !self.at_eof() {
                self.recover_to_item();
                if self.pos == before_pos && self.pending == before_pending && !self.at_eof() {
                    let _ = self.bump();
                }
            }
        }
        AstFile {
            file: self.file,
            inner_docs,
            inner_attrs,
            items: alloc_items(arena, local_items),
        }
    }

    /// Parses one top-level or local `Item`; `Option::None` when `cfg` removes it.
    pub fn parse_item(
        &mut self,
        arena: &mut AstArena,
        is_local: bool,
    ) -> (id: Option<ItemId>) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
    {
        match self.parse_item_val(arena, is_local, false) {
            Option::Some(item) => Option::Some(arena.items.alloc(item)),
            Option::None => Option::None,
        }
    }

    /// Parses a `TypeAst`, applying parser-side `&&` and `<<`/`>>` splits.
    pub fn parse_type(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (id: TypeId) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
    {
        self.parse_type_inner(arena, in_quote)
    }

    /// Parses a `Pattern` including optional leading and infix `|` alternatives.
    pub fn parse_pattern(
        &mut self,
        arena: &mut AstArena,
        allow_or: bool,
        in_quote: bool,
    ) -> (id: PatId) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
    {
        self.parse_pattern_inner(arena, allow_or, in_quote)
    }

    /// Parses a `Block` (`{ Stmt* Expr? }`).
    pub fn parse_block(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (id: BlockId) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
    {
        self.parse_block_inner(arena, in_quote)
    }

    /// Parses an expression with Pratt minimum binding power `min_bp` under `mode`,
    /// enforcing all 8 mandatory-parenthesis rules and bare-block
    /// clause recovery.
    pub fn parse_expr(
        &mut self,
        arena: &mut AstArena,
        min_bp: u8,
        mode: ExprMode,
    ) -> (id: ExprId) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let (id, _, _, _) = self.parse_expr_pratt(arena, min_bp, mode);
        id
    }

    /// Parses a `CallJ` proof justification after `by`.
    pub fn parse_call_j(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (cj: CallJ) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
    {
        self.parse_call_j_inner(arena, in_quote)
    }

    /// Synchronizes after a syntax error up to the nearest item-list recovery token,
    /// skipping balanced `()`, `[]`, `{}`.
    pub fn recover_to_item(&mut self)
        ensures self.advanced(old(self))
    {
        let mut paren_depth: u32 = 0u32;
        let mut bracket_depth: u32 = 0u32;
        let mut brace_depth: u32 = 0u32;
        while !self.at_eof()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            if paren_depth == 0u32 && bracket_depth == 0u32 && brace_depth == 0u32 {
                if self.at_item_sync_token() {
                    break;
                }
            }
            let tok = self.bump();
            match tok.kind {
                TokKind::Punct(Punct::LParen) => {
                    paren_depth = paren_depth.wrapping_add(1u32);
                }
                TokKind::Punct(Punct::RParen) => {
                    if paren_depth > 0u32 {
                        paren_depth -= 1u32;
                    }
                }
                TokKind::Punct(Punct::LBracket) => {
                    bracket_depth = bracket_depth.wrapping_add(1u32);
                }
                TokKind::Punct(Punct::RBracket) => {
                    if bracket_depth > 0u32 {
                        bracket_depth -= 1u32;
                    }
                }
                TokKind::Punct(Punct::LBrace) => {
                    brace_depth = brace_depth.wrapping_add(1u32);
                }
                TokKind::Punct(Punct::RBrace) => {
                    if brace_depth > 0u32 {
                        brace_depth -= 1u32;
                    }
                }
                TokKind::Punct(Punct::Semi) => {
                    if paren_depth == 0u32 && bracket_depth == 0u32 && brace_depth == 0u32 {
                        break;
                    }
                }
                TokKind::Eof => break,
                _ => {}
            }
        }
    }
}

// ---- Private Parser Helpers: Diagnostics, Arena Ranges & Token Predicates ---------------------------

fn emit_parse_diag(code: &str, msg: &str, help: Option<&str>) with Diag + Alloc {
    let mut d = DoorDiag::error(String::from_str(code), String::from_str(msg));
    match help {
        Option::Some(h) => {
            d.help = Option::Some(String::from_str(h));
        }
        Option::None => {}
    }
    Diag::report(d);
}

/// The message for one of the ten keywords Tactile adds to Rust's, written where a name belongs;
/// empty for every other token.
fn keyword_name_msg(kind: TokKind) -> &'static str {
    match kind {
        TokKind::Kw(Keyword::Ghost) => "`ghost` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Law) => "`law` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Effect) => "`effect` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Handle) => "`handle` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Resume) => "`resume` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Forall) => "`forall` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Exists) => "`exists` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Assert) => "`assert` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::Calc) => "`calc` is a keyword and cannot be used as a name",
        TokKind::Kw(Keyword::By) => "`by` is a keyword and cannot be used as a name",
        _ => "",
    }
}

fn alloc_items(arena: &mut AstArena, items: Vec<Item>) -> IdRange<Item> with Alloc {
    if items.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.items.len());
    let len = u32::narrow(items.len());
    for it in items {
        let _ = arena.items.alloc(it);
    }
    IdRange::new(start, len)
}

fn alloc_stmts(arena: &mut AstArena, stmts: Vec<Stmt>) -> IdRange<Stmt> with Alloc {
    if stmts.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.stmts.len());
    let len = u32::narrow(stmts.len());
    for st in stmts {
        let _ = arena.stmts.alloc(st);
    }
    IdRange::new(start, len)
}

fn alloc_clauses(arena: &mut AstArena, clauses: Vec<Clause>) -> IdRange<Clause> with Alloc {
    if clauses.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.clauses.len());
    let len = u32::narrow(clauses.len());
    for cl in clauses {
        let _ = arena.clauses.alloc(cl);
    }
    IdRange::new(start, len)
}

fn alloc_attrs(arena: &mut AstArena, attrs: Vec<AttrAst>) -> IdRange<AttrAst> with Alloc {
    if attrs.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.attrs.len());
    let len = u32::narrow(attrs.len());
    for at in attrs {
        let _ = arena.attrs.alloc(at);
    }
    IdRange::new(start, len)
}

fn alloc_arms(arena: &mut AstArena, arms: Vec<MatchArm>) -> IdRange<MatchArm> with Alloc {
    if arms.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.arms.len());
    let len = u32::narrow(arms.len());
    for arm in arms {
        let _ = arena.arms.alloc(arm);
    }
    IdRange::new(start, len)
}

fn alloc_handler_arms(arena: &mut AstArena, arms: Vec<HandlerArm>) -> IdRange<HandlerArm> with Alloc {
    if arms.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.handler_arms.len());
    let len = u32::narrow(arms.len());
    for arm in arms {
        let _ = arena.handler_arms.alloc(arm);
    }
    IdRange::new(start, len)
}

fn alloc_ind_arms(arena: &mut AstArena, arms: Vec<IndArm>) -> IdRange<IndArm> with Alloc {
    if arms.is_empty() {
        return IdRange::empty();
    }
    let start = u32::narrow(arena.ind_arms.len());
    let len = u32::narrow(arms.len());
    for arm in arms {
        let _ = arena.ind_arms.alloc(arm);
    }
    IdRange::new(start, len)
}

fn empty_meta_header() -> MetaHeader {
    MetaHeader {
        docs: Vec::new(),
        cost_docs: Vec::new(),
        attrs: IdRange::empty(),
    }
}

/// The visibility of a family's declaration, for the items it expands to.
fn family_member_mods(of: &ItemMods, sp: Span) -> ItemMods {
    let vis = match &of.vis {
        VisAst::Pub(s) => VisAst::Pub(*s),
        VisAst::PubCrate(s) => VisAst::PubCrate(*s),
        _ => VisAst::Private,
    };
    let mut mods = empty_item_mods(sp);
    mods.vis = vis;
    mods.ghost_span = of.ghost_span;
    mods.family = true;
    mods
}

fn one_seg(seg: GenericPathSeg) -> Vec<GenericPathSeg> with Alloc {
    let mut segs: Vec<GenericPathSeg> = Vec::new();
    segs.push(seg);
    segs
}

/// Appends the items a family expanded to, in the order they were pushed.
fn take_family_items(arena: &mut AstArena, items: &mut Vec<Item>) with Alloc {
    if arena.family_items.is_empty() {
        return;
    }
    let mut back: Vec<Item> = Vec::new();
    while let Option::Some(it) = arena.family_items.pop()
        decreases arena.family_items.len()
    {
        back.push(it);
    }
    while let Option::Some(it) = back.pop()
        decreases back.len()
    {
        items.push(it);
    }
}

fn empty_item_mods(sp: Span) -> ItemMods {
    ItemMods {
        vis: VisAst::Private,
        open_mod: OpenAst::None,
        linear_span: Option::None,
        ghost_span: Option::None,
        order_error: false,
        span: sp,
        family: false,
    }
}

fn is_ident_tok(kind: TokKind) -> bool {
    match kind {
        TokKind::Ident(_) | TokKind::RawIdent => true,
        _ => false,
    }
}

fn int_lit_to_tuple_index(data: IntLitData) -> Option<u32> {
    if data.radix != IntRadix::Dec || data.suffix != IntSuffix::None {
        return Option::None;
    }
    match data.value_u64 {
        Option::Some(v) => {
            if v <= (u32::MAX as u64) {
                Option::Some(u32::narrow(v))
            } else {
                Option::None
            }
        }
        Option::None => Option::None,
    }
}

fn is_path_seg_start(kind: TokKind) -> bool {
    match kind {
        TokKind::Ident(_)
        | TokKind::RawIdent
        | TokKind::Kw(Keyword::SelfLower)
        | TokKind::Kw(Keyword::SelfUpper)
        | TokKind::Kw(Keyword::Super)
        | TokKind::Kw(Keyword::Crate) => true,
        _ => false,
    }
}

fn token_to_path_seg(tok: Token) -> Option<PathSegKind> {
    match tok.kind {
        TokKind::Ident(_) | TokKind::RawIdent => Option::Some(PathSegKind::Ident(tok.span)),
        TokKind::Kw(Keyword::SelfLower) => Option::Some(PathSegKind::SelfLower(tok.span)),
        TokKind::Kw(Keyword::SelfUpper) => Option::Some(PathSegKind::SelfUpper(tok.span)),
        TokKind::Kw(Keyword::Super) => Option::Some(PathSegKind::Super(tok.span)),
        TokKind::Kw(Keyword::Crate) => Option::Some(PathSegKind::Crate(tok.span)),
        _ => Option::None,
    }
}

fn is_clause_word_kind(kind: TokKind) -> bool {
    match kind {
        TokKind::Ident(Option::Some(ContextKw::Requires))
        | TokKind::Ident(Option::Some(ContextKw::OkIf))
        | TokKind::Ident(Option::Some(ContextKw::Ensures))
        | TokKind::Ident(Option::Some(ContextKw::Exits))
        | TokKind::Ident(Option::Some(ContextKw::Decreases))
        | TokKind::Ident(Option::Some(ContextKw::Invariant))
        | TokKind::Ident(Option::Some(ContextKw::With)) => true,
        _ => false,
    }
}

fn clause_kind_from_tok(kind: TokKind) -> Option<ClauseKind> {
    match kind {
        TokKind::Ident(Option::Some(ContextKw::Requires)) => Option::Some(ClauseKind::Requires),
        TokKind::Ident(Option::Some(ContextKw::OkIf)) => Option::Some(ClauseKind::OkIf),
        TokKind::Ident(Option::Some(ContextKw::Ensures)) => Option::Some(ClauseKind::Ensures),
        TokKind::Ident(Option::Some(ContextKw::Exits)) => Option::Some(ClauseKind::Exits),
        TokKind::Ident(Option::Some(ContextKw::Decreases)) => Option::Some(ClauseKind::Decreases),
        TokKind::Ident(Option::Some(ContextKw::Invariant)) => Option::Some(ClauseKind::Invariant),
        _ => Option::None,
    }
}

fn fn_clause_rank(kind: ClauseKind) -> u8 {
    match kind {
        ClauseKind::Requires => 0u8,
        ClauseKind::OkIf => 1u8,
        ClauseKind::Ensures => 2u8,
        ClauseKind::Exits => 3u8,
        ClauseKind::Decreases => 4u8,
        ClauseKind::Invariant => 5u8,
    }
}

fn assign_op_from_tok(kind: TokKind) -> Option<AssignOp> {
    match kind {
        TokKind::Punct(Punct::Eq) => Option::Some(AssignOp::Assign),
        TokKind::Punct(Punct::PlusEq) => Option::Some(AssignOp::AddAssign),
        TokKind::Punct(Punct::MinusEq) => Option::Some(AssignOp::SubAssign),
        TokKind::Punct(Punct::StarEq) => Option::Some(AssignOp::MulAssign),
        TokKind::Punct(Punct::SlashEq) => Option::Some(AssignOp::DivAssign),
        TokKind::Punct(Punct::PercentEq) => Option::Some(AssignOp::RemAssign),
        TokKind::Punct(Punct::AmpEq) => Option::Some(AssignOp::BitAndAssign),
        TokKind::Punct(Punct::PipeEq) => Option::Some(AssignOp::BitOrAssign),
        TokKind::Punct(Punct::CaretEq) => Option::Some(AssignOp::BitXorAssign),
        TokKind::Punct(Punct::ShlEq) => Option::Some(AssignOp::ShlAssign),
        TokKind::Punct(Punct::ShrEq) => Option::Some(AssignOp::ShrAssign),
        _ => Option::None,
    }
}

fn bin_op_from_tok(kind: TokKind) -> Option<BinOp> {
    match kind {
        TokKind::Punct(Punct::Star) => Option::Some(BinOp::Mul),
        TokKind::Punct(Punct::Slash) => Option::Some(BinOp::Div),
        TokKind::Punct(Punct::Percent) => Option::Some(BinOp::Rem),
        TokKind::Punct(Punct::Plus) => Option::Some(BinOp::Add),
        TokKind::Punct(Punct::Minus) => Option::Some(BinOp::Sub),
        TokKind::Punct(Punct::PlusPlus) => Option::Some(BinOp::Append),
        TokKind::Punct(Punct::Shl) => Option::Some(BinOp::Shl),
        TokKind::Punct(Punct::Shr) => Option::Some(BinOp::Shr),
        TokKind::Punct(Punct::Amp) => Option::Some(BinOp::BitAnd),
        TokKind::Punct(Punct::Caret) => Option::Some(BinOp::BitXor),
        TokKind::Punct(Punct::Pipe) => Option::Some(BinOp::BitOr),
        TokKind::Punct(Punct::EqEq) => Option::Some(BinOp::Eq),
        TokKind::Punct(Punct::Ne) => Option::Some(BinOp::Ne),
        TokKind::Punct(Punct::Lt) => Option::Some(BinOp::Lt),
        TokKind::Punct(Punct::Le) => Option::Some(BinOp::Le),
        TokKind::Punct(Punct::Gt) => Option::Some(BinOp::Gt),
        TokKind::Punct(Punct::Ge) => Option::Some(BinOp::Ge),
        TokKind::Ident(Option::Some(ContextKw::Returns)) => Option::Some(BinOp::Returns),
        TokKind::Punct(Punct::AndAnd) => Option::Some(BinOp::And),
        TokKind::Punct(Punct::OrOr) => Option::Some(BinOp::Or),
        TokKind::Punct(Punct::Implies) => Option::Some(BinOp::Implies),
        TokKind::Punct(Punct::Iff) => Option::Some(BinOp::Iff),
        _ => Option::None,
    }
}

fn calc_rel_op_from_tok(kind: TokKind) -> Option<BinOp> {
    match kind {
        TokKind::Punct(Punct::EqEq) => Option::Some(BinOp::Eq),
        TokKind::Punct(Punct::Ne) => Option::Some(BinOp::Ne),
        TokKind::Punct(Punct::Lt) => Option::Some(BinOp::Lt),
        TokKind::Punct(Punct::Le) => Option::Some(BinOp::Le),
        TokKind::Punct(Punct::Gt) => Option::Some(BinOp::Gt),
        TokKind::Punct(Punct::Ge) => Option::Some(BinOp::Ge),
        TokKind::Punct(Punct::Implies) => Option::Some(BinOp::Implies),
        TokKind::Punct(Punct::Iff) => Option::Some(BinOp::Iff),
        _ => Option::None,
    }
}

fn can_start_expr_after_jump(kind: TokKind) -> bool {
    match kind {
        TokKind::Punct(Punct::RParen)
        | TokKind::Punct(Punct::RBracket)
        | TokKind::Punct(Punct::RBrace)
        | TokKind::Punct(Punct::Comma)
        | TokKind::Punct(Punct::Semi)
        | TokKind::Punct(Punct::FatArrow)
        | TokKind::Kw(Keyword::By)
        | TokKind::Eof => false,
        _ => true,
    }
}

fn can_start_range_end(kind: TokKind, mode: ExprMode) -> bool {
    if !can_start_expr_after_jump(kind) {
        return false;
    }
    if !mode.allow_struct_lit && kind == TokKind::Punct(Punct::LBrace) {
        return false;
    }
    if mode.in_clause && is_clause_word_kind(kind) {
        return false;
    }
    true
}

fn is_expr_block_like(arena: &AstArena, id: ExprId) -> bool {
    match &arena.exprs[id].kind {
        ExprKind::Block(_)
        | ExprKind::Labeled { .. }
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Loop { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::Handle { .. }
        | ExprKind::Calc { .. }
        | ExprKind::Induction { .. } => true,
        _ => false,
    }
}

/// Checks for bare-block clause recovery: when a construct's last clause has
/// no `by`, its expression is a bare `Block`, and no following `{` opens the body, reattach that
/// block as the construct's body and emit `error[clause-missing-expr]`.
fn reattach_bare_block_clause(
    arena: &mut AstArena,
    clauses: &mut Vec<Clause>,
) -> Option<BlockId> with Diag + Alloc {
    if clauses.is_empty() {
        return Option::None;
    }
    let last_idx = clauses.len() - 1usize;
    let candidate: Option<(BlockId, Span)> = match &clauses[last_idx].by_call {
        Option::Some(_) => Option::None,
        Option::None => {
            let expr_id = clauses[last_idx].expr;
            match arena.exprs[expr_id].kind {
                ExprKind::Block(blk) => Option::Some((blk, clauses[last_idx].span)),
                _ => Option::None,
            }
        }
    };
    match candidate {
        Option::Some((blk, cl_span)) => {
            emit_parse_diag(
                "clause-missing-expr",
                "contract or loop clause is missing its expression before the body block",
                Option::Some("supply the predicate or measure expression after the clause keyword"),
            );
            let err_expr = arena.exprs.alloc(Expr { kind: ExprKind::Error, span: cl_span });
            clauses.update(last_idx, |cl| {
                cl.expr = err_expr;
            });
            Option::Some(blk)
        }
        Option::None => Option::None,
    }
}

fn expr_mode_for_quote(in_quote: bool) -> ExprMode {
    ExprMode {
        allow_struct_lit: true,
        in_cond: false,
        in_quote,
        in_clause: false,
    }
}

fn expr_mode_no_struct(in_quote: bool) -> ExprMode {
    ExprMode {
        allow_struct_lit: false,
        in_cond: false,
        in_quote,
        in_clause: false,
    }
}

fn expr_mode_cond(in_quote: bool) -> ExprMode {
    ExprMode {
        allow_struct_lit: false,
        in_cond: true,
        in_quote,
        in_clause: false,
    }
}

fn expr_mode_clause(in_quote: bool) -> ExprMode {
    ExprMode {
        allow_struct_lit: false,
        in_cond: false,
        in_quote,
        in_clause: true,
    }
}

// ---- Private Parser Implementation: Cursor, Token Splits, Recovery ----------------------------------

impl Parser {
    fn cur_span(&self) -> Span {
        self.peek().span
    }

    fn empty_span_here(&self) -> Span {
        let sp = self.cur_span();
        Span::new(self.file, sp.lo, sp.lo)
    }

    fn enter_nesting(&mut self, sp: Span) with Fail<ParseErr>
        ensures self.advanced(old(self)) && self.nesting > 0u32
        exits self.advanced(old(self))
    {
        if self.nesting >= MAX_PARSE_NESTING {
            Fail::fail(ParseErr::TooDeep(sp))
        }
        self.nesting += 1u32;
    }

    fn leave_nesting(&mut self)
        ensures self.advanced(old(self))
    {
        if self.nesting > 0u32 {
            self.nesting -= 1u32;
        }
    }

    fn bump(&mut self) -> (tok: Token)
        ensures self.advanced(old(self))
    {
        match self.pending {
            SplitPending::Half(t) => {
                self.pending = SplitPending::None;
                t
            }
            SplitPending::None => {
                let t = self.toks[self.pos];
                if t.kind != TokKind::Eof && (self.pos + 1usize) < self.toks.len() {
                    self.pos += 1usize;
                }
                t
            }
        }
    }

    fn at_punct(&self, p: Punct) -> bool {
        self.peek().kind == TokKind::Punct(p)
    }

    fn at_kw(&self, kw: Keyword) -> bool {
        self.peek().kind == TokKind::Kw(kw)
    }

    fn eat_punct(&mut self, p: Punct) -> Option<Span>
        ensures self.advanced(old(self))
    {
        if self.at_punct(p) {
            Option::Some(self.bump().span)
        } else {
            Option::None
        }
    }

    fn eat_kw(&mut self, kw: Keyword) -> Option<Span>
        ensures self.advanced(old(self))
    {
        if self.at_kw(kw) {
            Option::Some(self.bump().span)
        } else {
            Option::None
        }
    }

    fn eat_ctx(&mut self, kw: ContextKw) -> Option<Span>
        ensures self.advanced(old(self))
    {
        if self.at_ctx(kw) {
            Option::Some(self.bump().span)
        } else {
            Option::None
        }
    }

    fn expect_punct(&mut self, p: Punct, msg: &str) -> Span with Diag + Alloc
        ensures self.advanced(old(self))
    {
        match self.eat_punct(p) {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", msg, Option::None);
                self.empty_span_here()
            }
        }
    }

    fn expect_kw(&mut self, kw: Keyword, msg: &str) -> Span with Diag + Alloc
        ensures self.advanced(old(self))
    {
        match self.eat_kw(kw) {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", msg, Option::None);
                self.empty_span_here()
            }
        }
    }

    /// Consumes `<`, or splits `<<` into `<` plus pending `<`.
    fn eat_lt_split(&mut self) -> Option<Span>
        ensures self.advanced(old(self))
    {
        let tok = self.peek();
        if tok.kind == TokKind::Punct(Punct::Lt) {
            Option::Some(self.bump().span)
        } else if tok.kind == TokKind::Punct(Punct::Shl) {
            let sp = tok.span;
            let mid = if sp.lo < sp.hi { sp.lo + 1u32 } else { sp.lo };
            let first = Span::new(self.file, sp.lo, mid);
            let rest = Token {
                kind: TokKind::Punct(Punct::Lt),
                span: Span::new(self.file, mid, sp.hi),
                space_before: false,
            };
            let _ = self.bump();
            self.pending = SplitPending::Half(rest);
            Option::Some(first)
        } else {
            Option::None
        }
    }

    /// Consumes `>`, or splits `>>`, `>=`, or `>>=` into `>` plus pending half.
    fn eat_gt_split(&mut self) -> Option<Span>
        ensures self.advanced(old(self))
    {
        let tok = self.peek();
        if tok.kind == TokKind::Punct(Punct::Gt) {
            Option::Some(self.bump().span)
        } else if tok.kind == TokKind::Punct(Punct::Shr) {
            let sp = tok.span;
            let mid = if sp.lo < sp.hi { sp.lo + 1u32 } else { sp.lo };
            let first = Span::new(self.file, sp.lo, mid);
            let rest = Token {
                kind: TokKind::Punct(Punct::Gt),
                span: Span::new(self.file, mid, sp.hi),
                space_before: false,
            };
            let _ = self.bump();
            self.pending = SplitPending::Half(rest);
            Option::Some(first)
        } else if tok.kind == TokKind::Punct(Punct::Ge) {
            let sp = tok.span;
            let mid = if sp.lo < sp.hi { sp.lo + 1u32 } else { sp.lo };
            let first = Span::new(self.file, sp.lo, mid);
            let rest = Token {
                kind: TokKind::Punct(Punct::Eq),
                span: Span::new(self.file, mid, sp.hi),
                space_before: false,
            };
            let _ = self.bump();
            self.pending = SplitPending::Half(rest);
            Option::Some(first)
        } else if tok.kind == TokKind::Punct(Punct::ShrEq) {
            let sp = tok.span;
            let mid = if sp.lo < sp.hi { sp.lo + 1u32 } else { sp.lo };
            let first = Span::new(self.file, sp.lo, mid);
            let rest = Token {
                kind: TokKind::Punct(Punct::Ge),
                span: Span::new(self.file, mid, sp.hi),
                space_before: false,
            };
            let _ = self.bump();
            self.pending = SplitPending::Half(rest);
            Option::Some(first)
        } else {
            Option::None
        }
    }

    fn at_gt_or_split(&self) -> bool {
        match self.peek().kind {
            TokKind::Punct(Punct::Gt)
            | TokKind::Punct(Punct::Shr)
            | TokKind::Punct(Punct::Ge)
            | TokKind::Punct(Punct::ShrEq) => true,
            _ => false,
        }
    }

    fn at_lt_or_split(&self) -> bool {
        match self.peek().kind {
            TokKind::Punct(Punct::Lt) | TokKind::Punct(Punct::Shl) => true,
            _ => false,
        }
    }

    /// Consumes `&`, or splits `&&` into `&` plus pending `&` (prefix, pattern, type positions).
    fn eat_amp_split(&mut self) -> Option<Span>
        ensures self.advanced(old(self))
    {
        let tok = self.peek();
        if tok.kind == TokKind::Punct(Punct::Amp) {
            Option::Some(self.bump().span)
        } else if tok.kind == TokKind::Punct(Punct::AndAnd) {
            let sp = tok.span;
            let mid = if sp.lo < sp.hi { sp.lo + 1u32 } else { sp.lo };
            let first = Span::new(self.file, sp.lo, mid);
            let rest = Token {
                kind: TokKind::Punct(Punct::Amp),
                span: Span::new(self.file, mid, sp.hi),
                space_before: false,
            };
            let _ = self.bump();
            self.pending = SplitPending::Half(rest);
            Option::Some(first)
        } else {
            Option::None
        }
    }

    fn at_item_sync_token(&self) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        match t1 {
            TokKind::Kw(Keyword::Fn)
            | TokKind::Kw(Keyword::Struct)
            | TokKind::Kw(Keyword::Enum)
            | TokKind::Kw(Keyword::Trait)
            | TokKind::Kw(Keyword::Impl)
            | TokKind::Kw(Keyword::Effect)
            | TokKind::Kw(Keyword::Law)
            | TokKind::Kw(Keyword::Mod)
            | TokKind::Kw(Keyword::Use)
            | TokKind::Kw(Keyword::Const)
            | TokKind::Kw(Keyword::Type)
            | TokKind::Kw(Keyword::Pub)
            | TokKind::Punct(Punct::Pound)
            | TokKind::OuterDoc(_)
            | TokKind::CostDoc(_)
            | TokKind::InnerDoc(_) => true,
            TokKind::Ident(Option::Some(ContextKw::Open)) => {
                t2 == TokKind::Kw(Keyword::Fn)
                    || t2 == TokKind::Kw(Keyword::Ghost)
                    || t2 == TokKind::Punct(Punct::LParen)
            }
            TokKind::Ident(Option::Some(ContextKw::Linear)) => {
                t2 == TokKind::Kw(Keyword::Struct)
                    || t2 == TokKind::Kw(Keyword::Enum)
                    || t2 == TokKind::Kw(Keyword::Type)
                    || t2 == TokKind::Kw(Keyword::Ghost)
            }
            TokKind::Ident(Option::Some(ContextKw::Asm)) => t2 == TokKind::Kw(Keyword::Fn),
            TokKind::Ident(Option::Some(ContextKw::Comptime)) => is_path_seg_start(t2),
            TokKind::Kw(Keyword::Ghost) => {
                t2 == TokKind::Kw(Keyword::Fn)
                    || t2 == TokKind::Kw(Keyword::Struct)
                    || t2 == TokKind::Kw(Keyword::Enum)
                    || t2 == TokKind::Kw(Keyword::Trait)
                    || t2 == TokKind::Kw(Keyword::Type)
                    || t2 == TokKind::Kw(Keyword::Const)
                    || t2 == TokKind::Ident(Option::Some(ContextKw::Linear))
            }
            _ => false,
        }
    }

    /// Module-level-only items that close unclosed blocks during error recovery.
    fn at_module_only_item_start(&self) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        // A keyword counts only with a declaration head after it, so that `law` written as a
        // name (`let law = ..`) does not end the block.
        match t1 {
            TokKind::Kw(Keyword::Impl) => is_path_seg_start(t2) || t2 == TokKind::Punct(Punct::Lt),
            TokKind::Kw(Keyword::Trait)
            | TokKind::Kw(Keyword::Mod)
            | TokKind::Kw(Keyword::Effect)
            | TokKind::Kw(Keyword::Law) => is_ident_tok(t2),
            TokKind::Ident(Option::Some(ContextKw::Asm)) => t2 == TokKind::Kw(Keyword::Fn),
            _ => false,
        }
    }

    fn at_block_like_start(&self, mode: ExprMode) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        match t1 {
            TokKind::Punct(Punct::LBrace)
            | TokKind::Kw(Keyword::If)
            | TokKind::Kw(Keyword::Match)
            | TokKind::Kw(Keyword::Loop)
            | TokKind::Kw(Keyword::While)
            | TokKind::Kw(Keyword::For)
            | TokKind::Kw(Keyword::Handle)
            | TokKind::Kw(Keyword::Calc) => true,
            TokKind::Label => t2 == TokKind::Punct(Punct::Colon),
            TokKind::Ident(Option::Some(ContextKw::Induction)) => {
                is_ident_tok(t2) && (!mode.in_clause || !is_clause_word_kind(t2))
            }
            _ => false,
        }
    }

    fn at_outer_meta_start(&self) -> bool {
        match self.peek().kind {
            TokKind::OuterDoc(_) | TokKind::CostDoc(_) => true,
            TokKind::Punct(Punct::Pound) => self.peek2().kind == TokKind::Punct(Punct::LBracket),
            _ => false,
        }
    }

    fn at_inner_meta_start(&self) -> bool {
        match self.peek().kind {
            TokKind::InnerDoc(_) => true,
            TokKind::Punct(Punct::Pound) => self.peek2().kind == TokKind::Punct(Punct::Bang),
            _ => false,
        }
    }

    // ---- Splices, Identifiers, Attributes & Modifiers -----------------------------------------------

    fn parse_splice(
        &mut self,
        arena: &mut AstArena,
    ) -> SpliceAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let dollar = self.expect_punct(Punct::Dollar, "expected `$` to start splice");
        if self.at_punct(Punct::LParen) {
            let _ = self.bump();
            let expr = self.parse_expr(arena, 0u8, expr_mode_for_quote(true));
            let close = self.expect_punct(Punct::RParen, "expected `)` after splice expression");
            SpliceAst::Expr(expr, dollar.merge(close))
        } else if is_ident_tok(self.peek().kind) {
            let id_tok = self.bump();
            SpliceAst::Ident(dollar.merge(id_tok.span))
        } else {
            emit_parse_diag("expected-splice", "expected identifier or `(expr)` after `$`", Option::None);
            SpliceAst::Ident(dollar)
        }
    }

    /// Reports a keyword written where a name belongs; `false` when the current token is not one.
    /// The span has `line == 0` and the 1-based byte offset in `col` (the parser holds no line map),
    /// as `ws_resolve_single_file_line` and `note_syntax_error` read it.
    fn report_keyword_name(&self) -> bool with Diag + Alloc {
        let tok = self.peek();
        let msg = keyword_name_msg(tok.kind);
        if msg.is_empty() {
            return false;
        }
        let mut d = DoorDiag::error(String::from_str("keyword-as-name"), String::from_str(msg));
        d.span = Option::Some(SourceSpan {
            file: Digest { bytes: [0u8; 32] },
            line: 0u32,
            col: tok.span.lo.saturating_add(1u32),
            len: 0u32,
        });
        Diag::report(d);
        true
    }

    fn parse_decl_ident(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (DeclIdent, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if in_quote && self.at_punct(Punct::Dollar) {
            let sp_start = self.cur_span();
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            (DeclIdent::Splice(spl), sp_start.merge(sp))
        } else if is_ident_tok(self.peek().kind) {
            let tok = self.bump();
            (DeclIdent::Ident(tok.span), tok.span)
        } else if self.report_keyword_name() {
            let sp = self.bump().span;
            (DeclIdent::Ident(sp), sp)
        } else {
            emit_parse_diag("expected-ident", "expected declaration identifier", Option::None);
            let sp = self.empty_span_here();
            (DeclIdent::Ident(sp), sp)
        }
    }

    fn parse_use_path(&mut self) -> UsePath with Diag + Alloc
        ensures self.advanced(old(self))
    {
        let mut segs: Vec<PathSegKind> = Vec::new();
        let first_tok = self.peek();
        let start = first_tok.span;
        let mut end = start;
        match token_to_path_seg(first_tok) {
            Option::Some(seg) => {
                let _ = self.bump();
                segs.push(seg);
                end = first_tok.span;
            }
            Option::None => {
                emit_parse_diag("expected-path", "expected path segment", Option::None);
                segs.push(PathSegKind::Ident(self.empty_span_here()));
                return UsePath { segs, span: self.empty_span_here() };
            }
        }
        while self.at_punct(Punct::ColonColon)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let next_k = self.peek2().kind;
            if next_k == TokKind::Punct(Punct::Star) || next_k == TokKind::Punct(Punct::LBrace) {
                break;
            }
            let _ = self.bump();
            let seg_tok = self.peek();
            if is_member_token(seg_tok.kind) {
                let _ = self.bump();
                segs.push(PathSegKind::Ident(seg_tok.span));
                end = seg_tok.span;
            } else if seg_tok.kind == TokKind::Kw(Keyword::SelfUpper) {
                let _ = self.bump();
                segs.push(PathSegKind::SelfUpper(seg_tok.span));
                end = seg_tok.span;
            } else if seg_tok.kind == TokKind::Kw(Keyword::Super) {
                let _ = self.bump();
                segs.push(PathSegKind::Super(seg_tok.span));
                end = seg_tok.span;
            } else if seg_tok.kind == TokKind::Kw(Keyword::SelfLower) {
                let _ = self.bump();
                segs.push(PathSegKind::SelfLower(seg_tok.span));
                end = seg_tok.span;
            } else {
                emit_parse_diag("expected-path", "expected path segment after `::`", Option::None);
                break;
            }
        }
        UsePath {
            segs,
            span: start.merge(end),
        }
    }

    fn parse_attr_arg_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
        fuel: u32,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Eq) {
            let name_tok = self.bump();
            let _ = self.bump();
            let mut segs: Vec<GenericPathSeg> = Vec::new();
            segs.push(GenericPathSeg {
                kind: PathSegKind::Ident(name_tok.span),
                args: Option::None,
                span: name_tok.span,
            });
            let lhs = arena.exprs.alloc(Expr {
                kind: ExprKind::Path(TypePathAst { segs, span: name_tok.span }),
                span: name_tok.span,
            });
            let rhs = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
            let rsp = arena.exprs[rhs].span;
            return arena.exprs.alloc(Expr {
                kind: ExprKind::Binary { op: BinOp::Eq, lhs, rhs },
                span: name_tok.span.merge(rsp),
            });
        }
        if fuel > 0u32
            && is_ident_tok(self.peek().kind)
            && self.peek2().kind == TokKind::Punct(Punct::LParen)
        {
            let name_tok = self.bump();
            let _ = self.bump();
            let mut segs: Vec<GenericPathSeg> = Vec::new();
            segs.push(GenericPathSeg {
                kind: PathSegKind::Ident(name_tok.span),
                args: Option::None,
                span: name_tok.span,
            });
            let callee = arena.exprs.alloc(Expr {
                kind: ExprKind::Path(TypePathAst { segs, span: name_tok.span }),
                span: name_tok.span,
            });
            let mut args: Vec<ArgAst> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RParen) && !self.at_punct(Punct::RBracket)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                let astart = self.cur_span();
                let arg_expr = self.parse_attr_arg_expr(arena, in_quote, fuel - 1u32);
                let aend = arena.exprs[arg_expr].span;
                args.push(ArgAst { is_ghost: false, expr: arg_expr, span: astart.merge(aend) });
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let close = self.expect_punct(Punct::RParen, "expected `)` after nested attribute arguments");
            return arena.exprs.alloc(Expr {
                kind: ExprKind::Call { callee, args },
                span: name_tok.span.merge(close),
            });
        }
        self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote))
    }

    fn parse_attr(
        &mut self,
        arena: &mut AstArena,
        is_inner: bool,
        in_quote: bool,
    ) -> AttrAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::Pound, "expected `#`");
        if is_inner {
            let _ = self.expect_punct(Punct::Bang, "expected `!` in inner attribute");
        }
        let _ = self.expect_punct(Punct::LBracket, "expected `[` in attribute");
        let path = self.parse_use_path();
        let args = if self.eat_punct(Punct::LParen).is_some() {
            let mut list: Vec<AttrArgAst> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RParen) && !self.at_punct(Punct::RBracket)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Eq) {
                    let name_tok = self.bump();
                    let _ = self.bump();
                    let value = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                    let val_sp = arena.exprs[value].span;
                    list.push(AttrArgAst::Named {
                        name: name_tok.span,
                        value,
                        span: name_tok.span.merge(val_sp),
                    });
                } else {
                    let expr = self.parse_attr_arg_expr(arena, in_quote, 16u32);
                    list.push(AttrArgAst::Pos(expr));
                }
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let _ = self.expect_punct(Punct::RParen, "expected `)` after attribute arguments");
            Option::Some(list)
        } else {
            Option::None
        };
        let mut end = self.cur_span();
        if !self.at_punct(Punct::RBracket) {
            emit_parse_diag("expected-token", "expected `]` to close attribute", Option::None);
            while !self.at_eof() && !self.at_punct(Punct::RBracket)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                end = self.bump().span;
            }
        }
        match self.eat_punct(Punct::RBracket) {
            Option::Some(sp) => {
                end = sp;
            }
            Option::None => {}
        }
        AttrAst {
            is_inner,
            path,
            args,
            span: start.merge(end),
        }
    }

    fn parse_inner_meta(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<u32>, IdRange<AttrAst>) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut docs: Vec<u32> = Vec::new();
        let mut attrs: Vec<AttrAst> = Vec::new();
        while self.at_inner_meta_start()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            match self.peek().kind {
                TokKind::InnerDoc(idx) => {
                    let _ = self.bump();
                    docs.push(idx);
                }
                TokKind::Punct(Punct::Pound) => {
                    let a = self.parse_attr(arena, true, in_quote);
                    if self.is_cfg_attr(&a) {
                        arena.refuse_meta(a.span, "misplaced-attribute", "`#![cfg(..)]` is not applied; put `#[cfg(..)]` on the item");
                    }
                    attrs.push(a);
                }
                _ => break,
            }
        }
        (docs, alloc_attrs(arena, attrs))
    }

    /// The meta header of a `trait`, `impl` or `effect` member: only items are `cfg`-filtered.
    fn parse_member_meta(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> MetaHeader with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let meta = self.parse_meta_header(arena, in_quote);
        for i in 0u32..meta.attrs.len() {
            let mut bad: Option<Span> = Option::None;
            if let Option::Some(a) = arena.attrs.get(meta.attrs.at(i)) {
                if self.is_cfg_attr(a) {
                    bad = Option::Some(a.span);
                }
            }
            if let Option::Some(sp) = bad {
                arena.refuse_meta(sp, "misplaced-attribute", "`cfg` on a member is not applied; put it on the whole item");
            }
        }
        meta
    }

    /// A meta header where nothing reads attributes (fields, variants, parameters, arms, ..).
    fn parse_unread_meta(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> MetaHeader with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let meta = self.parse_meta_header(arena, in_quote);
        for i in 0u32..meta.attrs.len() {
            let mut sp: Option<Span> = Option::None;
            if let Option::Some(a) = arena.attrs.get(meta.attrs.at(i)) {
                sp = Option::Some(a.span);
            }
            if let Option::Some(sp) = sp {
                arena.refuse_meta(sp, "misplaced-attribute", "nothing reads an attribute here (only items and `trait`, `impl`, `effect` members and rules carry them)");
            }
        }
        meta
    }

    /// The source text of `sp`, without a raw-identifier `r#`; empty when this parser keeps every
    /// item.
    fn cfg_text(&self, sp: Span) -> &[u8] {
        let mut lo = sp.lo as usize;
        let hi = sp.hi as usize;
        if lo <= hi && hi <= self.cfg_src.len() {
            let src = self.cfg_src.as_slice();
            if hi - lo > 2usize && src[lo] == b'r' && src[lo + 1usize] == b'#' {
                lo = lo + 2usize;
            }
            src.sub_slice(lo, hi)
        } else {
            b""
        }
    }

    /// The single identifier `e` names, or nothing.
    fn cfg_word(&self, arena: &AstArena, e: ExprId) -> &[u8] {
        if let Option::Some(x) = arena.exprs.get(e) {
            if let ExprKind::Path(tp) = &x.kind {
                if tp.segs.len() == 1usize {
                    if let PathSegKind::Ident(sp) = tp.segs[0usize].kind {
                        return self.cfg_text(sp);
                    }
                }
            }
        }
        b""
    }

    fn is_cfg_attr(&self, a: &AttrAst) -> bool {
        if a.path.segs.len() != 1usize {
            return false;
        }
        match a.path.segs[0usize] {
            PathSegKind::Ident(sp) => match self.cfg_text(sp) {
                b"cfg" => true,
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether every `#[cfg(..)]` in `attrs` holds on x86_64 Linux, the one target `tlc` verifies.
    /// A predicate that is not understood is refused.
    fn cfg_keeps(&self, arena: &mut AstArena, attrs: IdRange<AttrAst>) -> bool with Alloc {
        let mut refused: Vec<Span> = Vec::new();
        let keep = self.cfg_eval(arena, attrs, &mut refused);
        for i in 0usize..refused.len() {
            arena.refuse_meta(refused[i], "unknown-cfg", "`cfg` takes `test`, `target_os` (\"linux\", \"macos\"), `target_arch` (\"x86_64\", \"aarch64\") and `all`, `any`, `not`");
        }
        keep
    }

    /// Whether the understood `cfg`s of `attrs` all hold; the others' spans go to `refused`.
    fn cfg_eval(&self, arena: &AstArena, attrs: IdRange<AttrAst>, refused: &mut Vec<Span>) -> bool with Alloc {
        let mut keep = true;
        for i in 0u32..attrs.len() {
            let Option::Some(a) = arena.attrs.get(attrs.at(i)) else { continue; };
            if self.is_cfg_attr(a) {
                match self.cfg_attr_holds(arena, a) {
                    Option::Some(v) => { keep = keep && v; }
                    Option::None => { refused.push(a.span); }
                }
            }
        }
        keep
    }

    /// `Option::None` when the predicate of `a` is not understood.
    fn cfg_attr_holds(&self, arena: &AstArena, a: &AttrAst) -> Option<bool> {
        let Option::Some(args) = &a.args else { return Option::None; };
        if args.len() == 0usize {
            return Option::None;
        }
        let mut all = true;
        for i in 0usize..args.len() {
            let v = match &args[i] {
                AttrArgAst::Pos(e) => self.cfg_pred(arena, *e, 16u32),
                AttrArgAst::Named { name, value, span: _ } => self.cfg_eq(arena, self.cfg_text(*name), *value),
            };
            let Option::Some(b) = v else { return Option::None; };
            all = all && b;
        }
        Option::Some(all)
    }

    fn cfg_pred(&self, arena: &AstArena, e: ExprId, depth: u32) -> Option<bool>
        decreases depth
    {
        if depth == 0u32 {
            return Option::None;
        }
        let Option::Some(x) = arena.exprs.get(e) else { return Option::None; };
        match &x.kind {
            ExprKind::Path(_) => match self.cfg_word(arena, e) {
                b"test" => Option::Some(false),
                _ => Option::None,
            },
            ExprKind::Binary { op: BinOp::Eq, lhs, rhs } => self.cfg_eq(arena, self.cfg_word(arena, *lhs), *rhs),
            ExprKind::Call { callee, args } => {
                let any = match self.cfg_word(arena, *callee) {
                    b"not" => {
                        if args.len() != 1usize {
                            return Option::None;
                        }
                        let Option::Some(b) = self.cfg_pred(arena, args[0usize].expr, depth - 1u32) else { return Option::None; };
                        return Option::Some(!b);
                    }
                    b"all" => false,
                    b"any" => true,
                    _ => return Option::None,
                };
                let mut acc = !any;
                for i in 0usize..args.len() {
                    let Option::Some(b) = self.cfg_pred(arena, args[i].expr, depth - 1u32) else { return Option::None; };
                    acc = if any { acc || b } else { acc && b };
                }
                Option::Some(acc)
            }
            _ => Option::None,
        }
    }

    /// `key = value`, for the two keys and their known values.
    fn cfg_eq(&self, arena: &AstArena, key: &[u8], value: ExprId) -> Option<bool> {
        let Option::Some(x) = arena.exprs.get(value) else { return Option::None; };
        let ExprKind::Lit(LitAst::Str(sp)) = &x.kind else { return Option::None; };
        let val = self.cfg_text(*sp);
        match key {
            b"target_os" => match val {
                b"\"linux\"" => Option::Some(true),
                b"\"macos\"" => Option::Some(false),
                _ => Option::None,
            },
            b"target_arch" => match val {
                b"\"x86_64\"" => Option::Some(true),
                b"\"aarch64\"" => Option::Some(false),
                _ => Option::None,
            },
            _ => Option::None,
        }
    }

    fn parse_meta_header(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> MetaHeader with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut docs: Vec<u32> = Vec::new();
        let mut cost_docs: Vec<u32> = Vec::new();
        let mut attrs: Vec<AttrAst> = Vec::new();
        while self.at_outer_meta_start()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            match self.peek().kind {
                TokKind::OuterDoc(idx) => {
                    let _ = self.bump();
                    docs.push(idx);
                }
                TokKind::CostDoc(idx) => {
                    let _ = self.bump();
                    cost_docs.push(idx);
                }
                TokKind::Punct(Punct::Pound) => {
                    let a = self.parse_attr(arena, false, in_quote);
                    attrs.push(a);
                }
                _ => break,
            }
        }
        MetaHeader {
            docs,
            cost_docs,
            attrs: alloc_attrs(arena, attrs),
        }
    }

    fn parse_vis(&mut self) -> VisAst with Diag + Alloc
        ensures self.advanced(old(self))
    {
        let pub_sp = match self.eat_kw(Keyword::Pub) {
            Option::Some(sp) => sp,
            Option::None => return VisAst::Private,
        };
        if self.at_punct(Punct::LParen) {
            let t2 = self.peek2().kind;
            if t2 == TokKind::Kw(Keyword::Crate) {
                let _ = self.bump();
                let _ = self.bump();
                let close = self.expect_punct(Punct::RParen, "expected `)` after `pub(crate`");
                return VisAst::PubCrate(pub_sp.merge(close));
            } else if t2 == TokKind::Kw(Keyword::Super) {
                let _ = self.bump();
                let _ = self.bump();
                let close = self.expect_punct(Punct::RParen, "expected `)` after `pub(super`");
                return VisAst::PubSuper(pub_sp.merge(close));
            } else if t2 == TokKind::Kw(Keyword::In) {
                let _ = self.bump();
                let _ = self.bump();
                let path = self.parse_use_path();
                let close = self.expect_punct(Punct::RParen, "expected `)` after `pub(in ..`");
                return VisAst::PubIn(path, pub_sp.merge(close));
            }
        }
        VisAst::Pub(pub_sp)
    }

    fn parse_open_mod(&mut self) -> OpenAst with Diag + Alloc
        ensures self.advanced(old(self))
    {
        let open_sp = match self.eat_ctx(ContextKw::Open) {
            Option::Some(sp) => sp,
            Option::None => return OpenAst::None,
        };
        if self.at_punct(Punct::LParen) {
            let t2 = self.peek2().kind;
            if t2 == TokKind::Kw(Keyword::Crate) {
                let _ = self.bump();
                let _ = self.bump();
                let close = self.expect_punct(Punct::RParen, "expected `)` after `open(crate`");
                return OpenAst::Crate(open_sp.merge(close));
            } else if t2 == TokKind::Kw(Keyword::Pub) {
                let _ = self.bump();
                let _ = self.bump();
                let close = self.expect_punct(Punct::RParen, "expected `)` after `open(pub`");
                return OpenAst::Pub(open_sp.merge(close));
            }
        }
        OpenAst::Bare(open_sp)
    }

    fn parse_item_mods(&mut self) -> ItemMods with Diag + Alloc
        ensures self.advanced(old(self))
    {
        let start = self.cur_span();
        let mut end = Span::new(self.file, start.lo, start.lo);
        let mut has_any = false;
        let mut vis = VisAst::Private;
        let mut open_mod = OpenAst::None;
        let mut linear_span: Option<Span> = Option::None;
        let mut ghost_span: Option<Span> = Option::None;
        let mut order_error = false;
        let mut last_stage: u8 = 0u8;

        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            if self.at_kw(Keyword::Pub) {
                let v = self.parse_vis();
                let vsp = match &v {
                    VisAst::Private => self.empty_span_here(),
                    VisAst::Pub(s) | VisAst::PubCrate(s) | VisAst::PubSuper(s) | VisAst::PubIn(_, s) => *s,
                };
                if last_stage >= 1u8 {
                    order_error = true;
                }
                last_stage = if last_stage < 1u8 { 1u8 } else { last_stage };
                vis = v;
                end = vsp;
                has_any = true;
            } else if self.at_ctx(ContextKw::Open) {
                let om = self.parse_open_mod();
                let osp = match om {
                    OpenAst::None => self.empty_span_here(),
                    OpenAst::Bare(s) | OpenAst::Crate(s) | OpenAst::Pub(s) => s,
                };
                if last_stage >= 2u8 {
                    order_error = true;
                }
                last_stage = if last_stage < 2u8 { 2u8 } else { last_stage };
                open_mod = om;
                end = osp;
                has_any = true;
            } else if self.at_ctx(ContextKw::Linear) {
                let lsp = self.bump().span;
                if last_stage >= 3u8 {
                    order_error = true;
                }
                last_stage = if last_stage < 3u8 { 3u8 } else { last_stage };
                linear_span = Option::Some(lsp);
                end = lsp;
                has_any = true;
            } else if self.at_kw(Keyword::Ghost) {
                let gsp = self.bump().span;
                if last_stage >= 4u8 {
                    order_error = true;
                }
                last_stage = 4u8;
                ghost_span = Option::Some(gsp);
                end = gsp;
                has_any = true;
            } else {
                break;
            }
        }

        let span = if has_any {
            start.merge(end)
        } else {
            Span::new(self.file, start.lo, start.lo)
        };
        ItemMods {
            vis,
            open_mod,
            linear_span,
            ghost_span,
            order_error,
            span,
            family: false,
        }
    }

    // ---- Paths, Generics, Bounds, Effect Rows & Types -----------------------------------------------

    fn parse_const_arg(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Option<ConstArgAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let tok = self.peek();
        match tok.kind {
            TokKind::Int(lit) => {
                let _ = self.bump();
                Option::Some(ConstArgAst::Int { neg: false, lit, span: tok.span })
            }
            TokKind::Punct(Punct::Minus) => {
                if match self.peek2().kind { TokKind::Int(_) => true, _ => false } {
                    let minus_sp = self.bump().span;
                    let int_tok = self.bump();
                    match int_tok.kind {
                        TokKind::Int(lit) => Option::Some(ConstArgAst::Int {
                            neg: true,
                            lit,
                            span: minus_sp.merge(int_tok.span),
                        }),
                        _ => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            TokKind::Char(c) => {
                let _ = self.bump();
                Option::Some(ConstArgAst::Char(c, tok.span))
            }
            TokKind::Byte(b) => {
                let _ = self.bump();
                Option::Some(ConstArgAst::Byte(b, tok.span))
            }
            TokKind::Kw(Keyword::True) => {
                let _ = self.bump();
                Option::Some(ConstArgAst::Bool(true, tok.span))
            }
            TokKind::Kw(Keyword::False) => {
                let _ = self.bump();
                Option::Some(ConstArgAst::Bool(false, tok.span))
            }
            TokKind::Punct(Punct::LBrace) => {
                let start = tok.span;
                let _ = self.bump();
                let expr = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                let close = self.expect_punct(Punct::RBrace, "expected `}` after const generic block");
                Option::Some(ConstArgAst::Block(expr, start.merge(close)))
            }
            _ => Option::None,
        }
    }

    fn parse_generic_args(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<GenericArgAst>, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = match self.eat_lt_split() {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", "expected `<` to open generic arguments", Option::None);
                return (Vec::new(), self.empty_span_here());
            }
        };
        let mut args: Vec<GenericArgAst> = Vec::new();
        while !self.at_eof() && !self.at_gt_or_split()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let before_pending = self.pending;
            if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Eq) {
                let name_tok = self.bump();
                let _ = self.bump();
                let mut rhs: Vec<TypeId> = Vec::new();
                let first_ty = self.parse_type_inner(arena, in_quote);
                let mut end_sp = arena.types[first_ty].span;
                rhs.push(first_ty);
                while self.eat_punct(Punct::Plus).is_some()
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let ty = self.parse_type_inner(arena, in_quote);
                    end_sp = arena.types[ty].span;
                    rhs.push(ty);
                }
                args.push(GenericArgAst::Assoc {
                    name: name_tok.span,
                    rhs,
                    span: name_tok.span.merge(end_sp),
                });
            } else if self.peek().kind == TokKind::Label {
                let ltok = self.bump();
                args.push(GenericArgAst::Label(ltok.span));
            } else {
                match self.parse_const_arg(arena, in_quote) {
                    Option::Some(ca) => {
                        args.push(GenericArgAst::Const(ca));
                    }
                    Option::None => {
                        let mut tys: Vec<TypeId> = Vec::new();
                        let first_ty = self.parse_type_inner(arena, in_quote);
                        let first_sp = arena.types[first_ty].span;
                        let mut end_sp = first_sp;
                        tys.push(first_ty);
                        while self.eat_punct(Punct::Plus).is_some()
                            invariant self.advanced(old(self))
                            decreases self.remaining_steps()
                        {
                            let ty = self.parse_type_inner(arena, in_quote);
                            end_sp = arena.types[ty].span;
                            tys.push(ty);
                        }
                        args.push(GenericArgAst::TypeOrRow(tys, first_sp.merge(end_sp)));
                    }
                }
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos && self.pending == before_pending {
                let _ = self.bump();
            }
        }
        let close = match self.eat_gt_split() {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", "expected `>` to close generic arguments", Option::None);
                self.empty_span_here()
            }
        };
        (args, start.merge(close))
    }

    fn finish_type_path_from_first(
        &mut self,
        arena: &mut AstArena,
        first_kind: PathSegKind,
        first_sp: Span,
        in_quote: bool,
    ) -> TypePathAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut segs: Vec<GenericPathSeg> = Vec::new();
        let start = first_sp;
        let (first_args, first_end) = if self.at_lt_or_split() {
            let (ga, gsp) = self.parse_generic_args(arena, in_quote);
            (Option::Some(ga), gsp)
        } else {
            (Option::None, first_sp)
        };
        let mut end = first_end;
        segs.push(GenericPathSeg {
            kind: first_kind,
            args: first_args,
            span: first_sp.merge(first_end),
        });
        while self.eat_punct(Punct::ColonColon).is_some()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let seg_tok = self.peek();
            let (seg_kind, seg_base_sp) = if in_quote && seg_tok.kind == TokKind::Punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                let sp = match spl {
                    SpliceAst::Ident(s) => s,
                    SpliceAst::Expr(_, s) => s,
                };
                (PathSegKind::Ident(sp), sp)
            } else if is_member_token(seg_tok.kind) {
                let _ = self.bump();
                (PathSegKind::Ident(seg_tok.span), seg_tok.span)
            } else if seg_tok.kind == TokKind::Kw(Keyword::SelfUpper) {
                let _ = self.bump();
                (PathSegKind::SelfUpper(seg_tok.span), seg_tok.span)
            } else if seg_tok.kind == TokKind::Kw(Keyword::Super) {
                let _ = self.bump();
                (PathSegKind::Super(seg_tok.span), seg_tok.span)
            } else {
                emit_parse_diag("expected-type-path", "expected path segment after `::`", Option::None);
                break;
            };
            let (seg_args, seg_end) = if self.at_lt_or_split() {
                let (ga, gsp) = self.parse_generic_args(arena, in_quote);
                (Option::Some(ga), gsp)
            } else {
                (Option::None, seg_base_sp)
            };
            end = seg_end;
            segs.push(GenericPathSeg {
                kind: seg_kind,
                args: seg_args,
                span: seg_base_sp.merge(seg_end),
            });
        }
        TypePathAst {
            segs,
            span: start.merge(end),
        }
    }

    fn parse_type_path(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> TypePathAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let first_tok = self.peek();
        if in_quote && first_tok.kind == TokKind::Punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            return self.finish_type_path_from_first(arena, PathSegKind::Ident(sp), sp, in_quote);
        }
        let first_kind = match token_to_path_seg(first_tok) {
            Option::Some(k) => {
                let _ = self.bump();
                k
            }
            Option::None => {
                emit_parse_diag("expected-type-path", "expected type path segment", Option::None);
                let sp = self.empty_span_here();
                let mut segs: Vec<GenericPathSeg> = Vec::new();
                segs.push(GenericPathSeg {
                    kind: PathSegKind::Ident(sp),
                    args: Option::None,
                    span: sp,
                });
                return TypePathAst { segs, span: sp };
            }
        };
        self.finish_type_path_from_first(arena, first_kind, first_tok.span, in_quote)
    }

    fn parse_qual_path(
        &mut self,
        arena: &mut AstArena,
        is_expr_mode: bool,
        in_quote: bool,
    ) -> QualPathAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = match self.eat_lt_split() {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", "expected `<` to start qualified path", Option::None);
                self.empty_span_here()
            }
        };
        let self_ty = self.parse_type_inner(arena, in_quote);
        let as_trait = if self.eat_kw(Keyword::As).is_some() {
            Option::Some(self.parse_type_path(arena, in_quote))
        } else {
            Option::None
        };
        let mut end = match self.eat_gt_split() {
            Option::Some(sp) => sp,
            Option::None => {
                emit_parse_diag("expected-token", "expected `>` in qualified path", Option::None);
                self.empty_span_here()
            }
        };
        let mut segs: Vec<GenericPathSeg> = Vec::new();
        while self.at_punct(Punct::ColonColon)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            if is_expr_mode && self.peek2().kind == TokKind::Punct(Punct::Lt) {
                let _ = self.bump();
                let (ga, gsp) = self.parse_generic_args(arena, in_quote);
                end = gsp;
                if !segs.is_empty() {
                    let last_i = segs.len() - 1usize;
                    segs.update(last_i, |seg| {
                        seg.args = Option::Some(ga);
                        seg.span = seg.span.merge(gsp);
                    });
                }
                break;
            }
            let _ = self.bump();
            let seg_tok = self.peek();
            let (seg_kind, seg_base_sp) = if in_quote && seg_tok.kind == TokKind::Punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                let sp = match spl {
                    SpliceAst::Ident(s) => s,
                    SpliceAst::Expr(_, s) => s,
                };
                (PathSegKind::Ident(sp), sp)
            } else if is_member_token(seg_tok.kind) {
                let _ = self.bump();
                (PathSegKind::Ident(seg_tok.span), seg_tok.span)
            } else if seg_tok.kind == TokKind::Kw(Keyword::SelfUpper) {
                let _ = self.bump();
                (PathSegKind::SelfUpper(seg_tok.span), seg_tok.span)
            } else {
                emit_parse_diag("expected-path", "expected associated member after `::`", Option::None);
                break;
            };
            let (seg_args, seg_end) = if !is_expr_mode && self.at_lt_or_split() {
                let (ga, gsp) = self.parse_generic_args(arena, in_quote);
                (Option::Some(ga), gsp)
            } else {
                (Option::None, seg_base_sp)
            };
            end = seg_end;
            segs.push(GenericPathSeg {
                kind: seg_kind,
                args: seg_args,
                span: seg_base_sp.merge(seg_end),
            });
        }
        QualPathAst {
            self_ty,
            as_trait,
            segs,
            span: start.merge(end),
        }
    }

    fn finish_expr_path_from_first(
        &mut self,
        arena: &mut AstArena,
        first_kind: PathSegKind,
        first_sp: Span,
        in_quote: bool,
    ) -> TypePathAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut segs: Vec<GenericPathSeg> = Vec::new();
        let start = first_sp;
        let mut end = first_sp;
        segs.push(GenericPathSeg {
            kind: first_kind,
            args: Option::None,
            span: first_sp,
        });
        while self.eat_punct(Punct::ColonColon).is_some()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            if self.at_lt_or_split() {
                let (ga, gsp) = self.parse_generic_args(arena, in_quote);
                end = gsp;
                let last_i = segs.len() - 1usize;
                segs.update(last_i, |seg| {
                    seg.args = Option::Some(ga);
                    seg.span = seg.span.merge(gsp);
                });
            } else {
                let seg_tok = self.peek();
                if in_quote && seg_tok.kind == TokKind::Punct(Punct::Dollar) {
                    let spl = self.parse_splice(arena);
                    let sp = match spl {
                        SpliceAst::Ident(s) => s,
                        SpliceAst::Expr(_, s) => s,
                    };
                    end = sp;
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::Ident(sp),
                        args: Option::None,
                        span: sp,
                    });
                } else if is_member_token(seg_tok.kind) {
                    let _ = self.bump();
                    end = seg_tok.span;
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::Ident(seg_tok.span),
                        args: Option::None,
                        span: seg_tok.span,
                    });
                } else if seg_tok.kind == TokKind::Kw(Keyword::SelfUpper) {
                    let _ = self.bump();
                    end = seg_tok.span;
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::SelfUpper(seg_tok.span),
                        args: Option::None,
                        span: seg_tok.span,
                    });
                } else if seg_tok.kind == TokKind::Kw(Keyword::Super) {
                    let _ = self.bump();
                    end = seg_tok.span;
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::Super(seg_tok.span),
                        args: Option::None,
                        span: seg_tok.span,
                    });
                } else if seg_tok.kind == TokKind::Label {
                    let _ = self.bump();
                    end = seg_tok.span;
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::Label(seg_tok.span),
                        args: Option::None,
                        span: seg_tok.span,
                    });
                } else {
                    emit_parse_diag("expected-path", "expected member, `::<..>`, or `'label` after `::`", Option::None);
                    break;
                }
            }
        }
        TypePathAst {
            segs,
            span: start.merge(end),
        }
    }

    /// Parses `ExprPath = PathSeg ( '::' ( Member | 'Self' | 'super' | GenericArgs | LABEL ) )*`.
    fn parse_expr_path(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> TypePathAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let first_tok = self.peek();
        if in_quote && first_tok.kind == TokKind::Punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            return self.finish_expr_path_from_first(arena, PathSegKind::Ident(sp), sp, in_quote);
        }
        let first_kind = match token_to_path_seg(first_tok) {
            Option::Some(k) => {
                let _ = self.bump();
                k
            }
            Option::None => {
                emit_parse_diag("expected-path", "expected expression path", Option::None);
                let sp = self.empty_span_here();
                let mut segs: Vec<GenericPathSeg> = Vec::new();
                segs.push(GenericPathSeg {
                    kind: PathSegKind::Ident(sp),
                    args: Option::None,
                    span: sp,
                });
                return TypePathAst { segs, span: sp };
            }
        };
        self.finish_expr_path_from_first(arena, first_kind, first_tok.span, in_quote)
    }

    fn parse_effect_ref(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (EffectRefAst, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_lt_or_split() {
            let qp = self.parse_qual_path(arena, false, in_quote);
            let sp = qp.span;
            (EffectRefAst::QualPath(qp), sp)
        } else {
            let tp = self.parse_type_path(arena, in_quote);
            let sp = tp.span;
            (EffectRefAst::Path(tp), sp)
        }
    }

    fn parse_effect_list(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<EffectRefAst>, bool, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        if self.at_punct(Punct::LParen) && self.peek2().kind == TokKind::Punct(Punct::RParen) {
            let _ = self.bump();
            let close = self.bump().span;
            return (Vec::new(), true, start.merge(close));
        }
        let mut effects: Vec<EffectRefAst> = Vec::new();
        let (first, mut end) = self.parse_effect_ref(arena, in_quote);
        effects.push(first);
        while self.eat_punct(Punct::Plus).is_some()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let (eff, esp) = self.parse_effect_ref(arena, in_quote);
            end = esp;
            effects.push(eff);
        }
        (effects, false, start.merge(end))
    }

    fn parse_row_opt(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Option<RowAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let with_sp = match self.eat_ctx(ContextKw::With) {
            Option::Some(sp) => sp,
            Option::None => return Option::None,
        };
        let (effects, explicit_empty, list_sp) = self.parse_effect_list(arena, in_quote);
        Option::Some(RowAst {
            effects,
            explicit_empty,
            span: with_sp.merge(list_sp),
        })
    }

    fn parse_fn_sugar(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> FnSugarAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LParen, "expected `(` in `Fn*` bound");
        let mut params: Vec<TypeId> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let ty = self.parse_type_inner(arena, in_quote);
            params.push(ty);
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let mut end = self.expect_punct(Punct::RParen, "expected `)` after `Fn*` bound parameters");
        let ret = if self.eat_punct(Punct::Arrow).is_some() {
            let rty = self.parse_type_inner(arena, in_quote);
            end = arena.types[rty].span;
            Option::Some(rty)
        } else {
            Option::None
        };
        let row = self.parse_row_opt(arena, in_quote);
        match &row {
            Option::Some(r) => {
                end = r.span;
            }
            Option::None => {}
        }
        FnSugarAst {
            params,
            ret,
            row,
            span: start.merge(end),
        }
    }

    fn parse_bound(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> BoundAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::Question) {
            let qsp = self.bump().span;
            let tp = self.parse_type_path(arena, in_quote);
            let sp = qsp.merge(tp.span);
            BoundAst::Relaxed(tp, sp)
        } else if self.peek().kind == TokKind::Label {
            let ltok = self.bump();
            BoundAst::Label(ltok.span)
        } else if self.at_punct(Punct::LParen) {
            let start = self.bump().span;
            let tp = self.parse_type_path(arena, in_quote);
            let fn_sugar = if self.at_punct(Punct::LParen) {
                Option::Some(self.parse_fn_sugar(arena, in_quote))
            } else {
                Option::None
            };
            let close = self.expect_punct(Punct::RParen, "expected `)` after parenthesized bound");
            BoundAst::Trait {
                path: tp,
                fn_sugar,
                parenthesized: true,
                span: start.merge(close),
            }
        } else {
            let tp = self.parse_type_path(arena, in_quote);
            let start = tp.span;
            let mut end = tp.span;
            let fn_sugar = if self.at_punct(Punct::LParen) {
                let fs = self.parse_fn_sugar(arena, in_quote);
                end = fs.span;
                Option::Some(fs)
            } else {
                Option::None
            };
            BoundAst::Trait {
                path: tp,
                fn_sugar,
                parenthesized: false,
                span: start.merge(end),
            }
        }
    }

    fn parse_bounds(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Vec<BoundAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut bounds: Vec<BoundAst> = Vec::new();
        let first = self.parse_bound(arena, in_quote);
        bounds.push(first);
        while self.eat_punct(Punct::Plus).is_some()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let b = self.parse_bound(arena, in_quote);
            bounds.push(b);
        }
        bounds
    }

    fn parse_generics_opt(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Vec<GenericParamAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.eat_lt_split().is_none() {
            return Vec::new();
        }
        let mut params: Vec<GenericParamAst> = Vec::new();
        while !self.at_eof() && !self.at_gt_or_split()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let before_pending = self.pending;
            if in_quote && self.at_punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                params.push(GenericParamAst::Splice(spl));
            } else if self.at_kw(Keyword::Const) {
                let start = self.bump().span;
                let name_sp = if is_ident_tok(self.peek().kind) {
                    self.bump().span
                } else {
                    emit_parse_diag("expected-ident", "expected const generic parameter name", Option::None);
                    self.empty_span_here()
                };
                let _ = self.expect_punct(Punct::Colon, "expected `:` after const generic parameter");
                let ty = self.parse_type_inner(arena, in_quote);
                let mut end = arena.types[ty].span;
                let default_val = if self.eat_punct(Punct::Eq).is_some() {
                    match self.parse_const_arg(arena, in_quote) {
                        Option::Some(ca) => {
                            end = match ca {
                                ConstArgAst::Int { span, .. }
                                | ConstArgAst::Char(_, span)
                                | ConstArgAst::Byte(_, span)
                                | ConstArgAst::Bool(_, span)
                                | ConstArgAst::Block(_, span) => span,
                            };
                            Option::Some(ca)
                        }
                        Option::None => {
                            emit_parse_diag("expected-const-arg", "expected const default value", Option::None);
                            Option::None
                        }
                    }
                } else {
                    Option::None
                };
                params.push(GenericParamAst::Const {
                    name: name_sp,
                    ty,
                    default_val,
                    span: start.merge(end),
                });
            } else if self.at_kw(Keyword::Effect) {
                let start = self.bump().span;
                let name_sp = if is_ident_tok(self.peek().kind) {
                    self.bump().span
                } else {
                    emit_parse_diag("expected-ident", "expected effect parameter name after `effect`", Option::None);
                    self.empty_span_here()
                };
                params.push(GenericParamAst::Effect {
                    name: name_sp,
                    span: start.merge(name_sp),
                });
            } else if self.peek().kind == TokKind::Label {
                let ltok = self.bump();
                params.push(GenericParamAst::Label(ltok.span));
            } else if is_ident_tok(self.peek().kind) {
                let name_sp = self.bump().span;
                let mut end = name_sp;
                let bounds = if self.eat_punct(Punct::Colon).is_some() {
                    let bs = self.parse_bounds(arena, in_quote);
                    end = self.cur_span();
                    bs
                } else {
                    Vec::new()
                };
                let default_ty = if self.eat_punct(Punct::Eq).is_some() {
                    let dty = self.parse_type_inner(arena, in_quote);
                    end = arena.types[dty].span;
                    Option::Some(dty)
                } else {
                    Option::None
                };
                params.push(GenericParamAst::Type {
                    name: name_sp,
                    bounds,
                    default_ty,
                    span: name_sp.merge(end),
                });
            } else {
                emit_parse_diag("expected-generic-param", "expected generic parameter", Option::None);
                let _ = self.bump();
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos && self.pending == before_pending {
                let _ = self.bump();
            }
        }
        if self.eat_gt_split().is_none() {
            emit_parse_diag("expected-token", "expected `>` to close generic parameters", Option::None);
        }
        params
    }

    fn at_where_clause_end(&self) -> bool {
        let t1 = self.peek().kind;
        let t2 = self.peek2().kind;
        if t1 == TokKind::Punct(Punct::LBrace)
            || t1 == TokKind::Punct(Punct::Semi)
            || t1 == TokKind::Eof
        {
            return true;
        }
        if is_clause_word_kind(t1)
            && t2 != TokKind::Punct(Punct::Colon)
            && t2 != TokKind::Punct(Punct::ColonColon)
        {
            return true;
        }
        false
    }

    fn parse_where_clause_opt(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Vec<WherePredAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.eat_kw(Keyword::Where).is_none() {
            return Vec::new();
        }
        let mut preds: Vec<WherePredAst> = Vec::new();
        while !self.at_where_clause_end()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            if in_quote && self.at_punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                preds.push(WherePredAst::Splice(spl));
            } else {
                let subject = self.parse_type_inner(arena, in_quote);
                let subj_sp = arena.types[subject].span;
                let _ = self.expect_punct(Punct::Colon, "expected `:` in `where` predicate");
                let bounds = self.parse_bounds(arena, in_quote);
                let end_sp = self.cur_span();
                preds.push(WherePredAst::Bound {
                    subject,
                    bounds,
                    span: subj_sp.merge(end_sp),
                });
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        preds
    }

    fn parse_type_inner(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> TypeId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        self.enter_nesting(start);
        let tok = self.peek();
        let res = if in_quote && tok.kind == TokKind::Punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            if self.at_lt_or_split() || self.at_punct(Punct::ColonColon) {
                let path = self.finish_type_path_from_first(arena, PathSegKind::Ident(sp), sp, in_quote);
                let mut full_sp = path.span;
                let index_expr = if self.eat_punct(Punct::LBracket).is_some() {
                    let idx = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                    let close = self.expect_punct(Punct::RBracket, "expected `]` after `Proof[..]` term index");
                    full_sp = full_sp.merge(close);
                    Option::Some(idx)
                } else {
                    Option::None
                };
                arena.types.alloc(TypeAst {
                    kind: TypeKind::Path { path, index_expr },
                    span: full_sp,
                })
            } else {
                arena.types.alloc(TypeAst { kind: TypeKind::Splice(spl), span: sp })
            }
        } else if tok.kind == TokKind::Punct(Punct::Amp) || tok.kind == TokKind::Punct(Punct::AndAnd) {
            let amp_sp = match self.eat_amp_split() {
                Option::Some(s) => s,
                Option::None => start,
            };
            let label = if self.peek().kind == TokKind::Label {
                Option::Some(self.bump().span)
            } else {
                Option::None
            };
            let is_mut = self.eat_kw(Keyword::Mut).is_some();
            let inner = self.parse_type_inner(arena, in_quote);
            let end = arena.types[inner].span;
            arena.types.alloc(TypeAst {
                kind: TypeKind::Ref { label, is_mut, inner },
                span: amp_sp.merge(end),
            })
        } else if tok.kind == TokKind::Punct(Punct::Star) {
            let star_sp = self.bump().span;
            let is_mut = if self.eat_kw(Keyword::Mut).is_some() {
                true
            } else if self.eat_kw(Keyword::Const).is_some() {
                false
            } else {
                emit_parse_diag("expected-token", "expected `const` or `mut` after `*` in raw pointer type", Option::None);
                false
            };
            let inner = self.parse_type_inner(arena, in_quote);
            let end = arena.types[inner].span;
            arena.types.alloc(TypeAst {
                kind: TypeKind::RawPtr { is_mut, inner },
                span: star_sp.merge(end),
            })
        } else if tok.kind == TokKind::Punct(Punct::LParen) {
            let open_sp = self.bump().span;
            if self.at_punct(Punct::RParen) {
                let close = self.bump().span;
                arena.types.alloc(TypeAst {
                    kind: TypeKind::Tuple(Vec::new()),
                    span: open_sp.merge(close),
                })
            } else {
                let first = self.parse_type_inner(arena, in_quote);
                if self.eat_punct(Punct::Comma).is_some() {
                    let mut elems: Vec<TypeId> = Vec::new();
                    elems.push(first);
                    while !self.at_eof() && !self.at_punct(Punct::RParen)
                        invariant self.advanced(old(self))
                        decreases self.remaining_steps()
                    {
                        let before_pos = self.pos;
                        elems.push(self.parse_type_inner(arena, in_quote));
                        if self.eat_punct(Punct::Comma).is_none() {
                            break;
                        }
                        if self.pos == before_pos {
                            let _ = self.bump();
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after tuple type");
                    arena.types.alloc(TypeAst {
                        kind: TypeKind::Tuple(elems),
                        span: open_sp.merge(close),
                    })
                } else {
                    let _ = self.expect_punct(Punct::RParen, "expected `)` after parenthesized type");
                    first
                }
            }
        } else if tok.kind == TokKind::Punct(Punct::LBracket) {
            let open_sp = self.bump().span;
            let elem = self.parse_type_inner(arena, in_quote);
            if self.eat_punct(Punct::Semi).is_some() {
                let len_expr = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                let close = self.expect_punct(Punct::RBracket, "expected `]` after array type");
                arena.types.alloc(TypeAst {
                    kind: TypeKind::Array(elem, len_expr),
                    span: open_sp.merge(close),
                })
            } else {
                let close = self.expect_punct(Punct::RBracket, "expected `]` after slice type");
                arena.types.alloc(TypeAst {
                    kind: TypeKind::Slice(elem),
                    span: open_sp.merge(close),
                })
            }
        } else if tok.kind == TokKind::Punct(Punct::Bang) {
            let sp = self.bump().span;
            arena.types.alloc(TypeAst { kind: TypeKind::Never, span: sp })
        } else if tok.kind == TokKind::Punct(Punct::Underscore) {
            let sp = self.bump().span;
            arena.types.alloc(TypeAst { kind: TypeKind::Infer, span: sp })
        } else if tok.kind == TokKind::Kw(Keyword::Impl) {
            let start_sp = self.bump().span;
            let bounds = self.parse_bounds(arena, in_quote);
            let end_sp = self.cur_span();
            arena.types.alloc(TypeAst {
                kind: TypeKind::ImplTrait(bounds),
                span: start_sp.merge(end_sp),
            })
        } else if tok.kind == TokKind::Kw(Keyword::Ghost) && self.peek2().kind == TokKind::Kw(Keyword::Fn) {
            let start_sp = self.bump().span;
            let _ = self.bump();
            let _ = self.expect_punct(Punct::LParen, "expected `(` in `ghost fn` type");
            let mut params: Vec<TypeId> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RParen)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                params.push(self.parse_type_inner(arena, in_quote));
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let _ = self.expect_punct(Punct::RParen, "expected `)` in `ghost fn` type");
            let _ = self.expect_punct(Punct::Arrow, "expected `->` in `ghost fn` type");
            let ret = self.parse_type_inner(arena, in_quote);
            let end_sp = arena.types[ret].span;
            arena.types.alloc(TypeAst {
                kind: TypeKind::GhostFn { params, ret },
                span: start_sp.merge(end_sp),
            })
        } else if tok.kind == TokKind::Kw(Keyword::Fn) {
            emit_parse_diag(
                "exec-fn-type",
                "exec function pointer types `fn(..) -> ..` do not exist in Tactile",
                Option::Some("use a generic `F: Fn*(..) -> ..` bound or `ghost fn(..) -> ..`"),
            );
            let start_sp = self.bump().span;
            if self.eat_punct(Punct::LParen).is_some() {
                while !self.at_eof() && !self.at_punct(Punct::RParen)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    let _ = self.parse_type_inner(arena, in_quote);
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                let _ = self.eat_punct(Punct::RParen);
            }
            let mut end_sp = self.cur_span();
            if self.eat_punct(Punct::Arrow).is_some() {
                let r = self.parse_type_inner(arena, in_quote);
                end_sp = arena.types[r].span;
            }
            arena.types.alloc(TypeAst { kind: TypeKind::Error, span: start_sp.merge(end_sp) })
        } else if self.at_lt_or_split() {
            let qp = self.parse_qual_path(arena, false, in_quote);
            let sp = qp.span;
            arena.types.alloc(TypeAst { kind: TypeKind::QualPath(qp), span: sp })
        } else if is_path_seg_start(tok.kind) {
            let path = self.parse_type_path(arena, in_quote);
            let mut sp = path.span;
            let index_expr = if self.eat_punct(Punct::LBracket).is_some() {
                let idx = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                let close = self.expect_punct(Punct::RBracket, "expected `]` after `Proof[..]` term index");
                sp = sp.merge(close);
                Option::Some(idx)
            } else {
                Option::None
            };
            arena.types.alloc(TypeAst {
                kind: TypeKind::Path { path, index_expr },
                span: sp,
            })
        } else {
            emit_parse_diag("expected-type", "expected type", Option::None);
            arena.types.alloc(TypeAst { kind: TypeKind::Error, span: self.empty_span_here() })
        };
        self.leave_nesting();
        res
    }

    // ---- Patterns -----------------------------------------------------------------------------------

    fn parse_pattern_inner(
        &mut self,
        arena: &mut AstArena,
        allow_or: bool,
        in_quote: bool,
    ) -> PatId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        self.enter_nesting(start);
        if allow_or {
            let _ = self.eat_punct(Punct::Pipe);
        }
        let first = self.parse_pat_no_top(arena, in_quote);
        let res = if allow_or && self.at_punct(Punct::Pipe) {
            let mut alts: Vec<PatId> = Vec::new();
            let first_sp = arena.pats[first].span;
            let mut end_sp = first_sp;
            alts.push(first);
            while self.eat_punct(Punct::Pipe).is_some()
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let alt = self.parse_pat_no_top(arena, in_quote);
                end_sp = arena.pats[alt].span;
                alts.push(alt);
            }
            arena.pats.alloc(Pat {
                kind: PatKind::Or(alts),
                span: first_sp.merge(end_sp),
            })
        } else {
            first
        };
        self.leave_nesting();
        res
    }

    fn parse_range_end(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> Option<RangeEndAst> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let tok = self.peek();
        match tok.kind {
            TokKind::Int(lit) => {
                let _ = self.bump();
                Option::Some(RangeEndAst::Int { neg: false, lit, span: tok.span })
            }
            TokKind::Char(c) => {
                let _ = self.bump();
                Option::Some(RangeEndAst::Char(c, tok.span))
            }
            TokKind::Byte(b) => {
                let _ = self.bump();
                Option::Some(RangeEndAst::Byte(b, tok.span))
            }
            TokKind::Punct(Punct::Minus) => {
                let minus_sp = self.bump().span;
                let next = self.peek();
                match next.kind {
                    TokKind::Int(lit) => {
                        let _ = self.bump();
                        Option::Some(RangeEndAst::Int {
                            neg: true,
                            lit,
                            span: minus_sp.merge(next.span),
                        })
                    }
                    TokKind::Char(c) => {
                        let _ = self.bump();
                        Option::Some(RangeEndAst::Char(c, minus_sp.merge(next.span)))
                    }
                    TokKind::Byte(b) => {
                        let _ = self.bump();
                        Option::Some(RangeEndAst::Byte(b, minus_sp.merge(next.span)))
                    }
                    _ => {
                        emit_parse_diag("expected-range-end", "expected literal after `-` in range pattern", Option::None);
                        Option::None
                    }
                }
            }
            TokKind::Punct(Punct::Lt) | TokKind::Punct(Punct::Shl) => {
                let qp = self.parse_qual_path(arena, true, in_quote);
                Option::Some(RangeEndAst::QualPath(qp))
            }
            _ => {
                if is_path_seg_start(tok.kind) {
                    let p = self.parse_expr_path(arena, in_quote);
                    Option::Some(RangeEndAst::Path(p))
                } else {
                    Option::None
                }
            }
        }
    }

    fn parse_pat_elem(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> PatElem with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::DotDot) {
            let sp = self.bump().span;
            return PatElem::Rest { binding: Option::None, span: sp };
        }
        if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::At) {
            let name_tok = self.bump();
            let _ = self.bump();
            if self.at_punct(Punct::DotDot) {
                let dd = self.bump().span;
                return PatElem::Rest {
                    binding: Option::Some(name_tok.span),
                    span: name_tok.span.merge(dd),
                };
            }
            let sub = self.parse_pat_no_top(arena, in_quote);
            let sub_sp = arena.pats[sub].span;
            let pid = arena.pats.alloc(Pat {
                kind: PatKind::Ident {
                    is_mut: false,
                    name: name_tok.span,
                    subpat: Option::Some(sub),
                },
                span: name_tok.span.merge(sub_sp),
            });
            return PatElem::Pat { is_ghost: false, pat: pid };
        }
        let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
        let pat = self.parse_pattern_inner(arena, true, in_quote);
        PatElem::Pat { is_ghost, pat }
    }

    fn parse_pat_after_path(
        &mut self,
        arena: &mut AstArena,
        path: ExprPathOrQual,
        start: Span,
        in_quote: bool,
    ) -> PatId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::LBrace) {
            let _ = self.bump();
            let mut fields: Vec<FieldPatAst> = Vec::new();
            let mut has_rest = false;
            while !self.at_eof() && !self.at_punct(Punct::RBrace)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                if self.eat_punct(Punct::DotDot).is_some() {
                    has_rest = true;
                    let _ = self.eat_punct(Punct::Comma);
                    break;
                }
                if in_quote && self.at_punct(Punct::Dollar) {
                    let spl = self.parse_splice(arena);
                    fields.push(FieldPatAst::Splice(spl));
                } else {
                    let meta = self.parse_unread_meta(arena, in_quote);
                    let fstart = self.cur_span();
                    let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                    let is_mut = self.eat_kw(Keyword::Mut).is_some();
                    let ftok = self.peek();
                    match ftok.kind {
                        TokKind::Int(lit) => {
                            let _ = self.bump();
                            let tidx = int_lit_to_tuple_index(lit);
                            let _ = self.expect_punct(Punct::Colon, "expected `:` after tuple field index in pattern");
                            let sub = self.parse_pattern_inner(arena, true, in_quote);
                            let sub_sp = arena.pats[sub].span;
                            fields.push(FieldPatAst::Field {
                                meta,
                                is_ghost,
                                is_mut,
                                field_name: ftok.span,
                                tuple_index: tidx,
                                pat: Option::Some(sub),
                                span: fstart.merge(sub_sp),
                            });
                        }
                        _ => {
                            let fname = if is_ident_tok(ftok.kind) {
                                self.bump().span
                            } else {
                                emit_parse_diag("expected-ident", "expected field name in struct pattern", Option::None);
                                self.empty_span_here()
                            };
                            if self.eat_punct(Punct::Colon).is_some() {
                                let sub = self.parse_pattern_inner(arena, true, in_quote);
                                let sub_sp = arena.pats[sub].span;
                                fields.push(FieldPatAst::Field {
                                    meta,
                                    is_ghost,
                                    is_mut,
                                    field_name: fname,
                                    tuple_index: Option::None,
                                    pat: Option::Some(sub),
                                    span: fstart.merge(sub_sp),
                                });
                            } else {
                                fields.push(FieldPatAst::Field {
                                    meta,
                                    is_ghost,
                                    is_mut,
                                    field_name: fname,
                                    tuple_index: Option::None,
                                    pat: Option::None,
                                    span: fstart.merge(fname),
                                });
                            }
                        }
                    }
                }
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let close = self.expect_punct(Punct::RBrace, "expected `}` after struct pattern");
            arena.pats.alloc(Pat {
                kind: PatKind::Struct { path, fields, has_rest },
                span: start.merge(close),
            })
        } else if self.at_punct(Punct::LParen) {
            let _ = self.bump();
            let mut elems: Vec<PatElem> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RParen)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                elems.push(self.parse_pat_elem(arena, in_quote));
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let close = self.expect_punct(Punct::RParen, "expected `)` after tuple-struct pattern");
            arena.pats.alloc(Pat {
                kind: PatKind::TupleStruct { path, elems },
                span: start.merge(close),
            })
        } else if self.at_punct(Punct::DotDotEq) || self.at_punct(Punct::DotDot) {
            let inclusive = self.at_punct(Punct::DotDotEq);
            let op_sp = self.bump().span;
            let lo = match path {
                ExprPathOrQual::Path(tp) => RangeEndAst::Path(tp),
                ExprPathOrQual::Qual(qp) => RangeEndAst::QualPath(qp),
            };
            let (hi, end) = if inclusive {
                match self.parse_range_end(arena, in_quote) {
                    Option::Some(re) => {
                        let sp = self.cur_span();
                        (Option::Some(re), sp)
                    }
                    Option::None => {
                        emit_parse_diag("expected-range-end", "inclusive range pattern `..=` requires an upper bound", Option::None);
                        (Option::None, op_sp)
                    }
                }
            } else {
                match self.parse_range_end(arena, in_quote) {
                    Option::Some(re) => (Option::Some(re), self.cur_span()),
                    Option::None => (Option::None, op_sp),
                }
            };
            arena.pats.alloc(Pat {
                kind: PatKind::Range { lo: Option::Some(lo), hi, inclusive },
                span: start.merge(end),
            })
        } else {
            let sp = match &path {
                ExprPathOrQual::Path(tp) => tp.span,
                ExprPathOrQual::Qual(qp) => qp.span,
            };
            arena.pats.alloc(Pat {
                kind: PatKind::Path(path),
                span: sp,
            })
        }
    }

    fn parse_pat_no_top(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> PatId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let tok = self.peek();
        let start = tok.span;
        if in_quote && tok.kind == TokKind::Punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            if self.at_punct(Punct::ColonColon)
                || self.at_punct(Punct::LParen)
                || self.at_punct(Punct::LBrace)
            {
                let path = self.finish_expr_path_from_first(arena, PathSegKind::Ident(sp), sp, in_quote);
                let psp = path.span;
                return self.parse_pat_after_path(arena, ExprPathOrQual::Path(path), psp, in_quote);
            }
            return arena.pats.alloc(Pat { kind: PatKind::Splice(spl), span: sp });
        }
        if in_quote && tok.kind == TokKind::Kw(Keyword::Ghost) {
            let _ = self.bump();
            return self.parse_pat_no_top(arena, in_quote);
        }
        match tok.kind {
            TokKind::Punct(Punct::Underscore) => {
                let _ = self.bump();
                arena.pats.alloc(Pat { kind: PatKind::Wild, span: start })
            }
            TokKind::Punct(Punct::Amp) | TokKind::Punct(Punct::AndAnd) => {
                let amp_sp = match self.eat_amp_split() {
                    Option::Some(s) => s,
                    Option::None => start,
                };
                let is_mut = self.eat_kw(Keyword::Mut).is_some();
                let inner = self.parse_pat_no_top(arena, in_quote);
                let end = arena.pats[inner].span;
                arena.pats.alloc(Pat {
                    kind: PatKind::Ref { is_mut, inner },
                    span: amp_sp.merge(end),
                })
            }
            TokKind::Punct(Punct::LParen) => {
                let open_sp = self.bump().span;
                if self.at_punct(Punct::RParen) {
                    let close = self.bump().span;
                    return arena.pats.alloc(Pat {
                        kind: PatKind::Tuple(Vec::new()),
                        span: open_sp.merge(close),
                    });
                }
                let first_is_ghost_or_rest = self.at_kw(Keyword::Ghost)
                    || self.at_punct(Punct::DotDot)
                    || (is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::At));
                if first_is_ghost_or_rest {
                    let first_el = self.parse_pat_elem(arena, in_quote);
                    let mut elems: Vec<PatElem> = Vec::new();
                    elems.push(first_el);
                    if self.eat_punct(Punct::Comma).is_some() {
                        while !self.at_eof() && !self.at_punct(Punct::RParen)
                            invariant self.advanced(old(self))
                            decreases self.remaining_steps()
                        {
                            let before_pos = self.pos;
                            elems.push(self.parse_pat_elem(arena, in_quote));
                            if self.eat_punct(Punct::Comma).is_none() {
                                break;
                            }
                            if self.pos == before_pos {
                                let _ = self.bump();
                            }
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after tuple pattern");
                    return arena.pats.alloc(Pat {
                        kind: PatKind::Tuple(elems),
                        span: open_sp.merge(close),
                    });
                }
                let first_pat = self.parse_pattern_inner(arena, true, in_quote);
                if self.eat_punct(Punct::Comma).is_some() {
                    let mut elems: Vec<PatElem> = Vec::new();
                    elems.push(PatElem::Pat { is_ghost: false, pat: first_pat });
                    while !self.at_eof() && !self.at_punct(Punct::RParen)
                        invariant self.advanced(old(self))
                        decreases self.remaining_steps()
                    {
                        let before_pos = self.pos;
                        elems.push(self.parse_pat_elem(arena, in_quote));
                        if self.eat_punct(Punct::Comma).is_none() {
                            break;
                        }
                        if self.pos == before_pos {
                            let _ = self.bump();
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after tuple pattern");
                    arena.pats.alloc(Pat {
                        kind: PatKind::Tuple(elems),
                        span: open_sp.merge(close),
                    })
                } else {
                    let _ = self.expect_punct(Punct::RParen, "expected `)` after parenthesized pattern");
                    first_pat
                }
            }
            TokKind::Punct(Punct::LBracket) => {
                let open_sp = self.bump().span;
                let mut elems: Vec<PatElem> = Vec::new();
                while !self.at_eof() && !self.at_punct(Punct::RBracket)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    elems.push(self.parse_pat_elem(arena, in_quote));
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                let close = self.expect_punct(Punct::RBracket, "expected `]` after slice pattern");
                arena.pats.alloc(Pat {
                    kind: PatKind::Slice(elems),
                    span: open_sp.merge(close),
                })
            }
            TokKind::Punct(Punct::DotDotEq) => {
                let op_sp = self.bump().span;
                let hi = self.parse_range_end(arena, in_quote);
                if hi.is_none() {
                    emit_parse_diag("expected-range-end", "expected upper bound after `..=` in pattern", Option::None);
                }
                arena.pats.alloc(Pat {
                    kind: PatKind::Range { lo: Option::None, hi, inclusive: true },
                    span: op_sp.merge(self.cur_span()),
                })
            }
            TokKind::Punct(Punct::DotDot) => {
                let op_sp = self.bump().span;
                arena.pats.alloc(Pat {
                    kind: PatKind::Range { lo: Option::None, hi: Option::None, inclusive: false },
                    span: op_sp,
                })
            }
            TokKind::Kw(Keyword::True) => {
                let _ = self.bump();
                arena.pats.alloc(Pat { kind: PatKind::Lit(LitAst::Bool(true)), span: start })
            }
            TokKind::Kw(Keyword::False) => {
                let _ = self.bump();
                arena.pats.alloc(Pat { kind: PatKind::Lit(LitAst::Bool(false)), span: start })
            }
            TokKind::Str => {
                let _ = self.bump();
                arena.pats.alloc(Pat { kind: PatKind::Lit(LitAst::Str(start)), span: start })
            }
            TokKind::RawStr(hashes) => {
                let _ = self.bump();
                arena.pats.alloc(Pat {
                    kind: PatKind::Lit(LitAst::RawStr { hashes, span: start }),
                    span: start,
                })
            }
            TokKind::ByteStr => {
                let _ = self.bump();
                arena.pats.alloc(Pat { kind: PatKind::Lit(LitAst::ByteStr(start)), span: start })
            }
            TokKind::Int(_) | TokKind::Char(_) | TokKind::Byte(_) | TokKind::Punct(Punct::Minus) => {
                let neg = self.eat_punct(Punct::Minus).is_some();
                let ltok = self.peek();
                let (lit_ast, range_lo, lit_end) = match ltok.kind {
                    TokKind::Int(data) => {
                        let _ = self.bump();
                        (
                            LitAst::Int { neg, data },
                            RangeEndAst::Int { neg, lit: data, span: start.merge(ltok.span) },
                            ltok.span,
                        )
                    }
                    TokKind::Char(c) => {
                        let _ = self.bump();
                        (LitAst::Char(c), RangeEndAst::Char(c, start.merge(ltok.span)), ltok.span)
                    }
                    TokKind::Byte(b) => {
                        let _ = self.bump();
                        (LitAst::Byte(b), RangeEndAst::Byte(b, start.merge(ltok.span)), ltok.span)
                    }
                    _ => {
                        emit_parse_diag("expected-literal", "expected literal after `-` in pattern", Option::None);
                        return arena.pats.alloc(Pat { kind: PatKind::Error, span: start });
                    }
                };
                if self.at_punct(Punct::DotDotEq) || self.at_punct(Punct::DotDot) {
                    let inclusive = self.at_punct(Punct::DotDotEq);
                    let op_sp = self.bump().span;
                    let hi = self.parse_range_end(arena, in_quote);
                    if inclusive && hi.is_none() {
                        emit_parse_diag("expected-range-end", "expected upper bound after `..=`", Option::None);
                    }
                    arena.pats.alloc(Pat {
                        kind: PatKind::Range { lo: Option::Some(range_lo), hi, inclusive },
                        span: start.merge(op_sp),
                    })
                } else {
                    arena.pats.alloc(Pat {
                        kind: PatKind::Lit(lit_ast),
                        span: start.merge(lit_end),
                    })
                }
            }
            TokKind::Kw(Keyword::Mut) => {
                let mut_sp = self.bump().span;
                let name = if is_ident_tok(self.peek().kind) {
                    self.bump().span
                } else if self.report_keyword_name() {
                    self.bump().span
                } else {
                    emit_parse_diag("expected-ident", "expected identifier after `mut` in pattern", Option::None);
                    self.empty_span_here()
                };
                let (subpat, end) = if self.eat_punct(Punct::At).is_some() {
                    let sub = self.parse_pat_no_top(arena, in_quote);
                    let sp = arena.pats[sub].span;
                    (Option::Some(sub), sp)
                } else {
                    (Option::None, name)
                };
                arena.pats.alloc(Pat {
                    kind: PatKind::Ident { is_mut: true, name, subpat },
                    span: mut_sp.merge(end),
                })
            }
            TokKind::Punct(Punct::Lt) | TokKind::Punct(Punct::Shl) => {
                let qp = self.parse_qual_path(arena, true, in_quote);
                let sp = qp.span;
                self.parse_pat_after_path(arena, ExprPathOrQual::Qual(qp), sp, in_quote)
            }
            _ => {
                if is_ident_tok(tok.kind) && self.peek2().kind == TokKind::Punct(Punct::At) {
                    let name = self.bump().span;
                    let _ = self.bump();
                    let sub = self.parse_pat_no_top(arena, in_quote);
                    let end = arena.pats[sub].span;
                    arena.pats.alloc(Pat {
                        kind: PatKind::Ident { is_mut: false, name, subpat: Option::Some(sub) },
                        span: name.merge(end),
                    })
                } else if is_ident_tok(tok.kind)
                    && self.peek2().kind != TokKind::Punct(Punct::ColonColon)
                    && self.peek2().kind != TokKind::Punct(Punct::LBrace)
                    && self.peek2().kind != TokKind::Punct(Punct::LParen)
                    && self.peek2().kind != TokKind::Punct(Punct::DotDot)
                    && self.peek2().kind != TokKind::Punct(Punct::DotDotEq)
                {
                    let name = self.bump().span;
                    arena.pats.alloc(Pat {
                        kind: PatKind::Ident { is_mut: false, name, subpat: Option::None },
                        span: name,
                    })
                } else if is_path_seg_start(tok.kind) {
                    let path = self.parse_expr_path(arena, in_quote);
                    let sp = path.span;
                    self.parse_pat_after_path(arena, ExprPathOrQual::Path(path), sp, in_quote)
                } else if self.report_keyword_name() {
                    let sp = self.bump().span;
                    arena.pats.alloc(Pat { kind: PatKind::Error, span: sp })
                } else {
                    emit_parse_diag("expected-pattern", "expected pattern", Option::None);
                    arena.pats.alloc(Pat { kind: PatKind::Error, span: self.empty_span_here() })
                }
            }
        }
    }

    // ---- Contracts, CallJ, Parameters & Function Signatures -----------------------------------------

    fn parse_j_args(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<JArgAst>, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LParen, "expected `(` in proof justification arguments");
        let mut args: Vec<JArgAst> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            if self.at_punct(Punct::Underscore) {
                let sp = self.bump().span;
                args.push(JArgAst::Hole(sp));
            } else {
                let e = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                args.push(JArgAst::Expr(e));
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RParen, "expected `)` after proof justification arguments");
        (args, start.merge(close))
    }

    fn parse_call_j_inner(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> CallJ with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let head = self.parse_expr_path(arena, in_quote);
        let start = head.span;
        let mut end = head.span;
        let args = if self.at_punct(Punct::LParen) {
            let (ja, jsp) = self.parse_j_args(arena, in_quote);
            end = jsp;
            Option::Some(ja)
        } else {
            Option::None
        };
        let mut steps: Vec<CallJStep> = Vec::new();
        while self.eat_punct(Punct::Dot).is_some()
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let tok = self.peek();
            match tok.kind {
                TokKind::Int(lit) => {
                    let _ = self.bump();
                    let idx = match int_lit_to_tuple_index(lit) {
                        Option::Some(v) => v,
                        Option::None => {
                            emit_parse_diag("expected-tuple-index", "expected decimal tuple index after `.`", Option::None);
                            0u32
                        }
                    };
                    end = tok.span;
                    steps.push(CallJStep::TupleIndex(idx, tok.span));
                }
                _ => {
                    if is_member_token(tok.kind) {
                        let name = self.bump().span;
                        let mut step_end = name;
                        let step_args = if self.at_punct(Punct::LParen) {
                            let (ja, jsp) = self.parse_j_args(arena, in_quote);
                            step_end = jsp;
                            Option::Some(ja)
                        } else {
                            Option::None
                        };
                        end = step_end;
                        steps.push(CallJStep::Member {
                            name,
                            args: step_args,
                            span: name.merge(step_end),
                        });
                    } else {
                        emit_parse_diag("expected-member", "expected member name or tuple index after `.` in `by` justification", Option::None);
                        break;
                    }
                }
            }
        }
        CallJ {
            head,
            args,
            steps,
            span: start.merge(end),
        }
    }

    fn parse_clause(
        &mut self,
        arena: &mut AstArena,
        kind: ClauseKind,
        in_quote: bool,
    ) -> Clause with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.bump().span;
        let label = if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Colon) {
            let ltok = self.bump();
            let _ = self.bump();
            Option::Some(ltok.span)
        } else {
            Option::None
        };
        let next_k = self.peek().kind;
        let expr = if is_clause_word_kind(next_k)
            || next_k == TokKind::Punct(Punct::Semi)
            || next_k == TokKind::Kw(Keyword::By)
            || next_k == TokKind::Eof
        {
            emit_parse_diag(
                "clause-missing-expr",
                "expected expression after contract/loop clause keyword",
                Option::None,
            );
            arena.exprs.alloc(Expr { kind: ExprKind::Error, span: start })
        } else {
            self.parse_expr(arena, 0u8, expr_mode_clause(in_quote))
        };
        let mut end = arena.exprs[expr].span;
        let by_call = if self.eat_kw(Keyword::By).is_some() {
            let cj = self.parse_call_j_inner(arena, in_quote);
            end = cj.span;
            Option::Some(cj)
        } else {
            Option::None
        };
        Clause {
            kind,
            label,
            expr,
            by_call,
            span: start.merge(end),
        }
    }

    fn parse_fn_clauses_vec(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<Clause>, bool) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut clauses: Vec<Clause> = Vec::new();
        let mut order_error = false;
        let mut max_rank: u8 = 0u8;
        let mut saw_decreases = false;
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let ck = match clause_kind_from_tok(self.peek().kind) {
                Option::Some(ClauseKind::Invariant) => break,
                Option::Some(k) => k,
                Option::None => break,
            };
            let rank = fn_clause_rank(ck);
            if rank < max_rank || (ck == ClauseKind::Decreases && saw_decreases) {
                order_error = true;
            }
            if rank > max_rank {
                max_rank = rank;
            }
            if ck == ClauseKind::Decreases {
                saw_decreases = true;
            }
            let cl = self.parse_clause(arena, ck, in_quote);
            clauses.push(cl);
        }
        (clauses, order_error)
    }

    fn parse_loop_clauses_vec(
        &mut self,
        arena: &mut AstArena,
        allow_decreases: bool,
        in_quote: bool,
    ) -> Vec<Clause> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut clauses: Vec<Clause> = Vec::new();
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            if self.at_ctx(ContextKw::Invariant) {
                clauses.push(self.parse_clause(arena, ClauseKind::Invariant, in_quote));
            } else if allow_decreases && self.at_ctx(ContextKw::Decreases) {
                clauses.push(self.parse_clause(arena, ClauseKind::Decreases, in_quote));
            } else {
                break;
            }
        }
        clauses
    }

    fn parse_value_param_after_pat(
        &mut self,
        arena: &mut AstArena,
        meta: MetaHeader,
        is_ghost: bool,
        start: Span,
        pat: PatId,
        in_quote: bool,
    ) -> ValueParamAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let _ = self.expect_punct(Punct::Colon, "expected `:` after parameter pattern");
        let ty = self.parse_type_inner(arena, in_quote);
        let end = arena.types[ty].span;
        ValueParamAst {
            meta,
            is_ghost,
            pat,
            ty,
            span: start.merge(end),
        }
    }

    fn parse_params(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ParamsAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LParen, "expected `(` to open parameter list");
        let mut self_param: Option<SelfParamAst> = Option::None;
        let mut params: Vec<ValueParamAst> = Vec::new();
        let mut is_first = true;

        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_unread_meta(arena, in_quote);
            let pstart = self.cur_span();
            let is_ghost = self.eat_kw(Keyword::Ghost).is_some();

            if is_first && self.at_kw(Keyword::SelfLower)
                && (self.peek2().kind == TokKind::Punct(Punct::Comma)
                    || self.peek2().kind == TokKind::Punct(Punct::RParen))
            {
                let ssp = self.bump().span;
                self_param = Option::Some(SelfParamAst {
                    is_ghost,
                    is_ref: false,
                    label: Option::None,
                    is_mut: false,
                    span: pstart.merge(ssp),
                });
            } else if is_first && self.at_kw(Keyword::Mut) && self.peek2().kind == TokKind::Kw(Keyword::SelfLower) {
                let _ = self.bump();
                let ssp = self.bump().span;
                self_param = Option::Some(SelfParamAst {
                    is_ghost,
                    is_ref: false,
                    label: Option::None,
                    is_mut: true,
                    span: pstart.merge(ssp),
                });
            } else if is_first && (self.at_punct(Punct::Amp) || self.at_punct(Punct::AndAnd)) {
                let amp_sp = match self.eat_amp_split() {
                    Option::Some(s) => s,
                    Option::None => pstart,
                };
                if self.at_kw(Keyword::SelfLower) {
                    let ssp = self.bump().span;
                    self_param = Option::Some(SelfParamAst {
                        is_ghost,
                        is_ref: true,
                        label: Option::None,
                        is_mut: false,
                        span: pstart.merge(ssp),
                    });
                } else if self.peek().kind == TokKind::Label {
                    let lsp = self.bump().span;
                    let is_mut = self.eat_kw(Keyword::Mut).is_some();
                    let ssp = self.expect_kw(Keyword::SelfLower, "expected `self` after `&'label`");
                    self_param = Option::Some(SelfParamAst {
                        is_ghost,
                        is_ref: true,
                        label: Option::Some(lsp),
                        is_mut,
                        span: pstart.merge(ssp),
                    });
                } else if self.at_kw(Keyword::Mut) && self.peek2().kind == TokKind::Kw(Keyword::SelfLower) {
                    let _ = self.bump();
                    let ssp = self.bump().span;
                    self_param = Option::Some(SelfParamAst {
                        is_ghost,
                        is_ref: true,
                        label: Option::None,
                        is_mut: true,
                        span: pstart.merge(ssp),
                    });
                } else {
                    let is_mut = self.eat_kw(Keyword::Mut).is_some();
                    let inner = self.parse_pat_no_top(arena, in_quote);
                    let end = arena.pats[inner].span;
                    let pat = arena.pats.alloc(Pat {
                        kind: PatKind::Ref { is_mut, inner },
                        span: amp_sp.merge(end),
                    });
                    params.push(self.parse_value_param_after_pat(arena, meta, is_ghost, pstart, pat, in_quote));
                }
            } else {
                let pat = self.parse_pat_no_top(arena, in_quote);
                params.push(self.parse_value_param_after_pat(arena, meta, is_ghost, pstart, pat, in_quote));
            }

            is_first = false;
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RParen, "expected `)` after parameter list");
        ParamsAst {
            self_param,
            params,
            span: start.merge(close),
        }
    }

    fn parse_ret_type(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> RetTypeAst with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::LParen) {
            let open_sp = self.bump().span;
            if self.at_named_result_start() {
                let mut names: Vec<ResultNameAst> = Vec::new();
                while !self.at_eof() && !self.at_punct(Punct::RParen)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    let rstart = self.cur_span();
                    let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                    let name = if is_ident_tok(self.peek().kind) {
                        self.bump().span
                    } else {
                        emit_parse_diag("expected-ident", "expected named result identifier", Option::None);
                        self.empty_span_here()
                    };
                    let _ = self.expect_punct(Punct::Colon, "expected `:` after result binder name");
                    let ty = self.parse_type_inner(arena, in_quote);
                    let end = arena.types[ty].span;
                    names.push(ResultNameAst {
                        is_ghost,
                        name,
                        ty,
                        span: rstart.merge(end),
                    });
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                let close = self.expect_punct(Punct::RParen, "expected `)` after named return type");
                RetTypeAst::Named(names, open_sp.merge(close))
            } else if self.at_punct(Punct::RParen) {
                let close = self.bump().span;
                let unit_ty = arena.types.alloc(TypeAst {
                    kind: TypeKind::Tuple(Vec::new()),
                    span: open_sp.merge(close),
                });
                RetTypeAst::Unnamed(unit_ty)
            } else {
                let first = self.parse_type_inner(arena, in_quote);
                if self.eat_punct(Punct::Comma).is_some() {
                    let mut elems: Vec<TypeId> = Vec::new();
                    elems.push(first);
                    while !self.at_eof() && !self.at_punct(Punct::RParen)
                        invariant self.advanced(old(self))
                        decreases self.remaining_steps()
                    {
                        let before_pos = self.pos;
                        elems.push(self.parse_type_inner(arena, in_quote));
                        if self.eat_punct(Punct::Comma).is_none() {
                            break;
                        }
                        if self.pos == before_pos {
                            let _ = self.bump();
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after tuple return type");
                    let tup_ty = arena.types.alloc(TypeAst {
                        kind: TypeKind::Tuple(elems),
                        span: open_sp.merge(close),
                    });
                    RetTypeAst::Unnamed(tup_ty)
                } else {
                    let _ = self.expect_punct(Punct::RParen, "expected `)` after parenthesized return type");
                    RetTypeAst::Unnamed(first)
                }
            }
        } else {
            RetTypeAst::Unnamed(self.parse_type_inner(arena, in_quote))
        }
    }

    fn parse_loan_list_opt(&mut self) -> Option<LoanListAst> with Diag + Alloc
        ensures self.advanced(old(self))
    {
        let from_sp = match self.eat_ctx(ContextKw::From) {
            Option::Some(sp) => sp,
            Option::None => return Option::None,
        };
        if self.peek().kind == TokKind::Label {
            let lsp = self.bump().span;
            return Option::Some(LoanListAst::Label(lsp));
        }
        let mut sources: Vec<LoanSourceAst> = Vec::new();
        let mut end = from_sp;
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let sstart = self.cur_span();
            let deref = self.eat_punct(Punct::Star).is_some();
            if self.at_kw(Keyword::SelfLower) {
                let ssp = self.bump().span;
                end = ssp;
                sources.push(LoanSourceAst {
                    deref,
                    is_self: true,
                    target: ssp,
                    span: sstart.merge(ssp),
                });
            } else if is_ident_tok(self.peek().kind) {
                let isp = self.bump().span;
                end = isp;
                sources.push(LoanSourceAst {
                    deref,
                    is_self: false,
                    target: isp,
                    span: sstart.merge(isp),
                });
            } else {
                emit_parse_diag("expected-loan-source", "expected `'static`, parameter name, or `*param` after `from`", Option::None);
                break;
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
        }
        Option::Some(LoanListAst::Sources(sources, from_sp.merge(end)))
    }

    fn parse_fn_tail_with_vec(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Option<RetTypeAst>, Option<LoanListAst>, Option<RowAst>, Vec<WherePredAst>, Vec<Clause>, bool)
        with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let ret = if self.eat_punct(Punct::Arrow).is_some() {
            Option::Some(self.parse_ret_type(arena, in_quote))
        } else {
            Option::None
        };
        let loans = self.parse_loan_list_opt();
        let row = self.parse_row_opt(arena, in_quote);
        let where_preds = self.parse_where_clause_opt(arena, in_quote);
        let (clauses_vec, clause_order_error) = self.parse_fn_clauses_vec(arena, in_quote);
        (ret, loans, row, where_preds, clauses_vec, clause_order_error)
    }

    // ---- Items --------------------------------------------------------------------------------------

    fn parse_fn_item(
        &mut self,
        arena: &mut AstArena,
        allow_bodiless: bool,
        in_quote: bool,
    ) -> (FnItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Fn, "expected `fn`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);
        let params = self.parse_params(arena, in_quote);
        let (ret, loans, row, where_preds, mut clauses_vec, clause_order_error) =
            self.parse_fn_tail_with_vec(arena, in_quote);
        let (body, end) = if self.at_punct(Punct::LBrace) {
            let blk = self.parse_block_inner(arena, in_quote);
            let sp = arena.blocks[blk].span;
            (Option::Some(blk), sp)
        } else if self.at_punct(Punct::Semi) {
            let semi = self.bump().span;
            (Option::None, semi)
        } else {
            match reattach_bare_block_clause(arena, &mut clauses_vec) {
                Option::Some(blk) => {
                    let sp = arena.blocks[blk].span;
                    (Option::Some(blk), sp)
                }
                Option::None => {
                    if !allow_bodiless {
                        emit_parse_diag("expected-fn-body", "expected `{` function body or `;`", Option::None);
                    } else {
                        emit_parse_diag("expected-token", "expected `{` or `;` after function signature", Option::None);
                    }
                    (Option::None, self.cur_span())
                }
            }
        };
        let tail = FnTail {
            ret,
            loans,
            row,
            where_preds,
            clauses: alloc_clauses(arena, clauses_vec),
            clause_order_error,
        };
        (FnItem { name, generics, params, tail, body }, start.merge(end))
    }

    fn parse_asm_fn_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (AsmFnItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.bump().span;
        let _ = self.expect_kw(Keyword::Fn, "expected `fn` after `asm`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let params = self.parse_params(arena, in_quote);
        let (ret, loans, row, where_preds, clauses_vec, clause_order_error) =
            self.parse_fn_tail_with_vec(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open `asm fn` template block");
        let mut templates: Vec<Span> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let tok = self.peek();
            match tok.kind {
                TokKind::Str | TokKind::RawStr(_) => {
                    let _ = self.bump();
                    templates.push(tok.span);
                }
                _ => {
                    emit_parse_diag("expected-asm-template", "expected string literal inside `asm fn` body", Option::None);
                    let _ = self.bump();
                }
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `asm fn` body");
        let tail = FnTail {
            ret,
            loans,
            row,
            where_preds,
            clauses: alloc_clauses(arena, clauses_vec),
            clause_order_error,
        };
        (AsmFnItem { name, params, tail, templates }, start.merge(close))
    }

    fn parse_law_item(
        &mut self,
        arena: &mut AstArena,
        in_impl: bool,
        in_quote: bool,
    ) -> (LawItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Law, "expected `law`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);

        // LL(2) check for `ImplLaw` inside `impl` blocks.
        let is_impl_law_head = in_impl
            && generics.is_empty()
            && self.at_punct(Punct::LParen)
            && (match self.peek2().kind {
                TokKind::Punct(Punct::RParen) => true,
                TokKind::Ident(_) | TokKind::RawIdent => true,
                _ => false,
            });
        if is_impl_law_head {
            let open_sp = self.bump().span;
            let looks_like_impl_law = (self.at_punct(Punct::RParen)
                && (self.peek2().kind == TokKind::Kw(Keyword::By)
                    || self.peek2().kind == TokKind::Punct(Punct::LBrace)))
                || (is_ident_tok(self.peek().kind)
                    && (self.peek2().kind == TokKind::Punct(Punct::Comma)
                        || self.peek2().kind == TokKind::Punct(Punct::RParen)));
            if looks_like_impl_law {
                let mut vparams: Vec<ValueParamAst> = Vec::new();
                while !self.at_eof() && !self.at_punct(Punct::RParen)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    let id_sp = if is_ident_tok(self.peek().kind) {
                        self.bump().span
                    } else {
                        emit_parse_diag("expected-ident", "expected parameter name in `impl` law", Option::None);
                        self.empty_span_here()
                    };
                    let pat = arena.pats.alloc(Pat {
                        kind: PatKind::Ident { is_mut: false, name: id_sp, subpat: Option::None },
                        span: id_sp,
                    });
                    let ty = arena.types.alloc(TypeAst { kind: TypeKind::Infer, span: id_sp });
                    vparams.push(ValueParamAst {
                        meta: empty_meta_header(),
                        is_ghost: false,
                        pat,
                        ty,
                        span: id_sp,
                    });
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                let close = self.expect_punct(Punct::RParen, "expected `)` after `impl` law parameters");
                let params = ParamsAst {
                    self_param: Option::None,
                    params: vparams,
                    span: open_sp.merge(close),
                };
                let (mut clauses_vec, _) = self.parse_fn_clauses_vec(arena, in_quote);
                let (body, end) = if self.eat_kw(Keyword::By).is_some() {
                    let cj = self.parse_call_j_inner(arena, in_quote);
                    let semi = self.expect_punct(Punct::Semi, "expected `;` after `by` proof justification");
                    (LawBody::ByCall(cj), semi)
                } else if self.at_punct(Punct::LBrace) {
                    let blk = self.parse_block_inner(arena, in_quote);
                    let sp = arena.blocks[blk].span;
                    (LawBody::Block(blk), sp)
                } else if self.at_punct(Punct::Semi) {
                    let semi = self.bump().span;
                    (LawBody::None, semi)
                } else {
                    match reattach_bare_block_clause(arena, &mut clauses_vec) {
                        Option::Some(blk) => {
                            let sp = arena.blocks[blk].span;
                            (LawBody::Block(blk), sp)
                        }
                        Option::None => {
                            emit_parse_diag("expected-law-body", "expected `by <CallJ>;` or `{ .. }` proof block", Option::None);
                            (LawBody::None, self.cur_span())
                        }
                    }
                };
                return (
                    LawItem {
                        name,
                        generics,
                        params,
                        row: Option::None,
                        where_preds: Vec::new(),
                        clauses: alloc_clauses(arena, clauses_vec),
                        body,
                        is_impl_law: true,
                    },
                    start.merge(end),
                );
            } else {
                // Ordinary typed `LawItem` inside `impl` starting right after already-consumed `(`
                let mut vparams: Vec<ValueParamAst> = Vec::new();
                while !self.at_eof() && !self.at_punct(Punct::RParen)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    let meta = self.parse_unread_meta(arena, in_quote);
                    let pstart = self.cur_span();
                    let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                    let pat = self.parse_pat_no_top(arena, in_quote);
                    vparams.push(self.parse_value_param_after_pat(arena, meta, is_ghost, pstart, pat, in_quote));
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                let close = self.expect_punct(Punct::RParen, "expected `)` after law parameters");
                let params = ParamsAst {
                    self_param: Option::None,
                    params: vparams,
                    span: open_sp.merge(close),
                };
                return self.finish_law_item(arena, start, name, generics, params, false, in_quote);
            }
        }

        let params = self.parse_params(arena, in_quote);
        self.finish_law_item(arena, start, name, generics, params, false, in_quote)
    }

    fn finish_law_item(
        &mut self,
        arena: &mut AstArena,
        start: Span,
        name: DeclIdent,
        generics: Vec<GenericParamAst>,
        params: ParamsAst,
        is_impl_law: bool,
        in_quote: bool,
    ) -> (LawItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let row = self.parse_row_opt(arena, in_quote);
        let where_preds = self.parse_where_clause_opt(arena, in_quote);
        let (mut clauses_vec, _) = self.parse_fn_clauses_vec(arena, in_quote);
        let (body, end) = if self.eat_kw(Keyword::By).is_some() {
            let cj = self.parse_call_j_inner(arena, in_quote);
            let semi = self.expect_punct(Punct::Semi, "expected `;` after `by` proof justification");
            (LawBody::ByCall(cj), semi)
        } else if self.at_punct(Punct::LBrace) {
            let blk = self.parse_block_inner(arena, in_quote);
            let sp = arena.blocks[blk].span;
            (LawBody::Block(blk), sp)
        } else if self.at_punct(Punct::Semi) {
            let semi = self.bump().span;
            (LawBody::None, semi)
        } else {
            match reattach_bare_block_clause(arena, &mut clauses_vec) {
                Option::Some(blk) => {
                    let sp = arena.blocks[blk].span;
                    (LawBody::Block(blk), sp)
                }
                Option::None => {
                    emit_parse_diag("expected-law-body", "expected `;` or `{ .. }` proof block for `law`", Option::None);
                    (LawBody::None, self.cur_span())
                }
            }
        };
        (
            LawItem {
                name,
                generics,
                params,
                row,
                where_preds,
                clauses: alloc_clauses(arena, clauses_vec),
                body,
                is_impl_law,
            },
            start.merge(end),
        )
    }

    fn parse_field_decls(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<FieldDeclAst>, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LBrace, "expected `{` to open record fields");
        let mut fields: Vec<FieldDeclAst> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            if in_quote && self.at_punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                fields.push(FieldDeclAst::Splice(spl));
            } else {
                let meta = self.parse_unread_meta(arena, in_quote);
                let fstart = self.cur_span();
                let vis = self.parse_vis();
                let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                let (name, _) = self.parse_decl_ident(arena, in_quote);
                let _ = self.expect_punct(Punct::Colon, "expected `:` after field name");
                let ty = self.parse_type_inner(arena, in_quote);
                let end = arena.types[ty].span;
                fields.push(FieldDeclAst::Field {
                    meta,
                    vis,
                    is_ghost,
                    name,
                    ty,
                    span: fstart.merge(end),
                });
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close record fields");
        (fields, start.merge(close))
    }

    fn parse_tuple_fields(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<TupleFieldAst>, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LParen, "expected `(` to open tuple fields");
        let mut fields: Vec<TupleFieldAst> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_unread_meta(arena, in_quote);
            let fstart = self.cur_span();
            let vis = self.parse_vis();
            // LL(2) rule: `ghost` + `fn` is the type `ghost fn(..)`, not a field marker.
            let is_ghost = if self.at_kw(Keyword::Ghost) && self.peek2().kind != TokKind::Kw(Keyword::Fn) {
                let _ = self.bump();
                true
            } else {
                false
            };
            let ty = self.parse_type_inner(arena, in_quote);
            let end = arena.types[ty].span;
            fields.push(TupleFieldAst {
                meta,
                vis,
                is_ghost,
                ty,
                span: fstart.merge(end),
            });
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RParen, "expected `)` to close tuple fields");
        (fields, start.merge(close))
    }

    fn parse_struct_invariants(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<StructInvAst>, Option<Span>) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mut invs: Vec<StructInvAst> = Vec::new();
        let mut last_end: Option<Span> = Option::None;
        while self.at_ctx(ContextKw::Invariant)
            && (self.peek2().kind == TokKind::Punct(Punct::LBrace) || is_ident_tok(self.peek2().kind))
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let start = self.bump().span;
            let label = if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Colon) {
                let lsp = self.bump().span;
                let _ = self.bump();
                Option::Some(lsp)
            } else {
                Option::None
            };
            let body = self.parse_block_inner(arena, in_quote);
            let end = arena.blocks[body].span;
            last_end = Option::Some(end);
            invs.push(StructInvAst {
                label,
                body,
                span: start.merge(end),
            });
        }
        (invs, last_end)
    }

    fn parse_struct_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (StructItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Struct, "expected `struct`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);
        if self.at_punct(Punct::LParen) {
            let (fields, fsp) = self.parse_tuple_fields(arena, in_quote);
            let where_preds = self.parse_where_clause_opt(arena, in_quote);
            let (invariants, inv_end) = self.parse_struct_invariants(arena, in_quote);
            let end = match inv_end {
                Option::Some(sp) => sp,
                Option::None => {
                    let semi = self.expect_punct(Punct::Semi, "expected `;` or `invariant { .. }` after tuple struct");
                    fsp.merge(semi)
                }
            };
            (
                StructItem {
                    name,
                    generics,
                    where_preds,
                    body: StructBodyAst::Tuple(fields),
                    invariants,
                },
                start.merge(end),
            )
        } else {
            let where_preds = self.parse_where_clause_opt(arena, in_quote);
            if self.at_punct(Punct::LBrace) {
                let (fields, fsp) = self.parse_field_decls(arena, in_quote);
                let (invariants, inv_end) = self.parse_struct_invariants(arena, in_quote);
                let end = match inv_end {
                    Option::Some(sp) => sp,
                    Option::None => fsp,
                };
                (
                    StructItem {
                        name,
                        generics,
                        where_preds,
                        body: StructBodyAst::Record(fields),
                        invariants,
                    },
                    start.merge(end),
                )
            } else {
                let semi = self.expect_punct(Punct::Semi, "expected `{`, `(`, or `;` in `struct` declaration");
                (
                    StructItem {
                        name,
                        generics,
                        where_preds,
                        body: StructBodyAst::Unit,
                        invariants: Vec::new(),
                    },
                    start.merge(semi),
                )
            }
        }
    }

    /// The rest of `ghost enum NAME(params) -> Prop { rule(..) requires .. ensures NAME(..), .. }`
    /// after the name, an indexed family of propositions. Returns the bodiless `ghost fn NAME`, and
    /// leaves in `arena.family_items` an empty `enum NAME`, so that `NAME::rule` is a path, and
    /// `impl NAME` with one law per rule.
    fn parse_family(
        &mut self,
        arena: &mut AstArena,
        mods: &ItemMods,
        start: Span,
        name: DeclIdent,
        name_sp: Span,
        in_quote: bool,
    ) -> (ItemKind, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let params = self.parse_params(arena, in_quote);
        let _ = self.expect_punct(Punct::Arrow, "expected `-> Prop` after the parameters of a family");
        let ret = self.parse_ret_type(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open the rules of a family");
        let mut rules: Vec<ImplMember> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_member_meta(arena, in_quote);
            let rstart = self.cur_span();
            let (rname, rsp) = self.parse_decl_ident(arena, in_quote);
            let rparams = self.parse_params(arena, in_quote);
            let mut end = rparams.span;
            let (clauses, _) = self.parse_fn_clauses_vec(arena, in_quote);
            if clauses.len() > 0usize {
                end = clauses[clauses.len() - 1usize].span;
            }
            let body = arena.blocks.alloc(Block { stmts: IdRange::empty(), tail: Option::None, span: rsp });
            let rule = LawItem {
                name: rname,
                generics: Vec::new(),
                params: rparams,
                row: Option::None,
                where_preds: Vec::new(),
                clauses: alloc_clauses(arena, clauses),
                body: LawBody::Block(body),
                is_impl_law: false,
            };
            rules.push(ImplMember {
                meta,
                mods: family_member_mods(mods, rsp),
                kind: ImplMemberKind::Law(rule),
                span: rstart.merge(end),
            });
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close the rules of a family");
        let span = start.merge(close);
        let self_ty = arena.types.alloc(TypeAst {
            kind: TypeKind::Path {
                path: TypePathAst {
                    segs: one_seg(GenericPathSeg { kind: PathSegKind::Ident(name_sp), args: Option::None, span: name_sp }),
                    span: name_sp,
                },
                index_expr: Option::None,
            },
            span: name_sp,
        });
        let imp = ImplItem { generics: Vec::new(), trait_ty: Option::None, self_ty, where_preds: Vec::new(), members: rules };
        arena.family_items.push(Item { meta: empty_meta_header(), mods: family_member_mods(mods, name_sp), kind: ItemKind::Impl(imp), span });
        let empty = EnumItem { name, generics: Vec::new(), where_preds: Vec::new(), variants: Vec::new() };
        arena.family_items.push(Item { meta: empty_meta_header(), mods: family_member_mods(mods, name_sp), kind: ItemKind::Enum(empty), span });
        let tail = FnTail {
            ret: Option::Some(ret),
            loans: Option::None,
            row: Option::None,
            where_preds: Vec::new(),
            clauses: IdRange::empty(),
            clause_order_error: false,
        };
        (ItemKind::Fn(FnItem { name, generics: Vec::new(), params, tail, body: Option::None }), span)
    }

    fn parse_enum_rest(
        &mut self,
        arena: &mut AstArena,
        start: Span,
        name: DeclIdent,
        in_quote: bool,
    ) -> (EnumItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let generics = self.parse_generics_opt(arena, in_quote);
        let where_preds = self.parse_where_clause_opt(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open `enum` body");
        let mut variants: Vec<VariantAst> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_unread_meta(arena, in_quote);
            let vstart = self.cur_span();
            let (vname, vsp) = self.parse_decl_ident(arena, in_quote);
            let (vbody, mut vend) = if self.at_punct(Punct::LBrace) {
                let (fs, fsp) = self.parse_field_decls(arena, in_quote);
                (StructBodyAst::Record(fs), fsp)
            } else if self.at_punct(Punct::LParen) {
                let (fs, fsp) = self.parse_tuple_fields(arena, in_quote);
                (StructBodyAst::Tuple(fs), fsp)
            } else {
                (StructBodyAst::Unit, vsp)
            };
            let discr = if self.eat_punct(Punct::Eq).is_some() {
                let e = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                vend = arena.exprs[e].span;
                Option::Some(e)
            } else {
                Option::None
            };
            variants.push(VariantAst {
                meta,
                name: vname,
                body: vbody,
                discr,
                span: vstart.merge(vend),
            });
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `enum` body");
        (EnumItem { name, generics, where_preds, variants }, start.merge(close))
    }

    fn parse_type_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (TypeItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Type, "expected `type`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);
        let aliased = if self.eat_punct(Punct::Eq).is_some() {
            Option::Some(self.parse_type_inner(arena, in_quote))
        } else {
            Option::None
        };
        let semi = self.expect_punct(Punct::Semi, "expected `;` after `type` declaration");
        (TypeItem { name, generics, aliased }, start.merge(semi))
    }

    fn parse_trait_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (TraitItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Trait, "expected `trait`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);
        let supertraits = if self.eat_punct(Punct::Colon).is_some() {
            self.parse_bounds(arena, in_quote)
        } else {
            Vec::new()
        };
        let where_preds = self.parse_where_clause_opt(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open `trait` body");
        let mut members: Vec<TraitMember> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_member_meta(arena, in_quote);
            let mstart = self.cur_span();
            let mods = self.parse_item_mods();
            if self.at_kw(Keyword::Fn) {
                let (func, fsp) = self.parse_fn_item(arena, true, in_quote);
                members.push(TraitMember {
                    meta,
                    mods,
                    kind: TraitMemberKind::Fn(func),
                    span: mstart.merge(fsp),
                });
            } else if self.at_kw(Keyword::Law) {
                let (law_item, lsp) = self.parse_law_item(arena, false, in_quote);
                members.push(TraitMember {
                    meta,
                    mods,
                    kind: TraitMemberKind::Law(law_item),
                    span: mstart.merge(lsp),
                });
            } else if self.at_kw(Keyword::Type) {
                let _ = self.bump();
                let (aname, _) = self.parse_decl_ident(arena, in_quote);
                let bounds = if self.eat_punct(Punct::Colon).is_some() {
                    self.parse_bounds(arena, in_quote)
                } else {
                    Vec::new()
                };
                let default_ty = if self.eat_punct(Punct::Eq).is_some() {
                    Option::Some(self.parse_type_inner(arena, in_quote))
                } else {
                    Option::None
                };
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated type");
                members.push(TraitMember {
                    meta,
                    mods,
                    kind: TraitMemberKind::AssocType { name: aname, bounds, default_ty },
                    span: mstart.merge(semi),
                });
            } else if self.at_kw(Keyword::Const) {
                let _ = self.bump();
                let (cname, _) = self.parse_decl_ident(arena, in_quote);
                let _ = self.expect_punct(Punct::Colon, "expected `:` in associated const");
                let ty = self.parse_type_inner(arena, in_quote);
                let default_val = if self.eat_punct(Punct::Eq).is_some() {
                    Option::Some(self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote)))
                } else {
                    Option::None
                };
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated const");
                members.push(TraitMember {
                    meta,
                    mods,
                    kind: TraitMemberKind::AssocConst { name: cname, ty, default_val },
                    span: mstart.merge(semi),
                });
            } else if self.at_kw(Keyword::Effect) {
                let _ = self.bump();
                let (ename, _) = self.parse_decl_ident(arena, in_quote);
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated effect");
                members.push(TraitMember {
                    meta,
                    mods,
                    kind: TraitMemberKind::AssocEffect { name: ename },
                    span: mstart.merge(semi),
                });
            } else {
                emit_parse_diag("expected-trait-member", "expected `fn`, `law`, `type`, `const`, or `effect` inside `trait`", Option::None);
                let _ = self.bump();
            }
            if self.pos == before_pos && !self.at_eof() {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `trait` body");
        (
            TraitItem { name, generics, supertraits, where_preds, members },
            start.merge(close),
        )
    }

    fn parse_impl_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ImplItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Impl, "expected `impl`");
        // `impl` followed by `<` ALWAYS opens `Generics`.
        let generics = self.parse_generics_opt(arena, in_quote);
        let first_ty = self.parse_type_inner(arena, in_quote);
        let (trait_ty, self_ty) = if self.eat_kw(Keyword::For).is_some() {
            let st = self.parse_type_inner(arena, in_quote);
            (Option::Some(first_ty), st)
        } else {
            (Option::None, first_ty)
        };
        let where_preds = self.parse_where_clause_opt(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open `impl` body");
        let mut members: Vec<ImplMember> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_member_meta(arena, in_quote);
            let mstart = self.cur_span();
            let mods = self.parse_item_mods();
            if self.at_kw(Keyword::Fn) {
                let (func, fsp) = self.parse_fn_item(arena, false, in_quote);
                members.push(ImplMember {
                    meta,
                    mods,
                    kind: ImplMemberKind::Fn(func),
                    span: mstart.merge(fsp),
                });
            } else if self.at_kw(Keyword::Law) {
                let (law_item, lsp) = self.parse_law_item(arena, true, in_quote);
                members.push(ImplMember {
                    meta,
                    mods,
                    kind: ImplMemberKind::Law(law_item),
                    span: mstart.merge(lsp),
                });
            } else if self.at_kw(Keyword::Type) {
                let _ = self.bump();
                let (aname, _) = self.parse_decl_ident(arena, in_quote);
                let _ = self.expect_punct(Punct::Eq, "expected `=` in associated type definition");
                let ty = self.parse_type_inner(arena, in_quote);
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated type definition");
                members.push(ImplMember {
                    meta,
                    mods,
                    kind: ImplMemberKind::AssocTyDef { name: aname, ty },
                    span: mstart.merge(semi),
                });
            } else if self.at_kw(Keyword::Const) {
                let _ = self.bump();
                let (cname, _) = self.parse_decl_ident(arena, in_quote);
                let _ = self.expect_punct(Punct::Colon, "expected `:` in associated const definition");
                let ty = self.parse_type_inner(arena, in_quote);
                let _ = self.expect_punct(Punct::Eq, "expected `=` in associated const definition");
                let value = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated const definition");
                members.push(ImplMember {
                    meta,
                    mods,
                    kind: ImplMemberKind::AssocConstDef { name: cname, ty, value },
                    span: mstart.merge(semi),
                });
            } else if self.at_kw(Keyword::Effect) {
                let _ = self.bump();
                let (ename, _) = self.parse_decl_ident(arena, in_quote);
                let _ = self.expect_punct(Punct::Eq, "expected `=` in associated effect definition");
                let (effects, explicit_empty, _) = self.parse_effect_list(arena, in_quote);
                let semi = self.expect_punct(Punct::Semi, "expected `;` after associated effect definition");
                members.push(ImplMember {
                    meta,
                    mods,
                    kind: ImplMemberKind::AssocEffDef { name: ename, effects, explicit_empty },
                    span: mstart.merge(semi),
                });
            } else {
                emit_parse_diag("expected-impl-member", "expected `fn`, `law`, `type`, `const`, or `effect` inside `impl`", Option::None);
                let _ = self.bump();
            }
            if self.pos == before_pos && !self.at_eof() {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `impl` body");
        (
            ImplItem { generics, trait_ty, self_ty, where_preds, members },
            start.merge(close),
        )
    }

    fn parse_effect_item_or_alias(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ItemKind, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Effect, "expected `effect`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let generics = self.parse_generics_opt(arena, in_quote);
        if self.eat_punct(Punct::Eq).is_some() {
            let (effects, explicit_empty, _) = self.parse_effect_list(arena, in_quote);
            let semi = self.expect_punct(Punct::Semi, "expected `;` after `effect` alias");
            return (
                ItemKind::EffectAlias(EffectAliasItem { name, generics, effects, explicit_empty }),
                start.merge(semi),
            );
        }
        let _ = self.expect_punct(Punct::LBrace, "expected `{` or `=` after `effect` name");
        let mut members: Vec<EffectMember> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let meta = self.parse_member_meta(arena, in_quote);
            let mstart = self.cur_span();
            let vis = self.parse_vis();
            if self.at_ctx(ContextKw::Open) || self.at_kw(Keyword::Ghost) {
                let open_mod = self.parse_open_mod();
                let _ = self.expect_kw(Keyword::Ghost, "expected `ghost fn` helper inside `effect`");
                let (func, fsp) = self.parse_fn_item(arena, false, in_quote);
                members.push(EffectMember {
                    meta,
                    kind: EffectMemberKind::GhostFn { vis, open_mod, func },
                    span: mstart.merge(fsp),
                });
            } else if self.at_ctx(ContextKw::Ctl) || self.at_kw(Keyword::Fn) {
                let is_ctl = self.eat_ctx(ContextKw::Ctl).is_some();
                let _ = self.expect_kw(Keyword::Fn, "expected `fn` in effect operation");
                let (op_name, _) = self.parse_decl_ident(arena, in_quote);
                let op_generics = self.parse_generics_opt(arena, in_quote);
                let op_params = self.parse_params(arena, in_quote);
                let op_ret = if self.eat_punct(Punct::Arrow).is_some() {
                    Option::Some(self.parse_ret_type(arena, in_quote))
                } else {
                    Option::None
                };
                let (op_clauses_vec, _) = self.parse_fn_clauses_vec(arena, in_quote);
                let semi = self.expect_punct(Punct::Semi, "expected `;` after effect operation declaration");
                let op_sp = mstart.merge(semi);
                members.push(EffectMember {
                    meta,
                    kind: EffectMemberKind::Op(OpDeclAst {
                        vis,
                        is_ctl,
                        name: op_name,
                        generics: op_generics,
                        params: op_params,
                        ret: op_ret,
                        clauses: alloc_clauses(arena, op_clauses_vec),
                        span: op_sp,
                    }),
                    span: op_sp,
                });
            } else {
                emit_parse_diag("expected-effect-member", "expected `[ctl] fn` operation or `ghost fn` helper inside `effect`", Option::None);
                let _ = self.bump();
            }
            if self.pos == before_pos && !self.at_eof() {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `effect` body");
        (ItemKind::Effect(EffectItem { name, generics, members }), start.merge(close))
    }

    fn parse_mod_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ModItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Mod, "expected `mod`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        if self.eat_punct(Punct::LBrace).is_some() {
            let (inner_docs, inner_attrs) = self.parse_inner_meta(arena, in_quote);
            let mut local_items: Vec<Item> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RBrace)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                let before_pending = self.pending;
                if let Option::Some(item) = self.parse_item_val(arena, false, in_quote) {
                    local_items.push(item);
                }
                take_family_items(arena, &mut local_items);
                if self.pos == before_pos && self.pending == before_pending && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                    let _ = self.bump();
                }
            }
            let close = self.expect_punct(Punct::RBrace, "expected `}` to close inline `mod`");
            let body = InlineModBody {
                inner_docs,
                inner_attrs,
                items: alloc_items(arena, local_items),
            };
            (ModItem { name, inline_body: Option::Some(body) }, start.merge(close))
        } else {
            let semi = self.expect_punct(Punct::Semi, "expected `;` or `{` after `mod` name");
            (ModItem { name, inline_body: Option::None }, start.merge(semi))
        }
    }

    fn parse_use_tree(&mut self) -> UseTree with Diag + Alloc
        ensures self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let prefix = self.parse_use_path();
        let start = prefix.span;
        let mut end = prefix.span;
        let kind = if self.eat_kw(Keyword::As).is_some() {
            let tok = self.peek();
            if tok.kind == TokKind::Punct(Punct::Underscore) {
                let _ = self.bump();
                end = tok.span;
                UseTreeKind::Alias { alias: tok.span, is_underscore: true }
            } else if is_ident_tok(tok.kind) {
                let _ = self.bump();
                end = tok.span;
                UseTreeKind::Alias { alias: tok.span, is_underscore: false }
            } else {
                emit_parse_diag("expected-ident", "expected identifier or `_` after `as` in `use`", Option::None);
                UseTreeKind::Simple
            }
        } else if self.eat_punct(Punct::ColonColon).is_some() {
            if self.at_punct(Punct::Star) {
                end = self.bump().span;
                UseTreeKind::Glob
            } else if self.eat_punct(Punct::LBrace).is_some() {
                let mut group: Vec<UseTree> = Vec::new();
                while !self.at_eof() && !self.at_punct(Punct::RBrace)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let before_pos = self.pos;
                    group.push(self.parse_use_tree());
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == before_pos {
                        let _ = self.bump();
                    }
                }
                end = self.expect_punct(Punct::RBrace, "expected `}` to close `use` group");
                UseTreeKind::Group(group)
            } else {
                emit_parse_diag("expected-use-tree", "expected `*` or `{ .. }` after `::` in `use`", Option::None);
                UseTreeKind::Simple
            }
        } else {
            UseTreeKind::Simple
        };
        UseTree {
            prefix,
            kind,
            span: start.merge(end),
        }
    }

    fn parse_const_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ConstItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Const, "expected `const`");
        let (name, _) = self.parse_decl_ident(arena, in_quote);
        let _ = self.expect_punct(Punct::Colon, "expected `:` in `const` declaration");
        let ty = self.parse_type_inner(arena, in_quote);
        let _ = self.expect_punct(Punct::Eq, "expected `=` in `const` declaration");
        let value = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
        let semi = self.expect_punct(Punct::Semi, "expected `;` after `const` declaration");
        (ConstItem { name, ty, value }, start.merge(semi))
    }

    fn parse_comptime_item(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ComptimeItem, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.bump().span;
        let callee = self.parse_expr_path(arena, in_quote);
        let _ = self.expect_punct(Punct::LParen, "expected `(` in `comptime` item call");
        let mut args: Vec<ExprId> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            args.push(self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote)));
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let _ = self.expect_punct(Punct::RParen, "expected `)` in `comptime` item call");
        let semi = self.expect_punct(Punct::Semi, "expected `;` after `comptime` item");
        (ComptimeItem { callee, args }, start.merge(semi))
    }

    /// One item with its meta header; `Option::None` when its `cfg` removes it.
    fn parse_item_val(
        &mut self,
        arena: &mut AstArena,
        is_local: bool,
        in_quote: bool,
    ) -> Option<Item> with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        self.enter_nesting(start);
        let meta = self.parse_meta_header(arena, in_quote);
        if self.cfg_keeps(arena, meta.attrs) {
            let (mods, kind, span) = self.parse_item_rest(arena, is_local, in_quote);
            self.leave_nesting();
            return Option::Some(Item { meta, mods, kind, span });
        }
        // Removed: parsed into a throwaway arena, so syntax errors are still found and no later
        // pass sees any part of it.
        let mut scratch = AstArena::new();
        let (_, kind, span) = self.parse_item_rest(&mut scratch, is_local, in_quote);
        self.leave_nesting();
        if let ItemKind::Mod(m) = &kind {
            if m.inline_body.is_none() {
                arena.refuse_meta(span, "misplaced-attribute", "`cfg` cannot remove a module in its own file; put `#[cfg(..)]` on the items in the file");
            }
        }
        Option::None
    }

    fn parse_item_rest(
        &mut self,
        arena: &mut AstArena,
        is_local: bool,
        in_quote: bool,
    ) -> (ItemMods, ItemKind, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let item_start = self.cur_span();
        if in_quote && self.at_punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            return (empty_item_mods(self.empty_span_here()), ItemKind::Splice(spl), item_start.merge(sp));
        }
        let mut mods = self.parse_item_mods();
        let (kind, body_sp) = if self.at_kw(Keyword::Fn) {
            let (f, sp) = self.parse_fn_item(arena, !is_local, in_quote);
            (ItemKind::Fn(f), sp)
        } else if self.at_ctx(ContextKw::Asm) && self.peek2().kind == TokKind::Kw(Keyword::Fn) {
            let (af, sp) = self.parse_asm_fn_item(arena, in_quote);
            (ItemKind::AsmFn(af), sp)
        } else if self.at_kw(Keyword::Law) {
            let (l, sp) = self.parse_law_item(arena, false, in_quote);
            (ItemKind::Law(l), sp)
        } else if self.at_kw(Keyword::Struct) {
            let (s, sp) = self.parse_struct_item(arena, in_quote);
            (ItemKind::Struct(s), sp)
        } else if self.at_kw(Keyword::Enum) {
            let estart = self.expect_kw(Keyword::Enum, "expected `enum`");
            let (name, name_sp) = self.parse_decl_ident(arena, in_quote);
            if self.at_punct(Punct::LParen) {
                if is_local {
                    emit_parse_diag("local-family", "a family of propositions is declared at module level", Option::None);
                }
                mods.family = true;
                self.parse_family(arena, &mods, estart, name, name_sp, in_quote)
            } else {
                let (e, sp) = self.parse_enum_rest(arena, estart, name, in_quote);
                (ItemKind::Enum(e), sp)
            }
        } else if self.at_kw(Keyword::Type) {
            let (t, sp) = self.parse_type_item(arena, in_quote);
            (ItemKind::TypeAlias(t), sp)
        } else if self.at_kw(Keyword::Trait) {
            let (tr, sp) = self.parse_trait_item(arena, in_quote);
            (ItemKind::Trait(tr), sp)
        } else if self.at_kw(Keyword::Impl) {
            let (im, sp) = self.parse_impl_item(arena, in_quote);
            (ItemKind::Impl(im), sp)
        } else if self.at_kw(Keyword::Effect) {
            self.parse_effect_item_or_alias(arena, in_quote)
        } else if self.at_kw(Keyword::Mod) {
            let (m, sp) = self.parse_mod_item(arena, in_quote);
            (ItemKind::Mod(m), sp)
        } else if self.at_kw(Keyword::Use) {
            let usp = self.bump().span;
            let tree = self.parse_use_tree();
            let semi = self.expect_punct(Punct::Semi, "expected `;` after `use` declaration");
            (ItemKind::Use(tree), usp.merge(semi))
        } else if self.at_kw(Keyword::Const) {
            let (c, sp) = self.parse_const_item(arena, in_quote);
            (ItemKind::Const(c), sp)
        } else if self.at_ctx(ContextKw::Comptime) && is_path_seg_start(self.peek2().kind) {
            let (ct, sp) = self.parse_comptime_item(arena, in_quote);
            (ItemKind::Comptime(ct), sp)
        } else {
            emit_parse_diag("expected-item", "expected item declaration", Option::None);
            let bad = self.bump().span;
            if !is_local {
                self.recover_to_item();
            }
            (ItemKind::Error, bad)
        };
        (mods, kind, item_start.merge(body_sp))
    }

    // ---- Statements & Blocks ------------------------------------------------------------------------

    fn parse_ghost_by(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> GhostBy with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::LBrace) {
            GhostBy::Block(self.parse_block_inner(arena, in_quote))
        } else {
            GhostBy::Call(self.parse_call_j_inner(arena, in_quote))
        }
    }

    fn parse_assert_by(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> AssertBy with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mode = expr_mode_for_quote(in_quote);
        if self.at_punct(Punct::LBrace) {
            AssertBy::Block(self.parse_block_inner(arena, in_quote))
        } else if self.at_kw(Keyword::Calc) {
            let (id, _) = self.parse_calc_expr(arena, mode);
            AssertBy::Calc(id)
        } else if self.at_kw(Keyword::Forall) || self.at_kw(Keyword::Exists) {
            let (id, _) = self.parse_quant_expr(arena, mode);
            AssertBy::Quant(id)
        } else {
            AssertBy::Call(self.parse_call_j_inner(arena, in_quote))
        }
    }

    fn parse_block_inner(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> BlockId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LBrace, "expected `{` to open block");
        self.enter_nesting(start);
        let mut local_stmts: Vec<Stmt> = Vec::new();
        let mut tail: Option<ExprId> = Option::None;
        let mode = expr_mode_for_quote(in_quote);

        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let before_pending = self.pending;

            if self.at_module_only_item_start() {
                emit_parse_diag(
                    "unexpected-module-item",
                    "module-level item encountered inside block; closing unclosed `{`",
                    Option::None,
                );
                break;
            }

            if self.at_punct(Punct::Semi) {
                let sp = self.bump().span;
                local_stmts.push(Stmt { kind: StmtKind::Empty, span: sp });
            } else if self.at_outer_meta_start() || self.at_local_item_start() {
                if let Option::Some(item) = self.parse_item_val(arena, true, in_quote) {
                    let sp = item.span;
                    let item_id = arena.items.alloc(item);
                    local_stmts.push(Stmt { kind: StmtKind::LocalItem(item_id), span: sp });
                }
            } else if self.at_kw(Keyword::Let) {
                let lstart = self.bump().span;
                // In `let ghost = ..` the word is the binding's name, not the ghost marker.
                let after = self.peek2().kind;
                let is_ghost = after != TokKind::Punct(Punct::Eq)
                    && after != TokKind::Punct(Punct::Colon)
                    && self.eat_kw(Keyword::Ghost).is_some();
                let pat = self.parse_pattern_inner(arena, true, in_quote);
                let ty = if self.eat_punct(Punct::Colon).is_some() {
                    Option::Some(self.parse_type_inner(arena, in_quote))
                } else {
                    Option::None
                };
                let _ = self.expect_punct(Punct::Eq, "expected `=` in `let` statement (`let` always initializes in Tactile)");
                let init = self.parse_expr(arena, 0u8, mode);
                let else_block = if self.eat_kw(Keyword::Else).is_some() {
                    Option::Some(self.parse_block_inner(arena, in_quote))
                } else {
                    Option::None
                };
                let semi = self.expect_punct(Punct::Semi, "expected `;` after `let` statement");
                local_stmts.push(Stmt {
                    kind: StmtKind::Let { is_ghost, pat, ty, init, else_block },
                    span: lstart.merge(semi),
                });
            } else if self.at_kw(Keyword::Assert) {
                let astart = self.bump().span;
                let label = if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Colon) {
                    let lsp = self.bump().span;
                    let _ = self.bump();
                    Option::Some(lsp)
                } else {
                    Option::None
                };
                let pred = self.parse_expr(arena, 0u8, mode);
                let by_just = if self.eat_kw(Keyword::By).is_some() {
                    Option::Some(self.parse_assert_by(arena, in_quote))
                } else {
                    Option::None
                };
                let semi = self.expect_punct(Punct::Semi, "expected `;` after `assert` statement");
                local_stmts.push(Stmt {
                    kind: StmtKind::Assert { label, pred, by_just },
                    span: astart.merge(semi),
                });
            } else if self.at_ctx(ContextKw::Defer) && self.peek2().kind == TokKind::Punct(Punct::LBrace) {
                let dstart = self.bump().span;
                let blk = self.parse_block_inner(arena, in_quote);
                let end = arena.blocks[blk].span;
                local_stmts.push(Stmt { kind: StmtKind::Defer(blk), span: dstart.merge(end) });
            } else if self.at_kw(Keyword::Ghost) {
                let gstart = self.bump().span;
                if self.at_block_like_start(mode) {
                    let blk_expr = self.parse_block_like_expr(arena, mode);
                    if !self.at_block_like_continues() {
                        let end = match self.eat_punct(Punct::Semi) {
                            Option::Some(sp) => sp,
                            Option::None => arena.exprs[blk_expr].span,
                        };
                        local_stmts.push(Stmt {
                            kind: StmtKind::GhostBlock(blk_expr),
                            span: gstart.merge(end),
                        });
                    } else {
                        let (expr, _, _, _) = self.finish_expr_after_primary(arena, blk_expr, LitChainState::None, 0u8, mode);
                        match assign_op_from_tok(self.peek().kind) {
                            Option::Some(op) => {
                                let _ = self.bump();
                                let rhs = self.parse_expr(arena, 0u8, mode);
                                let semi = self.expect_punct(Punct::Semi, "expected `;` after `ghost` assignment");
                                local_stmts.push(Stmt {
                                    kind: StmtKind::GhostAssign { lhs: expr, op, rhs },
                                    span: gstart.merge(semi),
                                });
                            }
                            Option::None => {
                                let by_just = if self.eat_kw(Keyword::By).is_some() {
                                    Option::Some(self.parse_ghost_by(arena, in_quote))
                                } else {
                                    Option::None
                                };
                                let semi = self.expect_punct(Punct::Semi, "expected `;` after `ghost` statement");
                                local_stmts.push(Stmt {
                                    kind: StmtKind::GhostExpr { expr, by_just },
                                    span: gstart.merge(semi),
                                });
                            }
                        }
                    }
                } else {
                    let expr = self.parse_expr(arena, 0u8, mode);
                    match assign_op_from_tok(self.peek().kind) {
                        Option::Some(op) => {
                            let _ = self.bump();
                            let rhs = self.parse_expr(arena, 0u8, mode);
                            let semi = self.expect_punct(Punct::Semi, "expected `;` after `ghost` assignment");
                            local_stmts.push(Stmt {
                                kind: StmtKind::GhostAssign { lhs: expr, op, rhs },
                                span: gstart.merge(semi),
                            });
                        }
                        Option::None => {
                            let by_just = if self.eat_kw(Keyword::By).is_some() {
                                Option::Some(self.parse_ghost_by(arena, in_quote))
                            } else {
                                Option::None
                            };
                            let semi = self.expect_punct(Punct::Semi, "expected `;` after `ghost` statement");
                            local_stmts.push(Stmt {
                                kind: StmtKind::GhostExpr { expr, by_just },
                                span: gstart.merge(semi),
                            });
                        }
                    }
                }
            } else if self.at_block_like_start(mode) {
                let blk_expr = self.parse_block_like_expr(arena, mode);
                if !self.at_block_like_continues() {
                    if self.at_punct(Punct::RBrace) {
                        tail = Option::Some(blk_expr);
                        break;
                    }
                    let has_semi = self.eat_punct(Punct::Semi).is_some();
                    let sp = arena.exprs[blk_expr].span;
                    local_stmts.push(Stmt {
                        kind: StmtKind::Expr { expr: blk_expr, has_semi, by_just: Option::None },
                        span: sp,
                    });
                } else {
                    let (expr, _, _, _) = self.finish_expr_after_primary(arena, blk_expr, LitChainState::None, 0u8, mode);
                    let estart = arena.exprs[expr].span;
                    match assign_op_from_tok(self.peek().kind) {
                        Option::Some(op) => {
                            let _ = self.bump();
                            let rhs = self.parse_expr(arena, 0u8, mode);
                            let semi = self.expect_punct(Punct::Semi, "expected `;` after assignment");
                            local_stmts.push(Stmt {
                                kind: StmtKind::Assign { lhs: expr, op, rhs },
                                span: estart.merge(semi),
                            });
                        }
                        Option::None => {
                            if self.at_kw(Keyword::By) {
                                let _ = self.bump();
                                let bj = self.parse_ghost_by(arena, in_quote);
                                let semi = self.expect_punct(Punct::Semi, "expected `;` after proof-block statement");
                                local_stmts.push(Stmt {
                                    kind: StmtKind::Expr { expr, has_semi: true, by_just: Option::Some(bj) },
                                    span: estart.merge(semi),
                                });
                            } else if self.eat_punct(Punct::Semi).is_some() {
                                local_stmts.push(Stmt {
                                    kind: StmtKind::Expr { expr, has_semi: true, by_just: Option::None },
                                    span: estart,
                                });
                            } else if self.at_punct(Punct::RBrace) {
                                tail = Option::Some(expr);
                                break;
                            } else {
                                emit_parse_diag("expected-semi", "expected `;` after expression statement", Option::None);
                                local_stmts.push(Stmt {
                                    kind: StmtKind::Expr { expr, has_semi: false, by_just: Option::None },
                                    span: estart,
                                });
                            }
                        }
                    }
                }
            } else {
                let expr = self.parse_expr(arena, 0u8, mode);
                let estart = arena.exprs[expr].span;
                match assign_op_from_tok(self.peek().kind) {
                    Option::Some(op) => {
                        let _ = self.bump();
                        let rhs = self.parse_expr(arena, 0u8, mode);
                        let semi = self.expect_punct(Punct::Semi, "expected `;` after assignment statement");
                        local_stmts.push(Stmt {
                            kind: StmtKind::Assign { lhs: expr, op, rhs },
                            span: estart.merge(semi),
                        });
                    }
                    Option::None => {
                        if self.at_kw(Keyword::By) {
                            let _ = self.bump();
                            let bj = self.parse_ghost_by(arena, in_quote);
                            let semi = self.expect_punct(Punct::Semi, "expected `;` after `by` statement");
                            local_stmts.push(Stmt {
                                kind: StmtKind::Expr { expr, has_semi: true, by_just: Option::Some(bj) },
                                span: estart.merge(semi),
                            });
                        } else if self.eat_punct(Punct::Semi).is_some() {
                            local_stmts.push(Stmt {
                                kind: StmtKind::Expr { expr, has_semi: true, by_just: Option::None },
                                span: estart,
                            });
                        } else if self.at_punct(Punct::RBrace) {
                            tail = Option::Some(expr);
                            break;
                        } else {
                            emit_parse_diag("expected-semi", "expected `;` or `}` after expression", Option::None);
                            local_stmts.push(Stmt {
                                kind: StmtKind::Expr { expr, has_semi: false, by_just: Option::None },
                                span: estart,
                            });
                        }
                    }
                }
            }

            if self.pos == before_pos && self.pending == before_pending && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                let _ = self.bump();
            }
        }

        let close = self.expect_punct(Punct::RBrace, "expected `}` to close block");
        self.leave_nesting();
        arena.blocks.alloc(Block {
            stmts: alloc_stmts(arena, local_stmts),
            tail,
            span: start.merge(close),
        })
    }

    // ---- Arm Bodies, Conditionals, Loops, Handlers, Quantifiers, Calc, Induction, Quotes ------------

    fn parse_arm_body(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (ArmBody, bool, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let mode = expr_mode_for_quote(in_quote);
        if self.at_block_like_start(mode) {
            let blk = self.parse_block_like_expr(arena, mode);
            if !self.at_block_like_continues() {
                let sp = arena.exprs[blk].span;
                return (ArmBody::Expr(blk), true, sp);
            }
            let (expr, _, _, _) = self.finish_expr_after_primary(arena, blk, LitChainState::None, 0u8, mode);
            let sp = arena.exprs[expr].span;
            match assign_op_from_tok(self.peek().kind) {
                Option::Some(op) => {
                    let _ = self.bump();
                    let rhs = self.parse_expr(arena, 0u8, mode);
                    let end = arena.exprs[rhs].span;
                    (ArmBody::Assign { lhs: expr, op, rhs }, false, sp.merge(end))
                }
                Option::None => (ArmBody::Expr(expr), false, sp),
            }
        } else {
            let expr = self.parse_expr(arena, 0u8, mode);
            let sp = arena.exprs[expr].span;
            match assign_op_from_tok(self.peek().kind) {
                Option::Some(op) => {
                    let _ = self.bump();
                    let rhs = self.parse_expr(arena, 0u8, mode);
                    let end = arena.exprs[rhs].span;
                    (ArmBody::Assign { lhs: expr, op, rhs }, false, sp.merge(end))
                }
                Option::None => (ArmBody::Expr(expr), false, sp),
            }
        }
    }

    fn parse_if_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::If, "expected `if`");
        let cond = self.parse_expr(arena, 0u8, expr_mode_cond(in_quote));
        let then_block = self.parse_block_inner(arena, in_quote);
        let mut end = arena.blocks[then_block].span;
        let else_expr = if self.eat_kw(Keyword::Else).is_some() {
            if self.at_kw(Keyword::If) {
                let elif = self.parse_if_expr(arena, in_quote);
                end = arena.exprs[elif].span;
                Option::Some(elif)
            } else {
                let eblk = self.parse_block_inner(arena, in_quote);
                let bsp = arena.blocks[eblk].span;
                end = bsp;
                let eid = arena.exprs.alloc(Expr { kind: ExprKind::Block(eblk), span: bsp });
                Option::Some(eid)
            }
        } else {
            Option::None
        };
        arena.exprs.alloc(Expr {
            kind: ExprKind::If { cond, then_block, else_expr },
            span: start.merge(end),
        })
    }

    fn parse_match_arm(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (MatchArm, bool) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if in_quote && self.at_punct(Punct::Dollar) {
            let saved = self.pos;
            let spl = self.parse_splice(arena);
            if self.at_punct(Punct::Comma)
                || self.at_punct(Punct::RBrace)
                || self.at_punct(Punct::RParen)
                || self.at_eof()
            {
                return (MatchArm::Splice(spl), false);
            }
            self.pos = saved;
        }
        let meta = self.parse_unread_meta(arena, in_quote);
        let start = self.cur_span();
        let pat = self.parse_pattern_inner(arena, true, in_quote);
        let guard = if self.eat_kw(Keyword::If).is_some() {
            Option::Some(self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote)))
        } else {
            Option::None
        };
        let _ = self.expect_punct(Punct::FatArrow, "expected `=>` in `match` arm");
        let (body, ended_block, end) = self.parse_arm_body(arena, in_quote);
        (
            MatchArm::Arm {
                meta,
                pat,
                guard,
                body,
                span: start.merge(end),
            },
            ended_block,
        )
    }

    fn parse_match_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Match, "expected `match`");
        let scrutinee = self.parse_expr(arena, 0u8, expr_mode_no_struct(in_quote));
        let _ = self.expect_punct(Punct::LBrace, "expected `{` after `match` scrutinee");
        let mut arms: Vec<MatchArm> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let (arm, ended_block) = self.parse_match_arm(arena, in_quote);
            arms.push(arm);
            if self.eat_punct(Punct::Comma).is_none() && !ended_block && !self.at_punct(Punct::RBrace) {
                emit_parse_diag("expected-comma", "expected `,` after `match` arm", Option::None);
            }
            if self.pos == before_pos && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `match`");
        arena.exprs.alloc(Expr {
            kind: ExprKind::Match { scrutinee, arms: alloc_arms(arena, arms) },
            span: start.merge(close),
        })
    }

    fn parse_loop_body_with_recovery(
        &mut self,
        arena: &mut AstArena,
        clauses: &mut Vec<Clause>,
        in_quote: bool,
    ) -> BlockId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::LBrace) {
            self.parse_block_inner(arena, in_quote)
        } else {
            match reattach_bare_block_clause(arena, clauses) {
                Option::Some(blk) => blk,
                Option::None => self.parse_block_inner(arena, in_quote),
            }
        }
    }

    fn parse_loop_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Loop, "expected `loop`");
        let mut clauses = self.parse_loop_clauses_vec(arena, true, in_quote);
        let body = self.parse_loop_body_with_recovery(arena, &mut clauses, in_quote);
        let end = arena.blocks[body].span;
        arena.exprs.alloc(Expr {
            kind: ExprKind::Loop { clauses: alloc_clauses(arena, clauses), body },
            span: start.merge(end),
        })
    }

    fn parse_while_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::While, "expected `while`");
        let cond = self.parse_expr(arena, 0u8, expr_mode_cond(in_quote));
        let mut clauses = self.parse_loop_clauses_vec(arena, true, in_quote);
        let body = self.parse_loop_body_with_recovery(arena, &mut clauses, in_quote);
        let end = arena.blocks[body].span;
        arena.exprs.alloc(Expr {
            kind: ExprKind::While { cond, clauses: alloc_clauses(arena, clauses), body },
            span: start.merge(end),
        })
    }

    fn parse_for_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::For, "expected `for`");
        let pat = self.parse_pat_no_top(arena, in_quote);
        let _ = self.expect_kw(Keyword::In, "expected `in` in `for` loop");
        // LL(2) rule: `IDENT ':'` after `in` names the iterator.
        let iter_name = if is_ident_tok(self.peek().kind) && self.peek2().kind == TokKind::Punct(Punct::Colon) {
            let isp = self.bump().span;
            let _ = self.bump();
            Option::Some(isp)
        } else {
            Option::None
        };
        let iter_expr = self.parse_expr(arena, 0u8, expr_mode_no_struct(in_quote));
        // `decreases` on `for` parses † so `--check` emits its fix-it.
        let mut clauses = self.parse_loop_clauses_vec(arena, true, in_quote);
        let body = self.parse_loop_body_with_recovery(arena, &mut clauses, in_quote);
        let end = arena.blocks[body].span;
        arena.exprs.alloc(Expr {
            kind: ExprKind::For {
                pat,
                iter_name,
                iter_expr,
                clauses: alloc_clauses(arena, clauses),
                body,
            },
            span: start.merge(end),
        })
    }

    fn parse_handle_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Handle, "expected `handle`");
        let scrutinee = self.parse_expr(arena, 0u8, expr_mode_no_struct(in_quote));
        let invs = self.parse_loop_clauses_vec(arena, false, in_quote);
        if self.eat_ctx(ContextKw::With).is_none() {
            emit_parse_diag(
                "expected-with",
                "expected `with` before handler arm block `{ .. }`",
                Option::Some("write `handle <expr> with { E::op(..) => .. }`"),
            );
        }
        let _ = self.expect_punct(Punct::LBrace, "expected `{` after `handle .. with`");
        let mut arms: Vec<HandlerArm> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            if in_quote && self.at_punct(Punct::Dollar) {
                let saved = self.pos;
                let spl = self.parse_splice(arena);
                let ssp = match spl {
                    SpliceAst::Ident(s) => s,
                    SpliceAst::Expr(_, s) => s,
                };
                if self.at_punct(Punct::Comma) || self.at_punct(Punct::RBrace) || self.at_eof() {
                    let mut segs: Vec<GenericPathSeg> = Vec::new();
                    segs.push(GenericPathSeg {
                        kind: PathSegKind::Ident(ssp),
                        args: Option::None,
                        span: ssp,
                    });
                    let op_path = TypePathAst { segs, span: ssp };
                    let body_expr = arena.exprs.alloc(Expr { kind: ExprKind::Splice(spl), span: ssp });
                    arms.push(HandlerArm {
                        meta: MetaHeader {
                            docs: Vec::new(),
                            cost_docs: Vec::new(),
                            attrs: IdRange::empty(),
                        },
                        op_path,
                        params: Vec::new(),
                        body: ArmBody::Expr(body_expr),
                        span: ssp,
                    });
                    let _ = self.eat_punct(Punct::Comma);
                    continue;
                }
                self.pos = saved;
            }
            let meta = self.parse_unread_meta(arena, in_quote);
            let astart = self.cur_span();
            let op_path = self.parse_expr_path(arena, in_quote);
            let _ = self.expect_punct(Punct::LParen, "expected `(` after handler operation path");
            let mut params: Vec<PatId> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RParen)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let p_before = self.pos;
                params.push(self.parse_pat_no_top(arena, in_quote));
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == p_before {
                    let _ = self.bump();
                }
            }
            let _ = self.expect_punct(Punct::RParen, "expected `)` after handler arm parameters");
            let _ = self.expect_punct(Punct::FatArrow, "expected `=>` in handler arm");
            let (body, ended_block, end) = self.parse_arm_body(arena, in_quote);
            arms.push(HandlerArm {
                meta,
                op_path,
                params,
                body,
                span: astart.merge(end),
            });
            if self.eat_punct(Punct::Comma).is_none() && !ended_block && !self.at_punct(Punct::RBrace) {
                emit_parse_diag("expected-comma", "expected `,` after handler arm", Option::None);
            }
            if self.pos == before_pos && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `handle` block");
        arena.exprs.alloc(Expr {
            kind: ExprKind::Handle {
                scrutinee,
                invariants: alloc_clauses(arena, invs),
                arms: alloc_handler_arms(arena, arms),
            },
            span: start.merge(close),
        })
    }

    fn parse_quant_expr(
        &mut self,
        arena: &mut AstArena,
        mode: ExprMode,
    ) -> (ExprId, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let is_forall = self.at_kw(Keyword::Forall);
        let start = self.bump().span;
        let mut binders: Vec<QuantBinder> = Vec::new();
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let bstart = self.cur_span();
            let pat = self.parse_pat_no_top(arena, mode.in_quote);
            if self.eat_kw(Keyword::In).is_some() {
                let domain = self.parse_expr(arena, 0u8, expr_mode_no_struct(mode.in_quote));
                let end = arena.exprs[domain].span;
                binders.push(QuantBinder::Bounded { pat, domain, span: bstart.merge(end) });
            } else if self.eat_punct(Punct::Colon).is_some() {
                let ty = self.parse_type_inner(arena, mode.in_quote);
                let end = arena.types[ty].span;
                binders.push(QuantBinder::Typed { pat, ty, span: bstart.merge(end) });
            } else {
                emit_parse_diag("expected-quant-binder", "expected `in <domain>` or `: <Type>` in quantifier binder", Option::None);
                break;
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
        }
        let body = if self.at_punct(Punct::FatArrow) {
            // Refused form `†`: `forall i in r => p` -> `forall i in r { p }`.
            let arrow_sp = self.bump().span;
            emit_parse_diag(
                "quant-fat-arrow",
                "quantifiers take a `{ .. }` body, not `=>`",
                Option::Some("replace `=> p` with `{ p }`"),
            );
            let e = self.parse_expr(arena, 0u8, mode);
            let esp = arena.exprs[e].span;
            arena.blocks.alloc(Block {
                stmts: IdRange::empty(),
                tail: Option::Some(e),
                span: arrow_sp.merge(esp),
            })
        } else {
            self.parse_block_inner(arena, mode.in_quote)
        };
        let end = arena.blocks[body].span;
        let sp = start.merge(end);
        let id = arena.exprs.alloc(Expr {
            kind: ExprKind::Quant { is_forall, binders, body },
            span: sp,
        });
        (id, sp)
    }

    fn parse_calc_expr(
        &mut self,
        arena: &mut AstArena,
        mode: ExprMode,
    ) -> (ExprId, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_kw(Keyword::Calc, "expected `calc`");
        let _ = self.expect_punct(Punct::LBrace, "expected `{` after `calc`");
        let init_expr = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
        if self.at_kw(Keyword::By) {
            emit_parse_diag(
                "calc-start-term",
                "`calc` start term stands alone before `;` without `by`",
                Option::Some("write `calc { lhs; == rhs by J; }`"),
            );
            let _ = self.bump();
            let _ = self.parse_ghost_by(arena, mode.in_quote);
        }
        let _ = self.expect_punct(Punct::Semi, "expected `;` after `calc` start term");
        let mut steps: Vec<CalcStep> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let sstart = self.cur_span();
            if self.eat_punct(Punct::Dot).is_some() {
                let mtok = self.peek();
                let mspan = if is_member_token(mtok.kind) {
                    self.bump().span
                } else {
                    emit_parse_diag("expected-member", "expected method relation name after `.` in `calc` step", Option::None);
                    self.empty_span_here()
                };
                let _ = self.expect_punct(Punct::LParen, "expected `(` in `calc` method step");
                let rhs = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                let _ = self.expect_punct(Punct::RParen, "expected `)` in `calc` method step");
                let by_just = if self.eat_kw(Keyword::By).is_some() {
                    Option::Some(self.parse_ghost_by(arena, mode.in_quote))
                } else {
                    Option::None
                };
                let semi = self.expect_punct(Punct::Semi, "expected `;` after `calc` step");
                steps.push(CalcStep {
                    rel: CalcRel::Method(mspan),
                    rhs,
                    by_just,
                    span: sstart.merge(semi),
                });
            } else {
                match calc_rel_op_from_tok(self.peek().kind) {
                    Option::Some(rel_op) => {
                        let _ = self.bump();
                        let (lbp, _, _) = bp(rel_op);
                        let rhs = self.parse_expr(arena, lbp, expr_mode_for_quote(mode.in_quote));
                        let by_just = if self.eat_kw(Keyword::By).is_some() {
                            Option::Some(self.parse_ghost_by(arena, mode.in_quote))
                        } else {
                            Option::None
                        };
                        let semi = self.expect_punct(Punct::Semi, "expected `;` after `calc` step");
                        steps.push(CalcStep {
                            rel: CalcRel::Op(rel_op),
                            rhs,
                            by_just,
                            span: sstart.merge(semi),
                        });
                    }
                    Option::None => {
                        emit_parse_diag("expected-calc-step", "expected relation operator (`==`, `<=`, `<`, `==>`, `<==>`) or `.method(..)` in `calc`", Option::None);
                        while !self.at_eof() && !self.at_punct(Punct::Semi) && !self.at_punct(Punct::RBrace)
                            invariant self.advanced(old(self))
                            decreases self.remaining_steps()
                        {
                            let _ = self.bump();
                        }
                        let _ = self.eat_punct(Punct::Semi);
                    }
                }
            }
            if self.pos == before_pos && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `calc`");
        let sp = start.merge(close);
        let id = arena.exprs.alloc(Expr {
            kind: ExprKind::Calc { start: init_expr, steps },
            span: sp,
        });
        (id, sp)
    }

    fn parse_induction_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.bump().span;
        let target = if is_ident_tok(self.peek().kind) {
            self.bump().span
        } else {
            emit_parse_diag("expected-ident", "expected induction target parameter after `induction`", Option::None);
            self.empty_span_here()
        };
        if self.eat_ctx(ContextKw::Using).is_none() {
            emit_parse_diag("expected-using", "expected `using <Principle>` in `induction` expression", Option::None);
        }
        let principle = self.parse_expr_path(arena, in_quote);
        let _ = self.expect_punct(Punct::LBrace, "expected `{` to open `induction` arms");
        let mut arms: Vec<IndArm> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let case_name = if is_ident_tok(self.peek().kind) {
                self.bump().span
            } else {
                emit_parse_diag("expected-ident", "expected case name in `induction` arm", Option::None);
                self.empty_span_here()
            };
            let mut params: Vec<PatId> = Vec::new();
            if self.eat_punct(Punct::LParen).is_some() {
                while !self.at_eof() && !self.at_punct(Punct::RParen)
                    invariant self.advanced(old(self))
                    decreases self.remaining_steps()
                {
                    let p_before = self.pos;
                    params.push(self.parse_pat_no_top(arena, in_quote));
                    if self.eat_punct(Punct::Comma).is_none() {
                        break;
                    }
                    if self.pos == p_before {
                        let _ = self.bump();
                    }
                }
                let _ = self.expect_punct(Punct::RParen, "expected `)` after `induction` case binders");
            }
            let _ = self.expect_punct(Punct::FatArrow, "expected `=>` in `induction` arm");
            let (body, ended_block, end) = self.parse_arm_body(arena, in_quote);
            arms.push(IndArm {
                case_name,
                params,
                body,
                span: case_name.merge(end),
            });
            if self.eat_punct(Punct::Comma).is_none() && !ended_block && !self.at_punct(Punct::RBrace) {
                emit_parse_diag("expected-comma", "expected `,` after `induction` arm", Option::None);
            }
            if self.pos == before_pos && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close `induction`");
        arena.exprs.alloc(Expr {
            kind: ExprKind::Induction {
                target,
                principle,
                arms: alloc_ind_arms(arena, arms),
            },
            span: start.merge(close),
        })
    }

    fn parse_quote_expr(
        &mut self,
        arena: &mut AstArena,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.bump().span;
        if self.eat_punct(Punct::LBrace).is_some() {
            let mut items: Vec<Item> = Vec::new();
            while !self.at_eof() && !self.at_punct(Punct::RBrace)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                let before_pending = self.pending;
                if let Option::Some(item) = self.parse_item_val(arena, false, true) {
                    items.push(item);
                }
                if self.pos == before_pos && self.pending == before_pending && !self.at_eof() && !self.at_punct(Punct::RBrace) {
                    let _ = self.bump();
                }
            }
            let close = self.expect_punct(Punct::RBrace, "expected `}` to close `quote { .. }`");
            arena.exprs.alloc(Expr {
                kind: ExprKind::Quote {
                    kind: QuoteKind::Items,
                    payload: QuotePayload::Items(alloc_items(arena, items)),
                },
                span: start.merge(close),
            })
        } else if self.eat_ctx(ContextKw::Expr).is_some() {
            let _ = self.expect_punct(Punct::LParen, "expected `(` after `quote expr`");
            let e = self.parse_expr(arena, 0u8, expr_mode_for_quote(true));
            let close = self.expect_punct(Punct::RParen, "expected `)` after `quote expr(..)`");
            arena.exprs.alloc(Expr {
                kind: ExprKind::Quote { kind: QuoteKind::Expr, payload: QuotePayload::Expr(e) },
                span: start.merge(close),
            })
        } else if self.eat_kw(Keyword::Type).is_some() {
            let _ = self.expect_punct(Punct::LParen, "expected `(` after `quote type`");
            let ty = self.parse_type_inner(arena, true);
            let close = self.expect_punct(Punct::RParen, "expected `)` after `quote type(..)`");
            arena.exprs.alloc(Expr {
                kind: ExprKind::Quote { kind: QuoteKind::Type, payload: QuotePayload::Type(ty) },
                span: start.merge(close),
            })
        } else if self.eat_ctx(ContextKw::Arm).is_some() {
            let _ = self.expect_punct(Punct::LParen, "expected `(` after `quote arm`");
            let (arm, _) = self.parse_match_arm(arena, true);
            let arm_id = arena.arms.alloc(arm);
            let close = self.expect_punct(Punct::RParen, "expected `)` after `quote arm(..)`");
            arena.exprs.alloc(Expr {
                kind: ExprKind::Quote { kind: QuoteKind::Arm, payload: QuotePayload::Arm(arm_id) },
                span: start.merge(close),
            })
        } else if self.eat_ctx(ContextKw::Pat).is_some() {
            let _ = self.expect_punct(Punct::LParen, "expected `(` after `quote pat`");
            let pat = self.parse_pattern_inner(arena, true, true);
            let close = self.expect_punct(Punct::RParen, "expected `)` after `quote pat(..)`");
            arena.exprs.alloc(Expr {
                kind: ExprKind::Quote { kind: QuoteKind::Pat, payload: QuotePayload::Pat(pat) },
                span: start.merge(close),
            })
        } else {
            emit_parse_diag("expected-quote-kind", "expected `{ .. }`, `expr(..)`, `type(..)`, `arm(..)`, or `pat(..)` after `quote`", Option::None);
            arena.exprs.alloc(Expr { kind: ExprKind::Error, span: start })
        }
    }

    fn parse_labeled_expr(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let label = self.bump().span;
        let _ = self.expect_punct(Punct::Colon, "expected `:` after label");
        let body = if self.at_punct(Punct::LBrace) {
            let blk = self.parse_block_inner(arena, in_quote);
            let sp = arena.blocks[blk].span;
            arena.exprs.alloc(Expr { kind: ExprKind::Block(blk), span: sp })
        } else if self.at_kw(Keyword::Loop) {
            self.parse_loop_expr(arena, in_quote)
        } else if self.at_kw(Keyword::While) {
            self.parse_while_expr(arena, in_quote)
        } else if self.at_kw(Keyword::For) {
            self.parse_for_expr(arena, in_quote)
        } else {
            emit_parse_diag("expected-labeled-target", "expected `{`, `loop`, `while`, or `for` after label", Option::None);
            arena.exprs.alloc(Expr { kind: ExprKind::Error, span: label })
        };
        let end = arena.exprs[body].span;
        arena.exprs.alloc(Expr {
            kind: ExprKind::Labeled { label, body },
            span: label.merge(end),
        })
    }

    fn parse_block_like_expr(
        &mut self,
        arena: &mut AstArena,
        mode: ExprMode,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        if self.at_punct(Punct::LBrace) {
            let blk = self.parse_block_inner(arena, mode.in_quote);
            let sp = arena.blocks[blk].span;
            arena.exprs.alloc(Expr { kind: ExprKind::Block(blk), span: sp })
        } else if self.peek().kind == TokKind::Label && self.peek2().kind == TokKind::Punct(Punct::Colon) {
            self.parse_labeled_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::If) {
            self.parse_if_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::Match) {
            self.parse_match_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::Loop) {
            self.parse_loop_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::While) {
            self.parse_while_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::For) {
            self.parse_for_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::Handle) {
            self.parse_handle_expr(arena, mode.in_quote)
        } else if self.at_kw(Keyword::Calc) {
            let (id, _) = self.parse_calc_expr(arena, mode);
            id
        } else if self.at_ctx(ContextKw::Induction) {
            self.parse_induction_expr(arena, mode.in_quote)
        } else {
            emit_parse_diag("expected-block-expr", "expected block-like expression", Option::None);
            arena.exprs.alloc(Expr { kind: ExprKind::Error, span: self.empty_span_here() })
        }
    }

    fn parse_closure_expr(
        &mut self,
        arena: &mut AstArena,
        mode: ExprMode,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        let is_move = self.eat_kw(Keyword::Move).is_some();
        let mut params: Vec<ClosureParamAst> = Vec::new();
        if self.eat_punct(Punct::OrOr).is_none() {
            let _ = self.expect_punct(Punct::Pipe, "expected `|` to open closure parameters");
            while !self.at_eof() && !self.at_punct(Punct::Pipe)
                invariant self.advanced(old(self))
                decreases self.remaining_steps()
            {
                let before_pos = self.pos;
                let meta = self.parse_unread_meta(arena, mode.in_quote);
                let pstart = self.cur_span();
                let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                let pat = self.parse_pat_no_top(arena, mode.in_quote);
                let mut end = arena.pats[pat].span;
                let ty = if self.eat_punct(Punct::Colon).is_some() {
                    let t = self.parse_type_inner(arena, mode.in_quote);
                    end = arena.types[t].span;
                    Option::Some(t)
                } else {
                    Option::None
                };
                params.push(ClosureParamAst {
                    meta,
                    is_ghost,
                    pat,
                    ty,
                    span: pstart.merge(end),
                });
                if self.eat_punct(Punct::Comma).is_none() {
                    break;
                }
                if self.pos == before_pos {
                    let _ = self.bump();
                }
            }
            let _ = self.expect_punct(Punct::Pipe, "expected `|` to close closure parameters");
        }
        let (body, end) = if self.eat_punct(Punct::Arrow).is_some() {
            let ret = self.parse_ret_type(arena, mode.in_quote);
            let row = self.parse_row_opt(arena, mode.in_quote);
            let (mut clauses_vec, _) = self.parse_fn_clauses_vec(arena, mode.in_quote);
            let blk = self.parse_loop_body_with_recovery(arena, &mut clauses_vec, mode.in_quote);
            let bsp = arena.blocks[blk].span;
            (
                ClosureBody::TypedBlock {
                    ret,
                    row,
                    clauses: alloc_clauses(arena, clauses_vec),
                    body: blk,
                },
                bsp,
            )
        } else {
            let e = self.parse_expr(arena, 0u8, mode);
            let esp = arena.exprs[e].span;
            match assign_op_from_tok(self.peek().kind) {
                Option::Some(op) => {
                    let _ = self.bump();
                    let rhs = self.parse_expr(arena, 0u8, mode);
                    let rsp = arena.exprs[rhs].span;
                    (ClosureBody::Assign { lhs: e, op, rhs }, rsp)
                }
                Option::None => (ClosureBody::Expr(e), esp),
            }
        };
        arena.exprs.alloc(Expr {
            kind: ExprKind::Closure { is_move, params, body },
            span: start.merge(end),
        })
    }

    // ---- Pratt Expression Parser & All 8 Mandatory-Parenthesis Rules --------------------------------

    fn parse_call_args(
        &mut self,
        arena: &mut AstArena,
        in_quote: bool,
    ) -> (Vec<ArgAst>, Span) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.expect_punct(Punct::LParen, "expected `(` in call arguments");
        let mut args: Vec<ArgAst> = Vec::new();
        while !self.at_eof() && !self.at_punct(Punct::RParen)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            let astart = self.cur_span();
            let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
            let expr = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
            let end = arena.exprs[expr].span;
            args.push(ArgAst { is_ghost, expr, span: astart.merge(end) });
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RParen, "expected `)` after call arguments");
        (args, start.merge(close))
    }

    fn parse_struct_lit(
        &mut self,
        arena: &mut AstArena,
        path: TypePathAst,
        in_quote: bool,
    ) -> ExprId with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = path.span;
        let _ = self.expect_punct(Punct::LBrace, "expected `{` in struct literal");
        let mut fields: Vec<FieldInitAst> = Vec::new();
        let mut base: Option<ExprId> = Option::None;
        while !self.at_eof() && !self.at_punct(Punct::RBrace)
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let before_pos = self.pos;
            if self.eat_punct(Punct::DotDot).is_some() {
                let b = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                base = Option::Some(b);
                let _ = self.eat_punct(Punct::Comma);
                break;
            }
            if in_quote && self.at_punct(Punct::Dollar) {
                let spl = self.parse_splice(arena);
                fields.push(FieldInitAst::Splice(spl));
            } else {
                let meta = self.parse_unread_meta(arena, in_quote);
                let fstart = self.cur_span();
                let is_ghost = self.eat_kw(Keyword::Ghost).is_some();
                let ftok = self.peek();
                match ftok.kind {
                    TokKind::Int(lit) => {
                        let _ = self.bump();
                        let tidx = int_lit_to_tuple_index(lit);
                        let _ = self.expect_punct(Punct::Colon, "expected `:` after tuple index in struct literal");
                        let val = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                        let end = arena.exprs[val].span;
                        fields.push(FieldInitAst::Field {
                            meta,
                            is_ghost,
                            name: ftok.span,
                            tuple_index: tidx,
                            value: Option::Some(val),
                            span: fstart.merge(end),
                        });
                    }
                    _ => {
                        let fname = if is_ident_tok(ftok.kind) {
                            self.bump().span
                        } else {
                            emit_parse_diag("expected-ident", "expected field name in struct literal", Option::None);
                            self.empty_span_here()
                        };
                        if self.eat_punct(Punct::Colon).is_some() {
                            let val = self.parse_expr(arena, 0u8, expr_mode_for_quote(in_quote));
                            let end = arena.exprs[val].span;
                            fields.push(FieldInitAst::Field {
                                meta,
                                is_ghost,
                                name: fname,
                                tuple_index: Option::None,
                                value: Option::Some(val),
                                span: fstart.merge(end),
                            });
                        } else {
                            fields.push(FieldInitAst::Field {
                                meta,
                                is_ghost,
                                name: fname,
                                tuple_index: Option::None,
                                value: Option::None,
                                span: fstart.merge(fname),
                            });
                        }
                    }
                }
            }
            if self.eat_punct(Punct::Comma).is_none() {
                break;
            }
            if self.pos == before_pos {
                let _ = self.bump();
            }
        }
        let close = self.expect_punct(Punct::RBrace, "expected `}` to close struct literal");
        arena.exprs.alloc(Expr {
            kind: ExprKind::StructLit { path, fields, base },
            span: start.merge(close),
        })
    }

    fn parse_primary(
        &mut self,
        arena: &mut AstArena,
        mode: ExprMode,
    ) -> (ExprId, LitChainState) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let tok = self.peek();
        let start = tok.span;
        if mode.in_quote && tok.kind == TokKind::Punct(Punct::Dollar) {
            let spl = self.parse_splice(arena);
            let sp = match spl {
                SpliceAst::Ident(s) => s,
                SpliceAst::Expr(_, s) => s,
            };
            if self.at_punct(Punct::ColonColon) {
                let path = self.finish_expr_path_from_first(arena, PathSegKind::Ident(sp), sp, mode.in_quote);
                let psp = path.span;
                if mode.allow_struct_lit && self.at_punct(Punct::LBrace) {
                    return (self.parse_struct_lit(arena, path, mode.in_quote), LitChainState::None);
                }
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Path(path), span: psp });
                return (id, LitChainState::None);
            }
            let id = arena.exprs.alloc(Expr { kind: ExprKind::Splice(spl), span: sp });
            return (id, LitChainState::None);
        }
        if self.at_quote_start(mode) {
            return (self.parse_quote_expr(arena), LitChainState::None);
        }
        if self.at_block_like_start(mode) {
            return (self.parse_block_like_expr(arena, mode), LitChainState::None);
        }
        match tok.kind {
            TokKind::Int(data) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr {
                    kind: ExprKind::Lit(LitAst::Int { neg: false, data }),
                    span: start,
                });
                (id, LitChainState::IntLit)
            }
            TokKind::Char(c) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::Char(c)), span: start });
                (id, LitChainState::None)
            }
            TokKind::Byte(b) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::Byte(b)), span: start });
                (id, LitChainState::None)
            }
            TokKind::Str => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::Str(start)), span: start });
                (id, LitChainState::None)
            }
            TokKind::RawStr(hashes) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr {
                    kind: ExprKind::Lit(LitAst::RawStr { hashes, span: start }),
                    span: start,
                });
                (id, LitChainState::None)
            }
            TokKind::ByteStr => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::ByteStr(start)), span: start });
                (id, LitChainState::None)
            }
            TokKind::FStr(idx) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::FStr(idx)), span: start });
                (id, LitChainState::None)
            }
            TokKind::Kw(Keyword::True) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::Bool(true)), span: start });
                (id, LitChainState::None)
            }
            TokKind::Kw(Keyword::False) => {
                let _ = self.bump();
                let id = arena.exprs.alloc(Expr { kind: ExprKind::Lit(LitAst::Bool(false)), span: start });
                (id, LitChainState::None)
            }
            TokKind::Kw(Keyword::Forall) | TokKind::Kw(Keyword::Exists) => {
                let (id, _) = self.parse_quant_expr(arena, mode);
                (id, LitChainState::None)
            }
            TokKind::Kw(Keyword::Let) => {
                if !mode.in_cond {
                    emit_parse_diag("cond-let-outside-cond", "`let` expressions are only allowed inside `if`/`while` conditions", Option::None);
                }
                let _ = self.bump();
                let pat = self.parse_pattern_inner(arena, true, mode.in_quote);
                let _ = self.expect_punct(Punct::Eq, "expected `=` in `if let` / `while let` condition");
                let scrutinee = self.parse_expr(arena, BP_AND, expr_mode_no_struct(mode.in_quote));
                let end = arena.exprs[scrutinee].span;
                let id = arena.exprs.alloc(Expr {
                    kind: ExprKind::CondLet { pat, scrutinee },
                    span: start.merge(end),
                });
                (id, LitChainState::None)
            }
            TokKind::Punct(Punct::LParen) => {
                let open_sp = self.bump().span;
                if self.at_punct(Punct::RParen) {
                    let close = self.bump().span;
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Tuple(Vec::new()),
                        span: open_sp.merge(close),
                    });
                    return (id, LitChainState::None);
                }
                if self.at_kw(Keyword::Ghost) {
                    let gstart = self.bump().span;
                    let first_e = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                    let fend = arena.exprs[first_e].span;
                    let mut elems: Vec<ArgAst> = Vec::new();
                    elems.push(ArgAst { is_ghost: true, expr: first_e, span: gstart.merge(fend) });
                    if self.eat_punct(Punct::Comma).is_some() {
                        while !self.at_eof() && !self.at_punct(Punct::RParen)
                            invariant self.advanced(old(self))
                            decreases self.remaining_steps()
                        {
                            let before_pos = self.pos;
                            let astart = self.cur_span();
                            let is_g = self.eat_kw(Keyword::Ghost).is_some();
                            let e = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                            let end = arena.exprs[e].span;
                            elems.push(ArgAst { is_ghost: is_g, expr: e, span: astart.merge(end) });
                            if self.eat_punct(Punct::Comma).is_none() {
                                break;
                            }
                            if self.pos == before_pos {
                                let _ = self.bump();
                            }
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after ghost tuple");
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Tuple(elems),
                        span: open_sp.merge(close),
                    });
                    return (id, LitChainState::None);
                }
                let first_e = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                if self.eat_punct(Punct::Comma).is_some() {
                    let mut elems: Vec<ArgAst> = Vec::new();
                    let fsp = arena.exprs[first_e].span;
                    elems.push(ArgAst { is_ghost: false, expr: first_e, span: fsp });
                    while !self.at_eof() && !self.at_punct(Punct::RParen)
                        invariant self.advanced(old(self))
                        decreases self.remaining_steps()
                    {
                        let before_pos = self.pos;
                        let astart = self.cur_span();
                        let is_g = self.eat_kw(Keyword::Ghost).is_some();
                        let e = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                        let end = arena.exprs[e].span;
                        elems.push(ArgAst { is_ghost: is_g, expr: e, span: astart.merge(end) });
                        if self.eat_punct(Punct::Comma).is_none() {
                            break;
                        }
                        if self.pos == before_pos {
                            let _ = self.bump();
                        }
                    }
                    let close = self.expect_punct(Punct::RParen, "expected `)` after tuple expression");
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Tuple(elems),
                        span: open_sp.merge(close),
                    });
                    (id, LitChainState::None)
                } else {
                    let _ = self.expect_punct(Punct::RParen, "expected `)` after parenthesized expression");
                    (first_e, LitChainState::None)
                }
            }
            TokKind::Punct(Punct::LBracket) => {
                let open_sp = self.bump().span;
                if self.at_punct(Punct::RBracket) {
                    let close = self.bump().span;
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Array(Vec::new()),
                        span: open_sp.merge(close),
                    });
                    return (id, LitChainState::None);
                }
                let first = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                if self.eat_punct(Punct::Semi).is_some() {
                    let count = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                    let close = self.expect_punct(Punct::RBracket, "expected `]` after array repeat expression");
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Repeat { elem: first, count },
                        span: open_sp.merge(close),
                    });
                    (id, LitChainState::None)
                } else {
                    let mut elems: Vec<ExprId> = Vec::new();
                    elems.push(first);
                    if self.eat_punct(Punct::Comma).is_some() {
                        while !self.at_eof() && !self.at_punct(Punct::RBracket)
                            invariant self.advanced(old(self))
                            decreases self.remaining_steps()
                        {
                            let before_pos = self.pos;
                            elems.push(self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote)));
                            if self.eat_punct(Punct::Comma).is_none() {
                                break;
                            }
                            if self.pos == before_pos {
                                let _ = self.bump();
                            }
                        }
                    }
                    let close = self.expect_punct(Punct::RBracket, "expected `]` after array literal");
                    let id = arena.exprs.alloc(Expr {
                        kind: ExprKind::Array(elems),
                        span: open_sp.merge(close),
                    });
                    (id, LitChainState::None)
                }
            }
            TokKind::Punct(Punct::Lt) | TokKind::Punct(Punct::Shl) => {
                let qp = self.parse_qual_path(arena, true, mode.in_quote);
                let sp = qp.span;
                let id = arena.exprs.alloc(Expr { kind: ExprKind::QualPath(qp), span: sp });
                (id, LitChainState::None)
            }
            _ => {
                if is_path_seg_start(tok.kind) {
                    let path = self.parse_expr_path(arena, mode.in_quote);
                    let sp = path.span;
                    if mode.allow_struct_lit && self.at_punct(Punct::LBrace) {
                        (self.parse_struct_lit(arena, path, mode.in_quote), LitChainState::None)
                    } else {
                        let id = arena.exprs.alloc(Expr { kind: ExprKind::Path(path), span: sp });
                        (id, LitChainState::None)
                    }
                } else {
                    if self.report_keyword_name() {
                        let _ = self.bump();
                    } else {
                        emit_parse_diag("expected-expr", "expected expression", Option::None);
                    }
                    let id = arena.exprs.alloc(Expr { kind: ExprKind::Error, span: self.empty_span_here() });
                    (id, LitChainState::None)
                }
            }
        }
    }

    fn parse_postfix_from(
        &mut self,
        arena: &mut AstArena,
        mut base: ExprId,
        mut lit_state: LitChainState,
        mode: ExprMode,
    ) -> (ExprId, LitChainState) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let bsp = arena.exprs[base].span;
            if self.at_punct(Punct::LParen) {
                let (args, asp) = self.parse_call_args(arena, mode.in_quote);
                base = arena.exprs.alloc(Expr {
                    kind: ExprKind::Call { callee: base, args },
                    span: bsp.merge(asp),
                });
                lit_state = LitChainState::None;
            } else if self.eat_punct(Punct::Dot).is_some() {
                let tok = self.peek();
                if mode.in_quote && tok.kind == TokKind::Punct(Punct::Dollar) {
                    let spl = self.parse_splice(arena);
                    let ssp = match spl {
                        SpliceAst::Ident(s) => s,
                        SpliceAst::Expr(_, s) => s,
                    };
                    if self.at_punct(Punct::ColonColon) || self.at_punct(Punct::LParen) {
                        let turbofish = if self.eat_punct(Punct::ColonColon).is_some() {
                            let (ga, _) = self.parse_generic_args(arena, mode.in_quote);
                            Option::Some(ga)
                        } else {
                            Option::None
                        };
                        let (args, asp) = self.parse_call_args(arena, mode.in_quote);
                        base = arena.exprs.alloc(Expr {
                            kind: ExprKind::MethodCall {
                                receiver: base,
                                method: ssp,
                                method_splice: Option::Some(spl),
                                turbofish,
                                args,
                            },
                            span: bsp.merge(asp),
                        });
                        if lit_state == LitChainState::IntLit || lit_state == LitChainState::IntMethod {
                            lit_state = LitChainState::IntMethod;
                        } else {
                            lit_state = LitChainState::None;
                        }
                    } else {
                        base = arena.exprs.alloc(Expr {
                            kind: ExprKind::Field {
                                base,
                                member: ssp,
                                is_splice: true,
                                splice: Option::Some(spl),
                            },
                            span: bsp.merge(ssp),
                        });
                        lit_state = LitChainState::None;
                    }
                } else {
                    match tok.kind {
                        TokKind::Int(lit) => {
                            let _ = self.bump();
                            if lit_state == LitChainState::IntLit {
                                emit_parse_diag(
                                    "float-literal",
                                    "floating-point literals are not supported in Tactile",
                                    Option::Some("Tactile has no float types; use integers or rational structs"),
                                );
                            }
                            let idx = match int_lit_to_tuple_index(lit) {
                                Option::Some(v) => v,
                                Option::None => {
                                    emit_parse_diag("expected-tuple-index", "expected decimal tuple index after `.`", Option::None);
                                    0u32
                                }
                            };
                            base = arena.exprs.alloc(Expr {
                                kind: ExprKind::TupleIndex { base, index: idx, idx_span: tok.span },
                                span: bsp.merge(tok.span),
                            });
                            lit_state = LitChainState::None;
                        }
                        _ => {
                            if is_member_token(tok.kind) {
                                let msp = self.bump().span;
                                if (self.at_punct(Punct::ColonColon) && self.peek2().kind == TokKind::Punct(Punct::Lt))
                                    || self.at_punct(Punct::LParen)
                                {
                                    let turbofish = if self.eat_punct(Punct::ColonColon).is_some() {
                                        let (ga, _) = self.parse_generic_args(arena, mode.in_quote);
                                        Option::Some(ga)
                                    } else {
                                        Option::None
                                    };
                                    let (args, asp) = self.parse_call_args(arena, mode.in_quote);
                                    base = arena.exprs.alloc(Expr {
                                        kind: ExprKind::MethodCall {
                                            receiver: base,
                                            method: msp,
                                            method_splice: Option::None,
                                            turbofish,
                                            args,
                                        },
                                        span: bsp.merge(asp),
                                    });
                                    if lit_state == LitChainState::IntLit || lit_state == LitChainState::IntMethod {
                                        lit_state = LitChainState::IntMethod;
                                    } else {
                                        lit_state = LitChainState::None;
                                    }
                                } else {
                                    base = arena.exprs.alloc(Expr {
                                        kind: ExprKind::Field {
                                            base,
                                            member: msp,
                                            is_splice: false,
                                            splice: Option::None,
                                        },
                                        span: bsp.merge(msp),
                                    });
                                    lit_state = LitChainState::None;
                                }
                            } else {
                                emit_parse_diag("expected-member", "expected field, method, or tuple index after `.`", Option::None);
                                break;
                            }
                        }
                    }
                }
            } else if self.eat_punct(Punct::LBracket).is_some() {
                let idx = self.parse_expr(arena, 0u8, expr_mode_for_quote(mode.in_quote));
                let close = self.expect_punct(Punct::RBracket, "expected `]` after index expression");
                base = arena.exprs.alloc(Expr {
                    kind: ExprKind::Index { base, index: idx },
                    span: bsp.merge(close),
                });
                lit_state = LitChainState::None;
            } else if self.at_punct(Punct::Question) {
                let qsp = self.bump().span;
                base = arena.exprs.alloc(Expr {
                    kind: ExprKind::Try(base),
                    span: bsp.merge(qsp),
                });
                lit_state = LitChainState::None;
            } else {
                break;
            }
        }
        (base, lit_state)
    }

    fn finish_expr_after_primary(
        &mut self,
        arena: &mut AstArena,
        primary: ExprId,
        primary_lit_state: LitChainState,
        min_bp: u8,
        mode: ExprMode,
    ) -> (ExprId, Option<BinOp>, bool, LitChainState) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let (lhs0, lstate0) = self.parse_postfix_from(arena, primary, primary_lit_state, mode);
        self.parse_infix_loop(arena, lhs0, Option::None, false, lstate0, min_bp, mode)
    }

    fn parse_prefix(
        &mut self,
        arena: &mut AstArena,
        min_bp: u8,
        mode: ExprMode,
    ) -> (ExprId, Option<BinOp>, bool, LitChainState, bool) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let tok = self.peek();
        let start = tok.span;

        // `ByExpr` (`by CallJ`) is complete after `CallJ` at `min_bp == 0`.
        if tok.kind == TokKind::Kw(Keyword::By) {
            if min_bp > 0u8 {
                emit_parse_diag("unexpected-by", "`by <CallJ>` cannot appear as an operand of an operator", Option::None);
            }
            let _ = self.bump();
            let cj = self.parse_call_j_inner(arena, mode.in_quote);
            let sp = start.merge(cj.span);
            let id = arena.exprs.alloc(Expr { kind: ExprKind::ByExpr(cj), span: sp });
            return (id, Option::None, false, LitChainState::None, true);
        }

        // Closures: `|..|`, `||`, `move |..|`, `move ||`.
        if tok.kind == TokKind::Punct(Punct::Pipe)
            || tok.kind == TokKind::Punct(Punct::OrOr)
            || tok.kind == TokKind::Kw(Keyword::Move)
        {
            let id = self.parse_closure_expr(arena, mode);
            return (id, Option::None, false, LitChainState::None, true);
        }

        // Control-flow keyword prefixes (`return`, `break`, `continue`, `resume`).
        if tok.kind == TokKind::Kw(Keyword::Return) {
            let _ = self.bump();
            let (val, end) = if can_start_expr_after_jump(self.peek().kind) {
                let e = self.parse_expr(arena, 0u8, mode);
                (Option::Some(e), arena.exprs[e].span)
            } else {
                (Option::None, start)
            };
            let id = arena.exprs.alloc(Expr { kind: ExprKind::Return(val), span: start.merge(end) });
            return (id, Option::None, false, LitChainState::None, true);
        }
        if tok.kind == TokKind::Kw(Keyword::Break) {
            let _ = self.bump();
            let mut end = start;
            let label = if self.peek().kind == TokKind::Label {
                let lsp = self.bump().span;
                end = lsp;
                Option::Some(lsp)
            } else {
                Option::None
            };
            let value = if can_start_expr_after_jump(self.peek().kind) {
                let e = self.parse_expr(arena, 0u8, mode);
                end = arena.exprs[e].span;
                Option::Some(e)
            } else {
                Option::None
            };
            let id = arena.exprs.alloc(Expr {
                kind: ExprKind::Break { label, value },
                span: start.merge(end),
            });
            return (id, Option::None, false, LitChainState::None, true);
        }
        if tok.kind == TokKind::Kw(Keyword::Continue) {
            let _ = self.bump();
            let (label, end) = if self.peek().kind == TokKind::Label {
                let lsp = self.bump().span;
                (Option::Some(lsp), lsp)
            } else {
                (Option::None, start)
            };
            let id = arena.exprs.alloc(Expr {
                kind: ExprKind::Continue { label },
                span: start.merge(end),
            });
            return (id, Option::None, false, LitChainState::None, true);
        }
        if tok.kind == TokKind::Kw(Keyword::Resume) {
            let _ = self.bump();
            let (val, end) = if can_start_expr_after_jump(self.peek().kind) {
                let e = self.parse_expr(arena, 0u8, mode);
                (Option::Some(e), arena.exprs[e].span)
            } else {
                (Option::None, start)
            };
            let id = arena.exprs.alloc(Expr { kind: ExprKind::Resume(val), span: start.merge(end) });
            return (id, Option::None, false, LitChainState::None, true);
        }

        // Prefix ranges `..` / `..=` (the grammar: parens required when `min_bp > 0`).
        if tok.kind == TokKind::Punct(Punct::DotDot) || tok.kind == TokKind::Punct(Punct::DotDotEq) {
            let inclusive = tok.kind == TokKind::Punct(Punct::DotDotEq);
            let _ = self.bump();
            if min_bp > 0u8 {
                emit_parse_diag(
                    "parentheses-required",
                    "prefix range used as operand of an operator requires parentheses",
                    Option::Some("wrap the range operand in parentheses, e.g. `(..b)`"),
                );
            }
            let (hi, end) = if inclusive {
                let e = self.parse_expr(arena, BP_RANGE, mode);
                (Option::Some(e), arena.exprs[e].span)
            } else if can_start_range_end(self.peek().kind, mode) {
                let e = self.parse_expr(arena, BP_RANGE, mode);
                (Option::Some(e), arena.exprs[e].span)
            } else {
                (Option::None, start)
            };
            let id = arena.exprs.alloc(Expr {
                kind: ExprKind::Range { lo: Option::None, hi, inclusive },
                span: start.merge(end),
            });
            return (id, Option::None, true, LitChainState::None, false);
        }

        // Unary operators `-`, `!`, `*`, `&`, `&mut` (including `&&` split).
        if tok.kind == TokKind::Punct(Punct::Minus)
            || tok.kind == TokKind::Punct(Punct::Bang)
            || tok.kind == TokKind::Punct(Punct::Star)
            || tok.kind == TokKind::Punct(Punct::Amp)
            || tok.kind == TokKind::Punct(Punct::AndAnd)
        {
            let (op, op_sp) = if tok.kind == TokKind::Punct(Punct::Minus) {
                (UnOp::Neg, self.bump().span)
            } else if tok.kind == TokKind::Punct(Punct::Bang) {
                (UnOp::Not, self.bump().span)
            } else if tok.kind == TokKind::Punct(Punct::Star) {
                (UnOp::Deref, self.bump().span)
            } else {
                let asp = match self.eat_amp_split() {
                    Option::Some(s) => s,
                    Option::None => start,
                };
                if self.eat_kw(Keyword::Mut).is_some() {
                    (UnOp::RefMut, asp)
                } else {
                    (UnOp::Ref, asp)
                }
            };
            let (operand, _, _, op_lit_state) = self.parse_expr_pratt(arena, BP_PREFIX, mode);
            // the grammar: `-` before a method chain on a numeric literal (`-1.abs()`).
            if op == UnOp::Neg && op_lit_state == LitChainState::IntMethod {
                emit_parse_diag(
                    "parentheses-required",
                    "unary `-` before a method call on a numeric literal requires parentheses",
                    Option::Some("write `(-1).abs()` or `-(1.abs())`"),
                );
            }
            let end = arena.exprs[operand].span;
            let id = arena.exprs.alloc(Expr {
                kind: ExprKind::Unary { op, operand },
                span: op_sp.merge(end),
            });
            return (id, Option::None, false, LitChainState::None, false);
        }

        // Primary + Postfix.
        let (prim, lstate) = self.parse_primary(arena, mode);
        let (post, pstate) = self.parse_postfix_from(arena, prim, lstate, mode);
        (post, Option::None, false, pstate, false)
    }

    fn parse_infix_loop(
        &mut self,
        arena: &mut AstArena,
        mut lhs: ExprId,
        mut lhs_op: Option<BinOp>,
        mut lhs_is_range: bool,
        mut lhs_lit_state: LitChainState,
        min_bp: u8,
        mode: ExprMode,
    ) -> (ExprId, Option<BinOp>, bool, LitChainState) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        loop
            invariant self.advanced(old(self))
            decreases self.remaining_steps()
        {
            let tok = self.peek();

            // `as TypePathBare` at level 130.
            if tok.kind == TokKind::Kw(Keyword::As) {
                if BP_AS <= min_bp {
                    break;
                }
                let _ = self.bump();
                let target = self.parse_use_path();
                let lsp = arena.exprs[lhs].span;
                let tsp = target.span;
                lhs = arena.exprs.alloc(Expr {
                    kind: ExprKind::Cast { expr: lhs, target },
                    span: lsp.merge(tsp),
                });
                lhs_op = Option::None;
                lhs_is_range = false;
                lhs_lit_state = LitChainState::None;
                continue;
            }

            // Infix range `..` / `..=` at level 10 (non-associative).
            if tok.kind == TokKind::Punct(Punct::DotDot) || tok.kind == TokKind::Punct(Punct::DotDotEq) {
                if BP_RANGE <= min_bp {
                    break;
                }
                let inclusive = tok.kind == TokKind::Punct(Punct::DotDotEq);
                let op_sp = self.bump().span;
                if lhs_is_range {
                    emit_parse_diag(
                        "parentheses-required",
                        "range operators `..` and `..=` are non-associative",
                        Option::Some("parenthesize nested range expressions"),
                    );
                }
                let lsp = arena.exprs[lhs].span;
                let (hi, end) = if inclusive {
                    let (r, _, r_is_range, _) = self.parse_expr_pratt(arena, BP_RANGE, mode);
                    if r_is_range {
                        emit_parse_diag(
                            "parentheses-required",
                            "range operators `..` and `..=` are non-associative",
                            Option::Some("parenthesize nested range expressions"),
                        );
                    }
                    (Option::Some(r), arena.exprs[r].span)
                } else if can_start_range_end(self.peek().kind, mode) {
                    let (r, _, r_is_range, _) = self.parse_expr_pratt(arena, BP_RANGE, mode);
                    if r_is_range {
                        emit_parse_diag(
                            "parentheses-required",
                            "range operators `..` and `..=` are non-associative",
                            Option::Some("parenthesize nested range expressions"),
                        );
                    }
                    (Option::Some(r), arena.exprs[r].span)
                } else {
                    (Option::None, op_sp)
                };
                lhs = arena.exprs.alloc(Expr {
                    kind: ExprKind::Range { lo: Option::Some(lhs), hi, inclusive },
                    span: lsp.merge(end),
                });
                lhs_op = Option::None;
                lhs_is_range = true;
                lhs_lit_state = LitChainState::None;
                continue;
            }

            // Binary operator.
            match bin_op_from_tok(tok.kind) {
                Option::Some(op) => {
                    let (lbp, rbp, _) = bp(op);
                    if lbp <= min_bp {
                        break;
                    }
                    let _ = self.bump();
                    // Check turbofish fix-it when `IDENT < Type >` is followed by `::` or `(`.
                    let is_turbofish_case = match lhs_op {
                        Option::Some(BinOp::Lt) => {
                            op == BinOp::Gt
                                && (self.at_punct(Punct::ColonColon) || self.at_punct(Punct::LParen))
                        }
                        _ => false,
                    };
                    if is_turbofish_case {
                        emit_parse_diag(
                            "missing-turbofish",
                            "generic arguments in expressions require turbofish syntax `::<..>`",
                            Option::Some("insert `::` before `<`"),
                        );
                    } else {
                        match lhs_op {
                            Option::Some(inner) => {
                                if parentheses_required(op, inner) {
                                    if op_group(op) == OpGroup::Cmp && op_group(inner) == OpGroup::Cmp {
                                        emit_parse_diag(
                                            "parentheses-required",
                                            "chained comparisons are not allowed",
                                            Option::Some("split the chain with `&&`, e.g. `a < b && b < c`"),
                                        );
                                    } else {
                                        emit_parse_diag(
                                            "parentheses-required",
                                            "parentheses are required when mixing these operators",
                                            Option::Some("add explicit parentheses matching Rust's precedence"),
                                        );
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    if lhs_is_range {
                        emit_parse_diag(
                            "parentheses-required",
                            "range operand of a binary operator requires parentheses",
                            Option::Some("wrap the range in parentheses"),
                        );
                    }
                    // Inside `if`/`while` `Cond`, `&&` preserves `in_cond` for chained `let` patterns.
                    let rhs_mode = if op == BinOp::And {
                        mode
                    } else {
                        ExprMode {
                            allow_struct_lit: mode.allow_struct_lit,
                            in_cond: false,
                            in_quote: mode.in_quote,
                            in_clause: mode.in_clause,
                        }
                    };
                    let (rhs, rhs_op, rhs_is_range, _) = self.parse_expr_pratt(arena, rbp, rhs_mode);
                    match rhs_op {
                        Option::Some(inner) => {
                            if parentheses_required(op, inner) {
                                emit_parse_diag(
                                    "parentheses-required",
                                    "parentheses are required when mixing these operators",
                                    Option::Some("add explicit parentheses matching Rust's precedence"),
                                );
                            }
                        }
                        Option::None => {}
                    }
                    if rhs_is_range {
                        emit_parse_diag(
                            "parentheses-required",
                            "range operand of a binary operator requires parentheses",
                            Option::Some("wrap the range in parentheses"),
                        );
                    }
                    let lsp = arena.exprs[lhs].span;
                    let rsp = arena.exprs[rhs].span;
                    lhs = arena.exprs.alloc(Expr {
                        kind: ExprKind::Binary { op, lhs, rhs },
                        span: lsp.merge(rsp),
                    });
                    lhs_op = Option::Some(op);
                    lhs_is_range = false;
                    lhs_lit_state = LitChainState::None;
                }
                Option::None => break,
            }
        }
        (lhs, lhs_op, lhs_is_range, lhs_lit_state)
    }

    fn parse_expr_pratt(
        &mut self,
        arena: &mut AstArena,
        min_bp: u8,
        mode: ExprMode,
    ) -> (ExprId, Option<BinOp>, bool, LitChainState) with Diag + Fail<ParseErr> + Alloc
        ensures self.advanced(old(self))
        exits self.advanced(old(self))
        decreases (self.remaining_steps(), self.remaining_nesting())
    {
        let start = self.cur_span();
        self.enter_nesting(start);
        let (lhs, lhs_op, lhs_is_range, lhs_lit_state, is_complete) =
            self.parse_prefix(arena, min_bp, mode);
        let res = if is_complete {
            (lhs, lhs_op, lhs_is_range, lhs_lit_state)
        } else {
            self.parse_infix_loop(arena, lhs, lhs_op, lhs_is_range, lhs_lit_state, min_bp, mode)
        };
        self.leave_nesting();
        res
    }
}

/// Tracks whether an unparenthesized primary/postfix chain is a numeric literal (`1`) or a method
/// call directly on a numeric literal (`1.abs()`), used for float-literal (`1.5`) and (`-1.abs()`).
#[derive(Copy, Eq)]
enum LitChainState {
    None,
    IntLit,
    IntMethod,
}

/// Parses a lexed source file into `(AstFile, AstArena)` as written, keeping every item whatever
/// its `cfg` says (the formatter and syntax checks).  Compilation uses `Parser::parse_source_file`.
pub fn parse_file(
    lex_out: &LexOutput,
) -> (out: (AstFile, AstArena)) with Diag + Fail<ParseErr> + Alloc
    requires lex_out.is_well_formed()
    ensures out.0.file == lex_out.file
{
    let mut arena = AstArena::new();
    let mut parser = Parser::new(lex_out);
    let file_ast = parser.parse_whole_file(&mut arena);
    (file_ast, arena)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `&&` and `||` always require parentheses when nested directly in either direction.
#[simp]
pub law and_or_require_parens()
    ensures parentheses_required(BinOp::And, BinOp::Or)
        && parentheses_required(BinOp::Or, BinOp::And)
    by simp([parentheses_required, op_group]);

/// Chained comparisons and chained `<==>` always require parentheses.
#[simp]
pub law cmp_chain_requires_parens()
    ensures parentheses_required(BinOp::Lt, BinOp::Lt)
        && parentheses_required(BinOp::Eq, BinOp::Eq)
        && parentheses_required(BinOp::Returns, BinOp::Eq)
        && parentheses_required(BinOp::Iff, BinOp::Iff)
    by simp([parentheses_required, op_group]);

/// `==>` is right-associative (`rbp == lbp - 1`) and binds tighter than `<==>`.
#[simp]
pub law implies_right_assoc_above_iff()
    ensures bp(BinOp::Implies).2 == Assoc::Right
        && bp(BinOp::Implies).1 + 1u8 == bp(BinOp::Implies).0
        && bp(BinOp::Implies).0 > bp(BinOp::Iff).0
    by simp([bp]);

/// Identical bitwise operators (`a | b | c`, `a & b & c`, `a ^ b ^ c`) chain without parentheses,
/// while distinct bitwise operators always require them.
pub law bitwise_paren_rules()
    ensures !parentheses_required(BinOp::BitOr, BinOp::BitOr)
        && !parentheses_required(BinOp::BitAnd, BinOp::BitAnd)
        && !parentheses_required(BinOp::BitXor, BinOp::BitXor)
        && parentheses_required(BinOp::BitAnd, BinOp::BitOr)
        && parentheses_required(BinOp::BitAnd, BinOp::BitXor)
        && parentheses_required(BinOp::BitXor, BinOp::BitOr)
    by simp([parentheses_required, op_group]);
