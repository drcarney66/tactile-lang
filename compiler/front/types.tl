//! Hindley-Milner type inference, trait/associated-type unification, `Sized`/`?Sized`,
//! `T::Drop`, lossless `as` casts, `?` residual typing, and contracted closures (`compiler/front/types.tl`).
//!
//! Implements the Tactile type system:
//! - arena-interned `TyId` representation with HM unification (`TyVarId`, `IntVarId`, `ConstVarId`,
//!   `EffectVarId`), occurs check, and associated-type projection normalization (`<T as Tr>::Assoc`);
//! - implicit `Sized` and `Discard` bounds on generic type parameters (`Sized` also implicit on
//!   non-`ghost` associated `type`s; neither on trait `Self` or `ghost type`s), relaxed ONLY by
//!   `?Sized` / `?Discard`, with `[T]` and `str` as the sole `!Sized` types in Tactile;
//! - structural `T::Drop` drop-effect row computation (empty for `Copy`/trivial-drop, union over
//!   fields/variants, `<T as Drop>::E` joined with remaining fields, excluding `div`/`trap`);
//! - lossless `as` cast verification (plus checked ghost `Int -> Nat` with `0 <= e` obligation)
//!   vs target-first `T::narrow` / `T::truncate` / `cast_signed` / `cast_unsigned`;
//! - `?` residual typing decided solely by the exec result type of the innermost enclosing `fn`
//!   or closure (`Try` early return vs `Fail<R>`, refusing `error[try-ghost-result]` when paired
//!   with `ghost` tuple results and asking for `-> T` on open closure result types);
//! - exec unconstrained integer literal refusal (except `u32` shift-amount default) vs ghost
//!   `Nat` default and exact `Int` widening;
//! - scrutinee-enum fallback for unqualified unit variant patterns.

use crate::lex::{FileId, IntSuffix, Span};
use crate::parse::{
    ArmBody, AssignOp, AstArena, AstFile, AttrArgAst, BinOp, BlockId, BoundAst, ClauseId,
    ClosureBody, ConstArgAst, DeclIdent, EffectMemberKind, EffectRefAst, ExprId, ExprKind,
    FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, FnTail, GenericArgAst, GenericParamAst,
    ImplItem, ImplMemberKind, ItemId, ItemKind, LawBody, LawItem, LitAst, MatchArm, ParamsAst,
    PatElem, PatId, PatKind, PathSegKind, QualPathAst, QuantBinder, RetTypeAst, RowAst, StmtId,
    StmtKind, StructBodyAst, TraitItem, TraitMemberKind, TypeId, TypeKind, TypePathAst, UnOp, WherePredAst,
};
use crate::resolve::{
    BuiltinEffectKind, CrateId, DefId, DefKind, LocalId, ModId, PrimTyName, ResolveMap, Resolution,
};
use derive::copy::derive;
use door::types::{DiagSeverity, Diagnostic, Digest, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Int;
use lang::int::{i64, isize, u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Arena, Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::{Hash, Hasher};
use std::mem::{replace, size_of};
use tactics_api::attrs::simp;

// ---- Compact Type & Inference Variable Handles ------------------------------------------------------

/// Interned handle to a semantic `Ty` in `TyArena`.
pub type TyId = Id<Ty>;

/// Hindley-Milner type inference variable handle.
pub struct TyVarId(pub u32);
impl TyVarId {
    /// Underlying `u32` variable index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}
impl Copy for TyVarId {
    open(pub) fn copy(&self) -> (r: TyVarId) ensures r == *self { TyVarId(self.0) }
}
impl Clone for TyVarId {
    open(pub) fn clone(&self) -> (c: TyVarId) ensures c == *self { self.copy() }
}
impl Eq for TyVarId {
    open(pub) fn eq(&self, other: &TyVarId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([TyVarId::eq]);
}
impl Ord for TyVarId {
    open(pub) fn cmp(&self, other: &TyVarId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([TyVarId::cmp]);
    law cmp_antisym(a, b) by crush([TyVarId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([TyVarId::cmp]);
}
impl Hash for TyVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Unconstrained integer literal inference variable (the syntax rules: no exec default except
/// `u32` on shift RHS; defaults to `Nat` in ghost mode).
pub struct IntVarId(pub u32);
impl IntVarId {
    /// Underlying `u32` variable index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}
impl Copy for IntVarId {
    open(pub) fn copy(&self) -> (r: IntVarId) ensures r == *self { IntVarId(self.0) }
}
impl Clone for IntVarId {
    open(pub) fn clone(&self) -> (c: IntVarId) ensures c == *self { self.copy() }
}
impl Eq for IntVarId {
    open(pub) fn eq(&self, other: &IntVarId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([IntVarId::eq]);
}
impl Hash for IntVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Generic `const` inference variable handle.
pub struct ConstVarId(pub u32);
impl Copy for ConstVarId {
    open(pub) fn copy(&self) -> (r: ConstVarId) ensures r == *self { ConstVarId(self.0) }
}
impl Clone for ConstVarId {
    open(pub) fn clone(&self) -> (c: ConstVarId) ensures c == *self { self.copy() }
}
impl Eq for ConstVarId {
    open(pub) fn eq(&self, other: &ConstVarId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([ConstVarId::eq]);
}
impl Hash for ConstVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Effect-row inference variable handle (private items and closures).
pub struct EffectVarId(pub u32);
impl Copy for EffectVarId {
    open(pub) fn copy(&self) -> (r: EffectVarId) ensures r == *self { EffectVarId(self.0) }
}
impl Clone for EffectVarId {
    open(pub) fn clone(&self) -> (c: EffectVarId) ensures c == *self { self.copy() }
}
impl Eq for EffectVarId {
    open(pub) fn eq(&self, other: &EffectVarId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([EffectVarId::eq]);
}
impl Hash for EffectVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

// ---- Primitive Types & Lossless `as` Rules ----------------------------------------------------------

/// The 10 machine integer types (`u8`..`usize`, `i8`..`isize`).
#[derive(Copy, Eq)]
pub enum IntTy {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
}

impl IntTy {
    /// Whether `self` is a signed two's-complement integer type.
    pub open(pub) fn is_signed(self) -> bool {
        match self {
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize => true,
            IntTy::U8 | IntTy::U16 | IntTy::U32 | IntTy::U64 | IntTy::Usize => false,
        }
    }

    /// Bit width of `self` on 64-bit targets (`usize`/`isize` are 64-bit).
    pub open(pub) fn bits(self) -> (w: u32)
        ensures w == 8u32 || w == 16u32 || w == 32u32 || w == 64u32
    {
        match self {
            IntTy::U8 | IntTy::I8 => 8u32,
            IntTy::U16 | IntTy::I16 => 16u32,
            IntTy::U32 | IntTy::I32 => 32u32,
            IntTy::U64 | IntTy::Usize | IntTy::I64 | IntTy::Isize => 64u32,
        }
    }
}

/// All built-in primitive types.
#[derive(Copy, Eq)]
pub enum PrimTy {
    Int(IntTy),
    Bool,
    Char,
    /// Unsized UTF-8 byte sequence (`!Sized`; in ghost positions denotes `Seq<u8>`).
    Str,
    /// Mathematical natural number (ghost only).
    Nat,
    /// Mathematical arbitrary-precision integer (ghost only).
    GhostInt,
    /// Kernel proposition (ghost only; distinct from `bool`).
    Prop,
    /// Empty diverging type `!`.
    Never,
}

/// Suggested replacement method when an `as` cast is not lossless.
#[derive(Copy, Eq)]
pub enum CastFixit {
    /// Checked narrowing `T::narrow(x)` or wrapping truncation `T::truncate(x)`.
    NarrowOrTruncate,
    /// Same-width unsigned -> signed reinterpretation `x.cast_signed()`.
    CastSigned,
    /// Same-width signed -> unsigned reinterpretation `x.cast_unsigned()`.
    CastUnsigned,
    /// Incompatible source/target types with no numeric cast.
    Incompatible,
}

/// Outcome of checking `x as To`.
#[derive(Copy, Eq)]
pub enum CastCheck {
    /// Lossless widening or identity cast (`Core Widen`, zero proof obligation).
    Lossless,
    /// Ghost `e as Nat` from `Int` or signed machine int: valid with `0 <= e` obligation.
    GhostIntToNat,
    /// Refused `as` cast with pointed Tactile fix-it.
    Refused(CastFixit),
}

/// Pure decision function for `x as T`.
///
/// Lossless pairs:
/// - identity `T as T` (for numeric/scalar types);
/// - unsigned -> wider unsigned, wider signed, `Nat`, or `Int` (`u64` <-> `usize`);
/// - signed -> wider signed or `Int` (`i64` <-> `isize`);
/// - `bool` -> any machine int, `Nat`, or `Int`;
/// - `u8` -> `char`; `char` -> `u32`/`u64`/`usize`/`i64`/`isize`/`Nat`/`Int`;
/// - `Nat` -> `Int`;
/// - in ghost positions, `GhostInt` or signed `IntTy` -> `Nat` emits `GhostIntToNat` (`0 <= e`).
pub open(pub) fn check_as_cast(from: PrimTy, to: PrimTy, is_ghost: bool) -> CastCheck {
    if from == to {
        return match from {
            PrimTy::Str | PrimTy::Prop | PrimTy::Never => CastCheck::Refused(CastFixit::Incompatible),
            _ => CastCheck::Lossless,
        };
    }
    match (from, to) {
        (PrimTy::Bool, PrimTy::Int(_) | PrimTy::Nat | PrimTy::GhostInt) => CastCheck::Lossless,
        (PrimTy::Int(IntTy::U8), PrimTy::Char) => CastCheck::Lossless,
        (
            PrimTy::Char,
            PrimTy::Int(IntTy::U32 | IntTy::U64 | IntTy::Usize | IntTy::I64 | IntTy::Isize)
            | PrimTy::Nat
            | PrimTy::GhostInt,
        ) => CastCheck::Lossless,
        (PrimTy::Nat, PrimTy::GhostInt) => CastCheck::Lossless,
        (PrimTy::Int(_), PrimTy::GhostInt) => CastCheck::Lossless,
        (PrimTy::Int(a), PrimTy::Nat) => {
            if !a.is_signed() {
                CastCheck::Lossless
            } else if is_ghost {
                CastCheck::GhostIntToNat
            } else {
                CastCheck::Refused(CastFixit::NarrowOrTruncate)
            }
        }
        (PrimTy::GhostInt, PrimTy::Nat) => {
            if is_ghost {
                CastCheck::GhostIntToNat
            } else {
                CastCheck::Refused(CastFixit::Incompatible)
            }
        }
        (PrimTy::Int(a), PrimTy::Int(b)) => {
            let wa = a.bits();
            let wb = b.bits();
            match (a.is_signed(), b.is_signed()) {
                (false, false) => {
                    if wa <= wb { CastCheck::Lossless } else { CastCheck::Refused(CastFixit::NarrowOrTruncate) }
                }
                (true, true) => {
                    if wa <= wb { CastCheck::Lossless } else { CastCheck::Refused(CastFixit::NarrowOrTruncate) }
                }
                (false, true) => {
                    if wa < wb {
                        CastCheck::Lossless
                    } else if wa == wb {
                        CastCheck::Refused(CastFixit::CastSigned)
                    } else {
                        CastCheck::Refused(CastFixit::NarrowOrTruncate)
                    }
                }
                (true, false) => {
                    if wa == wb {
                        CastCheck::Refused(CastFixit::CastUnsigned)
                    } else {
                        CastCheck::Refused(CastFixit::NarrowOrTruncate)
                    }
                }
            }
        }
        _ => CastCheck::Refused(CastFixit::Incompatible),
    }
}

// ---- Semantic Types, Effects, Const Values & Trait References ---------------------------------------

/// Compile-time constant value used in `[T; N]` array lengths and `const` generic arguments.
#[derive(Copy, Eq)]
pub enum ConstVal {
    /// Concrete unsigned 64-bit constant (e.g. `usize` array length).
    U64(u64),
    /// Concrete signed 64-bit constant.
    I64(i64),
    /// Concrete boolean constant.
    Bool(bool),
    /// Generic `const` parameter by De Bruijn/parameter index.
    Param(u32),
    /// Inference variable awaiting unification.
    Infer(ConstVarId),
    /// Unevaluated constant expression (evaluated by comptime worker).
    Unevaluated(ExprId),
    /// Error recovery constant.
    Error,
}

/// Generic argument at the semantic type level (`Type`, `Const`, `EffectRow`, or fallback lifetime).
pub enum GenericArgTy {
    Type(TyId),
    Const(ConstVal),
    Effect(EffectRow),
    Lifetime(u32),
}

/// Single entry in a semantic effect row.
pub enum EffectAtom {
    /// Concrete declared effect `E<args>` (`Alloc`, `World`, `Diag`, `Fail<ParseErr>`, ..).
    Named { def: DefId, args: Vec<GenericArgTy> },
    /// Lexical generic `effect E` parameter (ranges over rows without `div`/`trap`).
    Param(u32),
    /// Trait associated effect `<self_ty as trait_def>::assoc_def` (`I::E`, `Self::E`).
    Assoc { self_ty: TyId, trait_def: DefId, assoc_def: DefId },
    /// Lang-provided structural drop effect `T::Drop` (ranges over rows without `div`/`trap`).
    DropOf(TyId),
    /// Built-in non-termination effect `div`.
    Div,
    /// Built-in trapping partiality effect `trap`.
    Trap,
    /// Row inference variable on a module-private item or closure.
    Infer(EffectVarId),
}

/// Canonical effect row (set of `EffectAtom`s, `div` then `trap` last; empty means `()`).
pub struct EffectRow {
    pub atoms: Vec<EffectAtom>,
}

impl EffectRow {
    /// Constructs the empty pure effect row `()`.
    pub fn empty() -> (r: EffectRow) with Alloc
        ensures r.atoms.len() == 0usize
    {
        EffectRow { atoms: Vec::new() }
    }

    /// Whether `self` contains zero effect entries.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.atoms.len() == 0usize)
    {
        self.atoms.len() == 0usize
    }

    /// Clones `self` deeply.
    pub fn clone_row(&self) -> (c: EffectRow) with Alloc
        ensures c.atoms.len() == self.atoms.len()
    {
        let mut out: Vec<EffectAtom> = Vec::with_capacity(self.atoms.len());
        for i in 0usize..self.atoms.len() {
            out.push(clone_effect_atom(&self.atoms[i], 32u32));
        }
        EffectRow { atoms: out }
    }

    /// Appends `atom` if not already present in `self`.
    pub fn push_unique(&mut self, atom: EffectAtom) with Alloc {
        for i in 0usize..self.atoms.len() {
            if effect_atom_eq(&self.atoms[i], &atom, 32u32) {
                return;
            }
        }
        self.atoms.push(atom);
    }

    /// Merges all atoms of `other` into `self` excluding `div` and `trap` (for `T::Drop` / row vars).
    pub fn extend_row_var_safe(&mut self, other: &EffectRow) with Alloc {
        for i in 0usize..other.atoms.len() {
            match &other.atoms[i] {
                EffectAtom::Div | EffectAtom::Trap => {}
                a => {
                    self.push_unique(clone_effect_atom(a, 32u32));
                }
            }
        }
    }
}

fn clone_generic_arg(arg: &GenericArgTy, limit: u32) -> GenericArgTy with Alloc
    decreases limit
{
    if limit == 0u32 {
        return GenericArgTy::Lifetime(0u32);
    }
    match arg {
        GenericArgTy::Type(t) => GenericArgTy::Type(*t),
        GenericArgTy::Const(c) => GenericArgTy::Const(*c),
        GenericArgTy::Effect(r) => {
            let mut out: Vec<EffectAtom> = Vec::with_capacity(r.atoms.len());
            for i in 0usize..r.atoms.len() {
                out.push(clone_effect_atom(&r.atoms[i], limit - 1u32));
            }
            GenericArgTy::Effect(EffectRow { atoms: out })
        }
        GenericArgTy::Lifetime(l) => GenericArgTy::Lifetime(*l),
    }
}

fn clone_effect_atom(atom: &EffectAtom, limit: u32) -> EffectAtom with Alloc
    decreases limit
{
    if limit == 0u32 {
        return EffectAtom::Div;
    }
    match atom {
        EffectAtom::Named { def, args } => {
            let mut out: Vec<GenericArgTy> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                out.push(clone_generic_arg(&args[i], limit - 1u32));
            }
            EffectAtom::Named { def: *def, args: out }
        }
        EffectAtom::Param(p) => EffectAtom::Param(*p),
        EffectAtom::Assoc { self_ty, trait_def, assoc_def } => EffectAtom::Assoc {
            self_ty: *self_ty,
            trait_def: *trait_def,
            assoc_def: *assoc_def,
        },
        EffectAtom::DropOf(t) => EffectAtom::DropOf(*t),
        EffectAtom::Div => EffectAtom::Div,
        EffectAtom::Trap => EffectAtom::Trap,
        EffectAtom::Infer(v) => EffectAtom::Infer(*v),
    }
}

fn clone_trait_ref(tr: &TraitRef) -> TraitRef with Alloc {
    let mut args: Vec<GenericArgTy> = Vec::with_capacity(tr.args.len());
    for i in 0usize..tr.args.len() {
        args.push(clone_generic_arg(&tr.args[i], 32u32));
    }
    TraitRef { def: tr.def, args }
}

fn generic_arg_eq(a: &GenericArgTy, b: &GenericArgTy, limit: u32) -> bool
    decreases limit
{
    if limit == 0u32 {
        return false;
    }
    match (a, b) {
        (GenericArgTy::Type(t1), GenericArgTy::Type(t2)) => *t1 == *t2,
        (GenericArgTy::Const(c1), GenericArgTy::Const(c2)) => *c1 == *c2,
        (GenericArgTy::Lifetime(l1), GenericArgTy::Lifetime(l2)) => *l1 == *l2,
        (GenericArgTy::Effect(r1), GenericArgTy::Effect(r2)) => {
            if r1.atoms.len() != r2.atoms.len() {
                return false;
            }
            for i in 0usize..r1.atoms.len() {
                if !effect_atom_eq(&r1.atoms[i], &r2.atoms[i], limit - 1u32) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn effect_atom_eq(a: &EffectAtom, b: &EffectAtom, limit: u32) -> bool
    decreases limit
{
    if limit == 0u32 {
        return false;
    }
    match (a, b) {
        (EffectAtom::Named { def: d1, args: a1 }, EffectAtom::Named { def: d2, args: a2 }) => {
            if *d1 != *d2 || a1.len() != a2.len() {
                return false;
            }
            for i in 0usize..a1.len() {
                if !generic_arg_eq(&a1[i], &a2[i], limit - 1u32) {
                    return false;
                }
            }
            true
        }
        (EffectAtom::Param(p1), EffectAtom::Param(p2)) => *p1 == *p2,
        (
            EffectAtom::Assoc { self_ty: s1, trait_def: t1, assoc_def: a1 },
            EffectAtom::Assoc { self_ty: s2, trait_def: t2, assoc_def: a2 },
        ) => *s1 == *s2 && *t1 == *t2 && *a1 == *a2,
        (EffectAtom::DropOf(t1), EffectAtom::DropOf(t2)) => *t1 == *t2,
        (EffectAtom::Div, EffectAtom::Div) => true,
        (EffectAtom::Trap, EffectAtom::Trap) => true,
        (EffectAtom::Infer(v1), EffectAtom::Infer(v2)) => *v1 == *v2,
        _ => false,
    }
}

/// Resolved trait reference `Trait<args>` with optional associated bindings.
pub struct TraitRef {
    pub def: DefId,
    pub args: Vec<GenericArgTy>,
}

/// Callable closure kind (`Fn` / `FnMut` / `FnOnce`).
#[derive(Copy, Eq)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
}

/// Semantic type node stored in `TyArena`.
pub struct Ty {
    pub kind: TyKind,
}

/// Variant payloads for semantic `Ty`.
pub enum TyKind {
    /// Built-in primitive type (`u8`..`isize`, `bool`, `char`, `str`, `Nat`, `Int`, `Prop`, `!`).
    Prim(PrimTy),
    /// User-defined struct, enum, or `lang::Seq<T>` instantiation.
    Adt {
        def: DefId,
        args: Vec<GenericArgTy>,
    },
    /// Indexed proof type `Proof[P]` (detailed checking in `proof_types.tl`).
    Proof {
        prop_expr: ExprId,
    },
    /// Shared (`&T`) or second-class mutable (`&mut T`) reference.
    Ref {
        is_mut: bool,
        is_static: bool,
        /// Optional named lifetime index when the Rust-lifetime fallback is active.
        fallback_lifetime: Option<u32>,
        inner: TyId,
    },
    /// Raw pointer `*const T` or `*mut T`.
    RawPtr {
        is_mut: bool,
        inner: TyId,
    },
    /// Tuple type `()`, `(T,)`, `(T1, T2, ..)`.
    Tuple(Vec<TyId>),
    /// Unsized slice type `[T]` (`!Sized`; denotes `Seq<T>` in ghost positions).
    Slice(TyId),
    /// Fixed-length array `[T; N]`.
    Array {
        elem: TyId,
        len: ConstVal,
    },
    /// Pure mathematical function type `ghost fn(A, ..) -> B` (the one function type in Tactile).
    GhostFn {
        params: Vec<TyId>,
        ret: TyId,
    },
    /// Unique anonymous closure type.
    Closure {
        def: DefId,
        args: Vec<GenericArgTy>,
        kind: ClosureKind,
        has_explicit_ret: bool,
        row: EffectRow,
    },
    /// Result-position opaque `impl Bounds` (captures every generic parameter in scope;
    /// never hides a second-class type).
    ImplTrait {
        bounds: Vec<TraitRef>,
        captured_generics: Vec<GenericArgTy>,
    },
    /// Generic type parameter by parameter index.
    Param {
        index: u32,
        span: Span,
    },
    /// Unnormalized associated type projection `<self_ty as trait_def>::assoc_def`.
    AssocProj {
        self_ty: TyId,
        trait_ref: TraitRef,
        assoc_def: DefId,
    },
    /// General Hindley-Milner type inference variable.
    Infer(TyVarId),
    /// Unconstrained integer literal variable (`u32` on exec shift RHS; `Nat` in ghost mode).
    IntInfer {
        var: IntVarId,
        is_shift_rhs: bool,
        is_ghost: bool,
        span: Span,
    },
    /// Error recovery sentinel type (unifies silently to prevent cascading errors).
    Error,
}

/// Implicit marker bounds carried by a generic type parameter or associated type.
#[derive(Copy, Eq)]
pub struct ImplicitBounds {
    /// Implicit `Sized` (`true` on generic type params and non-`ghost` assoc types; `false` on
    /// trait `Self`, `ghost type`s, or when relaxed via `?Sized`).
    pub sized: bool,
    /// Implicit `Discard` (`true` on generic type params unless relaxed via `?Discard`).
    pub discard: bool,
}

impl ImplicitBounds {
    /// Default bounds for a generic type parameter `<T>`: `Sized + Discard`.
    pub const TYPE_PARAM: ImplicitBounds = ImplicitBounds { sized: true, discard: true };
    /// Default bounds for a non-`ghost` associated `type`: `Sized` only.
    pub const ASSOC_TYPE: ImplicitBounds = ImplicitBounds { sized: true, discard: false };
    /// Default bounds for trait `Self` or `ghost type`: neither implicit `Sized` nor `Discard`.
    pub const TRAIT_SELF_OR_GHOST: ImplicitBounds = ImplicitBounds { sized: false, discard: false };
}

/// Pure fast-path `Sized` check for `TyKind` (`[T]` and `str` are the ONLY `!Sized` types in Tactile).
/// Returns `Option::None` when structural or param bounds
/// must be consulted.
pub open(pub) fn is_known_sized(kind: &TyKind) -> Option<bool> {
    match kind {
        TyKind::Slice(_) | TyKind::Prim(PrimTy::Str) => Option::Some(false),
        TyKind::Prim(_)
        | TyKind::Proof { .. }
        | TyKind::Ref { .. }
        | TyKind::RawPtr { .. }
        | TyKind::Array { .. }
        | TyKind::GhostFn { .. }
        | TyKind::Closure { .. }
        | TyKind::ImplTrait { .. }
        | TyKind::Error => Option::Some(true),
        TyKind::Adt { .. }
        | TyKind::Tuple(_)
        | TyKind::Param { .. }
        | TyKind::AssocProj { .. }
        | TyKind::Infer(_)
        | TyKind::IntInfer { .. } => Option::None,
    }
}

// ---- `?` Residual Typing ----------------------------------------------------------------------------

/// Decomposed `#[lang("try")]` shape of an expression or return type:
/// `Result<T, E>` has `(ok_ty = T, residual_ty = E)`, `Option<T>` has `(ok_ty = T, residual_ty = NoneError)`.
#[derive(Copy, Eq)]
pub struct TryShape {
    pub ok_ty: TyId,
    pub residual_ty: TyId,
}

/// Exec return context of the **innermost enclosing `fn` or closure** for `?` typing.
#[derive(Copy, Eq)]
pub struct EnclosingRetCtx {
    /// `true` when the innermost enclosing body is a closure rather than a `fn`.
    pub is_closure: bool,
    /// `true` when the innermost body is a closure with an unresolved open return type variable.
    pub ret_is_open_infer: bool,
    /// `true` when the enclosing signature returns named/mixed `ghost` tuple parts
    /// (`-> (r: T, ghost g: G)`).
    pub has_ghost_ret_parts: bool,
    /// `Option::Some(shape)` iff the enclosing exec return type implements `#[lang("try")]`.
    pub ret_try_shape: Option<TryShape>,
    /// Span of the enclosing signature header for diagnostics.
    pub header_span: Span,
}

/// Decision for postfix `e?`.
#[derive(Copy, Eq)]
pub enum TryDecision {
    /// Enclosing exec result type implements `Try` with matching residual: early return.
    EarlyReturn { ok_ty: TyId, residual_ty: TyId },
    /// Enclosing exec result type does not implement `Try`: perform `Fail::fail(r)` and join
    /// `Fail<residual_ty>` into the enclosing `fn`/closure's effect row.
    PerformFail { ok_ty: TyId, residual_ty: TyId },
    /// `error[try-ghost-result]`: enclosing `Try` return type paired with `ghost` tuple results.
    ErrTryGhostResult,
    /// Open closure return type before row inference: error asking for explicit `-> T`.
    ErrOpenClosureRet,
    /// Enclosing `Try` residual disagrees with operand's residual (no implicit `From` conversion).
    ErrResidualMismatch { expected: TyId, found: TyId },
}

/// Pure decision function for `e?`.
///
/// Decides `?` solely from the innermost enclosing `fn` or closure's exec return type — never from
/// an inferred effect row and never inserting an implicit `From` conversion.
pub open(pub) fn decide_try_operator(
    operand_try: TryShape,
    enclosing: EnclosingRetCtx,
) -> TryDecision {
    if enclosing.is_closure && enclosing.ret_is_open_infer {
        return TryDecision::ErrOpenClosureRet;
    }
    match enclosing.ret_try_shape {
        Option::Some(ret_shape) => {
            if enclosing.has_ghost_ret_parts {
                TryDecision::ErrTryGhostResult
            } else if ret_shape.residual_ty == operand_try.residual_ty {
                TryDecision::EarlyReturn {
                    ok_ty: operand_try.ok_ty,
                    residual_ty: operand_try.residual_ty,
                }
            } else {
                TryDecision::ErrResidualMismatch {
                    expected: ret_shape.residual_ty,
                    found: operand_try.residual_ty,
                }
            }
        }
        Option::None => TryDecision::PerformFail {
            ok_ty: operand_try.ok_ty,
            residual_ty: operand_try.residual_ty,
        },
    }
}

// ---- Unification, Trait Obligations & TypeChecker ---------------------------------------------------

/// Type unification error classification.
#[derive(Copy, Eq)]
pub enum UnifyErr {
    /// Structural type mismatch (`expected` vs `found`).
    Mismatch { expected: TyId, found: TyId },
    /// Occurs-check failure (cyclic type variable instantiation).
    InfiniteType { var: TyVarId, ty: TyId },
    /// Tuple or function parameter arity mismatch.
    ArityMismatch { expected: usize, found: usize },
    /// Constant generic value mismatch.
    ConstMismatch { expected: ConstVal, found: ConstVal },
    /// Attempted to instantiate a `!Sized` type where `Sized` is required.
    UnsizedType { ty: TyId },
    /// Attempted to instantiate a `linear` (`!Discard`) type where `Discard` is required.
    NonDiscardType { ty: TyId },
}

/// Deferred trait or marker obligation collected during expression/item checking.
pub struct TraitObligation {
    pub self_ty: TyId,
    pub trait_ref: TraitRef,
    pub span: Span,
    /// Anchor label for `Drop::drop(x)` implicit-drop diagnostics.
    pub is_implicit_drop: bool,
}

/// Typed function signature stored in `TypeTable` for every `fn`, `ghost fn`, `law`, and effect op.
pub struct FnSigTy {
    pub def: DefId,
    pub param_tys: Vec<TyId>,
    pub param_is_ghost: Vec<bool>,
    pub exec_ret_ty: TyId,
    pub ghost_ret_tys: Vec<TyId>,
    pub effect_row: EffectRow,
    pub has_self_ref: bool,
    pub has_self_mut_ref: bool,
    pub self_param_ty: Option<TyId>,
    pub is_ghost_fn: bool,
    pub is_law: bool,
}

/// Exported type-alias definition (`type Alias<T0, ..> = AliasedTy`).
#[derive(Copy, Eq)]
pub struct TypeAliasSig {
    pub def: DefId,
    pub param_count: usize,
    pub aliased: TyId,
}

/// Interned arena of semantic types (`Ty`).
pub struct TyArena {
    pub tys: Arena<Ty>,
}

impl TyArena {
    /// Creates an empty `TyArena`.
    pub fn new() -> (a: TyArena) with Alloc
        ensures a.tys.len() == 0usize
    {
        TyArena { tys: Arena::new() }
    }

    /// Allocates a new `Ty` node and returns its `TyId`.
    pub fn alloc(&mut self, kind: TyKind) -> (id: TyId) with Alloc
        requires self.tys.len() < (u32::MAX as usize)
        ensures self.tys.len() == old(self).tys.len() + 1usize
    {
        self.tys.alloc(Ty { kind })
    }

    /// Safe allocation helper guarding `Arena::alloc` layout preconditions.
    fn alloc_safe(&mut self, kind: TyKind) -> TyId with Alloc {
        let len = self.tys.len();
        let sz = size_of::<Ty>();
        let max_bytes: usize = isize::MAX.cast_unsigned();
        let fits = sz == 0usize || (len < (u32::MAX as usize) && (len + 1usize) <= (max_bytes / sz));
        if len < (u32::MAX as usize) && fits {
            self.alloc(kind)
        } else {
            Id::from_raw(0u32)
        }
    }
}

/// Remaps a single `TyId` tree from `src` arena into `dst` arena using an O(1) memoization `cache`.
fn remap_ty_between_arenas(
    ty: TyId,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    limit: u32,
) -> TyId with Alloc
    decreases limit
{
    if let Option::Some(mapped) = cache.get(&ty) {
        return *mapped;
    }
    if limit == 0u32 {
        return dst.alloc_safe(TyKind::Error);
    }
    let next = limit - 1u32;
    let out = match src.tys.get(ty) {
        Option::None => dst.alloc_safe(TyKind::Error),
        Option::Some(t) => match &t.kind {
            TyKind::Prim(p) => dst.alloc_safe(TyKind::Prim(*p)),
            TyKind::Error => dst.alloc_safe(TyKind::Error),
            TyKind::Proof { prop_expr } => dst.alloc_safe(TyKind::Proof { prop_expr: *prop_expr }),
            TyKind::Param { index, span } => dst.alloc_safe(TyKind::Param { index: *index, span: *span }),
            TyKind::Infer(v) => dst.alloc_safe(TyKind::Infer(*v)),
            TyKind::IntInfer { var, is_shift_rhs, is_ghost, span } => dst.alloc_safe(TyKind::IntInfer {
                var: *var,
                is_shift_rhs: *is_shift_rhs,
                is_ghost: *is_ghost,
                span: *span,
            }),
            TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                let ni = remap_ty_between_arenas(*inner, src, dst, cache, next);
                dst.alloc_safe(TyKind::Ref {
                    is_mut: *is_mut,
                    is_static: *is_static,
                    fallback_lifetime: *fallback_lifetime,
                    inner: ni,
                })
            }
            TyKind::RawPtr { is_mut, inner } => {
                let ni = remap_ty_between_arenas(*inner, src, dst, cache, next);
                dst.alloc_safe(TyKind::RawPtr { is_mut: *is_mut, inner: ni })
            }
            TyKind::Slice(inner) => {
                let ni = remap_ty_between_arenas(*inner, src, dst, cache, next);
                dst.alloc_safe(TyKind::Slice(ni))
            }
            TyKind::Array { elem, len } => {
                let ne = remap_ty_between_arenas(*elem, src, dst, cache, next);
                dst.alloc_safe(TyKind::Array { elem: ne, len: *len })
            }
            TyKind::Tuple(ts) => {
                let mut nts: Vec<TyId> = Vec::with_capacity(ts.len());
                for i in 0usize..ts.len() {
                    nts.push(remap_ty_between_arenas(ts[i], src, dst, cache, next));
                }
                dst.alloc_safe(TyKind::Tuple(nts))
            }
            TyKind::Adt { def, args } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for i in 0usize..args.len() {
                    nargs.push(remap_generic_arg_between_arenas(&args[i], src, dst, cache, next));
                }
                dst.alloc_safe(TyKind::Adt { def: *def, args: nargs })
            }
            TyKind::GhostFn { params, ret } => {
                let mut nps: Vec<TyId> = Vec::with_capacity(params.len());
                for i in 0usize..params.len() {
                    nps.push(remap_ty_between_arenas(params[i], src, dst, cache, next));
                }
                let nr = remap_ty_between_arenas(*ret, src, dst, cache, next);
                dst.alloc_safe(TyKind::GhostFn { params: nps, ret: nr })
            }
            TyKind::Closure { def, args, kind, has_explicit_ret, row } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for i in 0usize..args.len() {
                    nargs.push(remap_generic_arg_between_arenas(&args[i], src, dst, cache, next));
                }
                let nrow = remap_effect_row_between_arenas(row, src, dst, cache, next);
                dst.alloc_safe(TyKind::Closure {
                    def: *def,
                    args: nargs,
                    kind: *kind,
                    has_explicit_ret: *has_explicit_ret,
                    row: nrow,
                })
            }
            TyKind::ImplTrait { bounds, captured_generics } => {
                let mut nbounds: Vec<TraitRef> = Vec::with_capacity(bounds.len());
                for i in 0usize..bounds.len() {
                    let mut bargs: Vec<GenericArgTy> = Vec::with_capacity(bounds[i].args.len());
                    for j in 0usize..bounds[i].args.len() {
                        bargs.push(remap_generic_arg_between_arenas(&bounds[i].args[j], src, dst, cache, next));
                    }
                    nbounds.push(TraitRef { def: bounds[i].def, args: bargs });
                }
                let mut ncaps: Vec<GenericArgTy> = Vec::with_capacity(captured_generics.len());
                for i in 0usize..captured_generics.len() {
                    ncaps.push(remap_generic_arg_between_arenas(&captured_generics[i], src, dst, cache, next));
                }
                dst.alloc_safe(TyKind::ImplTrait { bounds: nbounds, captured_generics: ncaps })
            }
            TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                let ns = remap_ty_between_arenas(*self_ty, src, dst, cache, next);
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(trait_ref.args.len());
                for i in 0usize..trait_ref.args.len() {
                    nargs.push(remap_generic_arg_between_arenas(&trait_ref.args[i], src, dst, cache, next));
                }
                dst.alloc_safe(TyKind::AssocProj {
                    self_ty: ns,
                    trait_ref: TraitRef { def: trait_ref.def, args: nargs },
                    assoc_def: *assoc_def,
                })
            }
        },
    };
    let _ = cache.insert(ty, out);
    out
}

fn remap_generic_arg_between_arenas(
    arg: &GenericArgTy,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    limit: u32,
) -> GenericArgTy with Alloc
    decreases limit
{
    if limit == 0u32 {
        return GenericArgTy::Lifetime(0u32);
    }
    match arg {
        GenericArgTy::Type(t) => GenericArgTy::Type(remap_ty_between_arenas(*t, src, dst, cache, limit - 1u32)),
        GenericArgTy::Const(c) => GenericArgTy::Const(*c),
        GenericArgTy::Lifetime(l) => GenericArgTy::Lifetime(*l),
        GenericArgTy::Effect(r) => GenericArgTy::Effect(remap_effect_row_between_arenas(r, src, dst, cache, limit - 1u32)),
    }
}

fn remap_effect_row_between_arenas(
    row: &EffectRow,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    limit: u32,
) -> EffectRow with Alloc
    decreases limit
{
    if limit == 0u32 {
        return EffectRow::empty();
    }
    let next = limit - 1u32;
    let mut atoms: Vec<EffectAtom> = Vec::with_capacity(row.atoms.len());
    for i in 0usize..row.atoms.len() {
        match &row.atoms[i] {
            EffectAtom::Named { def, args } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for j in 0usize..args.len() {
                    nargs.push(remap_generic_arg_between_arenas(&args[j], src, dst, cache, next));
                }
                atoms.push(EffectAtom::Named { def: *def, args: nargs });
            }
            EffectAtom::Param(p) => atoms.push(EffectAtom::Param(*p)),
            EffectAtom::Assoc { self_ty, trait_def, assoc_def } => atoms.push(EffectAtom::Assoc {
                self_ty: remap_ty_between_arenas(*self_ty, src, dst, cache, next),
                trait_def: *trait_def,
                assoc_def: *assoc_def,
            }),
            EffectAtom::DropOf(t) => atoms.push(EffectAtom::DropOf(remap_ty_between_arenas(*t, src, dst, cache, next))),
            EffectAtom::Div => atoms.push(EffectAtom::Div),
            EffectAtom::Trap => atoms.push(EffectAtom::Trap),
            EffectAtom::Infer(v) => atoms.push(EffectAtom::Infer(*v)),
        }
    }
    EffectRow { atoms }
}

fn remap_fn_sig_between_arenas(
    sig: &FnSigTy,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
) -> FnSigTy with Alloc {
    let mut param_tys: Vec<TyId> = Vec::with_capacity(sig.param_tys.len());
    for i in 0usize..sig.param_tys.len() {
        param_tys.push(remap_ty_between_arenas(sig.param_tys[i], src, dst, cache, 32u32));
    }
    let mut param_is_ghost: Vec<bool> = Vec::with_capacity(sig.param_is_ghost.len());
    for i in 0usize..sig.param_is_ghost.len() {
        param_is_ghost.push(sig.param_is_ghost[i]);
    }
    let exec_ret_ty = remap_ty_between_arenas(sig.exec_ret_ty, src, dst, cache, 32u32);
    let mut ghost_ret_tys: Vec<TyId> = Vec::with_capacity(sig.ghost_ret_tys.len());
    for i in 0usize..sig.ghost_ret_tys.len() {
        ghost_ret_tys.push(remap_ty_between_arenas(sig.ghost_ret_tys[i], src, dst, cache, 32u32));
    }
    let effect_row = remap_effect_row_between_arenas(&sig.effect_row, src, dst, cache, 32u32);
    let self_param_ty = match sig.self_param_ty {
        Option::Some(st) => Option::Some(remap_ty_between_arenas(st, src, dst, cache, 32u32)),
        Option::None => Option::None,
    };
    FnSigTy {
        def: sig.def,
        param_tys,
        param_is_ghost,
        exec_ret_ty,
        ghost_ret_tys,
        effect_row,
        has_self_ref: sig.has_self_ref,
        has_self_mut_ref: sig.has_self_mut_ref,
        self_param_ty,
        is_ghost_fn: sig.is_ghost_fn,
        is_law: sig.is_law,
    }
}

/// Computes the `mod::path` prefix for a `ModId` inside `res_map.mod_tree` (empty for `ModId::ROOT`).
fn resolve_mod_path_string(res_map: &ResolveMap, mod_id: ModId) -> String with Alloc {
    let mut parts: Vec<String> = Vec::new();
    let mut cur = mod_id;
    let max_depth = res_map.mod_tree.nodes.len() + 1usize;
    for _ in 0usize..max_depth {
        if cur == ModId::ROOT {
            break;
        }
        let idx = cur.index() as usize;
        if idx >= res_map.mod_tree.nodes.len() {
            break;
        }
        let node = &res_map.mod_tree.nodes[idx];
        parts.push(node.name.clone());
        match node.parent {
            Option::Some(p) => {
                if p == cur {
                    break;
                }
                cur = p;
            }
            Option::None => break,
        }
    }
    let mut out = String::new();
    let mut i = parts.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        if !out.is_empty() {
            out.push_str("::");
        }
        out.push_str(parts[i].as_str());
    }
    out
}

/// Portable single-crate type summary produced by `export_type_summary` and imported via
/// `TypeChecker::import_extern_summary` or `WorkspaceTypeEnv::import_summary`.
pub struct ExternTypeSummary {
    pub krate: CrateId,
    pub arena: TyArena,
    pub copy_defs: HashMap<DefId, bool>,
    pub copy_def_keys: Vec<DefId>,
    pub ghost_defs: HashMap<DefId, bool>,
    pub ghost_def_keys: Vec<DefId>,
    pub linear_defs: HashMap<DefId, bool>,
    pub linear_def_keys: Vec<DefId>,
    pub fn_sigs: HashMap<DefId, FnSigTy>,
    pub fn_sig_keys: Vec<DefId>,
    pub type_aliases: HashMap<DefId, TypeAliasSig>,
    pub type_alias_keys: Vec<DefId>,
    pub adt_arity: HashMap<DefId, usize>,
    pub adt_arity_keys: Vec<DefId>,
    pub adt_fields: HashMap<DefId, Vec<TyId>>,
    pub adt_field_keys: Vec<DefId>,
    pub struct_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub struct_tuple_field_keys: Vec<DefId>,
    pub enum_variants: HashMap<DefId, Vec<DefId>>,
    pub enum_variant_keys: Vec<DefId>,
    pub variant_parent: HashMap<DefId, DefId>,
    pub variant_parent_keys: Vec<DefId>,
    pub variant_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub variant_tuple_field_keys: Vec<DefId>,
    pub inherent_methods: HashMap<(DefId, String), FnSigTy>,
    pub inherent_method_keys: Vec<(DefId, String)>,
    pub trait_methods: HashMap<(DefId, String), FnSigTy>,
    pub trait_method_keys: Vec<(DefId, String)>,
    pub trait_impl_pairs: HashMap<(DefId, DefId), bool>,
    pub trait_impl_pair_keys: Vec<(DefId, DefId)>,
    pub assoc_ty_bindings: HashMap<(DefId, DefId, DefId), TyId>,
    pub assoc_ty_binding_keys: Vec<(DefId, DefId, DefId)>,
    pub drop_impl_rows: HashMap<DefId, EffectRow>,
    pub drop_impl_row_keys: Vec<DefId>,
    pub const_tys: HashMap<DefId, TyId>,
    pub const_ty_keys: Vec<DefId>,
    pub const_vals: HashMap<DefId, ConstVal>,
    pub const_val_keys: Vec<DefId>,
    pub lang_defs: Vec<(String, DefId)>,
    pub named_defs: Vec<(String, DefId)>,
}

/// Zero-copy shared workspace type environment passed by `&WorkspaceTypeEnv` into
/// `TypeChecker::check_crate_with_env`, `BorrowChecker`, and `LoanSolver`.
///
/// Recording each checked crate appends ONLY its exported signature/declaration types once in
/// O(decls_in_crate), while downstream crates query `Copy`/`Ghost`/`Linear` markers in O(1) with
/// zero copying and lazily import only the external signature `TyId`s they actually reference.
pub struct WorkspaceTypeEnv {
    pub arena: TyArena,
    pub copy_defs: HashMap<DefId, bool>,
    pub ghost_defs: HashMap<DefId, bool>,
    pub linear_defs: HashMap<DefId, bool>,
    pub fn_sigs: HashMap<DefId, FnSigTy>,
    pub type_aliases: HashMap<DefId, TypeAliasSig>,
    pub adt_arity: HashMap<DefId, usize>,
    pub adt_fields: HashMap<DefId, Vec<TyId>>,
    pub struct_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub enum_variants: HashMap<DefId, Vec<DefId>>,
    pub variant_parent: HashMap<DefId, DefId>,
    pub variant_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub inherent_methods: HashMap<(DefId, String), FnSigTy>,
    pub trait_methods: HashMap<(DefId, String), FnSigTy>,
    pub trait_impl_pairs: HashMap<(DefId, DefId), bool>,
    pub assoc_ty_bindings: HashMap<(DefId, DefId, DefId), TyId>,
    pub drop_impl_rows: HashMap<DefId, EffectRow>,
    pub const_tys: HashMap<DefId, TyId>,
    pub const_vals: HashMap<DefId, ConstVal>,
    pub lang_defs: HashMap<String, Vec<DefId>>,
    pub def_aliases: HashMap<DefId, DefId>,
    pub name_to_def: HashMap<(CrateId, String), DefId>,
    pub def_names: HashMap<DefId, String>,
    pub adt_named_fields: HashMap<(DefId, String), TyId>,
    pub adt_index_output: HashMap<DefId, TyId>,
    pub adt_deref_target: HashMap<DefId, TyId>,
    pub trait_methods_by_name: HashMap<String, Vec<DefId>>,
    pub assoc_ty_bound_eq: HashMap<(DefId, String), TyId>,
    pub assoc_def_names: HashMap<DefId, String>,
    pub trait_name_assoc: HashMap<(String, String), DefId>,
    pub fn_param_kinds: HashMap<DefId, Vec<u8>>,
}

impl WorkspaceTypeEnv {
    /// Creates an empty `WorkspaceTypeEnv`.
    pub fn new() -> WorkspaceTypeEnv with Alloc {
        WorkspaceTypeEnv {
            arena: TyArena::new(),
            copy_defs: HashMap::new(),
            ghost_defs: HashMap::new(),
            linear_defs: HashMap::new(),
            fn_sigs: HashMap::new(),
            type_aliases: HashMap::new(),
            adt_arity: HashMap::new(),
            adt_fields: HashMap::new(),
            struct_tuple_fields: HashMap::new(),
            enum_variants: HashMap::new(),
            variant_parent: HashMap::new(),
            variant_tuple_fields: HashMap::new(),
            inherent_methods: HashMap::new(),
            trait_methods: HashMap::new(),
            trait_impl_pairs: HashMap::new(),
            assoc_ty_bindings: HashMap::new(),
            drop_impl_rows: HashMap::new(),
            const_tys: HashMap::new(),
            const_vals: HashMap::new(),
            lang_defs: HashMap::new(),
            def_aliases: HashMap::new(),
            name_to_def: HashMap::new(),
            def_names: HashMap::new(),
            adt_named_fields: HashMap::new(),
            adt_index_output: HashMap::new(),
            adt_deref_target: HashMap::new(),
            trait_methods_by_name: HashMap::new(),
            assoc_ty_bound_eq: HashMap::new(),
            assoc_def_names: HashMap::new(),
            trait_name_assoc: HashMap::new(),
            fn_param_kinds: HashMap::new(),
        }
    }

    /// Resolves any external-export `DefId` alias to its canonical recorded `DefId` in O(1).
    pub fn canonical_def(&self, def: DefId) -> DefId {
        match self.def_aliases.get(&def) {
            Option::Some(c) => *c,
            Option::None => def,
        }
    }

    /// Returns `true` iff `def` is a recorded `Copy` ADT (O(1)).
    pub fn is_copy(&self, def: DefId) -> bool {
        let cd = self.canonical_def(def);
        match self.copy_defs.get(&cd) {
            Option::Some(true) => true,
            _ => match self.copy_defs.get(&def) {
                Option::Some(true) => true,
                _ => false,
            },
        }
    }

    /// Returns `true` iff `def` is a recorded `ghost` type, trait, or item (O(1)).
    pub fn is_ghost(&self, def: DefId) -> bool {
        let cd = self.canonical_def(def);
        match self.ghost_defs.get(&cd) {
            Option::Some(true) => true,
            _ => match self.ghost_defs.get(&def) {
                Option::Some(true) => true,
                _ => false,
            },
        }
    }

    /// Returns `true` iff `def` is a recorded `linear` (`!Discard`) ADT (O(1)).
    pub fn is_linear(&self, def: DefId) -> bool {
        let cd = self.canonical_def(def);
        match self.linear_defs.get(&cd) {
            Option::Some(true) => true,
            _ => match self.linear_defs.get(&def) {
                Option::Some(true) => true,
                _ => false,
            },
        }
    }

    /// Returns `true` iff `def` (or its canonical alias) is registered under `#[lang(key)]`.
    pub fn is_lang_def(&self, key: &str, def: DefId) -> bool with Alloc {
        let cd = self.canonical_def(def);
        match self.lang_defs.get(&String::from_str(key)) {
            Option::Some(ds) => {
                for i in 0usize..ds.len() {
                    if ds[i] == cd || ds[i] == def {
                        return true;
                    }
                }
                false
            }
            Option::None => false,
        }
    }

    fn record_lang_def(&mut self, key: String, def: DefId) with Alloc {
        let mut list: Vec<DefId> = match self.lang_defs.get(&key) {
            Option::Some(existing) => {
                let mut out: Vec<DefId> = Vec::with_capacity(existing.len() + 1usize);
                for i in 0usize..existing.len() {
                    if existing[i] == def {
                        return;
                    }
                    out.push(existing[i]);
                }
                out
            }
            Option::None => Vec::with_capacity(2usize),
        };
        list.push(def);
        let _ = self.lang_defs.insert(key, list);
    }

    /// Bridges an external `ws.exports` `DefId` (`export_def`) to the canonical `DefId` recorded
    /// during `record_crate` for `(export_def.krate, mod_path, name)` in O(1).
    pub fn bind_export_alias(&mut self, export_def: DefId, mod_path: &str, name: &str) with Alloc {
        let mut found: Option<DefId> = Option::None;
        if !mod_path.is_empty() {
            let mut full = String::with_capacity(mod_path.len() + name.len() + 2usize);
            full.push_str(mod_path);
            full.push_str("::");
            full.push_str(name);
            if let Option::Some(d) = self.name_to_def.get(&(export_def.krate, full)) {
                found = Option::Some(*d);
            }
        }
        if found.is_none() {
            if let Option::Some(d) = self.name_to_def.get(&(export_def.krate, String::from_str(name))) {
                found = Option::Some(*d);
            }
        }
        if let Option::Some(canon) = found {
            if export_def != canon {
                let _ = self.def_aliases.insert(export_def, canon);
                if self.is_copy(canon) {
                    let _ = self.copy_defs.insert(export_def, true);
                }
                if self.is_ghost(canon) {
                    let _ = self.ghost_defs.insert(export_def, true);
                }
                if self.is_linear(canon) {
                    let _ = self.linear_defs.insert(export_def, true);
                }
            }
        }
    }

    /// Records a checked crate's exported declarations, signatures, `Copy`/`Ghost`/`Linear`
    /// markers, type aliases, enum variants, methods, trait impls, and `#[lang]` keys in
    /// O(decls_in_crate), copying ONLY signature/declaration types into `self.arena`.
    pub fn record_crate(&mut self, res_map: &ResolveMap, table: &TypeTable) with Alloc {
        let krate = res_map.mod_tree.krate;
        let mut cache: HashMap<TyId, TyId> = HashMap::new();

        // Index item names (both `mod::path::Name` and bare `Name`) and `#[lang]` keys.
        for i in 0usize..res_map.defs.len() {
            let di = &res_map.defs[i];
            if di.is_ghost {
                let _ = self.ghost_defs.insert(di.id, true);
            }
            if di.is_linear {
                let _ = self.linear_defs.insert(di.id, true);
            }
            if let Option::Some(lk) = &di.lang_key {
                self.record_lang_def(lk.clone(), di.id);
            }
            let is_top_decl = match di.kind {
                DefKind::Struct
                | DefKind::Enum
                | DefKind::TypeAlias
                | DefKind::PrimType
                | DefKind::Trait
                | DefKind::Effect
                | DefKind::EffectAlias
                | DefKind::Fn
                | DefKind::AsmFn
                | DefKind::Law
                | DefKind::Const => true,
                _ => false,
            };
            if is_top_decl && !di.name.is_empty() {
                let mpath = resolve_mod_path_string(res_map, di.def_mod);
                if !mpath.is_empty() {
                    let mut full = String::with_capacity(mpath.len() + di.name.len() + 2usize);
                    full.push_str(mpath.as_str());
                    full.push_str("::");
                    full.push_str(di.name.as_str());
                    let _ = self.name_to_def.insert((krate, full), di.id);
                }
                let bare_key = (krate, di.name.clone());
                if !self.name_to_def.contains_key(&bare_key) {
                    let _ = self.name_to_def.insert(bare_key, di.id);
                }
            }
        }

        // Copy markers (`Copy`, `Ghost`, `Linear`).
        for i in 0usize..table.copy_def_keys.len() {
            let d = table.copy_def_keys[i];
            if let Option::Some(true) = table.copy_defs.get(&d) {
                let _ = self.copy_defs.insert(d, true);
            }
        }
        for i in 0usize..table.ghost_def_keys.len() {
            let d = table.ghost_def_keys[i];
            if let Option::Some(true) = table.ghost_defs.get(&d) {
                let _ = self.ghost_defs.insert(d, true);
            }
        }
        for i in 0usize..table.linear_def_keys.len() {
            let d = table.linear_def_keys[i];
            if let Option::Some(true) = table.linear_defs.get(&d) {
                let _ = self.linear_defs.insert(d, true);
            }
        }

        // Function / law / method / op signatures.
        for i in 0usize..table.fn_sig_keys.len() {
            let d = table.fn_sig_keys[i];
            if let Option::Some(sig) = table.fn_sigs.get(&d) {
                let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut self.arena, &mut cache);
                let _ = self.fn_sigs.insert(d, mapped);
            }
        }

        // Type aliases.
        for i in 0usize..table.type_alias_keys.len() {
            let d = table.type_alias_keys[i];
            if let Option::Some(ta) = table.type_aliases.get(&d) {
                let ma = remap_ty_between_arenas(ta.aliased, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.type_aliases.insert(d, TypeAliasSig { def: ta.def, param_count: ta.param_count, aliased: ma });
            }
        }

        // ADT generic arity & structural fields.
        for i in 0usize..table.adt_arity_keys.len() {
            let d = table.adt_arity_keys[i];
            if let Option::Some(ar) = table.adt_arity.get(&d) {
                let _ = self.adt_arity.insert(d, *ar);
            }
        }
        for i in 0usize..table.adt_field_keys.len() {
            let d = table.adt_field_keys[i];
            if let Option::Some(fs) = table.adt_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.adt_fields.insert(d, mfs);
            }
        }
        for i in 0usize..table.struct_tuple_field_keys.len() {
            let d = table.struct_tuple_field_keys[i];
            if let Option::Some(fs) = table.struct_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.struct_tuple_fields.insert(d, mfs);
            }
        }

        // Enum variants & parents & tuple-variant payloads.
        for i in 0usize..table.enum_variant_keys.len() {
            let d = table.enum_variant_keys[i];
            if let Option::Some(vs) = table.enum_variants.get(&d) {
                let mut mvs: Vec<DefId> = Vec::with_capacity(vs.len());
                for j in 0usize..vs.len() {
                    mvs.push(vs[j]);
                }
                if !self.enum_variants.contains_key(&d) {
                    self.enum_variant_keys.push(d);
                }
                let _ = self.enum_variants.insert(d, mvs);
            }
        }
        for i in 0usize..table.variant_parent_keys.len() {
            let d = table.variant_parent_keys[i];
            if let Option::Some(p) = table.variant_parent.get(&d) {
                if !self.variant_parent.contains_key(&d) {
                    self.variant_parent_keys.push(d);
                }
                let _ = self.variant_parent.insert(d, *p);
            }
        }
        for i in 0usize..table.variant_tuple_field_keys.len() {
            let d = table.variant_tuple_field_keys[i];
            if let Option::Some(fs) = table.variant_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut self.arena, &mut cache, 32u32));
                }
                if !self.variant_tuple_fields.contains_key(&d) {
                    self.variant_tuple_field_keys.push(d);
                }
                let _ = self.variant_tuple_fields.insert(d, mfs);
            }
        }

        // Inherent & trait methods.
        for i in 0usize..table.inherent_method_keys.len() {
            let k = &table.inherent_method_keys[i];
            if let Option::Some(sig) = table.inherent_methods.get(k) {
                let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut self.arena, &mut cache);
                let _ = self.inherent_methods.insert((k.0, k.1.clone()), mapped);
            }
        }
        for i in 0usize..table.trait_method_keys.len() {
            let k = &table.trait_method_keys[i];
            if let Option::Some(sig) = table.trait_methods.get(k) {
                let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut self.arena, &mut cache);
                let _ = self.trait_methods.insert((k.0, k.1.clone()), mapped);
                self.record_trait_method_name(k.1.clone(), k.0);
            }
        }

        // Trait impl pairs, associated type bindings, and explicit `Drop` impl rows.
        for i in 0usize..table.trait_impl_pair_keys.len() {
            let k = table.trait_impl_pair_keys[i];
            let _ = self.trait_impl_pairs.insert(k, true);
        }
        for i in 0usize..table.assoc_ty_binding_keys.len() {
            let k = table.assoc_ty_binding_keys[i];
            if let Option::Some(t) = table.assoc_ty_bindings.get(&k) {
                let mt = remap_ty_between_arenas(*t, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.assoc_ty_bindings.insert(k, mt);
            }
        }
        for i in 0usize..table.drop_impl_row_keys.len() {
            let d = table.drop_impl_row_keys[i];
            if let Option::Some(dr) = table.drop_impl_rows.get(&d) {
                let mdr = remap_effect_row_between_arenas(dr, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.drop_impl_rows.insert(d, mdr);
            }
        }

        // Const item types & evaluated values.
        for i in 0usize..table.const_ty_keys.len() {
            let d = table.const_ty_keys[i];
            if let Option::Some(t) = table.const_tys.get(&d) {
                let mt = remap_ty_between_arenas(*t, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.const_tys.insert(d, mt);
            }
        }
        for i in 0usize..table.const_val_keys.len() {
            let d = table.const_val_keys[i];
            if let Option::Some(cv) = table.const_vals.get(&d) {
                let _ = self.const_vals.insert(d, *cv);
            }
        }
        for i in 0usize..table.def_name_keys.len() {
            let d = table.def_name_keys[i];
            if let Option::Some(nm) = table.def_names.get(&d) {
                let _ = self.def_names.insert(d, nm.clone());
            }
        }
        for i in 0usize..table.adt_named_field_keys.len() {
            let k = &table.adt_named_field_keys[i];
            if let Option::Some(ft) = table.adt_named_fields.get(k) {
                let mft = remap_ty_between_arenas(*ft, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.adt_named_fields.insert((k.0, k.1.clone()), mft);
            }
        }
        for i in 0usize..table.adt_index_output_keys.len() {
            let d = table.adt_index_output_keys[i];
            if let Option::Some(ot) = table.adt_index_output.get(&d) {
                let mot = remap_ty_between_arenas(*ot, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.adt_index_output.insert(d, mot);
            }
        }
        for i in 0usize..table.adt_deref_target_keys.len() {
            let d = table.adt_deref_target_keys[i];
            if let Option::Some(dt) = table.adt_deref_target.get(&d) {
                let mdt = remap_ty_between_arenas(*dt, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.adt_deref_target.insert(d, mdt);
            }
        }
        for i in 0usize..table.assoc_ty_bound_eq_keys.len() {
            let k = &table.assoc_ty_bound_eq_keys[i];
            if let Option::Some(bt) = table.assoc_ty_bound_eq.get(k) {
                let mbt = remap_ty_between_arenas(*bt, &table.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.assoc_ty_bound_eq.insert((k.0, k.1.clone()), mbt);
            }
        }
        for i in 0usize..table.assoc_def_name_keys.len() {
            let d = table.assoc_def_name_keys[i];
            if let Option::Some(nm) = table.assoc_def_names.get(&d) {
                let _ = self.assoc_def_names.insert(d, nm.clone());
            }
        }
        for i in 0usize..table.trait_name_assoc_keys.len() {
            let k = &table.trait_name_assoc_keys[i];
            if let Option::Some(ad) = table.trait_name_assoc.get(k) {
                let _ = self.trait_name_assoc.insert((k.0.clone(), k.1.clone()), *ad);
            }
        }
        for i in 0usize..table.fn_param_kind_keys.len() {
            let d = table.fn_param_kind_keys[i];
            if let Option::Some(ks) = table.fn_param_kinds.get(&d) {
                let mut kc: Vec<u8> = Vec::with_capacity(ks.len());
                for j in 0usize..ks.len() { kc.push(ks[j]); }
                let _ = self.fn_param_kinds.insert(d, kc);
            }
        }
    }

    /// Indexes `(method_name -> trait_def)` for O(1) trait method lookup.
    pub fn record_trait_method_name(&mut self, mname: String, trait_def: DefId) with Alloc {
        let mut list: Vec<DefId> = match self.trait_methods_by_name.get(&mname) {
            Option::Some(existing) => {
                let mut out: Vec<DefId> = Vec::with_capacity(existing.len() + 1usize);
                for i in 0usize..existing.len() {
                    if existing[i] == trait_def {
                        return;
                    }
                    out.push(existing[i]);
                }
                out
            }
            Option::None => Vec::with_capacity(1usize),
        };
        list.push(trait_def);
        let _ = self.trait_methods_by_name.insert(mname, list);
    }

    /// Merges a portable `ExternTypeSummary` into `self` in O(items_in_ext).
    pub fn import_summary(&mut self, ext: &ExternTypeSummary) with Alloc {
        let mut cache: HashMap<TyId, TyId> = HashMap::new();
        for i in 0usize..ext.lang_defs.len() {
            self.record_lang_def(ext.lang_defs[i].0.clone(), ext.lang_defs[i].1);
        }
        for i in 0usize..ext.named_defs.len() {
            let key = (ext.krate, ext.named_defs[i].0.clone());
            if !self.name_to_def.contains_key(&key) {
                let _ = self.name_to_def.insert(key, ext.named_defs[i].1);
            }
        }
        for i in 0usize..ext.copy_def_keys.len() {
            let _ = self.copy_defs.insert(ext.copy_def_keys[i], true);
        }
        for i in 0usize..ext.ghost_def_keys.len() {
            let _ = self.ghost_defs.insert(ext.ghost_def_keys[i], true);
        }
        for i in 0usize..ext.linear_def_keys.len() {
            let _ = self.linear_defs.insert(ext.linear_def_keys[i], true);
        }
        for i in 0usize..ext.fn_sig_keys.len() {
            let d = ext.fn_sig_keys[i];
            if let Option::Some(sig) = ext.fn_sigs.get(&d) {
                let mapped = remap_fn_sig_between_arenas(sig, &ext.arena, &mut self.arena, &mut cache);
                let _ = self.fn_sigs.insert(d, mapped);
            }
        }
        for i in 0usize..ext.type_alias_keys.len() {
            let d = ext.type_alias_keys[i];
            if let Option::Some(ta) = ext.type_aliases.get(&d) {
                let ma = remap_ty_between_arenas(ta.aliased, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.type_aliases.insert(d, TypeAliasSig { def: ta.def, param_count: ta.param_count, aliased: ma });
            }
        }
        for i in 0usize..ext.adt_arity_keys.len() {
            let d = ext.adt_arity_keys[i];
            if let Option::Some(ar) = ext.adt_arity.get(&d) {
                let _ = self.adt_arity.insert(d, *ar);
            }
        }
        for i in 0usize..ext.adt_field_keys.len() {
            let d = ext.adt_field_keys[i];
            if let Option::Some(fs) = ext.adt_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.adt_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.struct_tuple_field_keys.len() {
            let d = ext.struct_tuple_field_keys[i];
            if let Option::Some(fs) = ext.struct_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.struct_tuple_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.enum_variant_keys.len() {
            let d = ext.enum_variant_keys[i];
            if let Option::Some(vs) = ext.enum_variants.get(&d) {
                let mut mvs: Vec<DefId> = Vec::with_capacity(vs.len());
                for j in 0usize..vs.len() {
                    mvs.push(vs[j]);
                }
                if !self.enum_variants.contains_key(&d) {
                    self.enum_variant_keys.push(d);
                }
                let _ = self.enum_variants.insert(d, mvs);
            }
        }
        for i in 0usize..ext.variant_parent_keys.len() {
            let d = ext.variant_parent_keys[i];
            if let Option::Some(p) = ext.variant_parent.get(&d) {
                if !self.variant_parent.contains_key(&d) {
                    self.variant_parent_keys.push(d);
                }
                let _ = self.variant_parent.insert(d, *p);
            }
        }
        for i in 0usize..ext.variant_tuple_field_keys.len() {
            let d = ext.variant_tuple_field_keys[i];
            if let Option::Some(fs) = ext.variant_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                if !self.variant_tuple_fields.contains_key(&d) {
                    self.variant_tuple_field_keys.push(d);
                }
                let _ = self.variant_tuple_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.inherent_method_keys.len() {
            let k = &ext.inherent_method_keys[i];
            if let Option::Some(sig) = ext.inherent_methods.get(k) {
                let mapped = remap_fn_sig_between_arenas(sig, &ext.arena, &mut self.arena, &mut cache);
                let _ = self.inherent_methods.insert((k.0, k.1.clone()), mapped);
            }
        }
        for i in 0usize..ext.trait_method_keys.len() {
            let k = &ext.trait_method_keys[i];
            if let Option::Some(sig) = ext.trait_methods.get(k) {
                let mapped = remap_fn_sig_between_arenas(sig, &ext.arena, &mut self.arena, &mut cache);
                let _ = self.trait_methods.insert((k.0, k.1.clone()), mapped);
            }
        }
        for i in 0usize..ext.trait_impl_pair_keys.len() {
            let _ = self.trait_impl_pairs.insert(ext.trait_impl_pair_keys[i], true);
        }
        for i in 0usize..ext.assoc_ty_binding_keys.len() {
            let k = ext.assoc_ty_binding_keys[i];
            if let Option::Some(t) = ext.assoc_ty_bindings.get(&k) {
                let mt = remap_ty_between_arenas(*t, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.assoc_ty_bindings.insert(k, mt);
            }
        }
        for i in 0usize..ext.drop_impl_row_keys.len() {
            let d = ext.drop_impl_row_keys[i];
            if let Option::Some(dr) = ext.drop_impl_rows.get(&d) {
                let mdr = remap_effect_row_between_arenas(dr, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.drop_impl_rows.insert(d, mdr);
            }
        }
        for i in 0usize..ext.const_ty_keys.len() {
            let d = ext.const_ty_keys[i];
            if let Option::Some(t) = ext.const_tys.get(&d) {
                let mt = remap_ty_between_arenas(*t, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.const_tys.insert(d, mt);
            }
        }
        for i in 0usize..ext.const_val_keys.len() {
            let d = ext.const_val_keys[i];
            if let Option::Some(cv) = ext.const_vals.get(&d) {
                let _ = self.const_vals.insert(d, *cv);
            }
        }
    }
}

/// Exports a portable `ExternTypeSummary` for a checked crate in O(decls_in_crate).
pub fn export_type_summary(
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    table: &TypeTable,
) -> ExternTypeSummary with Alloc {
    let _ = (files, ast);
    let mut arena = TyArena::new();
    let mut cache: HashMap<TyId, TyId> = HashMap::new();
    let mut copy_defs: HashMap<DefId, bool> = HashMap::new();
    let mut copy_def_keys: Vec<DefId> = Vec::new();
    let mut ghost_defs: HashMap<DefId, bool> = HashMap::new();
    let mut ghost_def_keys: Vec<DefId> = Vec::new();
    let mut linear_defs: HashMap<DefId, bool> = HashMap::new();
    let mut linear_def_keys: Vec<DefId> = Vec::new();
    let mut fn_sigs: HashMap<DefId, FnSigTy> = HashMap::new();
    let mut fn_sig_keys: Vec<DefId> = Vec::new();
    let mut type_aliases: HashMap<DefId, TypeAliasSig> = HashMap::new();
    let mut type_alias_keys: Vec<DefId> = Vec::new();
    let mut adt_arity: HashMap<DefId, usize> = HashMap::new();
    let mut adt_arity_keys: Vec<DefId> = Vec::new();
    let mut adt_fields: HashMap<DefId, Vec<TyId>> = HashMap::new();
    let mut adt_field_keys: Vec<DefId> = Vec::new();
    let mut struct_tuple_fields: HashMap<DefId, Vec<TyId>> = HashMap::new();
    let mut struct_tuple_field_keys: Vec<DefId> = Vec::new();
    let mut enum_variants: HashMap<DefId, Vec<DefId>> = HashMap::new();
    let mut enum_variant_keys: Vec<DefId> = Vec::new();
    let mut variant_parent: HashMap<DefId, DefId> = HashMap::new();
    let mut variant_parent_keys: Vec<DefId> = Vec::new();
    let mut variant_tuple_fields: HashMap<DefId, Vec<TyId>> = HashMap::new();
    let mut variant_tuple_field_keys: Vec<DefId> = Vec::new();
    let mut inherent_methods: HashMap<(DefId, String), FnSigTy> = HashMap::new();
    let mut inherent_method_keys: Vec<(DefId, String)> = Vec::new();
    let mut trait_methods: HashMap<(DefId, String), FnSigTy> = HashMap::new();
    let mut trait_method_keys: Vec<(DefId, String)> = Vec::new();
    let mut trait_impl_pairs: HashMap<(DefId, DefId), bool> = HashMap::new();
    let mut trait_impl_pair_keys: Vec<(DefId, DefId)> = Vec::new();
    let mut assoc_ty_bindings: HashMap<(DefId, DefId, DefId), TyId> = HashMap::new();
    let mut assoc_ty_binding_keys: Vec<(DefId, DefId, DefId)> = Vec::new();
    let mut drop_impl_rows: HashMap<DefId, EffectRow> = HashMap::new();
    let mut drop_impl_row_keys: Vec<DefId> = Vec::new();
    let mut const_tys: HashMap<DefId, TyId> = HashMap::new();
    let mut const_ty_keys: Vec<DefId> = Vec::new();
    let mut const_vals: HashMap<DefId, ConstVal> = HashMap::new();
    let mut const_val_keys: Vec<DefId> = Vec::new();
    let mut lang_defs: Vec<(String, DefId)> = Vec::new();
    let mut named_defs: Vec<(String, DefId)> = Vec::new();

    for i in 0usize..res_map.defs.len() {
        let di = &res_map.defs[i];
        if let Option::Some(lk) = &di.lang_key {
            lang_defs.push((lk.clone(), di.id));
        }
        if !di.name.is_empty() {
            let mpath = resolve_mod_path_string(res_map, di.def_mod);
            if !mpath.is_empty() {
                let mut full = String::with_capacity(mpath.len() + di.name.len() + 2usize);
                full.push_str(mpath.as_str());
                full.push_str("::");
                full.push_str(di.name.as_str());
                named_defs.push((full, di.id));
            }
            named_defs.push((di.name.clone(), di.id));
        }
    }
    for i in 0usize..table.copy_def_keys.len() {
        let d = table.copy_def_keys[i];
        if let Option::Some(true) = table.copy_defs.get(&d) {
            let _ = copy_defs.insert(d, true);
            copy_def_keys.push(d);
        }
    }
    for i in 0usize..table.ghost_def_keys.len() {
        let d = table.ghost_def_keys[i];
        if let Option::Some(true) = table.ghost_defs.get(&d) {
            let _ = ghost_defs.insert(d, true);
            ghost_def_keys.push(d);
        }
    }
    for i in 0usize..table.linear_def_keys.len() {
        let d = table.linear_def_keys[i];
        if let Option::Some(true) = table.linear_defs.get(&d) {
            let _ = linear_defs.insert(d, true);
            linear_def_keys.push(d);
        }
    }
    for i in 0usize..table.fn_sig_keys.len() {
        let d = table.fn_sig_keys[i];
        if let Option::Some(sig) = table.fn_sigs.get(&d) {
            let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut arena, &mut cache);
            let _ = fn_sigs.insert(d, mapped);
            fn_sig_keys.push(d);
        }
    }
    for i in 0usize..table.type_alias_keys.len() {
        let d = table.type_alias_keys[i];
        if let Option::Some(ta) = table.type_aliases.get(&d) {
            let ma = remap_ty_between_arenas(ta.aliased, &table.arena, &mut arena, &mut cache, 32u32);
            let _ = type_aliases.insert(d, TypeAliasSig { def: ta.def, param_count: ta.param_count, aliased: ma });
            type_alias_keys.push(d);
        }
    }
    for i in 0usize..table.adt_arity_keys.len() {
        let d = table.adt_arity_keys[i];
        if let Option::Some(ar) = table.adt_arity.get(&d) {
            let _ = adt_arity.insert(d, *ar);
            adt_arity_keys.push(d);
        }
    }
    for i in 0usize..table.adt_field_keys.len() {
        let d = table.adt_field_keys[i];
        if let Option::Some(fs) = table.adt_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut arena, &mut cache, 32u32));
            }
            let _ = adt_fields.insert(d, mfs);
            adt_field_keys.push(d);
        }
    }
    for i in 0usize..table.struct_tuple_field_keys.len() {
        let d = table.struct_tuple_field_keys[i];
        if let Option::Some(fs) = table.struct_tuple_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut arena, &mut cache, 32u32));
            }
            let _ = struct_tuple_fields.insert(d, mfs);
            struct_tuple_field_keys.push(d);
        }
    }
    for i in 0usize..table.enum_variant_keys.len() {
        let d = table.enum_variant_keys[i];
        if let Option::Some(vs) = table.enum_variants.get(&d) {
            let mut mvs: Vec<DefId> = Vec::with_capacity(vs.len());
            for j in 0usize..vs.len() {
                mvs.push(vs[j]);
            }
            let _ = enum_variants.insert(d, mvs);
            enum_variant_keys.push(d);
        }
    }
    for i in 0usize..table.variant_parent_keys.len() {
        let d = table.variant_parent_keys[i];
        if let Option::Some(p) = table.variant_parent.get(&d) {
            let _ = variant_parent.insert(d, *p);
            variant_parent_keys.push(d);
        }
    }
    for i in 0usize..table.variant_tuple_field_keys.len() {
        let d = table.variant_tuple_field_keys[i];
        if let Option::Some(fs) = table.variant_tuple_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(remap_ty_between_arenas(fs[j], &table.arena, &mut arena, &mut cache, 32u32));
            }
            let _ = variant_tuple_fields.insert(d, mfs);
            variant_tuple_field_keys.push(d);
        }
    }
    for i in 0usize..table.inherent_method_keys.len() {
        let k = &table.inherent_method_keys[i];
        if let Option::Some(sig) = table.inherent_methods.get(k) {
            let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut arena, &mut cache);
            let _ = inherent_methods.insert((k.0, k.1.clone()), mapped);
            inherent_method_keys.push((k.0, k.1.clone()));
        }
    }
    for i in 0usize..table.trait_method_keys.len() {
        let k = &table.trait_method_keys[i];
        if let Option::Some(sig) = table.trait_methods.get(k) {
            let mapped = remap_fn_sig_between_arenas(sig, &table.arena, &mut arena, &mut cache);
            let _ = trait_methods.insert((k.0, k.1.clone()), mapped);
            trait_method_keys.push((k.0, k.1.clone()));
        }
    }
    for i in 0usize..table.trait_impl_pair_keys.len() {
        let k = table.trait_impl_pair_keys[i];
        let _ = trait_impl_pairs.insert(k, true);
        trait_impl_pair_keys.push(k);
    }
    for i in 0usize..table.assoc_ty_binding_keys.len() {
        let k = table.assoc_ty_binding_keys[i];
        if let Option::Some(t) = table.assoc_ty_bindings.get(&k) {
            let mt = remap_ty_between_arenas(*t, &table.arena, &mut arena, &mut cache, 32u32);
            let _ = assoc_ty_bindings.insert(k, mt);
            assoc_ty_binding_keys.push(k);
        }
    }
    for i in 0usize..table.drop_impl_row_keys.len() {
        let d = table.drop_impl_row_keys[i];
        if let Option::Some(dr) = table.drop_impl_rows.get(&d) {
            let mdr = remap_effect_row_between_arenas(dr, &table.arena, &mut arena, &mut cache, 32u32);
            let _ = drop_impl_rows.insert(d, mdr);
            drop_impl_row_keys.push(d);
        }
    }
    for i in 0usize..table.const_ty_keys.len() {
        let d = table.const_ty_keys[i];
        if let Option::Some(t) = table.const_tys.get(&d) {
            let mt = remap_ty_between_arenas(*t, &table.arena, &mut arena, &mut cache, 32u32);
            let _ = const_tys.insert(d, mt);
            const_ty_keys.push(d);
        }
    }
    for i in 0usize..table.const_val_keys.len() {
        let d = table.const_val_keys[i];
        if let Option::Some(cv) = table.const_vals.get(&d) {
            let _ = const_vals.insert(d, *cv);
            const_val_keys.push(d);
        }
    }

    ExternTypeSummary {
        krate: res_map.mod_tree.krate,
        arena,
        copy_defs,
        copy_def_keys,
        ghost_defs,
        ghost_def_keys,
        linear_defs,
        linear_def_keys,
        fn_sigs,
        fn_sig_keys,
        type_aliases,
        type_alias_keys,
        adt_arity,
        adt_arity_keys,
        adt_fields,
        adt_field_keys,
        struct_tuple_fields,
        struct_tuple_field_keys,
        enum_variants,
        enum_variant_keys,
        variant_parent,
        variant_parent_keys,
        variant_tuple_fields,
        variant_tuple_field_keys,
        inherent_methods,
        inherent_method_keys,
        trait_methods,
        trait_method_keys,
        trait_impl_pairs,
        trait_impl_pair_keys,
        assoc_ty_bindings,
        assoc_ty_binding_keys,
        drop_impl_rows,
        drop_impl_row_keys,
        const_tys,
        const_ty_keys,
        const_vals,
        const_val_keys,
        lang_defs,
        named_defs,
    }
}

/// Complete typed tables produced by `TypeChecker::check_crate`, consumed by `loans.tl`,
/// `borrow.tl`, `effects.tl`, `modes.tl`, `proof_types.tl`, `spec_wf.tl`, `check8.tl`, and `hir.tl`.
pub struct TypeTable {
    pub arena: TyArena,
    pub fn_sigs: HashMap<DefId, FnSigTy>,
    pub expr_tys: HashMap<ExprId, TyId>,
    pub pat_tys: HashMap<PatId, TyId>,
    pub local_tys: HashMap<LocalId, TyId>,
    pub try_decisions: HashMap<ExprId, TryDecision>,
    /// Resolved scrutinee-enum variants for `Resolution::ScrutineeVariantPending` patterns.
    pub resolved_pat_variants: HashMap<PatId, DefId>,
    /// Computed structural `T::Drop` rows cached per `TyId`.
    pub drop_rows: HashMap<TyId, EffectRow>,
    /// ADT definitions known to implement `Copy` (explicit `impl Copy`, `#[derive(Copy)]`, `ghost` ADTs, plus referenced cross-crate `Copy` ADTs).
    pub copy_defs: HashMap<DefId, bool>,
    /// Definitions marked `ghost` (local + referenced cross-crate).
    pub ghost_defs: HashMap<DefId, bool>,
    /// Definitions marked `linear` (`!Discard`, local + referenced cross-crate).
    pub linear_defs: HashMap<DefId, bool>,
    /// Exported type aliases, ADT arities/fields, enum variants, methods, trait impls, and consts.
    pub fn_sig_keys: Vec<DefId>,
    pub copy_def_keys: Vec<DefId>,
    pub ghost_def_keys: Vec<DefId>,
    pub linear_def_keys: Vec<DefId>,
    pub type_aliases: HashMap<DefId, TypeAliasSig>,
    pub type_alias_keys: Vec<DefId>,
    pub adt_arity: HashMap<DefId, usize>,
    pub adt_arity_keys: Vec<DefId>,
    pub adt_fields: HashMap<DefId, Vec<TyId>>,
    pub adt_field_keys: Vec<DefId>,
    pub struct_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub struct_tuple_field_keys: Vec<DefId>,
    pub enum_variants: HashMap<DefId, Vec<DefId>>,
    pub enum_variant_keys: Vec<DefId>,
    pub variant_parent: HashMap<DefId, DefId>,
    pub variant_parent_keys: Vec<DefId>,
    pub variant_tuple_fields: HashMap<DefId, Vec<TyId>>,
    pub variant_tuple_field_keys: Vec<DefId>,
    pub inherent_methods: HashMap<(DefId, String), FnSigTy>,
    pub inherent_method_keys: Vec<(DefId, String)>,
    pub trait_methods: HashMap<(DefId, String), FnSigTy>,
    pub trait_method_keys: Vec<(DefId, String)>,
    pub trait_impl_pairs: HashMap<(DefId, DefId), bool>,
    pub trait_impl_pair_keys: Vec<(DefId, DefId)>,
    pub assoc_ty_bindings: HashMap<(DefId, DefId, DefId), TyId>,
    pub assoc_ty_binding_keys: Vec<(DefId, DefId, DefId)>,
    pub drop_impl_rows: HashMap<DefId, EffectRow>,
    pub drop_impl_row_keys: Vec<DefId>,
    pub const_tys: HashMap<DefId, TyId>,
    pub const_ty_keys: Vec<DefId>,
    pub const_vals: HashMap<DefId, ConstVal>,
    pub const_val_keys: Vec<DefId>,
    pub def_names: HashMap<DefId, String>,
    pub def_name_keys: Vec<DefId>,
    pub adt_named_fields: HashMap<(DefId, String), TyId>,
    pub adt_named_field_keys: Vec<(DefId, String)>,
    pub adt_index_output: HashMap<DefId, TyId>,
    pub adt_index_output_keys: Vec<DefId>,
    pub adt_deref_target: HashMap<DefId, TyId>,
    pub adt_deref_target_keys: Vec<DefId>,
    pub assoc_ty_bound_eq: HashMap<(DefId, String), TyId>,
    pub assoc_ty_bound_eq_keys: Vec<(DefId, String)>,
    pub assoc_def_names: HashMap<DefId, String>,
    pub assoc_def_name_keys: Vec<DefId>,
    pub trait_name_assoc: HashMap<(String, String), DefId>,
    pub trait_name_assoc_keys: Vec<(String, String)>,
    pub fn_param_kinds: HashMap<DefId, Vec<u8>>,
    pub fn_param_kind_keys: Vec<DefId>,
    /// Resolved method `DefId` per `ExprKind::MethodCall` (for `loans.tl` / `borrow.tl`).
    pub resolved_method_defs: HashMap<ExprId, DefId>,
    /// Resolved `self` passing mode per `ExprKind::MethodCall` (`1=ByValue, 2=SharedRef, 3=MutRef`).
    pub method_self_passing: HashMap<ExprId, u8>,
    /// Per-function-body generic type parameter indices bounded by `#[lang("copy")]`.
    pub fn_copy_params: HashMap<BlockId, Vec<u32>>,
    /// Per-function-body generic type parameter indices bounded by `#[lang("fn")]` or `#[lang("fn_mut")]`.
    pub fn_borrow_callable_params: HashMap<BlockId, Vec<u32>>,
    /// Shorthand struct field initializer `(file, lo, hi) -> LocalId` for `borrow.tl` move tracking.
    pub shorthand_field_locals: HashMap<(u32, u32, u32), LocalId>,
}

/// Tracked metadata for an allocated integer-literal inference variable.
struct IntVarEntry {
    var: IntVarId,
    ty_id: TyId,
    is_shift_rhs: bool,
    is_ghost: bool,
    span: Span,
}

/// Recorded `impl Trait for SelfTy` entry used for trait bound checking and associated type projection.
struct TraitImplEntry {
    trait_def: DefId,
    self_def: Option<DefId>,
    self_ty: TyId,
    assoc_tys: Vec<(DefId, TyId)>,
    drop_row: Option<EffectRow>,
}

/// Recorded `Int -> Nat` or ghost well-formedness check note collected during typing (`0 <= e`, `b != 0`).
struct GhostWfNote {
    expr: ExprId,
    is_nat_nonneg: bool,
    span: Span,
}

/// Converts a byte-offset `Span` into a `door::types::SourceSpan` matching `loans.tl`/`borrow.tl`.
fn span_to_source_span(sp: Span) -> SourceSpan {
    let len = if sp.hi >= sp.lo { sp.hi - sp.lo } else { 0u32 };
    let line = if sp.file.index() < u32::MAX { sp.file.index() + 1u32 } else { u32::MAX };
    let col = if sp.lo < u32::MAX { sp.lo + 1u32 } else { u32::MAX };
    SourceSpan {
        file: Digest::ZERO,
        line,
        col,
        len,
    }
}

/// Emits a structured type-checker diagnostic through `effect Diag`.
fn emit_type_diag(
    code: &str,
    severity: DiagSeverity,
    message: &str,
    span: Option<Span>,
    help: Option<&str>,
) with Diag + Alloc {
    let help_owned = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    let src_span = match span {
        Option::Some(sp) => Option::Some(span_to_source_span(sp)),
        Option::None => Option::None,
    };
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity,
        message: String::from_str(message),
        span: src_span,
        obligation: Option::None,
        help: help_owned,
    });
}

fn int_suffix_to_ty(suffix: IntSuffix) -> Option<IntTy> {
    match suffix {
        IntSuffix::None => Option::None,
        IntSuffix::U8 => Option::Some(IntTy::U8),
        IntSuffix::U16 => Option::Some(IntTy::U16),
        IntSuffix::U32 => Option::Some(IntTy::U32),
        IntSuffix::U64 => Option::Some(IntTy::U64),
        IntSuffix::Usize => Option::Some(IntTy::Usize),
        IntSuffix::I8 => Option::Some(IntTy::I8),
        IntSuffix::I16 => Option::Some(IntTy::I16),
        IntSuffix::I32 => Option::Some(IntTy::I32),
        IntSuffix::I64 => Option::Some(IntTy::I64),
        IntSuffix::Isize => Option::Some(IntTy::Isize),
    }
}

fn prim_ty_name_to_prim(p: PrimTyName) -> Option<PrimTy> {
    match p {
        PrimTyName::U8 => Option::Some(PrimTy::Int(IntTy::U8)),
        PrimTyName::U16 => Option::Some(PrimTy::Int(IntTy::U16)),
        PrimTyName::U32 => Option::Some(PrimTy::Int(IntTy::U32)),
        PrimTyName::U64 => Option::Some(PrimTy::Int(IntTy::U64)),
        PrimTyName::Usize => Option::Some(PrimTy::Int(IntTy::Usize)),
        PrimTyName::I8 => Option::Some(PrimTy::Int(IntTy::I8)),
        PrimTyName::I16 => Option::Some(PrimTy::Int(IntTy::I16)),
        PrimTyName::I32 => Option::Some(PrimTy::Int(IntTy::I32)),
        PrimTyName::I64 => Option::Some(PrimTy::Int(IntTy::I64)),
        PrimTyName::Isize => Option::Some(PrimTy::Int(IntTy::Isize)),
        PrimTyName::Bool => Option::Some(PrimTy::Bool),
        PrimTyName::Char => Option::Some(PrimTy::Char),
        PrimTyName::Str => Option::Some(PrimTy::Str),
        PrimTyName::Nat => Option::Some(PrimTy::Nat),
        PrimTyName::Int => Option::Some(PrimTy::GhostInt),
        PrimTyName::Prop => Option::Some(PrimTy::Prop),
        PrimTyName::Seq => Option::None,
    }
}

fn is_numeric_prim(p: PrimTy) -> bool {
    match p {
        PrimTy::Int(_) | PrimTy::Nat | PrimTy::GhostInt => true,
        _ => false,
    }
}

fn prim_def_name_to_prim(name: &str) -> Option<PrimTy> {
    match name {
        "u8" => Option::Some(PrimTy::Int(IntTy::U8)),
        "u16" => Option::Some(PrimTy::Int(IntTy::U16)),
        "u32" => Option::Some(PrimTy::Int(IntTy::U32)),
        "u64" => Option::Some(PrimTy::Int(IntTy::U64)),
        "usize" => Option::Some(PrimTy::Int(IntTy::Usize)),
        "i8" => Option::Some(PrimTy::Int(IntTy::I8)),
        "i16" => Option::Some(PrimTy::Int(IntTy::I16)),
        "i32" => Option::Some(PrimTy::Int(IntTy::I32)),
        "i64" => Option::Some(PrimTy::Int(IntTy::I64)),
        "isize" => Option::Some(PrimTy::Int(IntTy::Isize)),
        "bool" => Option::Some(PrimTy::Bool),
        "char" => Option::Some(PrimTy::Char),
        "str" => Option::Some(PrimTy::Str),
        "Nat" | "nat" => Option::Some(PrimTy::Nat),
        "Int" | "int" => Option::Some(PrimTy::GhostInt),
        "Prop" | "prop" => Option::Some(PrimTy::Prop),
        _ => Option::None,
    }
}

/// Hindley-Milner + trait/associated-type checker for a resolved crate.
pub struct TypeChecker {
    arena: TyArena,
    next_ty_var: u32,
    next_int_var: u32,
    next_const_var: u32,
    next_eff_var: u32,
    ty_subst: HashMap<TyVarId, TyId>,
    int_subst: HashMap<IntVarId, PrimTy>,
    int_ty_subst: HashMap<IntVarId, TyId>,
    const_subst: HashMap<ConstVarId, ConstVal>,
    int_vars: Vec<IntVarEntry>,
    sized_vars: HashMap<TyVarId, bool>,
    discard_vars: HashMap<TyVarId, bool>,
    param_bounds: HashMap<u32, ImplicitBounds>,
    param_trait_bounds: HashMap<u32, Vec<DefId>>,
    copy_defs: HashMap<DefId, bool>,
    copy_def_keys: Vec<DefId>,
    ghost_defs: HashMap<DefId, bool>,
    ghost_def_keys: Vec<DefId>,
    linear_defs: HashMap<DefId, bool>,
    linear_def_keys: Vec<DefId>,
    type_aliases: HashMap<DefId, TypeAliasSig>,
    type_alias_keys: Vec<DefId>,
    adt_arity: HashMap<DefId, usize>,
    adt_arity_keys: Vec<DefId>,
    adt_param_is_const: HashMap<DefId, Vec<bool>>,
    adt_fields: HashMap<DefId, Vec<TyId>>,
    adt_field_keys: Vec<DefId>,
    struct_tuple_fields: HashMap<DefId, Vec<TyId>>,
    struct_tuple_field_keys: Vec<DefId>,
    enum_variants: HashMap<DefId, Vec<DefId>>,
    enum_variant_keys: Vec<DefId>,
    variant_parent: HashMap<DefId, DefId>,
    variant_parent_keys: Vec<DefId>,
    variant_tuple_fields: HashMap<DefId, Vec<TyId>>,
    variant_tuple_field_keys: Vec<DefId>,
    drop_impl_rows: HashMap<DefId, EffectRow>,
    drop_impl_row_keys: Vec<DefId>,
    trait_impls: Vec<TraitImplEntry>,
    trait_impl_pairs: HashMap<(DefId, DefId), bool>,
    trait_impl_pair_keys: Vec<(DefId, DefId)>,
    assoc_ty_bindings: HashMap<(DefId, DefId, DefId), TyId>,
    assoc_ty_binding_keys: Vec<(DefId, DefId, DefId)>,
    const_tys: HashMap<DefId, TyId>,
    const_ty_keys: Vec<DefId>,
    const_vals: HashMap<DefId, ConstVal>,
    const_val_keys: Vec<DefId>,
    span_to_def: HashMap<(u32, u32, u32), DefId>,
    def_names: HashMap<DefId, String>,
    def_name_keys: Vec<DefId>,
    /// Names of enum variants registered from a parsed dependency file (standalone units), used
    /// only to resolve unqualified variant patterns and to check `match` exhaustiveness.
    extern_variant_names: HashMap<DefId, String>,
    adt_named_fields: HashMap<(DefId, String), TyId>,
    adt_named_field_keys: Vec<(DefId, String)>,
    adt_index_output: HashMap<DefId, TyId>,
    adt_index_output_keys: Vec<DefId>,
    adt_deref_target: HashMap<DefId, TyId>,
    adt_deref_target_keys: Vec<DefId>,
    trait_methods_by_name: HashMap<String, Vec<DefId>>,
    local_def_aliases: HashMap<DefId, DefId>,
    export_to_local: HashMap<DefId, DefId>,
    assoc_ty_bound_eq: HashMap<(DefId, String), TyId>,
    assoc_ty_bound_eq_keys: Vec<(DefId, String)>,
    assoc_def_names: HashMap<DefId, String>,
    assoc_def_name_keys: Vec<DefId>,
    trait_name_assoc: HashMap<(String, String), DefId>,
    trait_name_assoc_keys: Vec<(String, String)>,
    param_assoc_eq_bounds: HashMap<u32, Vec<(String, TyId)>>,
    self_assoc_eq_bounds: HashMap<String, TyId>,
    current_trait_assoc_defs: HashMap<String, DefId>,
    current_trait_supertrait_names: Vec<String>,
    current_param_trait_names: HashMap<u32, Vec<String>>,
    fn_param_kinds: HashMap<DefId, Vec<u8>>,
    fn_param_kind_keys: Vec<DefId>,
    sources: HashMap<FileId, String>,
    shorthand_field_tys: HashMap<String, TyId>,
    active_local_by_name: HashMap<String, LocalId>,
    next_synth_method_def: u32,
    local_lang_defs: HashMap<String, Vec<DefId>>,
    imported_fn_sigs: HashMap<DefId, FnSigTy>,
    ext_ty_cache: HashMap<TyId, TyId>,
    ext_fn_sig_cache: HashMap<DefId, FnSigTy>,
    current_self_ty: Option<TyId>,
    current_self_param_ty: Option<TyId>,
    current_exec_ret_ty: Option<TyId>,
    const_param_tys: HashMap<DefId, TyId>,
    range_elem_tys: HashMap<ExprId, TyId>,
    sized_trait_def: Option<DefId>,
    discard_trait_def: Option<DefId>,
    copy_trait_def: Option<DefId>,
    drop_trait_def: Option<DefId>,
    try_trait_def: Option<DefId>,
    result_def: Option<DefId>,
    option_def: Option<DefId>,
    seq_def: Option<DefId>,
    ghost_wf_notes: Vec<GhostWfNote>,
    obligations: Vec<TraitObligation>,
}

impl TypeChecker {
    /// Ghost view of the next type-variable counter (for `pub` contracts over private fields).
    pub ghost fn next_ty_var_id(&self) -> u32 {
        self.next_ty_var
    }

    /// Ghost view of the number of interned types currently in the checker's arena.
    pub ghost fn arena_len(&self) -> usize {
        self.arena.tys.len()
    }

    /// Ghost view of the number of collected deferred trait obligations.
    pub ghost fn obligation_count(&self) -> usize {
        self.obligations.len()
    }

    /// Creates an empty `TypeChecker` ready to infer and check a crate.
    pub fn new() -> (tc: TypeChecker) with Alloc
        ensures tc.next_ty_var_id() == 0u32 && tc.obligation_count() == 0usize && tc.arena_len() == 0usize
    {
        TypeChecker {
            arena: TyArena::new(),
            next_ty_var: 0u32,
            next_int_var: 0u32,
            next_const_var: 0u32,
            next_eff_var: 0u32,
            ty_subst: HashMap::new(),
            int_subst: HashMap::new(),
            int_ty_subst: HashMap::new(),
            const_subst: HashMap::new(),
            int_vars: Vec::new(),
            sized_vars: HashMap::new(),
            discard_vars: HashMap::new(),
            param_bounds: HashMap::new(),
            param_trait_bounds: HashMap::new(),
            copy_defs: HashMap::new(),
            copy_def_keys: Vec::new(),
            ghost_defs: HashMap::new(),
            ghost_def_keys: Vec::new(),
            linear_defs: HashMap::new(),
            linear_def_keys: Vec::new(),
            type_aliases: HashMap::new(),
            type_alias_keys: Vec::new(),
            adt_arity: HashMap::new(),
            adt_arity_keys: Vec::new(),
            adt_param_is_const: HashMap::new(),
            adt_fields: HashMap::new(),
            adt_field_keys: Vec::new(),
            struct_tuple_fields: HashMap::new(),
            struct_tuple_field_keys: Vec::new(),
            enum_variants: HashMap::new(),
            enum_variant_keys: Vec::new(),
            variant_parent: HashMap::new(),
            variant_parent_keys: Vec::new(),
            variant_tuple_fields: HashMap::new(),
            variant_tuple_field_keys: Vec::new(),
            drop_impl_rows: HashMap::new(),
            drop_impl_row_keys: Vec::new(),
            trait_impls: Vec::new(),
            trait_impl_pairs: HashMap::new(),
            trait_impl_pair_keys: Vec::new(),
            assoc_ty_bindings: HashMap::new(),
            assoc_ty_binding_keys: Vec::new(),
            const_tys: HashMap::new(),
            const_ty_keys: Vec::new(),
            const_vals: HashMap::new(),
            const_val_keys: Vec::new(),
            span_to_def: HashMap::new(),
            def_names: HashMap::new(),
            def_name_keys: Vec::new(),
            extern_variant_names: HashMap::new(),
            adt_named_fields: HashMap::new(),
            adt_named_field_keys: Vec::new(),
            adt_index_output: HashMap::new(),
            adt_index_output_keys: Vec::new(),
            adt_deref_target: HashMap::new(),
            adt_deref_target_keys: Vec::new(),
            trait_methods_by_name: HashMap::new(),
            local_def_aliases: HashMap::new(),
            export_to_local: HashMap::new(),
            assoc_ty_bound_eq: HashMap::new(),
            assoc_ty_bound_eq_keys: Vec::new(),
            assoc_def_names: HashMap::new(),
            assoc_def_name_keys: Vec::new(),
            trait_name_assoc: HashMap::new(),
            trait_name_assoc_keys: Vec::new(),
            param_assoc_eq_bounds: HashMap::new(),
            self_assoc_eq_bounds: HashMap::new(),
            current_trait_assoc_defs: HashMap::new(),
            current_trait_supertrait_names: Vec::new(),
            current_param_trait_names: HashMap::new(),
            fn_param_kinds: HashMap::new(),
            fn_param_kind_keys: Vec::new(),
            sources: HashMap::new(),
            shorthand_field_tys: HashMap::new(),
            active_local_by_name: HashMap::new(),
            next_synth_method_def: 0x7100_0000u32,
            local_lang_defs: HashMap::new(),
            imported_fn_sigs: HashMap::new(),
            ext_ty_cache: HashMap::new(),
            ext_fn_sig_cache: HashMap::new(),
            current_self_ty: Option::None,
            current_self_param_ty: Option::None,
            current_exec_ret_ty: Option::None,
            const_param_tys: HashMap::new(),
            range_elem_tys: HashMap::new(),
            sized_trait_def: Option::None,
            discard_trait_def: Option::None,
            copy_trait_def: Option::None,
            drop_trait_def: Option::None,
            try_trait_def: Option::None,
            result_def: Option::None,
            option_def: Option::None,
            seq_def: Option::None,
            ghost_wf_notes: Vec::new(),
            obligations: Vec::new(),
        }
    }

    /// Registers a source file's UTF-8 text so field, method, and scrutinee-variant
    /// spans can be resolved to their exact declared types.
    /// Registers an external enum's arity, variants, parent mapping, and exact tuple-variant field generic parameter indices (zero hardcoded library names).
    pub fn seed_extern_enum_variants(
        &mut self,
        enum_def: DefId,
        arity: usize,
        var_defs: Vec<DefId>,
        var_field_params: Vec<Vec<u32>>,
    ) with Alloc {
        if !self.adt_arity.contains_key(&enum_def) {
            self.adt_arity_keys.push(enum_def);
        }
        let _ = self.adt_arity.insert(enum_def, arity);
        let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
        for i in 0usize..var_defs.len() {
            let vd = var_defs[i];
            if !self.variant_parent.contains_key(&vd) {
                self.variant_parent_keys.push(vd);
            }
            let _ = self.variant_parent.insert(vd, enum_def);
            if i < var_field_params.len() && var_field_params[i].len() > 0usize {
                let fps = &var_field_params[i];
                let mut fts: Vec<TyId> = Vec::with_capacity(fps.len());
                for fi in 0usize..fps.len() {
                    let pidx = fps[fi];
                    let k = if (pidx as usize) < arity {
                        TyKind::Param { index: pidx, span: sp }
                    } else {
                        TyKind::Error
                    };
                    fts.push(self.arena.alloc(k));
                }
                if !self.variant_tuple_fields.contains_key(&vd) {
                    self.variant_tuple_field_keys.push(vd);
                }
                let _ = self.variant_tuple_fields.insert(vd, fts);
            }
        }
        if !self.enum_variants.contains_key(&enum_def) {
            self.enum_variant_keys.push(enum_def);
        }
        let _ = self.enum_variants.insert(enum_def, var_defs);
    }

    pub fn register_source(&mut self, file: FileId, src: String) with Alloc {
        let _ = self.sources.insert(file, src);
    }

    /// Registers a local-to-canonical `DefId` bridge for the current file group so declarations
    /// referenced across intra-crate cycles or inline `mod` `use crate::...` unify identically.
    pub fn register_local_def_alias(&mut self, local_def: DefId, canon_def: DefId) with Alloc {
        if local_def != canon_def {
            let _ = self.local_def_aliases.insert(local_def, canon_def);
            let _ = self.export_to_local.insert(canon_def, local_def);
        }
    }

    fn canon_def(&self, def: DefId) -> DefId {
        match self.local_def_aliases.get(&def) {
            Option::Some(c) => *c,
            Option::None => def,
        }
    }

    fn ref_self_key(&self, ty: TyId) -> Option<DefId> {
        let base: u32 = 0x7000_0000u32;
        match self.arena.tys.get(self.resolve_ty(ty)) {
            Option::Some(t) => match &t.kind {
                TyKind::Ref { is_mut, inner, .. } => match self.arena.tys.get(self.resolve_ty(*inner)) {
                    Option::Some(it) => match &it.kind {
                        TyKind::Slice(_) => Option::Some(DefId::new(
                            CrateId::LANG,
                            base + (if *is_mut { 111u32 } else { 110u32 }),
                        )),
                        TyKind::Array { .. } => Option::Some(DefId::new(
                            CrateId::LANG,
                            base + (if *is_mut { 113u32 } else { 112u32 }),
                        )),
                        _ => Option::None,
                    },
                    Option::None => Option::None,
                },
                _ => Option::None,
            },
            Option::None => Option::None,
        }
    }

    fn span_ident(&self, sp: Span) -> String with Alloc {
        match self.sources.get(&sp.file) {
            Option::Some(src) => {
                let bs = src.as_bytes();
                let lo = sp.lo as usize;
                let hi = sp.hi as usize;
                if lo >= hi || hi > bs.len() {
                    return String::new();
                }
                let start = if hi - lo >= 2usize && bs[lo] == b'r' && bs[lo + 1usize] == b'#' {
                    lo + 2usize
                } else {
                    lo
                };
                if start >= hi {
                    return String::new();
                }
                let mut buf: Vec<u8> = Vec::with_capacity(hi - start);
                buf.extend_from_slice(bs.sub_slice(start, hi));
                match String::from_utf8(buf) {
                    Result::Ok(s) => s,
                    Result::Err(_) => String::new(),
                }
            }
            Option::None => String::new(),
        }
    }

    fn decl_ident_name(&self, di: DeclIdent) -> String with Alloc {
        match di {
            DeclIdent::Ident(sp) => self.span_ident(sp),
            DeclIdent::Splice(_) => String::new(),
        }
    }

    fn builtin_self_key(kind: &TyKind) -> Option<DefId> {
        let base: u32 = 0x7000_0000u32;
        match kind {
            TyKind::Prim(p) => {
                let tag: u32 = match *p {
                    PrimTy::Int(IntTy::U8) => 1u32,
                    PrimTy::Int(IntTy::U16) => 2u32,
                    PrimTy::Int(IntTy::U32) => 3u32,
                    PrimTy::Int(IntTy::U64) => 4u32,
                    PrimTy::Int(IntTy::Usize) => 5u32,
                    PrimTy::Int(IntTy::I8) => 6u32,
                    PrimTy::Int(IntTy::I16) => 7u32,
                    PrimTy::Int(IntTy::I32) => 8u32,
                    PrimTy::Int(IntTy::I64) => 9u32,
                    PrimTy::Int(IntTy::Isize) => 10u32,
                    PrimTy::Bool => 11u32,
                    PrimTy::Char => 12u32,
                    PrimTy::Str => 13u32,
                    PrimTy::Nat => 14u32,
                    PrimTy::GhostInt => 15u32,
                    PrimTy::Prop => 16u32,
                    PrimTy::Never => 17u32,
                };
                Option::Some(DefId::new(CrateId::LANG, base + tag))
            }
            TyKind::Slice(_) => Option::Some(DefId::new(CrateId::LANG, base + 100u32)),
            TyKind::Array { .. } => Option::Some(DefId::new(CrateId::LANG, base + 101u32)),
            TyKind::RawPtr { is_mut, .. } => {
                if *is_mut {
                    Option::Some(DefId::new(CrateId::LANG, base + 103u32))
                } else {
                    Option::Some(DefId::new(CrateId::LANG, base + 102u32))
                }
            }
            _ => Option::None,
        }
    }

    fn record_local_trait_method_name(&mut self, mname: String, trait_def: DefId) with Alloc {
        let mut list: Vec<DefId> = match self.trait_methods_by_name.get(&mname) {
            Option::Some(existing) => {
                let mut out: Vec<DefId> = Vec::with_capacity(existing.len() + 1usize);
                for i in 0usize..existing.len() {
                    if existing[i] == trait_def {
                        return;
                    }
                    out.push(existing[i]);
                }
                out
            }
            Option::None => Vec::with_capacity(1usize),
        };
        list.push(trait_def);
        let _ = self.trait_methods_by_name.insert(mname, list);
    }

    fn lookup_def_name(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<String> with Alloc {
        if let Option::Some(nm) = self.def_names.get(&def) {
            return Option::Some(nm.clone());
        }
        let cd = ext_env.canonical_def(def);
        if let Option::Some(nm) = ext_env.def_names.get(&cd) {
            return Option::Some(nm.clone());
        }
        if let Option::Some(nm) = ext_env.def_names.get(&def) {
            return Option::Some(nm.clone());
        }
        if let Option::Some(nm) = self.extern_variant_names.get(&def) {
            return Option::Some(nm.clone());
        }
        Option::None
    }

    /// Records the declared name of an enum variant registered by `seed_extern_enum_variants`.
    pub fn seed_extern_variant_name(&mut self, variant_def: DefId, name: &str) with Alloc {
        let _ = self.extern_variant_names.insert(variant_def, String::from_str(name));
    }

    fn lookup_named_field(
        &mut self,
        def: DefId,
        fname: &str,
        ext_env: &WorkspaceTypeEnv,
    ) -> Option<TyId> with Alloc {
        let key = (def, String::from_str(fname));
        if let Option::Some(ft) = self.adt_named_fields.get(&key) {
            return Option::Some(*ft);
        }
        let cd = ext_env.canonical_def(self.canon_def(def));
        if let Option::Some(ld) = self.export_to_local.get(&cd) {
            let lkey = (*ld, String::from_str(fname));
            if let Option::Some(ft) = self.adt_named_fields.get(&lkey) {
                return Option::Some(*ft);
            }
        }
        let ckey = (cd, String::from_str(fname));
        let ext_ft = match ext_env.adt_named_fields.get(&ckey) {
            Option::Some(ft) => Option::Some(*ft),
            Option::None => match ext_env.adt_named_fields.get(&key) {
                Option::Some(ft) => Option::Some(*ft),
                Option::None => Option::None,
            },
        };
        match ext_ft {
            Option::Some(ft) => {
                let lft = self.import_ext_ty(ft, ext_env);
                let _ = self.adt_named_fields.insert(key, lft);
                Option::Some(lft)
            }
            Option::None => Option::None,
        }
    }

    fn lookup_index_output(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<TyId> with Alloc {
        if let Option::Some(ot) = self.adt_index_output.get(&def) {
            return Option::Some(*ot);
        }
        let cd = ext_env.canonical_def(def);
        let ext_ot = match ext_env.adt_index_output.get(&cd) {
            Option::Some(ot) => Option::Some(*ot),
            Option::None => match ext_env.adt_index_output.get(&def) {
                Option::Some(ot) => Option::Some(*ot),
                Option::None => Option::None,
            },
        };
        match ext_ot {
            Option::Some(ot) => {
                let lot = self.import_ext_ty(ot, ext_env);
                let _ = self.adt_index_output.insert(def, lot);
                Option::Some(lot)
            }
            Option::None => Option::None,
        }
    }

    fn lookup_deref_target(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<TyId> with Alloc {
        if let Option::Some(dt) = self.adt_deref_target.get(&def) {
            return Option::Some(*dt);
        }
        let cd = ext_env.canonical_def(def);
        let ext_dt = match ext_env.adt_deref_target.get(&cd) {
            Option::Some(dt) => Option::Some(*dt),
            Option::None => match ext_env.adt_deref_target.get(&def) {
                Option::Some(dt) => Option::Some(*dt),
                Option::None => Option::None,
            },
        };
        match ext_dt {
            Option::Some(dt) => {
                let ldt = self.import_ext_ty(dt, ext_env);
                let _ = self.adt_deref_target.insert(def, ldt);
                Option::Some(ldt)
            }
            Option::None => Option::None,
        }
    }

    fn lookup_inherent_sig(
        &mut self,
        self_key: DefId,
        mname: &str,
        ext_env: &WorkspaceTypeEnv,
        table: &TypeTable,
    ) -> Option<(Option<TyId>, TyId, DefId, u8)> with Alloc {
        let key = (self_key, String::from_str(mname));
        if let Option::Some(sig) = table.inherent_methods.get(&key) {
            let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
            return Option::Some((sig.self_param_ty, sig.exec_ret_ty, sig.def, pass));
        }
        let cd = ext_env.canonical_def(self.canon_def(self_key));
        if let Option::Some(ld) = self.export_to_local.get(&cd) {
            let lkey = (*ld, String::from_str(mname));
            if let Option::Some(sig) = table.inherent_methods.get(&lkey) {
                let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                return Option::Some((sig.self_param_ty, sig.exec_ret_ty, sig.def, pass));
            }
        }
        let ckey = (cd, String::from_str(mname));
        if let Option::Some(sig) = table.inherent_methods.get(&ckey) {
            let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
            return Option::Some((sig.self_param_ty, sig.exec_ret_ty, sig.def, pass));
        }
        let ext_info = match ext_env.inherent_methods.get(&ckey) {
            Option::Some(sig) => {
                let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                Option::Some((sig.self_param_ty, sig.exec_ret_ty, sig.def, pass))
            }
            Option::None => match ext_env.inherent_methods.get(&key) {
                Option::Some(sig) => {
                    let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                    Option::Some((sig.self_param_ty, sig.exec_ret_ty, sig.def, pass))
                }
                Option::None => Option::None,
            },
        };
        match ext_info {
            Option::Some((sp_opt, rt, def, pass)) => {
                let lsp = match sp_opt {
                    Option::Some(sp) => Option::Some(self.import_ext_ty(sp, ext_env)),
                    Option::None => Option::None,
                };
                let lrt = self.import_ext_ty(rt, ext_env);
                Option::Some((lsp, lrt, def, pass))
            }
            Option::None => Option::None,
        }
    }

    /// Structurally matches a specialized impl's `self` type pattern (e.g. `Option<Option<Param(0)>>`
    /// or `Tree<Nat, Param(0)>`) against a concrete receiver type `act_ty`, populating `subst`/`csubst`.
    fn match_ty_pattern(
        &self,
        pat_ty: TyId,
        act_ty: TyId,
        subst: &mut HashMap<u32, TyId>,
        csubst: &mut HashMap<u32, ConstVal>,
        limit: u32,
    ) -> bool with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let rp = self.resolve_ty(pat_ty);
        let ra = self.resolve_ty(act_ty);
        match (self.arena.tys.get(rp), self.arena.tys.get(ra)) {
            (Option::Some(pt), Option::Some(at)) => match (&pt.kind, &at.kind) {
                (TyKind::Param { index, .. }, _) => {
                    let _ = subst.insert(*index, ra);
                    true
                }
                (_, TyKind::Infer(_) | TyKind::IntInfer { .. } | TyKind::Error) => true,
                (TyKind::Prim(p1), TyKind::Prim(p2)) => *p1 == *p2,
                (TyKind::Ref { is_mut: m1, inner: i1, .. }, TyKind::Ref { is_mut: m2, inner: i2, .. }) => {
                    (*m1 == *m2) && self.match_ty_pattern(*i1, *i2, subst, csubst, limit - 1u32)
                }
                (TyKind::RawPtr { is_mut: m1, inner: i1 }, TyKind::RawPtr { is_mut: m2, inner: i2 }) => {
                    (*m1 == *m2) && self.match_ty_pattern(*i1, *i2, subst, csubst, limit - 1u32)
                }
                (TyKind::Slice(e1), TyKind::Slice(e2)) => {
                    self.match_ty_pattern(*e1, *e2, subst, csubst, limit - 1u32)
                }
                (TyKind::Slice(e1), TyKind::Array { elem: e2, .. }) => {
                    self.match_ty_pattern(*e1, *e2, subst, csubst, limit - 1u32)
                }
                (TyKind::Array { elem: e1, len: l1 }, TyKind::Array { elem: e2, len: l2 }) => {
                    if let ConstVal::Param(ci) = *l1 {
                        let _ = csubst.insert(ci, *l2);
                    }
                    self.match_ty_pattern(*e1, *e2, subst, csubst, limit - 1u32)
                }
                (TyKind::Tuple(ts1), TyKind::Tuple(ts2)) => {
                    if ts1.len() != ts2.len() {
                        return false;
                    }
                    for i in 0usize..ts1.len() {
                        if !self.match_ty_pattern(ts1[i], ts2[i], subst, csubst, limit - 1u32) {
                            return false;
                        }
                    }
                    true
                }
                (TyKind::Adt { args: a1, .. }, TyKind::Adt { args: a2, .. }) => {
                    if a1.len() != a2.len() {
                        return false;
                    }
                    for i in 0usize..a1.len() {
                        match (&a1[i], &a2[i]) {
                            (GenericArgTy::Type(t1), GenericArgTy::Type(t2)) => {
                                if !self.match_ty_pattern(*t1, *t2, subst, csubst, limit - 1u32) {
                                    return false;
                                }
                            }
                            (GenericArgTy::Const(ConstVal::Param(ci)), GenericArgTy::Const(c2)) => {
                                let _ = csubst.insert(*ci, *c2);
                            }
                            _ => {}
                        }
                    }
                    true
                }
                _ => false,
            },
            _ => true,
        }
    }

    /// Replaces any remaining un-normalized concrete `TyKind::AssocProj` inside `ty` with a fresh
    /// type variable, while preserving rigid generic projections (`Param` / nested `AssocProj`)
    /// after normalizing against active associated-type equality bounds.
    fn strip_assoc_projs(&mut self, ty: TyId, limit: u32) -> TyId with Alloc
        decreases limit
    {
        let cur = self.normalize_proj_mut(ty, 16u32);
        if limit == 0u32 {
            return cur;
        }
        let next = limit - 1u32;
        let mut tag: u8 = 0u8;
        let mut is_mut_flag = false;
        let mut is_static_flag = false;
        let mut fb_lt: Option<u32> = Option::None;
        let mut inner_id = cur;
        let mut arr_len = ConstVal::U64(0u64);
        let mut adt_def = DefId::new(CrateId::LOCAL, 0u32);
        let mut sub_tys: Vec<TyId> = Vec::new();
        let mut adt_args_copy: Vec<GenericArgTy> = Vec::new();
        match self.arena.tys.get(cur) {
            Option::None => return cur,
            Option::Some(t) => match &t.kind {
                TyKind::AssocProj { self_ty, .. } => {
                    let is_rigid = match self.arena.tys.get(self.resolve_ty(*self_ty)) {
                        Option::Some(st) => match &st.kind {
                            TyKind::Param { .. } | TyKind::AssocProj { .. } => true,
                            _ => false,
                        },
                        Option::None => false,
                    };
                    if !is_rigid {
                        tag = 1u8;
                    }
                }
                TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                    tag = 2u8;
                    is_mut_flag = *is_mut;
                    is_static_flag = *is_static;
                    fb_lt = *fallback_lifetime;
                    inner_id = *inner;
                }
                TyKind::Slice(e) => {
                    tag = 3u8;
                    inner_id = *e;
                }
                TyKind::Array { elem, len } => {
                    tag = 4u8;
                    inner_id = *elem;
                    arr_len = *len;
                }
                TyKind::Tuple(ts) => {
                    if ts.len() > 0usize {
                        tag = 5u8;
                        for i in 0usize..ts.len() { sub_tys.push(ts[i]); }
                    }
                }
                TyKind::Adt { def, args } => {
                    if args.len() > 0usize {
                        tag = 6u8;
                        adt_def = *def;
                        for i in 0usize..args.len() {
                            adt_args_copy.push(clone_generic_arg(&args[i], 16u32));
                        }
                    }
                }
                _ => {}
            },
        }
        if tag == 1u8 {
            return self.fresh_ty_var_safe();
        }
        if tag == 2u8 {
            let ni = self.strip_assoc_projs(inner_id, next);
            return if ni == inner_id { cur } else { self.alloc_ty(TyKind::Ref { is_mut: is_mut_flag, is_static: is_static_flag, fallback_lifetime: fb_lt, inner: ni }) };
        }
        if tag == 3u8 {
            let ni = self.strip_assoc_projs(inner_id, next);
            return if ni == inner_id { cur } else { self.alloc_ty(TyKind::Slice(ni)) };
        }
        if tag == 4u8 {
            let ni = self.strip_assoc_projs(inner_id, next);
            return if ni == inner_id { cur } else { self.alloc_ty(TyKind::Array { elem: ni, len: arr_len }) };
        }
        if tag == 5u8 {
            let mut changed = false;
            let mut nts: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            for i in 0usize..sub_tys.len() {
                let nt = self.strip_assoc_projs(sub_tys[i], next);
                if nt != sub_tys[i] { changed = true; }
                nts.push(nt);
            }
            return if !changed { cur } else { self.alloc_ty(TyKind::Tuple(nts)) };
        }
        if tag == 6u8 {
            let mut changed = false;
            let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(adt_args_copy.len());
            for i in 0usize..adt_args_copy.len() {
                match &adt_args_copy[i] {
                    GenericArgTy::Type(at) => {
                        let nt = self.strip_assoc_projs(*at, next);
                        if nt != *at { changed = true; }
                        nargs.push(GenericArgTy::Type(nt));
                    }
                    other => {
                        nargs.push(clone_generic_arg(other, 16u32));
                    }
                }
            }
            return if !changed { cur } else { self.alloc_ty(TyKind::Adt { def: adt_def, args: nargs }) };
        }
        cur
    }

    fn has_trait_impl_pair(&self, self_key: DefId, trait_def: DefId, ext_env: &WorkspaceTypeEnv) -> bool {
        let cs = ext_env.canonical_def(self_key);
        let ct = ext_env.canonical_def(trait_def);
        if self.trait_impl_pairs.contains_key(&(self_key, trait_def))
            || self.trait_impl_pairs.contains_key(&(cs, ct))
            || ext_env.trait_impl_pairs.contains_key(&(cs, ct))
            || ext_env.trait_impl_pairs.contains_key(&(self_key, trait_def))
        {
            return true;
        }
        false
    }

    fn lookup_trait_method_sig(
        &mut self,
        self_key_opt: Option<DefId>,
        mname: &str,
        ext_env: &WorkspaceTypeEnv,
        table: &TypeTable,
    ) -> Option<(TyId, DefId, u8)> with Alloc {
        let mkey = String::from_str(mname);
        let mut cands: Vec<DefId> = Vec::new();
        if let Option::Some(ds) = self.trait_methods_by_name.get(&mkey) {
            for i in 0usize..ds.len() {
                cands.push(ds[i]);
            }
        }
        if let Option::Some(ds) = ext_env.trait_methods_by_name.get(&mkey) {
            for i in 0usize..ds.len() {
                cands.push(ds[i]);
            }
        }
        if cands.len() == 0usize {
            return Option::None;
        }
        let mut matched_tr: Option<DefId> = Option::None;
        if let Option::Some(sk) = self_key_opt {
            for i in 0usize..cands.len() {
                if self.has_trait_impl_pair(sk, cands[i], ext_env) {
                    matched_tr = Option::Some(cands[i]);
                    break;
                }
            }
        }
        let chosen = match matched_tr {
            Option::Some(t) => Option::Some(t),
            Option::None => if cands.len() == 1usize {
                Option::Some(cands[0usize])
            } else {
                let first = ext_env.canonical_def(cands[0usize]);
                let mut all_same = true;
                for i in 1usize..cands.len() {
                    if ext_env.canonical_def(cands[i]) != first {
                        all_same = false;
                        break;
                    }
                }
                if all_same { Option::Some(first) } else { Option::None }
            },
        };
        match chosen {
            Option::Some(tr) => {
                let tk = (tr, String::from_str(mname));
                if let Option::Some(sig) = table.trait_methods.get(&tk) {
                    let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                    return Option::Some((sig.exec_ret_ty, sig.def, pass));
                }
                let ctk = (ext_env.canonical_def(tr), String::from_str(mname));
                if let Option::Some(sig) = table.trait_methods.get(&ctk) {
                    let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                    return Option::Some((sig.exec_ret_ty, sig.def, pass));
                }
                let ext_info = match ext_env.trait_methods.get(&ctk) {
                    Option::Some(sig) => {
                        let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                        Option::Some((sig.exec_ret_ty, sig.def, pass))
                    }
                    Option::None => match ext_env.trait_methods.get(&tk) {
                        Option::Some(sig) => {
                            let pass: u8 = if sig.has_self_mut_ref { 3u8 } else if sig.has_self_ref { 2u8 } else { 1u8 };
                            Option::Some((sig.exec_ret_ty, sig.def, pass))
                        }
                        Option::None => Option::None,
                    },
                };
                match ext_info {
                    Option::Some((rt, def, pass)) => Option::Some((self.import_ext_ty(rt, ext_env), def, pass)),
                    Option::None => Option::None,
                }
            }
            Option::None => Option::None,
        }
    }

    fn resolve_method_call_ret(
        &mut self,
        call_eid: ExprId,
        recv_ty: TyId,
        mname: &str,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
    ) -> TyId with Alloc {
        if mname.is_empty() {
            return self.fresh_ty_var_safe();
        }
        // Check exact reference-impl methods (`impl IntoIter for &[T]`, `impl IntoIter for &[T; N]`)
        // before auto-derefing `&T` / `&mut T` receivers.
        let mut cur = self.normalize_proj_mut(recv_ty, 16u32);
        for _ in 0u32..4u32 {
            if let Option::Some(rk) = self.ref_self_key(cur) {
                if let Option::Some((sp_opt, rr, mdef, pass)) = self.lookup_inherent_sig(rk, mname, ext_env, table) {
                    let _ = table.method_self_passing.insert(call_eid, pass);
                    let _ = table.resolved_method_defs.insert(call_eid, mdef);
                    let mut subst: HashMap<u32, TyId> = HashMap::new();
                    let mut csubst: HashMap<u32, ConstVal> = HashMap::new();
                    let _ = subst.insert(u32::MAX, cur);
                    let mut pat_ok = true;
                    if let Option::Some(sp_ty) = sp_opt {
                        let pat_target = if pass == 2u8 || pass == 3u8 {
                            match self.arena.tys.get(self.resolve_ty(sp_ty)) {
                                Option::Some(st) => match &st.kind {
                                    TyKind::Ref { inner, .. } => *inner,
                                    _ => sp_ty,
                                },
                                Option::None => sp_ty,
                            }
                        } else {
                            sp_ty
                        };
                        if !self.match_ty_pattern(pat_target, cur, &mut subst, &mut csubst, 16u32) {
                            pat_ok = false;
                        }
                    }
                    if pat_ok {
                        let inst = self.instantiate_ty(rr, &mut subst, &mut csubst, 32u32);
                        return self.strip_assoc_projs(inst, 16u32);
                    }
                }
            }
            let next_ref = match self.arena.tys.get(cur) {
                Option::Some(t) => match &t.kind {
                    TyKind::Ref { inner, .. } => Option::Some(*inner),
                    _ => Option::None,
                },
                Option::None => Option::None,
            };
            match next_ref {
                Option::Some(inn) => { cur = self.normalize_proj_mut(inn, 16u32); }
                Option::None => break,
            }
        }
        let orig_recv = cur;
        // Walk up to 3 hops through `Deref::Target` (e.g. `Vec<T>` -> `[T]`, `String` -> `str`, `Box<T>` -> `T`).
        for hop in 0u32..3u32 {
            let mut self_key_opt: Option<DefId> = Option::None;
            let mut self_args: Vec<GenericArgTy> = Vec::new();
            let mut is_array = false;
            let mut array_elem: Option<TyId> = Option::None;
            let mut adt_def_opt: Option<DefId> = Option::None;
            match self.arena.tys.get(cur) {
                Option::Some(t) => match &t.kind {
                    TyKind::Adt { def, args } => {
                        self_key_opt = Option::Some(*def);
                        adt_def_opt = Option::Some(*def);
                        for ai in 0usize..args.len() {
                            self_args.push(clone_generic_arg(&args[ai], 16u32));
                        }
                    }
                    TyKind::Slice(e) => {
                        self_key_opt = TypeChecker::builtin_self_key(&t.kind);
                        self_args.push(GenericArgTy::Type(*e));
                    }
                    TyKind::Array { elem, len } => {
                        self_key_opt = TypeChecker::builtin_self_key(&t.kind);
                        self_args.push(GenericArgTy::Type(*elem));
                        self_args.push(GenericArgTy::Const(*len));
                        is_array = true;
                        array_elem = Option::Some(*elem);
                    }
                    TyKind::RawPtr { inner, .. } => {
                        self_key_opt = TypeChecker::builtin_self_key(&t.kind);
                        self_args.push(GenericArgTy::Type(*inner));
                    }
                    _ => {
                        self_key_opt = TypeChecker::builtin_self_key(&t.kind);
                    }
                },
                Option::None => {}
            }
            let mut found_sig: Option<(Option<TyId>, TyId, DefId, u8)> = Option::None;
            if let Option::Some(sk) = self_key_opt {
                found_sig = self.lookup_inherent_sig(sk, mname, ext_env, table);
            }
            // Auto-unsize `[T; N]` -> `[T]` for slice inherent methods (`.len()`, `.get()`, etc.).
            if found_sig.is_none() && is_array {
                let slice_key = DefId::new(CrateId::LANG, 0x7000_0000u32 + 100u32);
                found_sig = self.lookup_inherent_sig(slice_key, mname, ext_env, table);
                if found_sig.is_some() {
                    self_args.clear();
                    if let Option::Some(ae) = array_elem {
                        self_args.push(GenericArgTy::Type(ae));
                    }
                }
            }
            if let Option::Some((sp_opt, rr, mdef, pass)) = found_sig {
                let _ = table.method_self_passing.insert(call_eid, pass);
                let _ = table.resolved_method_defs.insert(call_eid, mdef);
                let mut subst: HashMap<u32, TyId> = HashMap::new();
                let mut csubst: HashMap<u32, ConstVal> = HashMap::new();
                let _ = subst.insert(u32::MAX, cur);
                let mut matched_by_pat = false;
                let mut pat_rejected = false;
                if let Option::Some(sp_ty) = sp_opt {
                    let pat_inner = match self.arena.tys.get(self.resolve_ty(sp_ty)) {
                        Option::Some(st) => match &st.kind {
                            TyKind::Ref { inner, .. } => *inner,
                            _ => sp_ty,
                        },
                        Option::None => sp_ty,
                    };
                    if self.match_ty_pattern(pat_inner, cur, &mut subst, &mut csubst, 16u32) {
                        matched_by_pat = true;
                    } else {
                        pat_rejected = true;
                    }
                }
                if pat_rejected {
                    return self.fresh_ty_var_safe();
                }
                if !matched_by_pat {
                    for ai in 0usize..self_args.len() {
                        match &self_args[ai] {
                            GenericArgTy::Type(at) => {
                                let _ = subst.insert(u32::truncate(ai), *at);
                            }
                            GenericArgTy::Const(cv) => {
                                let _ = csubst.insert(u32::truncate(ai), *cv);
                            }
                            _ => {}
                        }
                    }
                }
                let inst = self.instantiate_ty(rr, &mut subst, &mut csubst, 32u32);
                return self.strip_assoc_projs(inst, 16u32);
            }
            if hop < 2u32 {
                if let Option::Some(ad) = adt_def_opt {
                    if let Option::Some(dt) = self.lookup_deref_target(ad, ext_env) {
                        cur = self.subst_ty(dt, self_args.as_slice());
                        cur = self.normalize_proj(cur, 16u32);
                        continue;
                    }
                }
            }
            break;
        }
        // Fallback: check trait methods (using `orig_recv` as `Self`), ONLY when receiver is concrete.
        let mut orig_key: Option<DefId> = Option::None;
        let mut orig_is_unresolved = false;
        match self.arena.tys.get(orig_recv) {
            Option::Some(t) => match &t.kind {
                TyKind::Infer(_) | TyKind::IntInfer { .. } | TyKind::Error => {
                    orig_is_unresolved = true;
                }
                TyKind::Adt { def, .. } => { orig_key = Option::Some(*def); }
                _ => { orig_key = TypeChecker::builtin_self_key(&t.kind); }
            },
            Option::None => { orig_is_unresolved = true; }
        }
        if orig_is_unresolved {
            return self.fresh_ty_var_safe();
        }
        if let Option::Some((tr_ret, mdef, pass)) = self.lookup_trait_method_sig(orig_key, mname, ext_env, table) {
            let _ = table.method_self_passing.insert(call_eid, pass);
            let _ = table.resolved_method_defs.insert(call_eid, mdef);
            let mut subst: HashMap<u32, TyId> = HashMap::new();
            let mut csubst: HashMap<u32, ConstVal> = HashMap::new();
            let _ = subst.insert(u32::MAX, orig_recv);
            let inst = self.instantiate_ty(tr_ret, &mut subst, &mut csubst, 32u32);
            return self.strip_assoc_projs(inst, 16u32);
        }
        self.fresh_ty_var_safe()
    }

    /// Deeply resolves all unified `TyKind::Infer` / `TyKind::IntInfer` and `ConstVal::Infer`
    /// variables inside `ty` in O(nodes) via `memo`, allocating new arena nodes ONLY when a
    /// child `TyId` or `ConstVal` changed.
    fn resolve_ty_deep(
        &mut self,
        ty: TyId,
        memo: &mut HashMap<TyId, TyId>,
        limit: u32,
    ) -> TyId with Alloc
        decreases limit
    {
        let cur = self.resolve_ty(ty);
        if let Option::Some(cached) = memo.get(&cur) {
            return *cached;
        }
        if limit == 0u32 {
            return cur;
        }
        let _ = memo.insert(cur, cur);
        let next = limit - 1u32;
        let mut tag: u8 = 0u8;
        let mut is_mut_flag = false;
        let mut is_static_flag = false;
        let mut fb_lt: Option<u32> = Option::None;
        let mut inner_id = cur;
        let mut arr_len = ConstVal::U64(0u64);
        let mut adt_def = DefId::new(CrateId::LOCAL, 0u32);
        let mut sub_tys: Vec<TyId> = Vec::new();
        let mut adt_args_copy: Vec<GenericArgTy> = Vec::new();
        let mut ret_id = cur;
        match self.arena.tys.get(cur) {
            Option::None => return cur,
            Option::Some(t) => match &t.kind {
                TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                    tag = 1u8;
                    is_mut_flag = *is_mut;
                    is_static_flag = *is_static;
                    fb_lt = *fallback_lifetime;
                    inner_id = *inner;
                }
                TyKind::RawPtr { is_mut, inner } => {
                    tag = 2u8;
                    is_mut_flag = *is_mut;
                    inner_id = *inner;
                }
                TyKind::Slice(e) => {
                    tag = 3u8;
                    inner_id = *e;
                }
                TyKind::Array { elem, len } => {
                    tag = 4u8;
                    inner_id = *elem;
                    arr_len = *len;
                }
                TyKind::Tuple(ts) => {
                    if ts.len() > 0usize {
                        tag = 5u8;
                        for i in 0usize..ts.len() { sub_tys.push(ts[i]); }
                    }
                }
                TyKind::Adt { def, args } => {
                    if args.len() > 0usize {
                        tag = 6u8;
                        adt_def = *def;
                        for i in 0usize..args.len() {
                            adt_args_copy.push(clone_generic_arg(&args[i], 16u32));
                        }
                    }
                }
                TyKind::GhostFn { params, ret } => {
                    tag = 7u8;
                    for i in 0usize..params.len() { sub_tys.push(params[i]); }
                    ret_id = *ret;
                }
                _ => {}
            },
        }
        let out = if tag == 1u8 {
            let ni = self.resolve_ty_deep(inner_id, memo, next);
            if ni == inner_id { cur } else { self.alloc_ty(TyKind::Ref { is_mut: is_mut_flag, is_static: is_static_flag, fallback_lifetime: fb_lt, inner: ni }) }
        } else if tag == 2u8 {
            let ni = self.resolve_ty_deep(inner_id, memo, next);
            if ni == inner_id { cur } else { self.alloc_ty(TyKind::RawPtr { is_mut: is_mut_flag, inner: ni }) }
        } else if tag == 3u8 {
            let ni = self.resolve_ty_deep(inner_id, memo, next);
            if ni == inner_id { cur } else { self.alloc_ty(TyKind::Slice(ni)) }
        } else if tag == 4u8 {
            let ni = self.resolve_ty_deep(inner_id, memo, next);
            let nl = self.resolve_const(arr_len);
            if ni == inner_id && nl == arr_len { cur } else { self.alloc_ty(TyKind::Array { elem: ni, len: nl }) }
        } else if tag == 5u8 {
            let mut changed = false;
            let mut nts: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            for i in 0usize..sub_tys.len() {
                let nt = self.resolve_ty_deep(sub_tys[i], memo, next);
                if nt != sub_tys[i] { changed = true; }
                nts.push(nt);
            }
            if !changed { cur } else { self.alloc_ty(TyKind::Tuple(nts)) }
        } else if tag == 6u8 {
            let mut changed = false;
            let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(adt_args_copy.len());
            for i in 0usize..adt_args_copy.len() {
                match &adt_args_copy[i] {
                    GenericArgTy::Type(at) => {
                        let nt = self.resolve_ty_deep(*at, memo, next);
                        if nt != *at { changed = true; }
                        nargs.push(GenericArgTy::Type(nt));
                    }
                    GenericArgTy::Const(cv) => {
                        let nc = self.resolve_const(*cv);
                        if nc != *cv { changed = true; }
                        nargs.push(GenericArgTy::Const(nc));
                    }
                    other => {
                        nargs.push(clone_generic_arg(other, 16u32));
                    }
                }
            }
            if !changed { cur } else { self.alloc_ty(TyKind::Adt { def: adt_def, args: nargs }) }
        } else if tag == 7u8 {
            let mut changed = false;
            let mut nps: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            for i in 0usize..sub_tys.len() {
                let np = self.resolve_ty_deep(sub_tys[i], memo, next);
                if np != sub_tys[i] { changed = true; }
                nps.push(np);
            }
            let nr = self.resolve_ty_deep(ret_id, memo, next);
            if nr != ret_id { changed = true; }
            if !changed { cur } else { self.alloc_ty(TyKind::GhostFn { params: nps, ret: nr }) }
        } else {
            cur
        };
        let _ = memo.insert(cur, out);
        if ty != cur {
            let _ = memo.insert(ty, out);
        }
        out
    }

    /// Merges a portable `ExternTypeSummary` directly into `self` in O(items_in_ext),
    /// remapping external `TyId`s cleanly into `self.arena`.
    pub fn import_extern_summary(&mut self, ext: &ExternTypeSummary) with Alloc {
        let mut cache: HashMap<TyId, TyId> = HashMap::new();
        for i in 0usize..ext.lang_defs.len() {
            self.record_local_lang_def(ext.lang_defs[i].0.clone(), ext.lang_defs[i].1);
        }
        for i in 0usize..ext.copy_def_keys.len() {
            self.mark_copy_def(ext.copy_def_keys[i]);
        }
        for i in 0usize..ext.ghost_def_keys.len() {
            self.mark_ghost_def(ext.ghost_def_keys[i]);
        }
        for i in 0usize..ext.linear_def_keys.len() {
            self.mark_linear_def(ext.linear_def_keys[i]);
        }
        for i in 0usize..ext.fn_sig_keys.len() {
            let d = ext.fn_sig_keys[i];
            if let Option::Some(sig) = ext.fn_sigs.get(&d) {
                let mapped = remap_fn_sig_between_arenas(sig, &ext.arena, &mut self.arena, &mut cache);
                let _ = self.imported_fn_sigs.insert(d, mapped);
            }
        }
        for i in 0usize..ext.type_alias_keys.len() {
            let d = ext.type_alias_keys[i];
            if let Option::Some(ta) = ext.type_aliases.get(&d) {
                let ma = remap_ty_between_arenas(ta.aliased, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.type_aliases.insert(d, TypeAliasSig { def: ta.def, param_count: ta.param_count, aliased: ma });
            }
        }
        for i in 0usize..ext.adt_arity_keys.len() {
            let d = ext.adt_arity_keys[i];
            if let Option::Some(ar) = ext.adt_arity.get(&d) {
                let _ = self.adt_arity.insert(d, *ar);
            }
        }
        for i in 0usize..ext.adt_field_keys.len() {
            let d = ext.adt_field_keys[i];
            if let Option::Some(fs) = ext.adt_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.adt_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.struct_tuple_field_keys.len() {
            let d = ext.struct_tuple_field_keys[i];
            if let Option::Some(fs) = ext.struct_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                let _ = self.struct_tuple_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.enum_variant_keys.len() {
            let d = ext.enum_variant_keys[i];
            if let Option::Some(vs) = ext.enum_variants.get(&d) {
                let mut mvs: Vec<DefId> = Vec::with_capacity(vs.len());
                for j in 0usize..vs.len() {
                    mvs.push(vs[j]);
                }
                if !self.enum_variants.contains_key(&d) {
                    self.enum_variant_keys.push(d);
                }
                let _ = self.enum_variants.insert(d, mvs);
            }
        }
        for i in 0usize..ext.variant_parent_keys.len() {
            let d = ext.variant_parent_keys[i];
            if let Option::Some(p) = ext.variant_parent.get(&d) {
                if !self.variant_parent.contains_key(&d) {
                    self.variant_parent_keys.push(d);
                }
                let _ = self.variant_parent.insert(d, *p);
            }
        }
        for i in 0usize..ext.variant_tuple_field_keys.len() {
            let d = ext.variant_tuple_field_keys[i];
            if let Option::Some(fs) = ext.variant_tuple_fields.get(&d) {
                let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
                for j in 0usize..fs.len() {
                    mfs.push(remap_ty_between_arenas(fs[j], &ext.arena, &mut self.arena, &mut cache, 32u32));
                }
                if !self.variant_tuple_fields.contains_key(&d) {
                    self.variant_tuple_field_keys.push(d);
                }
                let _ = self.variant_tuple_fields.insert(d, mfs);
            }
        }
        for i in 0usize..ext.trait_impl_pair_keys.len() {
            let _ = self.trait_impl_pairs.insert(ext.trait_impl_pair_keys[i], true);
        }
        for i in 0usize..ext.assoc_ty_binding_keys.len() {
            let k = ext.assoc_ty_binding_keys[i];
            if let Option::Some(t) = ext.assoc_ty_bindings.get(&k) {
                let mt = remap_ty_between_arenas(*t, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.assoc_ty_bindings.insert(k, mt);
            }
        }
        for i in 0usize..ext.drop_impl_row_keys.len() {
            let d = ext.drop_impl_row_keys[i];
            if let Option::Some(dr) = ext.drop_impl_rows.get(&d) {
                let mdr = remap_effect_row_between_arenas(dr, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.drop_impl_rows.insert(d, mdr);
            }
        }
        for i in 0usize..ext.const_ty_keys.len() {
            let d = ext.const_ty_keys[i];
            if let Option::Some(t) = ext.const_tys.get(&d) {
                let mt = remap_ty_between_arenas(*t, &ext.arena, &mut self.arena, &mut cache, 32u32);
                let _ = self.const_tys.insert(d, mt);
            }
        }
        for i in 0usize..ext.const_val_keys.len() {
            let d = ext.const_val_keys[i];
            if let Option::Some(cv) = ext.const_vals.get(&d) {
                let _ = self.const_vals.insert(d, *cv);
            }
        }
    }

    fn mark_copy_def(&mut self, def: DefId) with Alloc {
        if !self.copy_defs.contains_key(&def) {
            self.copy_def_keys.push(def);
        }
        let _ = self.copy_defs.insert(def, true);
    }

    fn mark_ghost_def(&mut self, def: DefId) with Alloc {
        if !self.ghost_defs.contains_key(&def) {
            self.ghost_def_keys.push(def);
        }
        let _ = self.ghost_defs.insert(def, true);
    }

    fn mark_linear_def(&mut self, def: DefId) with Alloc {
        if !self.linear_defs.contains_key(&def) {
            self.linear_def_keys.push(def);
        }
        let _ = self.linear_defs.insert(def, true);
    }

    fn record_local_lang_def(&mut self, key: String, def: DefId) with Alloc {
        let mut list: Vec<DefId> = match self.local_lang_defs.get(&key) {
            Option::Some(existing) => {
                let mut out: Vec<DefId> = Vec::with_capacity(existing.len() + 1usize);
                for i in 0usize..existing.len() {
                    if existing[i] == def {
                        return;
                    }
                    out.push(existing[i]);
                }
                out
            }
            Option::None => Vec::with_capacity(2usize),
        };
        list.push(def);
        let _ = self.local_lang_defs.insert(key, list);
    }

    fn bound_matches_lang_trait(&self, b: &BoundAst, lang_key: &str, ext_env: &WorkspaceTypeEnv) -> bool with Alloc {
        match b {
            BoundAst::Trait { path, .. } => {
                if path.segs.len() == 0usize {
                    return false;
                }
                let last = &path.segs[path.segs.len() - 1usize];
                let bname = match last.kind {
                    PathSegKind::Ident(sp) => self.span_ident(sp),
                    _ => return false,
                };
                if bname.is_empty() {
                    return false;
                }
                let lkey = String::from_str(lang_key);
                if let Option::Some(ds) = self.local_lang_defs.get(&lkey) {
                    for i in 0usize..ds.len() {
                        if let Option::Some(nm) = self.def_names.get(&ds[i]) {
                            if nm.as_str() == bname.as_str() {
                                return true;
                            }
                        }
                        if let Option::Some(nm) = ext_env.def_names.get(&ds[i]) {
                            if nm.as_str() == bname.as_str() {
                                return true;
                            }
                        }
                    }
                }
                if let Option::Some(ds) = ext_env.lang_defs.get(&lkey) {
                    for i in 0usize..ds.len() {
                        if let Option::Some(nm) = ext_env.def_names.get(&ds[i]) {
                            if nm.as_str() == bname.as_str() {
                                return true;
                            }
                        }
                        if let Option::Some(nm) = self.def_names.get(&ds[i]) {
                            if nm.as_str() == bname.as_str() {
                                return true;
                            }
                        }
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn record_fn_param_trait_bounds(
        &mut self,
        body_id: BlockId,
        parent_generics: Option<&[GenericParamAst]>,
        fn_generics: &[GenericParamAst],
        where_preds: &[WherePredAst],
        ast: &AstArena,
        res_map: &ResolveMap,
        pmap: &HashMap<DefId, u32>,
        cmap: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
    ) with Alloc {
        let mut copy_ps: Vec<u32> = Vec::new();
        let mut fn_ps: Vec<u32> = Vec::new();
        let mut tidx: u32 = 0u32;
        if let Option::Some(pgs) = parent_generics {
            for i in 0usize..pgs.len() {
                if let GenericParamAst::Type { bounds, .. } = &pgs[i] {
                    for bi in 0usize..bounds.len() {
                        if self.bound_matches_lang_trait(&bounds[bi], "copy", ext_env) {
                            copy_ps.push(tidx);
                        }
                        if self.bound_matches_lang_trait(&bounds[bi], "fn", ext_env)
                            || self.bound_matches_lang_trait(&bounds[bi], "fn_mut", ext_env)
                        {
                            fn_ps.push(tidx);
                        }
                    }
                    tidx = tidx.wrapping_add(1u32);
                }
            }
        }
        for i in 0usize..fn_generics.len() {
            if let GenericParamAst::Type { bounds, .. } = &fn_generics[i] {
                for bi in 0usize..bounds.len() {
                    if self.bound_matches_lang_trait(&bounds[bi], "copy", ext_env) {
                        copy_ps.push(tidx);
                    }
                    if self.bound_matches_lang_trait(&bounds[bi], "fn", ext_env)
                        || self.bound_matches_lang_trait(&bounds[bi], "fn_mut", ext_env)
                    {
                        fn_ps.push(tidx);
                    }
                }
                tidx = tidx.wrapping_add(1u32);
            }
        }
        for wi in 0usize..where_preds.len() {
            if let WherePredAst::Bound { subject, bounds, .. } = &where_preds[wi] {
                let lt = self.lower_type(*subject, ast, res_map, pmap, cmap, ext_env, 16u32);
                if let Option::Some(t) = self.arena.tys.get(self.resolve_ty(lt)) {
                    if let TyKind::Param { index, .. } = &t.kind {
                        let pi = *index;
                        for bi in 0usize..bounds.len() {
                            if self.bound_matches_lang_trait(&bounds[bi], "copy", ext_env) {
                                copy_ps.push(pi);
                            }
                            if self.bound_matches_lang_trait(&bounds[bi], "fn", ext_env)
                                || self.bound_matches_lang_trait(&bounds[bi], "fn_mut", ext_env)
                            {
                                fn_ps.push(pi);
                            }
                        }
                    }
                }
            }
        }
        if copy_ps.len() > 0usize {
            let _ = table.fn_copy_params.insert(body_id, copy_ps);
        }
        if fn_ps.len() > 0usize {
            let _ = table.fn_borrow_callable_params.insert(body_id, fn_ps);
        }
    }

    fn is_lang_def(&self, key: &str, def: DefId, ext_env: &WorkspaceTypeEnv) -> bool with Alloc {
        let cd = ext_env.canonical_def(def);
        if let Option::Some(ds) = self.local_lang_defs.get(&String::from_str(key)) {
            for i in 0usize..ds.len() {
                if ds[i] == def || ds[i] == cd {
                    return true;
                }
            }
        }
        ext_env.is_lang_def(key, def)
    }

    fn is_copy_def(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> bool {
        match self.copy_defs.get(&def) {
            Option::Some(true) => true,
            _ => ext_env.is_copy(def),
        }
    }

    fn is_ghost_def(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> bool {
        match self.ghost_defs.get(&def) {
            Option::Some(true) => true,
            _ => ext_env.is_ghost(def),
        }
    }

    fn is_linear_def(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> bool {
        match self.linear_defs.get(&def) {
            Option::Some(true) => true,
            _ => ext_env.is_linear(def),
        }
    }

    fn fresh_const_var_safe(&mut self) -> ConstVal {
        let v = ConstVarId(self.next_const_var);
        self.next_const_var = self.next_const_var.wrapping_add(1u32);
        ConstVal::Infer(v)
    }

    fn import_ext_ty(&mut self, ext_ty: TyId, ext_env: &WorkspaceTypeEnv) -> TyId with Alloc {
        remap_ty_between_arenas(ext_ty, &ext_env.arena, &mut self.arena, &mut self.ext_ty_cache, 32u32)
    }

    fn lookup_adt_arity(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> usize {
        if let Option::Some(a) = self.adt_arity.get(&def) {
            return *a;
        }
        let cd = ext_env.canonical_def(self.canon_def(def));
        if let Option::Some(ld) = self.export_to_local.get(&cd) {
            if let Option::Some(a) = self.adt_arity.get(ld) {
                return *a;
            }
        }
        if let Option::Some(a) = ext_env.adt_arity.get(&cd) {
            return *a;
        }
        if let Option::Some(a) = ext_env.adt_arity.get(&def) {
            return *a;
        }
        0usize
    }

    fn lookup_variant_parent(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<DefId> {
        if let Option::Some(p) = self.variant_parent.get(&def) {
            return Option::Some(*p);
        }
        let cd = ext_env.canonical_def(self.canon_def(def));
        if let Option::Some(ld) = self.export_to_local.get(&cd) {
            if let Option::Some(p) = self.variant_parent.get(ld) {
                return Option::Some(*p);
            }
        }
        if let Option::Some(p) = ext_env.variant_parent.get(&cd) {
            return Option::Some(*p);
        }
        if let Option::Some(p) = ext_env.variant_parent.get(&def) {
            return Option::Some(*p);
        }
        Option::None
    }

    fn lookup_type_alias(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<TypeAliasSig> with Alloc {
        if let Option::Some(ta) = self.type_aliases.get(&def) {
            return Option::Some(*ta);
        }
        let cd = ext_env.canonical_def(self.canon_def(def));
        if let Option::Some(ta) = self.type_aliases.get(&cd) {
            return Option::Some(*ta);
        }
        if let Option::Some(ld) = self.export_to_local.get(&cd) {
            if let Option::Some(ta) = self.type_aliases.get(ld) {
                return Option::Some(*ta);
            }
        }
        let ext_ta = match ext_env.type_aliases.get(&cd) {
            Option::Some(ta) => Option::Some(*ta),
            Option::None => match ext_env.type_aliases.get(&def) {
                Option::Some(ta) => Option::Some(*ta),
                Option::None => Option::None,
            },
        };
        match ext_ta {
            Option::Some(ta) => {
                let local_aliased = self.import_ext_ty(ta.aliased, ext_env);
                let local_ta = TypeAliasSig { def: ta.def, param_count: ta.param_count, aliased: local_aliased };
                let _ = self.type_aliases.insert(def, local_ta);
                Option::Some(local_ta)
            }
            Option::None => Option::None,
        }
    }

    fn lookup_const_val(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<ConstVal> {
        if let Option::Some(cv) = self.const_vals.get(&def) {
            return Option::Some(*cv);
        }
        let cd = ext_env.canonical_def(def);
        if let Option::Some(cv) = ext_env.const_vals.get(&cd) {
            return Option::Some(*cv);
        }
        if let Option::Some(cv) = ext_env.const_vals.get(&def) {
            return Option::Some(*cv);
        }
        Option::None
    }

    fn lookup_const_ty(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<TyId> with Alloc {
        if let Option::Some(t) = self.const_tys.get(&def) {
            return Option::Some(*t);
        }
        let cd = ext_env.canonical_def(def);
        let ext_t = match ext_env.const_tys.get(&cd) {
            Option::Some(t) => Option::Some(*t),
            Option::None => match ext_env.const_tys.get(&def) {
                Option::Some(t) => Option::Some(*t),
                Option::None => Option::None,
            },
        };
        match ext_t {
            Option::Some(t) => {
                let lt = self.import_ext_ty(t, ext_env);
                let _ = self.const_tys.insert(def, lt);
                Option::Some(lt)
            }
            Option::None => Option::None,
        }
    }

    fn lookup_tuple_fields(
        &mut self,
        def: DefId,
        is_variant: bool,
        ext_env: &WorkspaceTypeEnv,
    ) -> Option<Vec<TyId>> with Alloc {
        if is_variant {
            if let Option::Some(fs) = self.variant_tuple_fields.get(&def) {
                let mut out: Vec<TyId> = Vec::with_capacity(fs.len());
                for i in 0usize..fs.len() {
                    out.push(fs[i]);
                }
                return Option::Some(out);
            }
            let cd = ext_env.canonical_def(def);
            let ext_fs = match ext_env.variant_tuple_fields.get(&cd) {
                Option::Some(fs) => Option::Some(fs),
                Option::None => ext_env.variant_tuple_fields.get(&def),
            };
            if let Option::Some(fs) = ext_fs {
                let mut out: Vec<TyId> = Vec::with_capacity(fs.len());
                for i in 0usize..fs.len() {
                    out.push(self.import_ext_ty(fs[i], ext_env));
                }
                return Option::Some(out);
            }
            Option::None
        } else {
            if let Option::Some(fs) = self.struct_tuple_fields.get(&def) {
                let mut out: Vec<TyId> = Vec::with_capacity(fs.len());
                for i in 0usize..fs.len() {
                    out.push(fs[i]);
                }
                return Option::Some(out);
            }
            let cd = ext_env.canonical_def(def);
            let ext_fs = match ext_env.struct_tuple_fields.get(&cd) {
                Option::Some(fs) => Option::Some(fs),
                Option::None => ext_env.struct_tuple_fields.get(&def),
            };
            if let Option::Some(fs) = ext_fs {
                let mut out: Vec<TyId> = Vec::with_capacity(fs.len());
                for i in 0usize..fs.len() {
                    out.push(self.import_ext_ty(fs[i], ext_env));
                }
                return Option::Some(out);
            }
            Option::None
        }
    }

    fn ensure_ext_fn_sig(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> bool with Alloc {
        if self.ext_fn_sig_cache.contains_key(&def) || self.imported_fn_sigs.contains_key(&def) {
            return true;
        }
        let cd = ext_env.canonical_def(def);
        let sig_opt = match ext_env.fn_sigs.get(&cd) {
            Option::Some(s) => Option::Some(s),
            Option::None => ext_env.fn_sigs.get(&def),
        };
        match sig_opt {
            Option::Some(s) => {
                let mapped = remap_fn_sig_between_arenas(s, &ext_env.arena, &mut self.arena, &mut self.ext_ty_cache);
                let _ = self.ext_fn_sig_cache.insert(def, mapped);
                true
            }
            Option::None => false,
        }
    }

    fn ty_is_ghost(&self, ty: TyId, ext_env: &WorkspaceTypeEnv) -> bool with Alloc {
        let rty = self.normalize_proj(ty, 16u32);
        match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::Prim(PrimTy::Nat | PrimTy::GhostInt | PrimTy::Prop) => true,
                TyKind::GhostFn { .. } | TyKind::Proof { .. } => true,
                TyKind::Adt { def, .. } => {
                    self.is_ghost_def(*def, ext_env) || self.is_lang_def("seq", *def, ext_env)
                }
                _ => false,
            },
            Option::None => false,
        }
    }

    fn alloc_fresh_adt(&mut self, def: DefId, ext_env: &WorkspaceTypeEnv) -> TyId with Alloc {
        let mut is_const_flags: Vec<bool> = Vec::new();
        if let Option::Some(fs) = self.adt_param_is_const.get(&def) {
            for i in 0usize..fs.len() {
                is_const_flags.push(fs[i]);
            }
        }
        if is_const_flags.len() > 0usize {
            let mut args: Vec<GenericArgTy> = Vec::with_capacity(is_const_flags.len());
            for i in 0usize..is_const_flags.len() {
                if is_const_flags[i] {
                    args.push(GenericArgTy::Const(self.fresh_const_var_safe()));
                } else {
                    args.push(GenericArgTy::Type(self.fresh_ty_var_safe()));
                }
            }
            return self.alloc_ty(TyKind::Adt { def, args });
        }
        let arity = self.lookup_adt_arity(def, ext_env);
        let mut args: Vec<GenericArgTy> = Vec::with_capacity(arity);
        for _ in 0usize..arity {
            args.push(GenericArgTy::Type(self.fresh_ty_var_safe()));
        }
        self.alloc_ty(TyKind::Adt { def, args })
    }

    /// Safe arena allocation helper checking `TyArena::alloc` layout preconditions.
    fn alloc_ty(&mut self, kind: TyKind) -> TyId with Alloc {
        let len = self.arena.tys.len();
        let sz = size_of::<Ty>();
        let max_bytes: usize = isize::MAX.cast_unsigned();
        let fits = sz == 0usize || (len < (u32::MAX as usize) && (len + 1usize) <= (max_bytes / sz));
        if len < (u32::MAX as usize) && fits {
            self.arena.alloc(kind)
        } else {
            Id::from_raw(0u32)
        }
    }

    /// Allocates a fresh HM inference variable `TyKind::Infer(v)`.
    pub fn fresh_ty_var(&mut self) -> (id: TyId) with Alloc
        requires self.next_ty_var_id() < u32::MAX
        requires self.arena_len() < (u32::MAX as usize)
        ensures self.next_ty_var_id() == old(self).next_ty_var_id() + 1u32
            && self.arena_len() == old(self).arena_len() + 1usize
    {
        let v = TyVarId(self.next_ty_var);
        self.next_ty_var += 1u32;
        self.arena.alloc(TyKind::Infer(v))
    }

    fn fresh_ty_var_safe(&mut self) -> TyId with Alloc {
        if self.next_ty_var < u32::MAX {
            let v = TyVarId(self.next_ty_var);
            self.next_ty_var += 1u32;
            self.alloc_ty(TyKind::Infer(v))
        } else {
            self.alloc_ty(TyKind::Error)
        }
    }

    fn fresh_int_var(&mut self, is_shift_rhs: bool, is_ghost: bool, span: Span) -> TyId with Alloc {
        let v = IntVarId(self.next_int_var);
        self.next_int_var = self.next_int_var.wrapping_add(1u32);
        let id = self.alloc_ty(TyKind::IntInfer { var: v, is_shift_rhs, is_ghost, span });
        self.int_vars.push(IntVarEntry { var: v, ty_id: id, is_shift_rhs, is_ghost, span });
        id
    }

    fn alloc_unit(&mut self) -> TyId with Alloc {
        self.alloc_ty(TyKind::Tuple(Vec::new()))
    }

    fn alloc_prim(&mut self, p: PrimTy) -> TyId with Alloc {
        self.alloc_ty(TyKind::Prim(p))
    }

    /// Follows substitution chains to the current representative `TyId`.
    pub fn resolve_ty(&self, ty: TyId) -> (out: TyId)
        ensures out == out
    {
        let mut cur = ty;
        let max_steps = self.ty_subst.len() + self.int_ty_subst.len() + 1usize;
        for _ in 0usize..max_steps {
            match self.arena.tys.get(cur) {
                Option::Some(t) => match &t.kind {
                    TyKind::Infer(v) => match self.ty_subst.get(v) {
                        Option::Some(next) => {
                            if *next == cur {
                                break;
                            }
                            cur = *next;
                        }
                        Option::None => break,
                    },
                    TyKind::IntInfer { var, .. } => match self.int_ty_subst.get(var) {
                        Option::Some(next) => {
                            if *next == cur {
                                break;
                            }
                            cur = *next;
                        }
                        Option::None => break,
                    },
                    _ => break,
                },
                Option::None => break,
            }
        }
        cur
    }

    /// Resolves a `ConstVal` through `self.const_subst`.
    fn resolve_const(&self, c: ConstVal) -> ConstVal {
        let mut cur = c;
        let max_steps = self.const_subst.len() + 1usize;
        for _ in 0usize..max_steps {
            match cur {
                ConstVal::Infer(cv) => match self.const_subst.get(&cv) {
                    Option::Some(next) => {
                        if *next == cur {
                            break;
                        }
                        cur = *next;
                    }
                    Option::None => break,
                },
                _ => break,
            }
        }
        cur
    }

    /// Normalizes `<SelfTy as Trait>::Assoc` projections when a concrete impl binding or
    /// active parameter/supertrait associated-type equality bound exists (zero-allocation).
    fn normalize_proj(&self, ty: TyId, limit: u32) -> TyId
        decreases limit
    {
        let rty = self.resolve_ty(ty);
        if limit == 0u32 {
            return rty;
        }
        match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                    let rs = self.normalize_proj(*self_ty, limit - 1u32);
                    let aname_opt = match self.assoc_def_names.get(assoc_def) {
                        Option::Some(nm) => Option::Some(nm),
                        Option::None => match self.assoc_def_names.get(&self.canon_def(*assoc_def)) {
                            Option::Some(nm) => Option::Some(nm),
                            Option::None => self.def_names.get(assoc_def),
                        },
                    };
                    match self.arena.tys.get(rs) {
                        Option::Some(st) => match &st.kind {
                            TyKind::Adt { def: self_def, .. } => {
                                match self.assoc_ty_bindings.get(&(*self_def, trait_ref.def, *assoc_def)) {
                                    Option::Some(target) => self.normalize_proj(*target, limit - 1u32),
                                    Option::None => rty,
                                }
                            }
                            TyKind::Param { index, .. } => {
                                if let Option::Some(aname) = aname_opt {
                                    if *index == u32::MAX {
                                        if let Option::Some(target) = self.self_assoc_eq_bounds.get(aname) {
                                            return self.normalize_proj(*target, limit - 1u32);
                                        }
                                    }
                                    if let Option::Some(entries) = self.param_assoc_eq_bounds.get(index) {
                                        for ei in 0usize..entries.len() {
                                            if entries[ei].0.as_str() == aname.as_str() {
                                                return self.normalize_proj(entries[ei].1, limit - 1u32);
                                            }
                                        }
                                    }
                                }
                                rty
                            }
                            _ => rty,
                        },
                        Option::None => rty,
                    }
                }
                _ => rty,
            },
            Option::None => rty,
        }
    }

    /// Substitutes ONLY `Self` (`TyKind::Param { index: u32::MAX }`) inside `ty` with `repl`.
    fn subst_self_only(&mut self, ty: TyId, repl: TyId, limit: u32) -> TyId with Alloc
        decreases limit
    {
        let rty = self.resolve_ty(ty);
        if limit == 0u32 {
            return rty;
        }
        let next = limit - 1u32;
        let mut tag: u8 = 0u8;
        let mut is_mut_flag = false;
        let mut is_static_flag = false;
        let mut fb_lt: Option<u32> = Option::None;
        let mut inner_id = rty;
        let mut arr_len = ConstVal::U64(0u64);
        let mut adt_def = DefId::new(CrateId::LOCAL, 0u32);
        let mut sub_tys: Vec<TyId> = Vec::new();
        let mut adt_args_copy: Vec<GenericArgTy> = Vec::new();
        let mut proj_tr: Option<(TraitRef, DefId)> = Option::None;
        match self.arena.tys.get(rty) {
            Option::None => return rty,
            Option::Some(t) => match &t.kind {
                TyKind::Param { index, .. } => {
                    if *index == u32::MAX {
                        return repl;
                    }
                    return rty;
                }
                TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                    tag = 1u8;
                    is_mut_flag = *is_mut;
                    is_static_flag = *is_static;
                    fb_lt = *fallback_lifetime;
                    inner_id = *inner;
                }
                TyKind::RawPtr { is_mut, inner } => {
                    tag = 2u8;
                    is_mut_flag = *is_mut;
                    inner_id = *inner;
                }
                TyKind::Slice(e) => {
                    tag = 3u8;
                    inner_id = *e;
                }
                TyKind::Array { elem, len } => {
                    tag = 4u8;
                    inner_id = *elem;
                    arr_len = *len;
                }
                TyKind::Tuple(ts) => {
                    if ts.len() > 0usize {
                        tag = 5u8;
                        for i in 0usize..ts.len() { sub_tys.push(ts[i]); }
                    }
                }
                TyKind::Adt { def, args } => {
                    if args.len() > 0usize {
                        tag = 6u8;
                        adt_def = *def;
                        for i in 0usize..args.len() {
                            adt_args_copy.push(clone_generic_arg(&args[i], 16u32));
                        }
                    }
                }
                TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                    tag = 7u8;
                    inner_id = *self_ty;
                    proj_tr = Option::Some((clone_trait_ref(trait_ref), *assoc_def));
                }
                _ => {}
            },
        }
        if tag == 1u8 {
            let ni = self.subst_self_only(inner_id, repl, next);
            return if ni == inner_id { rty } else { self.alloc_ty(TyKind::Ref { is_mut: is_mut_flag, is_static: is_static_flag, fallback_lifetime: fb_lt, inner: ni }) };
        }
        if tag == 2u8 {
            let ni = self.subst_self_only(inner_id, repl, next);
            return if ni == inner_id { rty } else { self.alloc_ty(TyKind::RawPtr { is_mut: is_mut_flag, inner: ni }) };
        }
        if tag == 3u8 {
            let ni = self.subst_self_only(inner_id, repl, next);
            return if ni == inner_id { rty } else { self.alloc_ty(TyKind::Slice(ni)) };
        }
        if tag == 4u8 {
            let ni = self.subst_self_only(inner_id, repl, next);
            return if ni == inner_id { rty } else { self.alloc_ty(TyKind::Array { elem: ni, len: arr_len }) };
        }
        if tag == 5u8 {
            let mut changed = false;
            let mut nts: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            for i in 0usize..sub_tys.len() {
                let nt = self.subst_self_only(sub_tys[i], repl, next);
                if nt != sub_tys[i] { changed = true; }
                nts.push(nt);
            }
            return if !changed { rty } else { self.alloc_ty(TyKind::Tuple(nts)) };
        }
        if tag == 6u8 {
            let mut changed = false;
            let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(adt_args_copy.len());
            for i in 0usize..adt_args_copy.len() {
                match &adt_args_copy[i] {
                    GenericArgTy::Type(at) => {
                        let nt = self.subst_self_only(*at, repl, next);
                        if nt != *at { changed = true; }
                        nargs.push(GenericArgTy::Type(nt));
                    }
                    other => {
                        nargs.push(clone_generic_arg(other, 16u32));
                    }
                }
            }
            return if !changed { rty } else { self.alloc_ty(TyKind::Adt { def: adt_def, args: nargs }) };
        }
        if tag == 7u8 {
            if let Option::Some((tr, ad)) = proj_tr {
                let ns = self.subst_self_only(inner_id, repl, next);
                return if ns == inner_id { rty } else { self.alloc_ty(TyKind::AssocProj { self_ty: ns, trait_ref: tr, assoc_def: ad }) };
            }
        }
        rty
    }

    /// Full normalizing pass over `TyKind::AssocProj` (including nested associated-type equality
    /// bounds such as `type IntoIter: Iterator<Item = Self::Item>`).
    fn normalize_proj_mut(&mut self, ty: TyId, limit: u32) -> TyId with Alloc
        decreases limit
    {
        let rty = self.normalize_proj(ty, limit);
        if limit == 0u32 {
            return rty;
        }
        let next = limit - 1u32;
        let proj_opt: Option<(TyId, TraitRef, DefId)> = match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                    Option::Some((*self_ty, clone_trait_ref(trait_ref), *assoc_def))
                }
                _ => Option::None,
            },
            Option::None => Option::None,
        };
        let Option::Some((self_ty, tr, assoc_def)) = proj_opt else {
            return rty;
        };
        let ns = self.normalize_proj_mut(self_ty, next);
        let aname_opt: Option<String> = match self.assoc_def_names.get(&assoc_def) {
            Option::Some(nm) => Option::Some(nm.clone()),
            Option::None => match self.assoc_def_names.get(&self.canon_def(assoc_def)) {
                Option::Some(nm) => Option::Some(nm.clone()),
                Option::None => match self.def_names.get(&assoc_def) {
                    Option::Some(nm) => Option::Some(nm.clone()),
                    Option::None => Option::None,
                },
            },
        };
        let mut inner_proj: Option<(TyId, DefId)> = Option::None;
        let mut param_idx_opt: Option<u32> = Option::None;
        match self.arena.tys.get(ns) {
            Option::Some(st) => match &st.kind {
                TyKind::AssocProj { self_ty: ibase, assoc_def: iad, .. } => {
                    inner_proj = Option::Some((*ibase, *iad));
                }
                TyKind::Param { index, .. } => {
                    param_idx_opt = Option::Some(*index);
                }
                _ => {}
            },
            Option::None => {}
        }
        if let Option::Some(aname) = aname_opt {
            if let Option::Some(pidx) = param_idx_opt {
                if pidx == u32::MAX {
                    if let Option::Some(target) = self.self_assoc_eq_bounds.get(&aname) {
                        let t = *target;
                        return self.normalize_proj_mut(t, next);
                    }
                }
                if let Option::Some(entries) = self.param_assoc_eq_bounds.get(&pidx) {
                    let mut hit: Option<TyId> = Option::None;
                    for ei in 0usize..entries.len() {
                        if entries[ei].0.as_str() == aname.as_str() {
                            hit = Option::Some(entries[ei].1);
                            break;
                        }
                    }
                    if let Option::Some(t) = hit {
                        return self.normalize_proj_mut(t, next);
                    }
                }
            }
            if let Option::Some((ibase, iad)) = inner_proj {
                let mut rule_opt: Option<TyId> = match self.assoc_ty_bound_eq.get(&(iad, aname.clone())) {
                    Option::Some(t) => Option::Some(*t),
                    Option::None => Option::None,
                };
                if rule_opt.is_none() {
                    let ciad = self.canon_def(iad);
                    if let Option::Some(t) = self.assoc_ty_bound_eq.get(&(ciad, aname.clone())) {
                        rule_opt = Option::Some(*t);
                    }
                }
                if rule_opt.is_none() {
                    if let Option::Some(ld) = self.export_to_local.get(&iad) {
                        if let Option::Some(t) = self.assoc_ty_bound_eq.get(&(*ld, aname)) {
                            rule_opt = Option::Some(*t);
                        }
                    }
                }
                if let Option::Some(template) = rule_opt {
                    let inst = self.subst_self_only(template, ibase, 16u32);
                    return self.normalize_proj_mut(inst, next);
                }
            }
        }
        if ns != self_ty {
            self.alloc_ty(TyKind::AssocProj { self_ty: ns, trait_ref: tr, assoc_def })
        } else {
            rty
        }
    }

    /// Occurs check: returns `true` if `var` appears anywhere inside `ty`.
    fn occurs_in(&self, var: TyVarId, ty: TyId, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        let rty = self.resolve_ty(ty);
        match self.arena.tys.get(rty) {
            Option::None => false,
            Option::Some(t) => match &t.kind {
                TyKind::Infer(v) => *v == var,
                TyKind::Ref { inner, .. }
                | TyKind::RawPtr { inner, .. }
                | TyKind::Slice(inner)
                | TyKind::Array { elem: inner, .. } => self.occurs_in(var, *inner, limit - 1u32),
                TyKind::Tuple(ts) => {
                    for i in 0usize..ts.len() {
                        if self.occurs_in(var, ts[i], limit - 1u32) {
                            return true;
                        }
                    }
                    false
                }
                TyKind::Adt { args, .. } | TyKind::Closure { args, .. } => {
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(at) => {
                                if self.occurs_in(var, *at, limit - 1u32) {
                                    return true;
                                }
                            }
                            _ => {}
                        }
                    }
                    false
                }
                TyKind::GhostFn { params, ret } => {
                    for i in 0usize..params.len() {
                        if self.occurs_in(var, params[i], limit - 1u32) {
                            return true;
                        }
                    }
                    self.occurs_in(var, *ret, limit - 1u32)
                }
                TyKind::AssocProj { self_ty, .. } => self.occurs_in(var, *self_ty, limit - 1u32),
                _ => false,
            },
        }
    }

    /// Substitutes generic parameters (`TyKind::Param`, `ConstVal::Param`, `EffectAtom::Param`)
    /// with concrete arguments `subst`.
    pub fn subst_ty(&mut self, ty: TyId, subst: &[GenericArgTy]) -> (out: TyId) with Alloc
        ensures out == out
    {
        self.subst_ty_bounded(ty, subst, 48u32)
    }

    fn subst_ty_bounded(&mut self, ty: TyId, subst: &[GenericArgTy], limit: u32) -> TyId with Alloc
        decreases limit
    {
        let rty = self.resolve_ty(ty);
        if limit == 0u32 || subst.len() == 0usize {
            return rty;
        }
        // Snapshot the kind variant structure before allocating into `self.arena`.
        let kind_opt: Option<(u8, bool, bool, Option<u32>, TyId)> = match self.arena.tys.get(rty) {
            Option::None => return rty,
            Option::Some(t) => match &t.kind {
                TyKind::Param { index, .. } => {
                    let idx = *index as usize;
                    if idx < subst.len() {
                        match &subst[idx] {
                            GenericArgTy::Type(replacement) => return *replacement,
                            _ => return rty,
                        }
                    } else {
                        return rty;
                    }
                }
                TyKind::Prim(_)
                | TyKind::Proof { .. }
                | TyKind::Infer(_)
                | TyKind::IntInfer { .. }
                | TyKind::Error => return rty,
                TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                    Option::Some((1u8, *is_mut, *is_static, *fallback_lifetime, *inner))
                }
                TyKind::RawPtr { is_mut, inner } => {
                    Option::Some((2u8, *is_mut, false, Option::None, *inner))
                }
                TyKind::Slice(inner) => Option::Some((3u8, false, false, Option::None, *inner)),
                _ => Option::None,
            },
        };
        match kind_opt {
            Option::Some((1u8, is_mut, is_static, fallback_lifetime, inner)) => {
                let ni = self.subst_ty_bounded(inner, subst, limit - 1u32);
                return self.alloc_ty(TyKind::Ref { is_mut, is_static, fallback_lifetime, inner: ni });
            }
            Option::Some((2u8, is_mut, _, _, inner)) => {
                let ni = self.subst_ty_bounded(inner, subst, limit - 1u32);
                return self.alloc_ty(TyKind::RawPtr { is_mut, inner: ni });
            }
            Option::Some((3u8, _, _, _, inner)) => {
                let ni = self.subst_ty_bounded(inner, subst, limit - 1u32);
                return self.alloc_ty(TyKind::Slice(ni));
            }
            _ => {}
        }
        // Handle compound types (`Array`, `Tuple`, `Adt`, `GhostFn`, `AssocProj`).
        let mut tuple_elems: Vec<TyId> = Vec::new();
        let mut is_tuple = false;
        let mut arr_info: Option<(TyId, ConstVal)> = Option::None;
        let mut adt_info: Option<(DefId, Vec<GenericArgTy>)> = Option::None;
        let mut gfn_info: Option<(Vec<TyId>, TyId)> = Option::None;
        let mut proj_info: Option<(TyId, TraitRef, DefId)> = Option::None;
        match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::Tuple(ts) => {
                    is_tuple = true;
                    for i in 0usize..ts.len() {
                        tuple_elems.push(ts[i]);
                    }
                }
                TyKind::Array { elem, len } => {
                    arr_info = Option::Some((*elem, *len));
                }
                TyKind::Adt { def, args } => {
                    let mut cloned: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                    for i in 0usize..args.len() {
                        cloned.push(clone_generic_arg(&args[i], 32u32));
                    }
                    adt_info = Option::Some((*def, cloned));
                }
                TyKind::GhostFn { params, ret } => {
                    let mut ps: Vec<TyId> = Vec::with_capacity(params.len());
                    for i in 0usize..params.len() {
                        ps.push(params[i]);
                    }
                    gfn_info = Option::Some((ps, *ret));
                }
                TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                    proj_info = Option::Some((*self_ty, clone_trait_ref(trait_ref), *assoc_def));
                }
                _ => {}
            },
            Option::None => {}
        }
        if is_tuple {
            let mut out: Vec<TyId> = Vec::with_capacity(tuple_elems.len());
            for i in 0usize..tuple_elems.len() {
                out.push(self.subst_ty_bounded(tuple_elems[i], subst, limit - 1u32));
            }
            return self.alloc_ty(TyKind::Tuple(out));
        }
        match arr_info {
            Option::Some((elem, len)) => {
                let ne = self.subst_ty_bounded(elem, subst, limit - 1u32);
                let nl = match len {
                    ConstVal::Param(idx) => {
                        if (idx as usize) < subst.len() {
                            match &subst[idx as usize] {
                                GenericArgTy::Const(c) => *c,
                                _ => len,
                            }
                        } else {
                            len
                        }
                    }
                    other => other,
                };
                return self.alloc_ty(TyKind::Array { elem: ne, len: nl });
            }
            Option::None => {}
        }
        match adt_info {
            Option::Some((def, args)) => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for i in 0usize..args.len() {
                    nargs.push(self.subst_generic_arg(&args[i], subst, limit - 1u32));
                }
                return self.alloc_ty(TyKind::Adt { def, args: nargs });
            }
            Option::None => {}
        }
        match gfn_info {
            Option::Some((params, ret)) => {
                let mut nps: Vec<TyId> = Vec::with_capacity(params.len());
                for i in 0usize..params.len() {
                    nps.push(self.subst_ty_bounded(params[i], subst, limit - 1u32));
                }
                let nr = self.subst_ty_bounded(ret, subst, limit - 1u32);
                return self.alloc_ty(TyKind::GhostFn { params: nps, ret: nr });
            }
            Option::None => {}
        }
        match proj_info {
            Option::Some((self_ty, tr, assoc_def)) => {
                let ns = self.subst_ty_bounded(self_ty, subst, limit - 1u32);
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(tr.args.len());
                for i in 0usize..tr.args.len() {
                    nargs.push(self.subst_generic_arg(&tr.args[i], subst, limit - 1u32));
                }
                let proj = self.alloc_ty(TyKind::AssocProj {
                    self_ty: ns,
                    trait_ref: TraitRef { def: tr.def, args: nargs },
                    assoc_def,
                });
                return self.normalize_proj(proj, 16u32);
            }
            Option::None => {}
        }
        rty
    }

    fn subst_generic_arg(
        &mut self,
        arg: &GenericArgTy,
        subst: &[GenericArgTy],
        limit: u32,
    ) -> GenericArgTy with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return clone_generic_arg(arg, 8u32);
        }
        match arg {
            GenericArgTy::Type(t) => GenericArgTy::Type(self.subst_ty_bounded(*t, subst, limit - 1u32)),
            GenericArgTy::Const(ConstVal::Param(idx)) => {
                if (*idx as usize) < subst.len() {
                    match &subst[*idx as usize] {
                        GenericArgTy::Const(c) => GenericArgTy::Const(*c),
                        _ => GenericArgTy::Const(ConstVal::Param(*idx)),
                    }
                } else {
                    GenericArgTy::Const(ConstVal::Param(*idx))
                }
            }
            GenericArgTy::Const(c) => GenericArgTy::Const(*c),
            GenericArgTy::Effect(r) => GenericArgTy::Effect(self.subst_effect_row(r, subst, limit - 1u32)),
            GenericArgTy::Lifetime(l) => GenericArgTy::Lifetime(*l),
        }
    }

    fn subst_effect_row(
        &mut self,
        row: &EffectRow,
        subst: &[GenericArgTy],
        limit: u32,
    ) -> EffectRow with Alloc
        decreases limit
    {
        let mut out = EffectRow::empty();
        if limit == 0u32 {
            return out;
        }
        for i in 0usize..row.atoms.len() {
            match &row.atoms[i] {
                EffectAtom::Param(idx) => {
                    if (*idx as usize) < subst.len() {
                        match &subst[*idx as usize] {
                            GenericArgTy::Effect(er) => {
                                out.extend_row_var_safe(er);
                            }
                            _ => out.push_unique(EffectAtom::Param(*idx)),
                        }
                    } else {
                        out.push_unique(EffectAtom::Param(*idx));
                    }
                }
                EffectAtom::DropOf(t) => {
                    let nt = self.subst_ty_bounded(*t, subst, limit - 1u32);
                    let drow = self.compute_drop_row(nt);
                    out.extend_row_var_safe(&drow);
                }
                EffectAtom::Named { def, args } => {
                    let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                    for j in 0usize..args.len() {
                        nargs.push(self.subst_generic_arg(&args[j], subst, limit - 1u32));
                    }
                    out.push_unique(EffectAtom::Named { def: *def, args: nargs });
                }
                EffectAtom::Assoc { self_ty, trait_def, assoc_def } => {
                    let ns = self.subst_ty_bounded(*self_ty, subst, limit - 1u32);
                    out.push_unique(EffectAtom::Assoc {
                        self_ty: ns,
                        trait_def: *trait_def,
                        assoc_def: *assoc_def,
                    });
                }
                EffectAtom::Div => out.push_unique(EffectAtom::Div),
                EffectAtom::Trap => out.push_unique(EffectAtom::Trap),
                EffectAtom::Infer(v) => out.push_unique(EffectAtom::Infer(*v)),
            }
        }
        out
    }

    fn unify_const(&mut self, a: ConstVal, b: ConstVal) -> Result<(), UnifyErr> with Alloc {
        let ra = self.resolve_const(a);
        let rb = self.resolve_const(b);
        if ra == rb {
            return Result::Ok(());
        }
        match (ra, rb) {
            (ConstVal::Error, _) | (_, ConstVal::Error) => Result::Ok(()),
            (ConstVal::Infer(v), other) | (other, ConstVal::Infer(v)) => {
                let _ = self.const_subst.insert(v, other);
                Result::Ok(())
            }
            _ => Result::Err(UnifyErr::ConstMismatch { expected: ra, found: rb }),
        }
    }

    /// Unifies `a` and `b` with occurs check and associated-type projection normalization.
    pub fn unify(
        &mut self,
        a: TyId,
        b: TyId,
        span: Span,
    ) -> (res: Result<(), UnifyErr>) with Alloc
        ensures match res { Result::Ok(()) => true, Result::Err(_) => true }
    {
        self.unify_bounded(a, b, span, 64u32)
    }

    fn unify_bounded(
        &mut self,
        a: TyId,
        b: TyId,
        span: Span,
        limit: u32,
    ) -> Result<(), UnifyErr> with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Result::Ok(());
        }
        let ra = self.normalize_proj_mut(a, 16u32);
        let rb = self.normalize_proj_mut(b, 16u32);
        if ra == rb {
            return Result::Ok(());
        }
        // Inspect both resolved kinds without holding borrows across mutations.
        let mut a_err = false;
        let mut b_err = false;
        let mut a_infer: Option<TyVarId> = Option::None;
        let mut b_infer: Option<TyVarId> = Option::None;
        let mut a_int_infer: Option<(IntVarId, bool)> = Option::None;
        let mut b_int_infer: Option<(IntVarId, bool)> = Option::None;
        let mut a_prim: Option<PrimTy> = Option::None;
        let mut b_prim: Option<PrimTy> = Option::None;
        let mut a_unsized = false;
        let mut b_unsized = false;
        let mut a_linear = false;
        let mut b_linear = false;

        match self.arena.tys.get(ra) {
            Option::Some(ta) => {
                match is_known_sized(&ta.kind) {
                    Option::Some(false) => { a_unsized = true; }
                    _ => {}
                }
                match &ta.kind {
                    TyKind::Error => { a_err = true; }
                    TyKind::Infer(v) => { a_infer = Option::Some(*v); }
                    TyKind::IntInfer { var, is_ghost, .. } => {
                        a_int_infer = Option::Some((*var, *is_ghost));
                    }
                    TyKind::Prim(p) => { a_prim = Option::Some(*p); }
                    TyKind::Adt { def, .. } => {
                        match self.linear_defs.get(def) {
                            Option::Some(true) => { a_linear = true; }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            Option::None => { a_err = true; }
        }
        match self.arena.tys.get(rb) {
            Option::Some(tb) => {
                match is_known_sized(&tb.kind) {
                    Option::Some(false) => { b_unsized = true; }
                    _ => {}
                }
                match &tb.kind {
                    TyKind::Error => { b_err = true; }
                    TyKind::Infer(v) => { b_infer = Option::Some(*v); }
                    TyKind::IntInfer { var, is_ghost, .. } => {
                        b_int_infer = Option::Some((*var, *is_ghost));
                    }
                    TyKind::Prim(p) => { b_prim = Option::Some(*p); }
                    TyKind::Adt { def, .. } => {
                        match self.linear_defs.get(def) {
                            Option::Some(true) => { b_linear = true; }
                            _ => {}
                        }
                    }
                    _ => {}
                }
            }
            Option::None => { b_err = true; }
        }

        if a_err || b_err {
            return Result::Ok(());
        }
        // HM type inference variable binding with occurs check & `Sized`/`Discard` enforcement.
        match a_infer {
            Option::Some(v) => {
                if self.occurs_in(v, rb, 64u32) {
                    return Result::Err(UnifyErr::InfiniteType { var: v, ty: rb });
                }
                match self.sized_vars.get(&v) {
                    Option::Some(true) => {
                        if b_unsized {
                            return Result::Err(UnifyErr::UnsizedType { ty: rb });
                        }
                    }
                    _ => {}
                }
                match self.discard_vars.get(&v) {
                    Option::Some(true) => {
                        if b_linear {
                            return Result::Err(UnifyErr::NonDiscardType { ty: rb });
                        }
                    }
                    _ => {}
                }
                let _ = self.ty_subst.insert(v, rb);
                return Result::Ok(());
            }
            Option::None => {}
        }
        match b_infer {
            Option::Some(v) => {
                if self.occurs_in(v, ra, 64u32) {
                    return Result::Err(UnifyErr::InfiniteType { var: v, ty: ra });
                }
                match self.sized_vars.get(&v) {
                    Option::Some(true) => {
                        if a_unsized {
                            return Result::Err(UnifyErr::UnsizedType { ty: ra });
                        }
                    }
                    _ => {}
                }
                match self.discard_vars.get(&v) {
                    Option::Some(true) => {
                        if a_linear {
                            return Result::Err(UnifyErr::NonDiscardType { ty: ra });
                        }
                    }
                    _ => {}
                }
                let _ = self.ty_subst.insert(v, ra);
                return Result::Ok(());
            }
            Option::None => {}
        }
        // Integer literal inference variables (`IntInfer`).
        match (a_int_infer, b_int_infer) {
            (Option::Some((va, _)), Option::Some((vb, _))) => {
                if va != vb {
                    let _ = self.int_ty_subst.insert(va, rb);
                }
                return Result::Ok(());
            }
            (Option::Some((va, _)), Option::None) => match b_prim {
                Option::Some(PrimTy::Int(it)) => {
                    let _ = self.int_subst.insert(va, PrimTy::Int(it));
                    let _ = self.int_ty_subst.insert(va, rb);
                    return Result::Ok(());
                }
                Option::Some(PrimTy::Nat) | Option::Some(PrimTy::GhostInt) => {
                    let p = match b_prim {
                        Option::Some(pp) => pp,
                        Option::None => PrimTy::Nat,
                    };
                    let _ = self.int_subst.insert(va, p);
                    let _ = self.int_ty_subst.insert(va, rb);
                    return Result::Ok(());
                }
                _ => return Result::Err(UnifyErr::Mismatch { expected: ra, found: rb }),
            },
            (Option::None, Option::Some((vb, _))) => match a_prim {
                Option::Some(PrimTy::Int(it)) => {
                    let _ = self.int_subst.insert(vb, PrimTy::Int(it));
                    let _ = self.int_ty_subst.insert(vb, ra);
                    return Result::Ok(());
                }
                Option::Some(PrimTy::Nat) | Option::Some(PrimTy::GhostInt) => {
                    let p = match a_prim {
                        Option::Some(pp) => pp,
                        Option::None => PrimTy::Nat,
                    };
                    let _ = self.int_subst.insert(vb, p);
                    let _ = self.int_ty_subst.insert(vb, ra);
                    return Result::Ok(());
                }
                _ => return Result::Err(UnifyErr::Mismatch { expected: ra, found: rb }),
            },
            (Option::None, Option::None) => {}
        }
        // Primitive equality.
        match (a_prim, b_prim) {
            (Option::Some(pa), Option::Some(pb)) => {
                if pa == pb {
                    return Result::Ok(());
                }
                return Result::Err(UnifyErr::Mismatch { expected: ra, found: rb });
            }
            (Option::Some(_), Option::None) | (Option::None, Option::Some(_)) => {
                return Result::Err(UnifyErr::Mismatch { expected: ra, found: rb });
            }
            (Option::None, Option::None) => {}
        }

        // Structural compound unification: copy sub-handles out before recursing.
        let mut sub_pairs: Vec<(TyId, TyId)> = Vec::new();
        let mut const_pairs: Vec<(ConstVal, ConstVal)> = Vec::new();
        let mut early_err: Option<UnifyErr> = Option::None;

        match (self.arena.tys.get(ra), self.arena.tys.get(rb)) {
            (Option::Some(ta), Option::Some(tb)) => match (&ta.kind, &tb.kind) {
                (TyKind::Ref { is_mut: m1, inner: i1, .. }, TyKind::Ref { is_mut: m2, inner: i2, .. }) => {
                    if *m1 != *m2 {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    } else {
                        sub_pairs.push((*i1, *i2));
                    }
                }
                (TyKind::RawPtr { is_mut: m1, inner: i1 }, TyKind::RawPtr { is_mut: m2, inner: i2 }) => {
                    if *m1 != *m2 {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    } else {
                        sub_pairs.push((*i1, *i2));
                    }
                }
                (TyKind::Slice(e1), TyKind::Slice(e2)) => {
                    sub_pairs.push((*e1, *e2));
                }
                (TyKind::Array { elem: e1, len: l1 }, TyKind::Array { elem: e2, len: l2 }) => {
                    sub_pairs.push((*e1, *e2));
                    const_pairs.push((*l1, *l2));
                }
                (TyKind::Array { elem: e1, .. }, TyKind::Slice(e2))
                | (TyKind::Slice(e2), TyKind::Array { elem: e1, .. }) => {
                    // Unsized array-to-slice coercion (`&[T; N] -> &[T]`, `&mut [T; N] -> &mut [T]`).
                    sub_pairs.push((*e1, *e2));
                }
                (TyKind::Tuple(ts1), TyKind::Tuple(ts2)) => {
                    if ts1.len() != ts2.len() {
                        early_err = Option::Some(UnifyErr::ArityMismatch {
                            expected: ts1.len(),
                            found: ts2.len(),
                        });
                    } else {
                        for i in 0usize..ts1.len() {
                            sub_pairs.push((ts1[i], ts2[i]));
                        }
                    }
                }
                (TyKind::Adt { def: d1, args: a1 }, TyKind::Adt { def: d2, args: a2 }) => {
                    if *d1 != *d2 && self.canon_def(*d1) != self.canon_def(*d2) {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    } else if a1.len() != a2.len() {
                        early_err = Option::Some(UnifyErr::ArityMismatch {
                            expected: a1.len(),
                            found: a2.len(),
                        });
                    } else {
                        for i in 0usize..a1.len() {
                            match (&a1[i], &a2[i]) {
                                (GenericArgTy::Type(t1), GenericArgTy::Type(t2)) => {
                                    sub_pairs.push((*t1, *t2));
                                }
                                (GenericArgTy::Const(c1), GenericArgTy::Const(c2)) => {
                                    const_pairs.push((*c1, *c2));
                                }
                                (GenericArgTy::Lifetime(l1), GenericArgTy::Lifetime(l2)) => {
                                    if *l1 != *l2 {
                                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                                        break;
                                    }
                                }
                                (GenericArgTy::Effect(_), GenericArgTy::Effect(_)) => {}
                                _ => {
                                    early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                                    break;
                                }
                            }
                        }
                    }
                }
                (TyKind::GhostFn { params: p1, ret: r1 }, TyKind::GhostFn { params: p2, ret: r2 }) => {
                    if p1.len() != p2.len() {
                        early_err = Option::Some(UnifyErr::ArityMismatch {
                            expected: p1.len(),
                            found: p2.len(),
                        });
                    } else {
                        for i in 0usize..p1.len() {
                            sub_pairs.push((p1[i], p2[i]));
                        }
                        sub_pairs.push((*r1, *r2));
                    }
                }
                (TyKind::Closure { def: d1, args: a1, .. }, TyKind::Closure { def: d2, args: a2, .. }) => {
                    if *d1 != *d2 || a1.len() != a2.len() {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    } else {
                        for i in 0usize..a1.len() {
                            match (&a1[i], &a2[i]) {
                                (GenericArgTy::Type(t1), GenericArgTy::Type(t2)) => {
                                    sub_pairs.push((*t1, *t2));
                                }
                                _ => {}
                            }
                        }
                    }
                }
                (TyKind::Param { index: i1, .. }, TyKind::Param { index: i2, .. }) => {
                    if *i1 != *i2 {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    }
                }
                (TyKind::Proof { prop_expr: p1 }, TyKind::Proof { prop_expr: p2 }) => {
                    let _ = (p1, p2);
                }
                (
                    TyKind::AssocProj { self_ty: s1, trait_ref: tr1, assoc_def: ad1 },
                    TyKind::AssocProj { self_ty: s2, trait_ref: tr2, assoc_def: ad2 },
                ) => {
                    if (tr1.def != tr2.def && self.canon_def(tr1.def) != self.canon_def(tr2.def))
                        || (*ad1 != *ad2 && self.canon_def(*ad1) != self.canon_def(*ad2))
                    {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    } else {
                        sub_pairs.push((*s1, *s2));
                    }
                }
                (TyKind::ImplTrait { bounds: b1, .. }, TyKind::ImplTrait { bounds: b2, .. }) => {
                    if b1.len() != b2.len() {
                        early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                    }
                }
                _ => {
                    early_err = Option::Some(UnifyErr::Mismatch { expected: ra, found: rb });
                }
            },
            _ => {}
        }

        match early_err {
            Option::Some(e) => return Result::Err(e),
            Option::None => {}
        }
        for i in 0usize..const_pairs.len() {
            match self.unify_const(const_pairs[i].0, const_pairs[i].1) {
                Result::Ok(()) => {}
                Result::Err(e) => return Result::Err(e),
            }
        }
        for i in 0usize..sub_pairs.len() {
            match self.unify_bounded(sub_pairs[i].0, sub_pairs[i].1, span, limit - 1u32) {
                Result::Ok(()) => {}
                Result::Err(e) => return Result::Err(e),
            }
        }
        Result::Ok(())
    }

    /// Computes the structural drop effect row `T::Drop` for `ty`:
    /// `()` for `Copy` / trivial-drop, structural over fields/variants,
    /// `<T as Drop>::E` joined with remaining fields for `T: Drop`, never containing `div`/`trap`.
    pub fn compute_drop_row(&self, ty: TyId) -> (row: EffectRow) with Alloc
        ensures row.atoms.len() <= usize::MAX
    {
        let mut visited: Vec<DefId> = Vec::new();
        self.compute_drop_row_bounded(ty, 32u32, &mut visited)
    }

    fn compute_drop_row_bounded(
        &self,
        ty: TyId,
        limit: u32,
        visited: &mut Vec<DefId>,
    ) -> EffectRow with Alloc
        decreases limit
    {
        let mut out = EffectRow::empty();
        if limit == 0u32 {
            return out;
        }
        let rty = self.normalize_proj(ty, 16u32);
        match self.arena.tys.get(rty) {
            Option::None => out,
            Option::Some(t) => match &t.kind {
                TyKind::Prim(_)
                | TyKind::Ref { .. }
                | TyKind::RawPtr { .. }
                | TyKind::GhostFn { .. }
                | TyKind::Proof { .. }
                | TyKind::IntInfer { .. }
                | TyKind::Error => out,
                TyKind::Slice(elem) | TyKind::Array { elem, .. } => {
                    self.compute_drop_row_bounded(*elem, limit - 1u32, visited)
                }
                TyKind::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        let sub = self.compute_drop_row_bounded(elems[i], limit - 1u32, visited);
                        out.extend_row_var_safe(&sub);
                    }
                    out
                }
                TyKind::Param { index, .. } => {
                    let is_copy = match self.copy_trait_def {
                        Option::Some(copy_tr) => match self.param_trait_bounds.get(index) {
                            Option::Some(bs) => {
                                let mut found = false;
                                for i in 0usize..bs.len() {
                                    if bs[i] == copy_tr {
                                        found = true;
                                        break;
                                    }
                                }
                                found
                            }
                            Option::None => false,
                        },
                        Option::None => false,
                    };
                    if !is_copy {
                        out.push_unique(EffectAtom::DropOf(rty));
                    }
                    out
                }
                TyKind::AssocProj { .. } | TyKind::Infer(_) | TyKind::ImplTrait { .. } => {
                    out.push_unique(EffectAtom::DropOf(rty));
                    out
                }
                TyKind::Closure { args, .. } => {
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(at) => {
                                let sub = self.compute_drop_row_bounded(*at, limit - 1u32, visited);
                                out.extend_row_var_safe(&sub);
                            }
                            _ => {}
                        }
                    }
                    out
                }
                TyKind::Adt { def, args } => {
                    match self.copy_defs.get(def) {
                        Option::Some(true) => return out,
                        _ => {}
                    }
                    for vi in 0usize..visited.len() {
                        if visited[vi] == *def {
                            return out;
                        }
                    }
                    visited.push(*def);
                    // Explicit `<T as Drop>::E` row (excluding `div`/`trap`).
                    match self.drop_impl_rows.get(def) {
                        Option::Some(dr) => {
                            out.extend_row_var_safe(dr);
                        }
                        Option::None => {}
                    }
                    // Structural drop over fields and generic type arguments.
                    match self.adt_fields.get(def) {
                        Option::Some(fields) => {
                            for i in 0usize..fields.len() {
                                let sub = self.compute_drop_row_bounded(fields[i], limit - 1u32, visited);
                                out.extend_row_var_safe(&sub);
                            }
                        }
                        Option::None => {}
                    }
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(at) => {
                                let sub = self.compute_drop_row_bounded(*at, limit - 1u32, visited);
                                out.extend_row_var_safe(&sub);
                            }
                            _ => {}
                        }
                    }
                    out
                }
            },
        }
    }

    /// Verifies that `ty` satisfies `Sized` (refusing bare `[T]`, `str`, or `?Sized` params
    /// outside `&`, `&mut`, `*const`, `*mut` in exec positions).
    pub fn require_sized(&mut self, ty: TyId, span: Span) with Diag + Alloc
        ensures self.obligation_count() >= old(self).obligation_count()
    {
        self.require_sized_bounded(ty, span, 32u32);
    }

    fn require_sized_bounded(&mut self, ty: TyId, span: Span, limit: u32) with Diag + Alloc
        ensures self.obligation_count() >= old(self).obligation_count()
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let rty = self.normalize_proj(ty, 16u32);
        let mut tuple_elems: Vec<TyId> = Vec::new();
        let mut adt_last_field: Option<(TyId, Vec<GenericArgTy>)> = Option::None;
        let mut infer_var: Option<TyVarId> = Option::None;
        let mut param_unsized = false;
        let mut direct_unsized = false;
        let mut defer_proj = false;

        match self.arena.tys.get(rty) {
            Option::None => return,
            Option::Some(t) => match is_known_sized(&t.kind) {
                Option::Some(true) => return,
                Option::Some(false) => {
                    direct_unsized = true;
                }
                Option::None => match &t.kind {
                    TyKind::Param { index, .. } => match self.param_bounds.get(index) {
                        Option::Some(b) => {
                            if !b.sized {
                                param_unsized = true;
                            }
                        }
                        Option::None => {}
                    },
                    TyKind::Tuple(elems) => {
                        for i in 0usize..elems.len() {
                            tuple_elems.push(elems[i]);
                        }
                    }
                    TyKind::Adt { def, args } => match self.adt_fields.get(def) {
                        Option::Some(fs) => {
                            if fs.len() > 0usize {
                                let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                                for ai in 0usize..args.len() {
                                    ca.push(clone_generic_arg(&args[ai], 16u32));
                                }
                                adt_last_field = Option::Some((fs[fs.len() - 1usize], ca));
                            }
                        }
                        Option::None => {}
                    },
                    TyKind::Infer(v) => {
                        infer_var = Option::Some(*v);
                    }
                    TyKind::AssocProj { .. } => {
                        defer_proj = true;
                    }
                    TyKind::IntInfer { .. } => return,
                    _ => {}
                },
            },
        }

        if direct_unsized {
            emit_type_diag(
                "unsized-type",
                DiagSeverity::Error,
                "unsized type `[T]` or `str` cannot appear by value where `Sized` is required",
                Option::Some(span),
                Option::Some("place the type behind `&`, `&mut`, `*const`, or `*mut`"),
            );
            return;
        }
        if param_unsized {
            emit_type_diag(
                "unsized-type",
                DiagSeverity::Error,
                "generic parameter relaxed with `?Sized` does not satisfy `Sized` here",
                Option::Some(span),
                Option::Some("remove `?Sized` or pass the value behind a reference"),
            );
            return;
        }
        for i in 0usize..tuple_elems.len() {
            self.require_sized_bounded(tuple_elems[i], span, limit - 1u32);
        }
        match adt_last_field {
            Option::Some((ft, args)) => {
                let sft = if args.len() > 0usize {
                    self.subst_ty(ft, args.as_slice())
                } else {
                    ft
                };
                self.require_sized_bounded(sft, span, limit - 1u32);
            }
            Option::None => {}
        }
        match infer_var {
            Option::Some(v) => {
                let _ = self.sized_vars.insert(v, true);
                match self.sized_trait_def {
                    Option::Some(sd) => {
                        self.obligations.push(TraitObligation {
                            self_ty: rty,
                            trait_ref: TraitRef { def: sd, args: Vec::new() },
                            span,
                            is_implicit_drop: false,
                        });
                    }
                    Option::None => {}
                }
            }
            Option::None => {}
        }
        if defer_proj {
            match self.sized_trait_def {
                Option::Some(sd) => {
                    self.obligations.push(TraitObligation {
                        self_ty: rty,
                        trait_ref: TraitRef { def: sd, args: Vec::new() },
                        span,
                        is_implicit_drop: false,
                    });
                }
                Option::None => {}
            }
        }
    }

    /// Checks a deferred `TraitObligation` against in-scope generic bounds and collected impls.
    fn check_trait_obligation(&self, ob: &TraitObligation) -> bool {
        let rty = self.normalize_proj(ob.self_ty, 16u32);
        match self.arena.tys.get(rty) {
            Option::None => true,
            Option::Some(t) => match &t.kind {
                TyKind::Error => true,
                TyKind::Param { index, .. } => {
                    match self.sized_trait_def {
                        Option::Some(sd) => {
                            if ob.trait_ref.def == sd {
                                return match self.param_bounds.get(index) {
                                    Option::Some(b) => b.sized,
                                    Option::None => true,
                                };
                            }
                        }
                        Option::None => {}
                    }
                    match self.discard_trait_def {
                        Option::Some(dd) => {
                            if ob.trait_ref.def == dd {
                                return match self.param_bounds.get(index) {
                                    Option::Some(b) => b.discard,
                                    Option::None => true,
                                };
                            }
                        }
                        Option::None => {}
                    }
                    match self.param_trait_bounds.get(index) {
                        Option::Some(bs) => {
                            for i in 0usize..bs.len() {
                                if bs[i] == ob.trait_ref.def {
                                    return true;
                                }
                            }
                            false
                        }
                        Option::None => false,
                    }
                }
                TyKind::Slice(_) | TyKind::Prim(PrimTy::Str) => {
                    match self.sized_trait_def {
                        Option::Some(sd) => {
                            if ob.trait_ref.def == sd {
                                return false;
                            }
                        }
                        Option::None => {}
                    }
                    true
                }
                TyKind::Prim(_) | TyKind::Ref { .. } | TyKind::RawPtr { .. } => {
                    match self.sized_trait_def {
                        Option::Some(sd) => {
                            if ob.trait_ref.def == sd {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                    match self.discard_trait_def {
                        Option::Some(dd) => {
                            if ob.trait_ref.def == dd {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                    match self.copy_trait_def {
                        Option::Some(cd) => {
                            if ob.trait_ref.def == cd {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                    for i in 0usize..self.trait_impls.len() {
                        if self.trait_impls[i].trait_def == ob.trait_ref.def
                            && self.trait_impls[i].self_ty == rty
                        {
                            return true;
                        }
                    }
                    true
                }
                TyKind::Adt { def, .. } => {
                    match self.sized_trait_def {
                        Option::Some(sd) => {
                            if ob.trait_ref.def == sd {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                    match self.discard_trait_def {
                        Option::Some(dd) => {
                            if ob.trait_ref.def == dd {
                                return match self.linear_defs.get(def) {
                                    Option::Some(true) => false,
                                    _ => true,
                                };
                            }
                        }
                        Option::None => {}
                    }
                    for i in 0usize..self.trait_impls.len() {
                        if self.trait_impls[i].trait_def == ob.trait_ref.def {
                            match self.trait_impls[i].self_def {
                                Option::Some(sd) => {
                                    if sd == *def {
                                        return true;
                                    }
                                }
                                Option::None => {}
                            }
                        }
                    }
                    false
                }
                _ => true,
            },
        }
    }

    /// Checks and defaults all remaining `IntVarId`s after body inference:
    /// - ghost mode: defaults unconstrained literals to `PrimTy::Nat`;
    /// - exec mode shift RHS: defaults to `IntTy::U32`;
    /// - exec mode elsewhere: reports unconstrained integer literal error with canonical suffix fix-it.
    pub fn finalize_int_vars(&mut self) with Diag + Alloc
        ensures true
    {
        let nat_ty = self.alloc_prim(PrimTy::Nat);
        let u32_ty = self.alloc_prim(PrimTy::Int(IntTy::U32));
        for i in 0usize..self.int_vars.len() {
            let entry_var = self.int_vars[i].var;
            let entry_span = self.int_vars[i].span;
            let is_ghost = self.int_vars[i].is_ghost;
            let is_shift_rhs = self.int_vars[i].is_shift_rhs;
            if self.int_subst.contains_key(&entry_var) || self.int_ty_subst.contains_key(&entry_var) {
                continue;
            }
            if is_ghost {
                let _ = self.int_subst.insert(entry_var, PrimTy::Nat);
                let _ = self.int_ty_subst.insert(entry_var, nat_ty);
            } else if is_shift_rhs {
                let _ = self.int_subst.insert(entry_var, PrimTy::Int(IntTy::U32));
                let _ = self.int_ty_subst.insert(entry_var, u32_ty);
            } else {
                emit_type_diag(
                    "unconstrained-int-lit",
                    DiagSeverity::Error,
                    "unconstrained integer literal in exec code has no default type",
                    Option::Some(entry_span),
                    Option::Some("add an explicit integer suffix such as `0u64`, `0usize`, or `0i64`"),
                );
            }
        }
    }

    // ---- Surface Type Lowering & Try Decomposition --------------------------------------------------

    fn eval_const_expr(
        &self,
        eid: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
    ) -> ConstVal {
        match ast.exprs.get(eid) {
            Option::None => ConstVal::Error,
            Option::Some(le) => match &le.kind {
                ExprKind::Lit(LitAst::Int { neg: false, data }) => match data.value_u64 {
                    Option::Some(v) => ConstVal::U64(v),
                    Option::None => ConstVal::Unevaluated(eid),
                },
                ExprKind::Lit(LitAst::Int { neg: true, data }) => match data.value_u64 {
                    Option::Some(v) => ConstVal::I64(0i64.wrapping_sub(v.cast_signed())),
                    Option::None => ConstVal::Unevaluated(eid),
                },
                ExprKind::Lit(LitAst::Bool(b)) => ConstVal::Bool(*b),
                ExprKind::Path(_) | ExprKind::QualPath(_) => match res_map.expr_res.get(&eid) {
                    Option::Some(Resolution::Def(DefKind::GenericConstParam, did)) => {
                        match const_param_map.get(did) {
                            Option::Some(idx) => ConstVal::Param(*idx),
                            Option::None => ConstVal::Param(did.index),
                        }
                    }
                    Option::Some(Resolution::Def(DefKind::Const, did)) => {
                        match self.lookup_const_val(*did, ext_env) {
                            Option::Some(cv) => cv,
                            Option::None => ConstVal::Unevaluated(eid),
                        }
                    }
                    _ => ConstVal::Unevaluated(eid),
                },
                _ => ConstVal::Unevaluated(eid),
            },
        }
    }

    fn lower_type(
        &mut self,
        tid: TypeId,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        limit: u32,
    ) -> TyId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.alloc_ty(TyKind::Error);
        }
        match ast.types.get(tid) {
            Option::None => self.alloc_ty(TyKind::Error),
            Option::Some(t) => match &t.kind {
                TypeKind::Never => self.alloc_prim(PrimTy::Never),
                TypeKind::Infer => self.fresh_ty_var_safe(),
                TypeKind::Error | TypeKind::Splice(_) => self.alloc_ty(TyKind::Error),
                TypeKind::Ref { label, is_mut, inner } => {
                    let inn = self.lower_type(*inner, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    self.alloc_ty(TyKind::Ref {
                        is_mut: *is_mut,
                        is_static: label.is_some(),
                        fallback_lifetime: Option::None,
                        inner: inn,
                    })
                }
                TypeKind::RawPtr { is_mut, inner } => {
                    let inn = self.lower_type(*inner, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    self.alloc_ty(TyKind::RawPtr { is_mut: *is_mut, inner: inn })
                }
                TypeKind::Slice(inner) => {
                    let inn = self.lower_type(*inner, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    self.alloc_ty(TyKind::Slice(inn))
                }
                TypeKind::Array(elem, len_expr) => {
                    let el = self.lower_type(*elem, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    let len = self.eval_const_expr(*len_expr, ast, res_map, const_param_map, ext_env);
                    self.alloc_ty(TyKind::Array { elem: el, len })
                }
                TypeKind::Tuple(ts) => {
                    let mut out: Vec<TyId> = Vec::with_capacity(ts.len());
                    for i in 0usize..ts.len() {
                        out.push(self.lower_type(ts[i], ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32));
                    }
                    self.alloc_ty(TyKind::Tuple(out))
                }
                TypeKind::GhostFn { params, ret } => {
                    let mut ps: Vec<TyId> = Vec::with_capacity(params.len());
                    for i in 0usize..params.len() {
                        ps.push(self.lower_type(params[i], ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32));
                    }
                    let rt = self.lower_type(*ret, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    self.alloc_ty(TyKind::GhostFn { params: ps, ret: rt })
                }
                TypeKind::ImplTrait(_) => self.alloc_ty(TyKind::ImplTrait {
                    bounds: Vec::new(),
                    captured_generics: Vec::new(),
                }),
                TypeKind::QualPath(qp) => {
                    let st = self.lower_type(qp.self_ty, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    match res_map.type_res.get(&tid) {
                        Option::Some(Resolution::Def(DefKind::AssocType, assoc_def)) => {
                            let cad = ext_env.canonical_def(*assoc_def);
                            let proj = self.alloc_ty(TyKind::AssocProj {
                                self_ty: st,
                                trait_ref: TraitRef { def: cad, args: Vec::new() },
                                assoc_def: cad,
                            });
                            self.normalize_proj_mut(proj, 16u32)
                        }
                        _ => self.alloc_ty(TyKind::Error),
                    }
                }
                TypeKind::Path { path, index_expr } => {
                    match index_expr {
                        Option::Some(pe) => return self.alloc_ty(TyKind::Proof { prop_expr: *pe }),
                        Option::None => {}
                    }
                    let mut args: Vec<GenericArgTy> = Vec::new();
                    if path.segs.len() > 0usize {
                        let last = path.segs.len() - 1usize;
                        match &path.segs[last].args {
                            Option::Some(gargs) => {
                                for i in 0usize..gargs.len() {
                                    match &gargs[i] {
                                        GenericArgAst::TypeOrRow(ts, _) => {
                                            if ts.len() == 1usize {
                                                match res_map.type_res.get(&ts[0usize]) {
                                                    Option::Some(Resolution::Def(DefKind::GenericConstParam, cdid)) => {
                                                        let cidx = match const_param_map.get(cdid) {
                                                            Option::Some(ci) => *ci,
                                                            Option::None => cdid.index,
                                                        };
                                                        args.push(GenericArgTy::Const(ConstVal::Param(cidx)));
                                                    }
                                                    Option::Some(Resolution::Def(DefKind::Const, cdid)) => {
                                                        match self.lookup_const_val(*cdid, ext_env) {
                                                            Option::Some(cv) => args.push(GenericArgTy::Const(cv)),
                                                            Option::None => args.push(GenericArgTy::Const(ConstVal::Error)),
                                                        }
                                                    }
                                                    _ => {
                                                        let lt = self.lower_type(
                                                            ts[0usize],
                                                            ast,
                                                            res_map,
                                                            param_index_map,
                                                            const_param_map,
                                                            ext_env,
                                                            limit - 1u32,
                                                        );
                                                        args.push(GenericArgTy::Type(lt));
                                                    }
                                                }
                                            }
                                        }
                                        GenericArgAst::Const(ConstArgAst::Int { neg: false, lit, .. }) => {
                                            match lit.value_u64 {
                                                Option::Some(v) => args.push(GenericArgTy::Const(ConstVal::U64(v))),
                                                Option::None => {}
                                            }
                                        }
                                        GenericArgAst::Const(ConstArgAst::Bool(b, _)) => {
                                            args.push(GenericArgTy::Const(ConstVal::Bool(*b)));
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    match res_map.type_res.get(&tid) {
                        Option::Some(Resolution::PrimTy(p)) => match prim_ty_name_to_prim(*p) {
                            Option::Some(prim) => self.alloc_prim(prim),
                            Option::None => match self.seq_def {
                                Option::Some(sd) => {
                                    let csd = ext_env.canonical_def(sd);
                                    self.alloc_ty(TyKind::Adt { def: csd, args })
                                }
                                Option::None => self.alloc_ty(TyKind::Error),
                            },
                        },
                        Option::Some(Resolution::Def(DefKind::GenericTypeParam, did)) => {
                            let idx = match param_index_map.get(did) {
                                Option::Some(i) => *i,
                                Option::None => 0u32,
                            };
                            self.alloc_ty(TyKind::Param { index: idx, span: t.span })
                        }
                        Option::Some(Resolution::SelfType(did)) => {
                            match self.current_self_ty {
                                Option::Some(st) => st,
                                Option::None => {
                                    let cd = ext_env.canonical_def(*did);
                                    self.alloc_ty(TyKind::Adt { def: cd, args })
                                }
                            }
                        }
                        Option::Some(Resolution::Def(DefKind::AssocType, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            let st = match self.current_self_ty {
                                Option::Some(s) => s,
                                Option::None => self.alloc_ty(TyKind::Param { index: u32::MAX, span: t.span }),
                            };
                            let proj = self.alloc_ty(TyKind::AssocProj {
                                self_ty: st,
                                trait_ref: TraitRef { def: cd, args: Vec::new() },
                                assoc_def: cd,
                            });
                            self.normalize_proj_mut(proj, 16u32)
                        }
                        Option::Some(Resolution::Def(_, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            if let Option::Some(ta) = self.lookup_type_alias(cd, ext_env) {
                                let mut cur = if ta.param_count == 0usize {
                                    ta.aliased
                                } else {
                                    let mut sub_args: Vec<GenericArgTy> = Vec::with_capacity(ta.param_count);
                                    for ai in 0usize..ta.param_count {
                                        if ai < args.len() {
                                            sub_args.push(clone_generic_arg(&args[ai], 16u32));
                                        } else {
                                            sub_args.push(GenericArgTy::Type(self.fresh_ty_var_safe()));
                                        }
                                    }
                                    self.subst_ty(ta.aliased, sub_args.as_slice())
                                };
                                for _hop in 0u32..8u32 {
                                    let next_info: Option<(DefId, Vec<GenericArgTy>)> = match self.arena.tys.get(self.resolve_ty(cur)) {
                                        Option::Some(ct) => match &ct.kind {
                                            TyKind::Adt { def: nd, args: nargs } => {
                                                let mut nc: Vec<GenericArgTy> = Vec::with_capacity(nargs.len());
                                                for j in 0usize..nargs.len() {
                                                    nc.push(clone_generic_arg(&nargs[j], 16u32));
                                                }
                                                Option::Some((*nd, nc))
                                            }
                                            _ => Option::None,
                                        },
                                        Option::None => Option::None,
                                    };
                                    let Option::Some((nd, nargs)) = next_info else { break; };
                                    if let Option::Some(nta) = self.lookup_type_alias(nd, ext_env) {
                                        let next_ty = if nta.param_count == 0usize {
                                            nta.aliased
                                        } else {
                                            let mut sa: Vec<GenericArgTy> = Vec::with_capacity(nta.param_count);
                                            for ai in 0usize..nta.param_count {
                                                if ai < nargs.len() {
                                                    sa.push(clone_generic_arg(&nargs[ai], 16u32));
                                                } else {
                                                    sa.push(GenericArgTy::Type(self.fresh_ty_var_safe()));
                                                }
                                            }
                                            self.subst_ty(nta.aliased, sa.as_slice())
                                        };
                                        if next_ty == cur { break; }
                                        cur = next_ty;
                                    } else {
                                        break;
                                    }
                                }
                                return cur;
                            }
                            self.alloc_ty(TyKind::Adt { def: cd, args })
                        }
                        _ => self.alloc_ty(TyKind::Error),
                    }
                }
            },
        }
    }

    /// Lowers a type inside a trait-bound associated-type equality (`Item = &T`, `Item = Self::Item`)
    /// even when `Resolver::resolve_bounds` did not populate `res_map.type_res` for bound generic args.
    fn lower_bound_assoc_ty(
        &mut self,
        tid: TypeId,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        param_name_map: &HashMap<String, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        limit: u32,
    ) -> Option<TyId> with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        if let Option::Some(r) = res_map.type_res.get(&tid) {
            match r {
                Resolution::Err => {}
                _ => {
                    return Option::Some(self.lower_type(
                        tid,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        limit - 1u32,
                    ));
                }
            }
        }
        match ast.types.get(tid) {
            Option::None => Option::None,
            Option::Some(t) => match &t.kind {
                TypeKind::Ref { label, is_mut, inner } => {
                    let inn = self.lower_bound_assoc_ty(
                        *inner,
                        ast,
                        res_map,
                        param_index_map,
                        param_name_map,
                        const_param_map,
                        ext_env,
                        limit - 1u32,
                    )?;
                    Option::Some(self.alloc_ty(TyKind::Ref {
                        is_mut: *is_mut,
                        is_static: label.is_some(),
                        fallback_lifetime: Option::None,
                        inner: inn,
                    }))
                }
                TypeKind::RawPtr { is_mut, inner } => {
                    let inn = self.lower_bound_assoc_ty(
                        *inner,
                        ast,
                        res_map,
                        param_index_map,
                        param_name_map,
                        const_param_map,
                        ext_env,
                        limit - 1u32,
                    )?;
                    Option::Some(self.alloc_ty(TyKind::RawPtr { is_mut: *is_mut, inner: inn }))
                }
                TypeKind::Slice(inner) => {
                    let inn = self.lower_bound_assoc_ty(
                        *inner,
                        ast,
                        res_map,
                        param_index_map,
                        param_name_map,
                        const_param_map,
                        ext_env,
                        limit - 1u32,
                    )?;
                    Option::Some(self.alloc_ty(TyKind::Slice(inn)))
                }
                TypeKind::Tuple(ts) => {
                    let mut out: Vec<TyId> = Vec::with_capacity(ts.len());
                    for i in 0usize..ts.len() {
                        let el = self.lower_bound_assoc_ty(
                            ts[i],
                            ast,
                            res_map,
                            param_index_map,
                            param_name_map,
                            const_param_map,
                            ext_env,
                            limit - 1u32,
                        )?;
                        out.push(el);
                    }
                    Option::Some(self.alloc_ty(TyKind::Tuple(out)))
                }
                TypeKind::Path { path, .. } => {
                    if path.segs.len() == 1usize {
                        match path.segs[0usize].kind {
                            PathSegKind::SelfUpper(_) => {
                                return Option::Some(match self.current_self_ty {
                                    Option::Some(st) => st,
                                    Option::None => self.alloc_ty(TyKind::Param { index: u32::MAX, span: t.span }),
                                });
                            }
                            PathSegKind::Ident(sp) => {
                                let nm = self.span_ident(sp);
                                if let Option::Some(pidx) = param_name_map.get(&nm) {
                                    return Option::Some(self.alloc_ty(TyKind::Param { index: *pidx, span: t.span }));
                                }
                                if let Option::Some(prim) = prim_def_name_to_prim(nm.as_str()) {
                                    return Option::Some(self.alloc_prim(prim));
                                }
                            }
                            _ => {}
                        }
                    } else if path.segs.len() == 2usize {
                        match (path.segs[0usize].kind, path.segs[1usize].kind) {
                            (PathSegKind::SelfUpper(_), PathSegKind::Ident(sp)) => {
                                let aname = self.span_ident(sp);
                                let mut ad_opt: Option<DefId> = match self.current_trait_assoc_defs.get(&aname) {
                                    Option::Some(d) => Option::Some(*d),
                                    Option::None => Option::None,
                                };
                                if ad_opt.is_none() {
                                    for si in 0usize..self.current_trait_supertrait_names.len() {
                                        let skey = (self.current_trait_supertrait_names[si].clone(), aname.clone());
                                        if let Option::Some(d) = self.trait_name_assoc.get(&skey) {
                                            ad_opt = Option::Some(*d);
                                            break;
                                        }
                                        if let Option::Some(d) = ext_env.trait_name_assoc.get(&skey) {
                                            ad_opt = Option::Some(*d);
                                            break;
                                        }
                                    }
                                }
                                if let Option::Some(ad) = ad_opt {
                                    let st = match self.current_self_ty {
                                        Option::Some(s) => s,
                                        Option::None => self.alloc_ty(TyKind::Param { index: u32::MAX, span: t.span }),
                                    };
                                    return Option::Some(self.alloc_ty(TyKind::AssocProj {
                                        self_ty: st,
                                        trait_ref: TraitRef { def: ad, args: Vec::new() },
                                        assoc_def: ad,
                                    }));
                                }
                            }
                            (PathSegKind::Ident(sp0), PathSegKind::Ident(sp1)) => {
                                let pnm = self.span_ident(sp0);
                                let aname = self.span_ident(sp1);
                                if let Option::Some(pidx) = param_name_map.get(&pnm) {
                                    let mut ad_opt: Option<DefId> = Option::None;
                                    if let Option::Some(tnames) = self.current_param_trait_names.get(pidx) {
                                        for ti in 0usize..tnames.len() {
                                            let skey = (tnames[ti].clone(), aname.clone());
                                            if let Option::Some(d) = self.trait_name_assoc.get(&skey) {
                                                ad_opt = Option::Some(*d);
                                                break;
                                            }
                                            if let Option::Some(d) = ext_env.trait_name_assoc.get(&skey) {
                                                ad_opt = Option::Some(*d);
                                                break;
                                            }
                                        }
                                    }
                                    if let Option::Some(ad) = ad_opt {
                                        let pty = self.alloc_ty(TyKind::Param { index: *pidx, span: t.span });
                                        return Option::Some(self.alloc_ty(TyKind::AssocProj {
                                            self_ty: pty,
                                            trait_ref: TraitRef { def: ad, args: Vec::new() },
                                            assoc_def: ad,
                                        }));
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    Option::None
                }
                _ => Option::None,
            },
        }
    }

    fn record_param_assoc_eq(&mut self, pidx: u32, aname: String, rhs: TyId) with Alloc {
        if pidx == u32::MAX {
            let _ = self.self_assoc_eq_bounds.insert(aname, rhs);
            return;
        }
        let mut entries: Vec<(String, TyId)> = match self.param_assoc_eq_bounds.get(&pidx) {
            Option::Some(existing) => {
                let mut out: Vec<(String, TyId)> = Vec::with_capacity(existing.len() + 1usize);
                for i in 0usize..existing.len() {
                    if existing[i].0.as_str() != aname.as_str() {
                        out.push((existing[i].0.clone(), existing[i].1));
                    }
                }
                out
            }
            Option::None => Vec::with_capacity(2usize),
        };
        entries.push((aname, rhs));
        let _ = self.param_assoc_eq_bounds.insert(pidx, entries);
    }

    fn collect_assoc_eq_from_bounds(
        &mut self,
        target_param_idx: u32,
        bounds: &[BoundAst],
        ast: &AstArena,
        res_map: &ResolveMap,
        pmap: &HashMap<DefId, u32>,
        param_name_map: &HashMap<String, u32>,
        cmap: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
    ) with Alloc {
        for bi in 0usize..bounds.len() {
            if let BoundAst::Trait { path, .. } = &bounds[bi] {
                for si in 0usize..path.segs.len() {
                    if let Option::Some(gargs) = &path.segs[si].args {
                        for gi in 0usize..gargs.len() {
                            if let GenericArgAst::Assoc { name, rhs, .. } = &gargs[gi] {
                                if rhs.len() == 1usize {
                                    let aname = self.span_ident(*name);
                                    if !aname.is_empty() {
                                        if let Option::Some(rhs_ty) = self.lower_bound_assoc_ty(
                                            rhs[0usize],
                                            ast,
                                            res_map,
                                            pmap,
                                            param_name_map,
                                            cmap,
                                            ext_env,
                                            16u32,
                                        ) {
                                            self.record_param_assoc_eq(target_param_idx, aname, rhs_ty);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn lookup_fn_param_kinds(&self, def: DefId, ext_env: &WorkspaceTypeEnv) -> Option<Vec<u8>> with Alloc {
        let src_opt: Option<&Vec<u8>> = if let Option::Some(ks) = self.fn_param_kinds.get(&def) {
            Option::Some(ks)
        } else {
            let cd = ext_env.canonical_def(self.canon_def(def));
            if let Option::Some(ld) = self.export_to_local.get(&cd) {
                match self.fn_param_kinds.get(ld) {
                    Option::Some(ks) => Option::Some(ks),
                    Option::None => match ext_env.fn_param_kinds.get(&cd) {
                        Option::Some(ks) => Option::Some(ks),
                        Option::None => ext_env.fn_param_kinds.get(&def),
                    },
                }
            } else {
                match ext_env.fn_param_kinds.get(&cd) {
                    Option::Some(ks) => Option::Some(ks),
                    Option::None => ext_env.fn_param_kinds.get(&def),
                }
            }
        };
        match src_opt {
            Option::Some(ks) => {
                let mut out: Vec<u8> = Vec::with_capacity(ks.len());
                for i in 0usize..ks.len() {
                    out.push(ks[i]);
                }
                Option::Some(out)
            }
            Option::None => Option::None,
        }
    }

    fn lower_row(&mut self, row: &RowAst, res_map: &ResolveMap) -> EffectRow with Alloc {
        let _ = res_map;
        let mut out = EffectRow::empty();
        if row.explicit_empty {
            return out;
        }
        for i in 0usize..row.effects.len() {
            match &row.effects[i] {
                EffectRefAst::Path(_) | EffectRefAst::QualPath(_) => {}
            }
        }
        out
    }

    /// Decomposes a `TyId` into `TryShape` if it is `Result<T, E>` or `Option<T>` (expanding aliases).
    fn decompose_try_shape(&mut self, ty: TyId, ext_env: &WorkspaceTypeEnv) -> Option<TryShape> with Alloc {
        let mut rty = self.normalize_proj(ty, 16u32);
        // Expand type alias if `rty` is an alias ADT (e.g. `type KResult<T> = Result<T, KErr>`).
        for _ in 0u32..8u32 {
            let alias_exp: Option<(DefId, Vec<GenericArgTy>)> = match self.arena.tys.get(rty) {
                Option::Some(t) => match &t.kind {
                    TyKind::Adt { def, args } => {
                        let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                        for i in 0usize..args.len() {
                            ca.push(clone_generic_arg(&args[i], 16u32));
                        }
                        Option::Some((*def, ca))
                    }
                    _ => Option::None,
                },
                Option::None => Option::None,
            };
            match alias_exp {
                Option::Some((def, args)) => match self.lookup_type_alias(def, ext_env) {
                    Option::Some(ta) => {
                        if ta.param_count == 0usize {
                            rty = self.normalize_proj(ta.aliased, 16u32);
                        } else {
                            let mut sub_args: Vec<GenericArgTy> = Vec::with_capacity(ta.param_count);
                            for ai in 0usize..ta.param_count {
                                if ai < args.len() {
                                    sub_args.push(clone_generic_arg(&args[ai], 16u32));
                                } else {
                                    sub_args.push(GenericArgTy::Type(self.fresh_ty_var_safe()));
                                }
                            }
                            let sub = self.subst_ty(ta.aliased, sub_args.as_slice());
                            rty = self.normalize_proj(sub, 16u32);
                        }
                    }
                    Option::None => break,
                },
                Option::None => break,
            }
        }
        let adt_parts: Option<(DefId, Option<TyId>, Option<TyId>)> = match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::Adt { def, args } => {
                    let a0 = if args.len() >= 1usize {
                        match &args[0usize] {
                            GenericArgTy::Type(tt) => Option::Some(*tt),
                            _ => Option::None,
                        }
                    } else {
                        Option::None
                    };
                    let a1 = if args.len() >= 2usize {
                        match &args[1usize] {
                            GenericArgTy::Type(tt) => Option::Some(*tt),
                            _ => Option::None,
                        }
                    } else {
                        Option::None
                    };
                    Option::Some((*def, a0, a1))
                }
                _ => Option::None,
            },
            Option::None => Option::None,
        };
        match adt_parts {
            Option::Some((def, a0, a1)) => {
                let is_res = self.is_lang_def("result", def, ext_env) || match self.result_def {
                    Option::Some(rd) => def == rd || ext_env.canonical_def(def) == ext_env.canonical_def(rd),
                    Option::None => false,
                };
                if is_res {
                    match (a0, a1) {
                        (Option::Some(ok_ty), Option::Some(residual_ty)) => {
                            return Option::Some(TryShape { ok_ty, residual_ty });
                        }
                        _ => {}
                    }
                }
                let is_opt = self.is_lang_def("option", def, ext_env) || match self.option_def {
                    Option::Some(od) => def == od || ext_env.canonical_def(def) == ext_env.canonical_def(od),
                    Option::None => false,
                };
                if is_opt {
                    match a0 {
                        Option::Some(ok_ty) => {
                            let canon_opt = ext_env.canonical_def(def);
                            let none_res = self.alloc_ty(TyKind::Adt { def: canon_opt, args: Vec::new() });
                            return Option::Some(TryShape { ok_ty, residual_ty: none_res });
                        }
                        Option::None => {}
                    }
                }
                Option::None
            }
            Option::None => Option::None,
        }
    }

    /// Bidirectional coercion helper: handles `!` (`Never`), `&mut T -> &T` reborrow downgrade,
    /// ghost `Int`/`Nat`/machine widening, and ghost `Int -> Nat` under `0 <= e` before `unify`.
    fn coerce_or_unify(
        &mut self,
        found: TyId,
        expected: TyId,
        is_ghost: bool,
        expr_id: ExprId,
        span: Span,
    ) with Diag + Alloc {
        self.coerce_or_unify_bounded(found, expected, is_ghost, expr_id, span, 32u32);
    }

    fn coerce_or_unify_bounded(
        &mut self,
        found: TyId,
        expected: TyId,
        is_ghost: bool,
        expr_id: ExprId,
        span: Span,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let rf = self.normalize_proj(found, 16u32);
        let re = self.normalize_proj(expected, 16u32);
        if rf == re {
            return;
        }
        // Sound `&mut T -> &T` shared reborrow downgrade (never `&T -> &mut T`).
        let mut ref_downgrade: Option<(TyId, TyId)> = Option::None;
        match (self.arena.tys.get(rf), self.arena.tys.get(re)) {
            (
                Option::Some(tf),
                Option::Some(te),
            ) => match (&tf.kind, &te.kind) {
                (
                    TyKind::Ref { is_mut: true, inner: fi, .. },
                    TyKind::Ref { is_mut: false, inner: ei, .. },
                ) => {
                    ref_downgrade = Option::Some((*fi, *ei));
                }
                _ => {}
            },
            _ => {}
        }
        if let Option::Some((fi, ei)) = ref_downgrade {
            self.coerce_or_unify_bounded(fi, ei, is_ghost, expr_id, span, limit - 1u32);
            return;
        }
        let fp = match self.arena.tys.get(rf) {
            Option::Some(t) => match &t.kind {
                TyKind::Prim(p) => Option::Some(*p),
                TyKind::Error => return,
                _ => Option::None,
            },
            Option::None => return,
        };
        let ep = match self.arena.tys.get(re) {
            Option::Some(t) => match &t.kind {
                TyKind::Prim(p) => Option::Some(*p),
                TyKind::Error => return,
                _ => Option::None,
            },
            Option::None => return,
        };
        match fp {
            Option::Some(PrimTy::Never) => return,
            _ => {}
        }
        // `bool` coerces to `Prop` (`b == true`) whenever `Prop` is expected.
        if fp == Option::Some(PrimTy::Bool) && ep == Option::Some(PrimTy::Prop) {
            return;
        }
        if is_ghost {
            // Elementwise ghost coercion across equal-arity tuples (e.g. `(A, GhostInt, Nat)` -> `(A, Nat, Nat)`).
            let mut ghost_tup_pairs: Vec<(TyId, TyId)> = Vec::new();
            let mut is_ghost_tup = false;
            match (self.arena.tys.get(rf), self.arena.tys.get(re)) {
                (Option::Some(tf), Option::Some(te)) => match (&tf.kind, &te.kind) {
                    (TyKind::Tuple(fs), TyKind::Tuple(es)) => {
                        if fs.len() == es.len() {
                            is_ghost_tup = true;
                            for i in 0usize..fs.len() {
                                ghost_tup_pairs.push((fs[i], es[i]));
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
            if is_ghost_tup {
                for i in 0usize..ghost_tup_pairs.len() {
                    self.coerce_or_unify_bounded(ghost_tup_pairs[i].0, ghost_tup_pairs[i].1, true, expr_id, span, limit - 1u32);
                }
                return;
            }
            match (fp, ep) {
                // Lossless widening into ghost `Int`: machine ints and `Nat` widen implicitly.
                (Option::Some(PrimTy::Int(_) | PrimTy::Nat), Option::Some(PrimTy::GhostInt)) => return,
                // Unsigned machine int widens losslessly to `Nat`.
                (Option::Some(PrimTy::Int(it)), Option::Some(PrimTy::Nat)) => {
                    if !it.is_signed() {
                        return;
                    }
                    // Signed machine int -> `Nat` accepted in ghost with `0 <= e` WF obligation.
                    self.ghost_wf_notes.push(GhostWfNote { expr: expr_id, is_nat_nonneg: true, span });
                    return;
                }
                // `Int -> Nat` accepted directly in ghost positions with `0 <= e` WF obligation.
                (Option::Some(PrimTy::GhostInt), Option::Some(PrimTy::Nat)) => {
                    self.ghost_wf_notes.push(GhostWfNote { expr: expr_id, is_nat_nonneg: true, span });
                    return;
                }
                // Ghost exact arithmetic (`Int`/`Nat`) narrowed back to a machine int in ghost positions
                // (e.g. `n - 1usize` or `a + b` in a `ghost fn -> usize`, with range WF obligation).
                (Option::Some(PrimTy::GhostInt | PrimTy::Nat), Option::Some(PrimTy::Int(_))) => {
                    self.ghost_wf_notes.push(GhostWfNote { expr: expr_id, is_nat_nonneg: true, span });
                    return;
                }
                // `bool` coerces to `Prop` (`b == true`), and mixed `bool`/`Prop`
                // arms inside ghost `match`/`if` unify to `Prop`.
                (Option::Some(PrimTy::Bool), Option::Some(PrimTy::Prop))
                | (Option::Some(PrimTy::Prop), Option::Some(PrimTy::Bool)) => return,
                _ => {}
            }
        }
        match self.unify(re, rf, span) {
            Result::Ok(()) => {}
            Result::Err(UnifyErr::InfiniteType { .. }) => {
                emit_type_diag(
                    "infinite-type",
                    DiagSeverity::Error,
                    "cyclic infinite type detected during unification",
                    Option::Some(span),
                    Option::None,
                );
            }
            Result::Err(UnifyErr::UnsizedType { .. }) => {
                emit_type_diag(
                    "unsized-type",
                    DiagSeverity::Error,
                    "unsized type `[T]` or `str` cannot instantiate a `Sized` type parameter",
                    Option::Some(span),
                    Option::Some("relax the parameter with `?Sized` or pass a reference"),
                );
            }
            Result::Err(UnifyErr::NonDiscardType { .. }) => {
                emit_type_diag(
                    "non-discard-type",
                    DiagSeverity::Error,
                    "linear (`?Discard`) type cannot instantiate a `Discard` type parameter",
                    Option::Some(span),
                    Option::Some("relax the parameter with `?Discard`"),
                );
            }
            Result::Err(_) => {
                emit_type_diag(
                    "type-mismatch",
                    DiagSeverity::Error,
                    "expression type does not match expected type",
                    Option::Some(span),
                    Option::None,
                );
            }
        }
    }

    // ---- Bidirectional Pattern, Statement, Block, and Expression Checking ---------------------------

    fn pat_is_irrefutable(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        table: &TypeTable,
        limit: u32,
    ) -> bool
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        let is_var_res = table.resolved_pat_variants.contains_key(&pat_id)
            || match res_map.pat_res.get(&pat_id) {
                Option::Some(Resolution::Def(DefKind::Variant, _))
                | Option::Some(Resolution::ScrutineeVariantPending(_)) => true,
                _ => false,
            };
        match ast.pats.get(pat_id) {
            Option::None => false,
            Option::Some(pat) => match &pat.kind {
                PatKind::Wild | PatKind::Error | PatKind::Splice(_) => true,
                PatKind::Ident { subpat, .. } => {
                    if is_var_res { return false; }
                    match subpat {
                        Option::None => true,
                        Option::Some(sp) => self.pat_is_irrefutable(*sp, ast, res_map, table, limit - 1u32),
                    }
                }
                PatKind::Ref { inner, .. } => self.pat_is_irrefutable(*inner, ast, res_map, table, limit - 1u32),
                PatKind::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if let PatElem::Pat { pat: ep, .. } = &elems[i] {
                            if !self.pat_is_irrefutable(*ep, ast, res_map, table, limit - 1u32) {
                                return false;
                            }
                        }
                    }
                    true
                }
                PatKind::Struct { fields, .. } => {
                    if is_var_res { return false; }
                    for i in 0usize..fields.len() {
                        if let FieldPatAst::Field { pat: Option::Some(fp), .. } = &fields[i] {
                            if !self.pat_is_irrefutable(*fp, ast, res_map, table, limit - 1u32) {
                                return false;
                            }
                        }
                    }
                    true
                }
                PatKind::TupleStruct { elems, .. } => {
                    if is_var_res { return false; }
                    for i in 0usize..elems.len() {
                        if let PatElem::Pat { pat: ep, .. } = &elems[i] {
                            if !self.pat_is_irrefutable(*ep, ast, res_map, table, limit - 1u32) {
                                return false;
                            }
                        }
                    }
                    true
                }
                PatKind::Or(subs) => {
                    for i in 0usize..subs.len() {
                        if self.pat_is_irrefutable(subs[i], ast, res_map, table, limit - 1u32) {
                            return true;
                        }
                    }
                    false
                }
                _ => false,
            },
        }
    }

    fn pat_last_seg_ident(&self, pat_id: PatId, ast: &AstArena) -> String with Alloc {
        let Option::Some(pat) = ast.pats.get(pat_id) else { return String::new(); };
        match &pat.kind {
            PatKind::Ident { name, .. } => self.span_ident(*name),
            PatKind::Path(pq) | PatKind::TupleStruct { path: pq, .. } | PatKind::Struct { path: pq, .. } => {
                match pq {
                    ExprPathOrQual::Path(tp) => {
                        if tp.segs.len() > 0usize {
                            if let PathSegKind::Ident(sp) = tp.segs[tp.segs.len() - 1usize].kind {
                                return self.span_ident(sp);
                            }
                        }
                        String::new()
                    }
                    ExprPathOrQual::Qual(qp) => {
                        if qp.segs.len() > 0usize {
                            if let PathSegKind::Ident(sp) = qp.segs[qp.segs.len() - 1usize].kind {
                                return self.span_ident(sp);
                            }
                        }
                        String::new()
                    }
                }
            }
            _ => String::new(),
        }
    }

    fn flatten_match_pats(
        &self,
        pat_id: PatId,
        ast: &AstArena,
        res_map: &ResolveMap,
        table: &TypeTable,
        out: &mut Vec<PatId>,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            out.push(pat_id);
            return;
        }
        let Option::Some(pat) = ast.pats.get(pat_id) else { return; };
        match &pat.kind {
            PatKind::Ref { inner, .. } => {
                self.flatten_match_pats(*inner, ast, res_map, table, out, limit - 1u32);
            }
            PatKind::Or(subs) => {
                for i in 0usize..subs.len() {
                    self.flatten_match_pats(subs[i], ast, res_map, table, out, limit - 1u32);
                }
            }
            PatKind::Ident { subpat: Option::Some(sp), .. } => {
                let is_var = table.resolved_pat_variants.contains_key(&pat_id)
                    || match res_map.pat_res.get(&pat_id) {
                        Option::Some(Resolution::Def(DefKind::Variant, _)) => true,
                        _ => false,
                    };
                if is_var {
                    out.push(pat_id);
                } else {
                    self.flatten_match_pats(*sp, ast, res_map, table, out, limit - 1u32);
                }
            }
            _ => { out.push(pat_id); }
        }
    }

    fn pats_cover_ty(
        &mut self,
        raw_pats: &[PatId],
        ty: TyId,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &TypeTable,
        limit: u32,
    ) -> bool with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return true;
        }
        let mut flat: Vec<PatId> = Vec::with_capacity(raw_pats.len());
        for i in 0usize..raw_pats.len() {
            self.flatten_match_pats(raw_pats[i], ast, res_map, table, &mut flat, 8u32);
        }
        for i in 0usize..flat.len() {
            let pid = flat[i];
            if let Option::Some(pat) = ast.pats.get(pid) {
                match &pat.kind {
                    PatKind::Wild | PatKind::Error | PatKind::Splice(_) => return true,
                    PatKind::Ident { subpat: Option::None, .. } => {
                        let is_var = table.resolved_pat_variants.contains_key(&pid)
                            || match res_map.pat_res.get(&pid) {
                                Option::Some(Resolution::Def(DefKind::Variant, _))
                                | Option::Some(Resolution::ScrutineeVariantPending(_)) => true,
                                _ => false,
                            };
                        if !is_var {
                            return true;
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut cur = self.normalize_proj(ty, 16u32);
        for _ in 0usize..4usize {
            match self.arena.tys.get(cur) {
                Option::Some(t) => match &t.kind {
                    TyKind::Ref { inner, .. } => {
                        cur = self.normalize_proj(*inner, 16u32);
                    }
                    _ => break,
                },
                Option::None => break,
            }
        }
        let mut is_bool = false;
        let mut tuple_tys: Vec<TyId> = Vec::new();
        let mut adt_opt: Option<(DefId, Vec<GenericArgTy>)> = Option::None;
        if let Option::Some(t) = self.arena.tys.get(cur) {
            match &t.kind {
                TyKind::Prim(PrimTy::Bool) => { is_bool = true; }
                TyKind::Tuple(es) => {
                    for ei in 0usize..es.len() { tuple_tys.push(es[ei]); }
                }
                TyKind::Adt { def, args } => {
                    let mut ac: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() { ac.push(clone_generic_arg(&args[ai], 12u32)); }
                    adt_opt = Option::Some((*def, ac));
                }
                _ => { return true; }
            }
        }
        if is_bool {
            let mut has_t = false;
            let mut has_f = false;
            for i in 0usize..flat.len() {
                if let Option::Some(pat) = ast.pats.get(flat[i]) {
                    if let PatKind::Lit(LitAst::Bool(b, _)) = &pat.kind {
                        if *b { has_t = true; } else { has_f = true; }
                    }
                }
            }
            return has_t && has_f;
        }
        if !tuple_tys.is_empty() {
            // Collect per-column patterns for rows where all OTHER columns are irrefutable.
            for col in 0usize..tuple_tys.len() {
                let mut col_pats: Vec<PatId> = Vec::new();
                for i in 0usize..flat.len() {
                    if let Option::Some(pat) = ast.pats.get(flat[i]) {
                        if let PatKind::Tuple(elems) = &pat.kind {
                            if col < elems.len() {
                                let mut others_ok = true;
                                for c2 in 0usize..elems.len() {
                                    if c2 != col {
                                        if let PatElem::Pat { pat: ep, .. } = &elems[c2] {
                                            if !self.pat_is_irrefutable(*ep, ast, res_map, table, 12u32) {
                                                others_ok = false;
                                                break;
                                            }
                                        }
                                    }
                                }
                                if others_ok {
                                    if let PatElem::Pat { pat: cp, .. } = &elems[col] {
                                        col_pats.push(*cp);
                                    }
                                }
                            }
                        }
                    }
                }
                if !col_pats.is_empty()
                    && self.pats_cover_ty(col_pats.as_slice(), tuple_tys[col], ast, res_map, ext_env, table, limit - 1u32)
                {
                    return true;
                }
            }
            // The column test is exact for a 1-tuple and only sufficient otherwise: a missing
            // case is reported only when it is certain.
            return tuple_tys.len() != 1usize;
        }
        let Option::Some((ed, adt_args)) = adt_opt else { return true; };
        let mut variants: Vec<DefId> = Vec::new();
        let ced_loc = self.canon_def(ed);
        let ced_ext = ext_env.canonical_def(ed);
        if let Option::Some(vs) = self.enum_variants.get(&ed) {
            for vi in 0usize..vs.len() { variants.push(vs[vi]); }
        } else if let Option::Some(vs) = self.enum_variants.get(&ced_loc) {
            for vi in 0usize..vs.len() { variants.push(vs[vi]); }
        } else if let Option::Some(vs) = ext_env.enum_variants.get(&ced_ext) {
            for vi in 0usize..vs.len() { variants.push(vs[vi]); }
        } else if let Option::Some(vs) = ext_env.enum_variants.get(&ed) {
            for vi in 0usize..vs.len() { variants.push(vs[vi]); }
        }
        if variants.is_empty() {
            return true;
        }
        // What each arm pattern names, read once: its resolved variant (as written and under
        // both canonical maps) and the spelling of its last path segment. The loop below is
        // then one cheap comparison per (variant, pattern) pair.
        let mut p_vd: Vec<Option<DefId>> = Vec::with_capacity(flat.len());
        let mut p_cl: Vec<Option<DefId>> = Vec::with_capacity(flat.len());
        let mut p_ce: Vec<Option<DefId>> = Vec::with_capacity(flat.len());
        let mut p_nm: Vec<String> = Vec::with_capacity(flat.len());
        for i in 0usize..flat.len() {
            let pid = flat[i];
            let resolved_var: Option<DefId> = match table.resolved_pat_variants.get(&pid) {
                Option::Some(vd) => Option::Some(*vd),
                Option::None => match res_map.pat_res.get(&pid) {
                    Option::Some(Resolution::Def(DefKind::Variant, vd)) => Option::Some(*vd),
                    _ => Option::None,
                },
            };
            match &resolved_var {
                Option::Some(vd) => {
                    p_cl.push(Option::Some(self.canon_def(*vd)));
                    p_ce.push(Option::Some(ext_env.canonical_def(*vd)));
                }
                Option::None => {
                    p_cl.push(Option::None);
                    p_ce.push(Option::None);
                }
            }
            p_vd.push(resolved_var);
            p_nm.push(self.pat_last_seg_ident(pid, ast));
        }
        for vi in 0usize..variants.len() {
            let v_def = variants[vi];
            let v_cl = self.canon_def(v_def);
            let v_ce = ext_env.canonical_def(v_def);
            let v_name = match self.lookup_def_name(v_def, ext_env) {
                Option::Some(s) => s,
                Option::None => String::new(),
            };
            let mut v_covered = false;
            // Set when some arm names this variant with sub-patterns this check cannot decide;
            // the variant is then not reported as missing.
            let mut undecided = false;
            let mut var_tuple_pats: Vec<PatId> = Vec::new();
            for i in 0usize..flat.len() {
                let pid = flat[i];
                let mut names_v = false;
                if let Option::Some(vd) = &p_vd[i] { if *vd == v_def { names_v = true; } }
                if let Option::Some(cl) = &p_cl[i] { if *cl == v_cl { names_v = true; } }
                if let Option::Some(ce) = &p_ce[i] { if *ce == v_ce { names_v = true; } }
                if !names_v && !v_name.is_empty() && p_nm[i].as_str() == v_name.as_str() {
                    names_v = true;
                }
                if !names_v {
                    continue;
                }
                if let Option::Some(pat) = ast.pats.get(pid) {
                    match &pat.kind {
                        PatKind::Path(_) | PatKind::Ident { .. } => {
                            v_covered = true;
                            break;
                        }
                        PatKind::TupleStruct { elems, .. } => {
                            let mut all_irref = true;
                            for ei in 0usize..elems.len() {
                                if let PatElem::Pat { pat: ep, .. } = &elems[ei] {
                                    if !self.pat_is_irrefutable(*ep, ast, res_map, table, 12u32) {
                                        all_irref = false;
                                        break;
                                    }
                                }
                            }
                            if all_irref {
                                v_covered = true;
                                break;
                            }
                            var_tuple_pats.push(pid);
                        }
                        PatKind::Struct { fields, .. } => {
                            let mut all_irref = true;
                            for fi in 0usize..fields.len() {
                                if let FieldPatAst::Field { pat: Option::Some(fp), .. } = &fields[fi] {
                                    if !self.pat_is_irrefutable(*fp, ast, res_map, table, 12u32) {
                                        all_irref = false;
                                        break;
                                    }
                                }
                            }
                            if all_irref {
                                v_covered = true;
                                break;
                            }
                            undecided = true;
                        }
                        _ => {}
                    }
                }
            }
            if !v_covered && !var_tuple_pats.is_empty() {
                let mut field_tys: Vec<TyId> = Vec::new();
                let cv = ext_env.canonical_def(v_def);
                if let Option::Some(fts) = self.variant_tuple_fields.get(&v_def) {
                    for fi in 0usize..fts.len() { field_tys.push(fts[fi]); }
                } else if let Option::Some(fts) = ext_env.variant_tuple_fields.get(&cv) {
                    for fi in 0usize..fts.len() { field_tys.push(self.import_ext_ty(fts[fi], ext_env)); }
                } else if let Option::Some(fts) = ext_env.variant_tuple_fields.get(&v_def) {
                    for fi in 0usize..fts.len() { field_tys.push(self.import_ext_ty(fts[fi], ext_env)); }
                }
                for col in 0usize..field_tys.len() {
                    let mut col_pats: Vec<PatId> = Vec::new();
                    for pi in 0usize..var_tuple_pats.len() {
                        if let Option::Some(pat) = ast.pats.get(var_tuple_pats[pi]) {
                            if let PatKind::TupleStruct { elems, .. } = &pat.kind {
                                if col < elems.len() {
                                    let mut others_ok = true;
                                    for c2 in 0usize..elems.len() {
                                        if c2 != col {
                                            if let PatElem::Pat { pat: ep, .. } = &elems[c2] {
                                                if !self.pat_is_irrefutable(*ep, ast, res_map, table, 12u32) {
                                                    others_ok = false;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    if others_ok {
                                        if let PatElem::Pat { pat: cp, .. } = &elems[col] {
                                            col_pats.push(*cp);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if !col_pats.is_empty() {
                        let col_ty = self.subst_ty(field_tys[col], adt_args.as_slice());
                        if self.pats_cover_ty(col_pats.as_slice(), col_ty, ast, res_map, ext_env, table, limit - 1u32) {
                            v_covered = true;
                            break;
                        }
                    }
                }
                // The column test is exact only for a single payload field.
                if field_tys.len() != 1usize {
                    undecided = true;
                }
            }
            if !v_covered && !undecided {
                return false;
            }
        }
        true
    }

    fn check_match_enum_exhaustiveness(
        &mut self,
        scrut_ty: TyId,
        arms: IdRange<MatchArm>,
        span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &TypeTable,
    ) with Diag + Alloc {
        let mut cur = self.normalize_proj(scrut_ty, 16u32);
        for _ in 0usize..4usize {
            match self.arena.tys.get(cur) {
                Option::Some(t) => match &t.kind {
                    TyKind::Ref { inner, .. } => { cur = self.normalize_proj(*inner, 16u32); }
                    _ => break,
                },
                Option::None => break,
            }
        }
        let is_enum = match self.arena.tys.get(cur) {
            Option::Some(t) => match &t.kind {
                TyKind::Adt { def, .. } => {
                    let ced_loc = self.canon_def(*def);
                    let ced_ext = ext_env.canonical_def(*def);
                    self.enum_variants.contains_key(def)
                        || self.enum_variants.contains_key(&ced_loc)
                        || ext_env.enum_variants.contains_key(&ced_ext)
                        || ext_env.enum_variants.contains_key(def)
                }
                _ => false,
            },
            Option::None => false,
        };
        if !is_enum {
            return;
        }
        let mut arm_pats: Vec<PatId> = Vec::with_capacity(arms.len() as usize);
        for i in 0u32..arms.len() {
            match ast.arms.get(arms.at(i)) {
                Option::Some(MatchArm::Arm { pat, guard, .. }) => {
                    if guard.is_none() {
                        arm_pats.push(*pat);
                    }
                }
                Option::Some(MatchArm::Splice(_)) => return,
                Option::None => {}
            }
        }
        if !self.pats_cover_ty(arm_pats.as_slice(), cur, ast, res_map, ext_env, table, 4u32) {
            emit_type_diag(
                "non-exhaustive-match",
                DiagSeverity::Error,
                "non-exhaustive `match`: missing arm for one or more enum variants",
                Option::Some(span),
                Option::None,
            );
        }
    }

    fn check_pat(
        &mut self,
        pat_id: PatId,
        expected_ty: TyId,
        is_ghost: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let exp = self.normalize_proj(expected_ty, 16u32);
        let _ = table.pat_tys.insert(pat_id, exp);

        // Scrutinee-enum fallback for `Resolution::ScrutineeVariantPending`.
        match res_map.pat_res.get(&pat_id) {
            Option::Some(Resolution::ScrutineeVariantPending(vspan)) => {
                let vname = self.span_ident(*vspan);
                let enum_def = match self.arena.tys.get(exp) {
                    Option::Some(t) => match &t.kind {
                        TyKind::Adt { def, .. } => Option::Some(*def),
                        TyKind::Ref { inner, .. } => match self.arena.tys.get(self.normalize_proj(*inner, 16u32)) {
                            Option::Some(it) => match &it.kind {
                                TyKind::Adt { def, .. } => Option::Some(*def),
                                _ => Option::None,
                            },
                            Option::None => Option::None,
                        },
                        _ => Option::None,
                    },
                    Option::None => Option::None,
                };
                match enum_def {
                    Option::Some(ed) => {
                        let mut cands: Vec<DefId> = Vec::new();
                        match self.enum_variants.get(&ed) {
                            Option::Some(vs) => {
                                for vi in 0usize..vs.len() { cands.push(vs[vi]); }
                            }
                            Option::None => {
                                let ced = ext_env.canonical_def(ed);
                                if let Option::Some(vs) = ext_env.enum_variants.get(&ced) {
                                    for vi in 0usize..vs.len() { cands.push(vs[vi]); }
                                }
                            }
                        }
                        if cands.len() > 0usize {
                            let mut chosen = cands[0usize];
                            if !vname.is_empty() {
                                for vi in 0usize..cands.len() {
                                    if let Option::Some(nm) = self.lookup_def_name(cands[vi], ext_env) {
                                        if nm.as_str() == vname.as_str() {
                                            chosen = cands[vi];
                                            break;
                                        }
                                    }
                                }
                            }
                            let _ = table.resolved_pat_variants.insert(pat_id, chosen);
                        }
                    }
                    Option::None => {}
                }
            }
            Option::Some(Resolution::Local(lid)) => {
                let _ = table.local_tys.insert(*lid, exp);
            }
            _ => {}
        }

        match ast.pats.get(pat_id) {
            Option::None => {}
            Option::Some(pat) => match &pat.kind {
                PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } | PatKind::Path(_) | PatKind::Splice(_) | PatKind::Error => {}
                PatKind::Ident { name, subpat, .. } => {
                    if let Option::Some(Resolution::Local(lid)) = res_map.pat_res.get(&pat_id) {
                        let nm = self.span_ident(*name);
                        if !nm.is_empty() {
                            let _ = self.active_local_by_name.insert(nm, *lid);
                        }
                    }
                    if !is_ghost {
                        self.require_sized(exp, pat.span);
                    }
                    match subpat {
                        Option::Some(sp) => {
                            self.check_pat(*sp, exp, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                PatKind::Ref { inner, .. } => {
                    let inner_ty = match self.arena.tys.get(exp) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Ref { inner: it, .. } => *it,
                            _ => self.fresh_ty_var_safe(),
                        },
                        Option::None => self.fresh_ty_var_safe(),
                    };
                    self.check_pat(*inner, inner_ty, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                }
                PatKind::Tuple(elems) => {
                    // Unwrap match-ergonomics `&(...)` / `&mut (...)` if present.
                    let mut ref_wrap: Option<bool> = Option::None;
                    let mut core_exp = exp;
                    if let Option::Some(t) = self.arena.tys.get(exp) {
                        if let TyKind::Ref { is_mut, inner, .. } = &t.kind {
                            ref_wrap = Option::Some(*is_mut);
                            core_exp = self.normalize_proj(*inner, 16u32);
                        }
                    }
                    let mut elem_tys: Vec<TyId> = Vec::new();
                    match self.arena.tys.get(core_exp) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Tuple(ts) => {
                                for i in 0usize..ts.len() {
                                    elem_tys.push(ts[i]);
                                }
                            }
                            _ => {}
                        },
                        Option::None => {}
                    }
                    // Mixed exec+ghost tuple pattern binding single exec result (`let (ptr, ghost tok) = ..`).
                    let mut exec_count = 0usize;
                    let mut has_ghost_elem = false;
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost: eg, .. } => {
                                if *eg { has_ghost_elem = true; } else { exec_count += 1usize; }
                            }
                            PatElem::Rest { .. } => {}
                        }
                    }
                    let mut exec_idx = 0usize;
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost: eg, pat: ep } => {
                                let base_et = if has_ghost_elem {
                                    if *eg {
                                        self.fresh_ty_var_safe()
                                    } else if exec_count == 1usize && elem_tys.len() == 0usize {
                                        core_exp
                                    } else if exec_idx < elem_tys.len() {
                                        let t = elem_tys[exec_idx];
                                        exec_idx += 1usize;
                                        t
                                    } else {
                                        exec_idx += 1usize;
                                        self.fresh_ty_var_safe()
                                    }
                                } else if i < elem_tys.len() {
                                    elem_tys[i]
                                } else {
                                    self.fresh_ty_var_safe()
                                };
                                let et = match ref_wrap {
                                    Option::Some(rm) => if *eg {
                                        base_et
                                    } else {
                                        self.alloc_ty(TyKind::Ref {
                                            is_mut: rm,
                                            is_static: false,
                                            fallback_lifetime: Option::None,
                                            inner: base_et,
                                        })
                                    },
                                    Option::None => base_et,
                                };
                                self.check_pat(*ep, et, is_ghost || *eg, ast, res_map, ext_env, table, limit - 1u32);
                            }
                            PatElem::Rest { .. } => {}
                        }
                    }
                }
                PatKind::Slice(elems) => {
                    let elem_ty = match self.arena.tys.get(exp) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Slice(e) | TyKind::Array { elem: e, .. } => *e,
                            TyKind::Ref { inner, .. } => match self.arena.tys.get(self.normalize_proj(*inner, 16u32)) {
                                Option::Some(it) => match &it.kind {
                                    TyKind::Slice(e) | TyKind::Array { elem: e, .. } => *e,
                                    _ => self.fresh_ty_var_safe(),
                                },
                                Option::None => self.fresh_ty_var_safe(),
                            },
                            _ => self.fresh_ty_var_safe(),
                        },
                        Option::None => self.fresh_ty_var_safe(),
                    };
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost: eg, pat: ep } => {
                                self.check_pat(*ep, elem_ty, is_ghost || *eg, ast, res_map, ext_env, table, limit - 1u32);
                            }
                            PatElem::Rest { .. } => {}
                        }
                    }
                }
                PatKind::Struct { fields, .. } => {
                    let mut ref_wrap: Option<bool> = Option::None;
                    let mut core_exp = exp;
                    if let Option::Some(t) = self.arena.tys.get(exp) {
                        if let TyKind::Ref { is_mut, inner, .. } = &t.kind {
                            ref_wrap = Option::Some(*is_mut);
                            core_exp = self.normalize_proj(*inner, 16u32);
                        }
                    }
                    let mut has_concrete_adt = false;
                    let mut adt_def_opt: Option<DefId> = Option::None;
                    let mut adt_args: Vec<GenericArgTy> = Vec::new();
                    if let Option::Some(t) = self.arena.tys.get(core_exp) {
                        if let TyKind::Adt { def, args } = &t.kind {
                            has_concrete_adt = true;
                            adt_def_opt = Option::Some(*def);
                            for ai in 0usize..args.len() {
                                adt_args.push(clone_generic_arg(&args[ai], 16u32));
                            }
                        }
                    }
                    let owner_def = match table.resolved_pat_variants.get(&pat_id) {
                        Option::Some(vd) => Option::Some(*vd),
                        Option::None => match res_map.pat_res.get(&pat_id) {
                            Option::Some(Resolution::Def(DefKind::Variant | DefKind::Struct, d)) => {
                                Option::Some(ext_env.canonical_def(*d))
                            }
                            _ => adt_def_opt,
                        },
                    };
                    let mut pat_subst: HashMap<u32, TyId> = HashMap::new();
                    let mut pat_const_subst: HashMap<u32, ConstVal> = HashMap::new();
                    for i in 0usize..fields.len() {
                        match &fields[i] {
                            FieldPatAst::Field { is_ghost: fg, field_name, pat: fp, .. } => {
                                let fname = self.span_ident(*field_name);
                                let raw_fty = match owner_def {
                                    Option::Some(od) => {
                                        if !fname.is_empty() {
                                            match self.lookup_named_field(od, fname.as_str(), ext_env) {
                                                Option::Some(ft) => if has_concrete_adt {
                                                    self.subst_ty(ft, adt_args.as_slice())
                                                } else {
                                                    self.instantiate_ty(ft, &mut pat_subst, &mut pat_const_subst, 16u32)
                                                },
                                                Option::None => self.fresh_ty_var_safe(),
                                            }
                                        } else {
                                            self.fresh_ty_var_safe()
                                        }
                                    }
                                    Option::None => self.fresh_ty_var_safe(),
                                };
                                let fty = match ref_wrap {
                                    Option::Some(rm) => if *fg {
                                        raw_fty
                                    } else {
                                        self.alloc_ty(TyKind::Ref {
                                            is_mut: rm,
                                            is_static: false,
                                            fallback_lifetime: Option::None,
                                            inner: raw_fty,
                                        })
                                    },
                                    Option::None => raw_fty,
                                };
                                match fp {
                                    Option::Some(fpat) => {
                                        self.check_pat(*fpat, fty, is_ghost || *fg, ast, res_map, ext_env, table, limit - 1u32);
                                    }
                                    Option::None => {
                                        if !fname.is_empty() {
                                            let _ = self.shorthand_field_tys.insert(fname, fty);
                                        }
                                    }
                                }
                            }
                            FieldPatAst::Splice(_) => {}
                        }
                    }
                }
                PatKind::TupleStruct { elems, .. } => {
                    // Unwrap match-ergonomics `&Adt` / `&mut Adt` and substitute scrutinee generic args.
                    let mut ref_wrap: Option<bool> = Option::None;
                    let mut core_exp = exp;
                    if let Option::Some(t) = self.arena.tys.get(exp) {
                        if let TyKind::Ref { is_mut, inner, .. } = &t.kind {
                            ref_wrap = Option::Some(*is_mut);
                            core_exp = self.normalize_proj(*inner, 16u32);
                        }
                    }
                    let mut has_concrete_adt = false;
                    let mut adt_args: Vec<GenericArgTy> = Vec::new();
                    if let Option::Some(t) = self.arena.tys.get(core_exp) {
                        if let TyKind::Adt { args, .. } = &t.kind {
                            has_concrete_adt = true;
                            for ai in 0usize..args.len() {
                                adt_args.push(clone_generic_arg(&args[ai], 16u32));
                            }
                        }
                    }
                    let mut pat_subst: HashMap<u32, TyId> = HashMap::new();
                    let mut pat_const_subst: HashMap<u32, ConstVal> = HashMap::new();
                    let mut payload_tys: Vec<TyId> = Vec::new();
                    let resolved_var_opt = match table.resolved_pat_variants.get(&pat_id) {
                        Option::Some(vd) => Option::Some(*vd),
                        Option::None => match res_map.pat_res.get(&pat_id) {
                            Option::Some(Resolution::Def(DefKind::Variant, vdef)) => {
                                Option::Some(ext_env.canonical_def(*vdef))
                            }
                            _ => Option::None,
                        },
                    };
                    match resolved_var_opt {
                        Option::Some(cv) => {
                            if let Option::Some(fs) = self.lookup_tuple_fields(cv, true, ext_env) {
                                for fi in 0usize..fs.len() {
                                    let ft = if has_concrete_adt {
                                        self.subst_ty(fs[fi], adt_args.as_slice())
                                    } else {
                                        self.instantiate_ty(fs[fi], &mut pat_subst, &mut pat_const_subst, 16u32)
                                    };
                                    payload_tys.push(ft);
                                }
                            }
                        }
                        Option::None => match res_map.pat_res.get(&pat_id) {
                            Option::Some(Resolution::Def(DefKind::Struct, sdef)) => {
                                let cs = ext_env.canonical_def(*sdef);
                                if let Option::Some(fs) = self.lookup_tuple_fields(cs, false, ext_env) {
                                    for fi in 0usize..fs.len() {
                                        let ft = if has_concrete_adt {
                                            self.subst_ty(fs[fi], adt_args.as_slice())
                                        } else {
                                            self.instantiate_ty(fs[fi], &mut pat_subst, &mut pat_const_subst, 16u32)
                                        };
                                        payload_tys.push(ft);
                                    }
                                }
                            }
                            _ => {}
                        },
                    }
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost: eg, pat: ep } => {
                                let base_et = if i < payload_tys.len() {
                                    payload_tys[i]
                                } else {
                                    self.fresh_ty_var_safe()
                                };
                                let et = match ref_wrap {
                                    Option::Some(rm) => if *eg {
                                        base_et
                                    } else {
                                        self.alloc_ty(TyKind::Ref {
                                            is_mut: rm,
                                            is_static: false,
                                            fallback_lifetime: Option::None,
                                            inner: base_et,
                                        })
                                    },
                                    Option::None => base_et,
                                };
                                self.check_pat(*ep, et, is_ghost || *eg, ast, res_map, ext_env, table, limit - 1u32);
                            }
                            PatElem::Rest { .. } => {}
                        }
                    }
                }
                PatKind::Or(alts) => {
                    for i in 0usize..alts.len() {
                        self.check_pat(alts[i], exp, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                    }
                }
            },
        }
    }

    /// Checks binary operators in exec vs ghost mode:
    /// - ghost `+ - *` on machine ints / `Nat` widen to `GhostInt`;
    /// - ghost `/` `%` truncate toward zero over `GhostInt` (with `b != 0` WF note);
    /// - `< <= > >=` stay word-typed when both operands share one machine type `M`, else widen to `GhostInt`;
    /// - `<<` / `>>` keep LHS machine type and default exec shift RHS literals to `u32`.
    fn check_binary_expr(
        &mut self,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        is_ghost: bool,
        enclosing: EnclosingRetCtx,
        span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) -> TyId with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.alloc_ty(TyKind::Error);
        }
        match op {
            BinOp::And | BinOp::Or => {
                let bool_ty = self.alloc_prim(PrimTy::Bool);
                let op_exp = if is_ghost { Option::None } else { Option::Some(bool_ty) };
                let lt = self.check_expr(
                    lhs,
                    op_exp,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    op_exp,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                if is_ghost {
                    let lp = self.prim_of(lt);
                    let rp = self.prim_of(rt);
                    if lp == Option::Some(PrimTy::Prop) || rp == Option::Some(PrimTy::Prop) {
                        return self.alloc_prim(PrimTy::Prop);
                    }
                }
                return bool_ty;
            }
            BinOp::Implies | BinOp::Iff => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    true,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    Option::None,
                    true,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let lp = self.prim_of(lt);
                let rp = self.prim_of(rt);
                if lp == Option::Some(PrimTy::Prop) || rp == Option::Some(PrimTy::Prop) {
                    return self.alloc_prim(PrimTy::Prop);
                }
                return self.alloc_prim(PrimTy::Bool);
            }
            BinOp::Shl | BinOp::Shr => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let _ = self.check_expr(
                    rhs,
                    Option::None,
                    is_ghost,
                    !is_ghost,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                return lt;
            }
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    if is_ghost { Option::None } else { Option::Some(lt) },
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                if is_ghost {
                    if op == BinOp::Div || op == BinOp::Rem {
                        self.ghost_wf_notes.push(GhostWfNote { expr: rhs, is_nat_nonneg: false, span });
                    }
                    let lp = self.prim_of(lt);
                    let rp = self.prim_of(rt);
                    let l_num = match lp { Option::Some(p) => is_numeric_prim(p), Option::None => false };
                    let r_num = match rp { Option::Some(p) => is_numeric_prim(p), Option::None => false };
                    if l_num || r_num {
                        return self.alloc_prim(PrimTy::GhostInt);
                    }
                }
                return lt;
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    if is_ghost { Option::None } else { Option::Some(lt) },
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                if is_ghost {
                    // Mixed machine `M` and ghost `Int` narrows `Int` to `M`.
                    match (self.prim_of(lt), self.prim_of(rt)) {
                        (Option::Some(PrimTy::Int(_)), Option::Some(PrimTy::GhostInt | PrimTy::Nat)) => {
                            return lt;
                        }
                        (Option::Some(PrimTy::GhostInt | PrimTy::Nat), Option::Some(PrimTy::Int(_))) => {
                            return rt;
                        }
                        _ => {}
                    }
                    self.coerce_or_unify(rt, lt, true, rhs, span);
                }
                return lt;
            }
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    if is_ghost { Option::None } else { Option::Some(lt) },
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                if is_ghost {
                    // Word-typed `< <= > >=` when both sides share machine type `M`; mixed widens to `Int`.
                    match (self.prim_of(lt), self.prim_of(rt)) {
                        (Option::Some(PrimTy::Int(_)), Option::Some(PrimTy::Int(_))) => {
                            return self.alloc_prim(PrimTy::Bool);
                        }
                        (Option::Some(pa), Option::Some(pb)) => {
                            if is_numeric_prim(pa) && is_numeric_prim(pb) {
                                return self.alloc_prim(PrimTy::Bool);
                            }
                        }
                        _ => {}
                    }
                    self.coerce_or_unify(rt, lt, true, rhs, span);
                }
                return self.alloc_prim(PrimTy::Bool);
            }
            BinOp::Eq | BinOp::Ne => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let rt = self.check_expr(
                    rhs,
                    if is_ghost { Option::None } else { Option::Some(lt) },
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                if is_ghost {
                    match (self.prim_of(lt), self.prim_of(rt)) {
                        (Option::Some(pa), Option::Some(pb)) => {
                            if is_numeric_prim(pa) && is_numeric_prim(pb) {
                                return self.alloc_prim(PrimTy::Bool);
                            }
                        }
                        _ => {}
                    }
                    self.coerce_or_unify(rt, lt, true, rhs, span);
                }
                return self.alloc_prim(PrimTy::Bool);
            }
            BinOp::Returns => {
                let _ = self.check_expr(
                    lhs,
                    Option::None,
                    true,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let _ = self.check_expr(
                    rhs,
                    Option::None,
                    true,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                return self.alloc_prim(PrimTy::Prop);
            }
            BinOp::Append => {
                let lt = self.check_expr(
                    lhs,
                    Option::None,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                let _ = self.check_expr(
                    rhs,
                    Option::Some(lt),
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                );
                return lt;
            }
        }
    }

    fn prim_of(&self, ty: TyId) -> Option<PrimTy> {
        let rty = self.normalize_proj(ty, 16u32);
        match self.arena.tys.get(rty) {
            Option::Some(t) => match &t.kind {
                TyKind::Prim(p) => Option::Some(*p),
                _ => Option::None,
            },
            Option::None => Option::None,
        }
    }

    fn check_block(
        &mut self,
        bid: BlockId,
        expected: Option<TyId>,
        is_ghost: bool,
        enclosing: EnclosingRetCtx,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) -> TyId with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.alloc_ty(TyKind::Error);
        }
        match ast.blocks.get(bid) {
            Option::None => self.alloc_unit(),
            Option::Some(blk) => {
                let mut block_diverges = false;
                for i in 0u32..blk.stmts.len() {
                    if self.check_stmt(
                        blk.stmts.at(i),
                        is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    ) {
                        block_diverges = true;
                    }
                }
                match blk.tail {
                    Option::Some(te) => self.check_expr(
                        te,
                        expected,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    ),
                    Option::None => {
                        if block_diverges {
                            return self.alloc_prim(PrimTy::Never);
                        }
                        let u = self.alloc_unit();
                        match expected {
                            Option::Some(exp) => {
                                self.coerce_or_unify(u, exp, is_ghost, ExprId::from_raw(0u32), blk.span);
                            }
                            Option::None => {}
                        }
                        u
                    }
                }
            }
        }
    }

    fn check_stmt(
        &mut self,
        sid: StmtId,
        is_ghost: bool,
        enclosing: EnclosingRetCtx,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) -> bool with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        match ast.stmts.get(sid) {
            Option::None => false,
            Option::Some(st) => match &st.kind {
                StmtKind::Empty => false,
                StmtKind::LocalItem(iid) => {
                    self.check_item_body(*iid, ast, res_map, ext_env, table, limit - 1u32);
                    false
                }
                StmtKind::Let { is_ghost: lg, pat, ty, init, else_block } => {
                    let mode_g = is_ghost || *lg;
                    let ascribed = match ty {
                        Option::Some(tid) => {
                            let lt = self.lower_type(*tid, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                            if !mode_g {
                                self.require_sized(lt, st.span);
                            }
                            Option::Some(lt)
                        }
                        Option::None => Option::None,
                    };
                    let init_ty = self.check_expr(
                        *init,
                        ascribed,
                        mode_g,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let bind_ty = match ascribed {
                        Option::Some(at) => at,
                        Option::None => init_ty,
                    };
                    self.check_pat(*pat, bind_ty, mode_g, ast, res_map, ext_env, table, limit - 1u32);
                    match else_block {
                        Option::Some(eb) => {
                            let never_ty = self.alloc_prim(PrimTy::Never);
                            let _ = self.check_block(
                                *eb,
                                Option::Some(never_ty),
                                mode_g,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                        }
                        Option::None => {}
                    }
                    self.prim_of(init_ty) == Option::Some(PrimTy::Never)
                }
                StmtKind::GhostBlock(eid) => {
                    let _ = self.check_expr(
                        *eid,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::GhostAssign { lhs, op, rhs } => {
                    let lt = self.check_expr(
                        *lhs,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let is_shift = *op == AssignOp::ShlAssign || *op == AssignOp::ShrAssign;
                    let _ = self.check_expr(
                        *rhs,
                        if is_shift { Option::None } else { Option::Some(lt) },
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::Assign { lhs, op, rhs } => {
                    let lt = self.check_expr(
                        *lhs,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let is_shift = *op == AssignOp::ShlAssign || *op == AssignOp::ShrAssign;
                    let _ = self.check_expr(
                        *rhs,
                        if is_shift { Option::None } else { Option::Some(lt) },
                        is_ghost,
                        is_shift && !is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::GhostExpr { expr, .. } => {
                    let _ = self.check_expr(
                        *expr,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::Assert { pred, .. } => {
                    let _ = self.check_expr(
                        *pred,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::Defer(bid) => {
                    let unit_ty = self.alloc_unit();
                    let _ = self.check_block(
                        *bid,
                        Option::Some(unit_ty),
                        is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    false
                }
                StmtKind::Expr { expr, .. } => {
                    let et = self.check_expr(
                        *expr,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    self.prim_of(et) == Option::Some(PrimTy::Never)
                }
            },
        }
    }

    fn check_expr(
        &mut self,
        eid: ExprId,
        expected: Option<TyId>,
        is_ghost: bool,
        is_shift_rhs: bool,
        enclosing: EnclosingRetCtx,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) -> TyId with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return self.alloc_ty(TyKind::Error);
        }
        let synth = match ast.exprs.get(eid) {
            Option::None => self.alloc_ty(TyKind::Error),
            Option::Some(expr) => match &expr.kind {
                ExprKind::Error | ExprKind::Splice(_) => self.alloc_ty(TyKind::Error),
                ExprKind::Lit(lit) => match lit {
                    LitAst::Bool(_) => self.alloc_prim(PrimTy::Bool),
                    LitAst::Char(_) => self.alloc_prim(PrimTy::Char),
                    LitAst::Byte(_) => self.alloc_prim(PrimTy::Int(IntTy::U8)),
                    LitAst::Str(_) | LitAst::RawStr { .. } => {
                        let s = self.alloc_prim(PrimTy::Str);
                        self.alloc_ty(TyKind::Ref {
                            is_mut: false,
                            is_static: true,
                            fallback_lifetime: Option::None,
                            inner: s,
                        })
                    }
                    LitAst::ByteStr(_) => {
                        let b = self.alloc_prim(PrimTy::Int(IntTy::U8));
                        let sl = self.alloc_ty(TyKind::Slice(b));
                        self.alloc_ty(TyKind::Ref {
                            is_mut: false,
                            is_static: true,
                            fallback_lifetime: Option::None,
                            inner: sl,
                        })
                    }
                    LitAst::FStr(_) => self.fresh_ty_var_safe(),
                    LitAst::Int { data, .. } => match int_suffix_to_ty(data.suffix) {
                        Option::Some(it) => self.alloc_prim(PrimTy::Int(it)),
                        Option::None => self.fresh_int_var(is_shift_rhs, is_ghost, expr.span),
                    },
                },
                ExprKind::Path(tp) => {
                    let is_self_lower = tp.segs.len() == 1usize
                        && match tp.segs[0usize].kind {
                            PathSegKind::SelfLower(_) => true,
                            _ => false,
                        };
                    if is_self_lower {
                        let st = match self.current_self_param_ty {
                            Option::Some(t) => t,
                            Option::None => self.fresh_ty_var_safe(),
                        };
                        if let Option::Some(Resolution::Local(lid)) = res_map.expr_res.get(&eid) {
                            if !table.local_tys.contains_key(lid) {
                                let _ = table.local_tys.insert(*lid, st);
                            }
                        }
                        st
                    } else {
                        match res_map.expr_res.get(&eid) {
                            Option::Some(Resolution::Local(lid)) => match table.local_tys.get(lid) {
                                Option::Some(lt) => *lt,
                                Option::None => {
                                    let resolved_ty = if tp.segs.len() == 1usize {
                                        match tp.segs[0usize].kind {
                                            PathSegKind::Ident(sp) => {
                                                let nm = self.span_ident(sp);
                                                match self.shorthand_field_tys.get(&nm) {
                                                    Option::Some(ft) => *ft,
                                                    Option::None => self.fresh_ty_var_safe(),
                                                }
                                            }
                                            _ => self.fresh_ty_var_safe(),
                                        }
                                    } else {
                                        self.fresh_ty_var_safe()
                                    };
                                    let _ = table.local_tys.insert(*lid, resolved_ty);
                                    resolved_ty
                                }
                            },
                            Option::Some(Resolution::Def(DefKind::GenericConstParam, did)) => {
                                match self.const_param_tys.get(did) {
                                    Option::Some(ct) => *ct,
                                    Option::None => self.alloc_prim(PrimTy::Int(IntTy::Usize)),
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Const, did)) => {
                                let cd = ext_env.canonical_def(*did);
                                match self.lookup_const_ty(cd, ext_env) {
                                    Option::Some(ct) => ct,
                                    Option::None => self.fresh_ty_var_safe(),
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Variant, did)) => {
                                let cd = ext_env.canonical_def(*did);
                                match self.lookup_variant_parent(cd, ext_env) {
                                    Option::Some(ed) => self.alloc_fresh_adt(ext_env.canonical_def(ed), ext_env),
                                    Option::None => self.fresh_ty_var_safe(),
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Struct, did)) => {
                                let cd = ext_env.canonical_def(*did);
                                match self.lookup_type_alias(cd, ext_env) {
                                    Option::Some(ta) => {
                                        let mut sub: HashMap<u32, TyId> = HashMap::new();
                                        let mut csub: HashMap<u32, ConstVal> = HashMap::new();
                                        self.instantiate_ty(ta.aliased, &mut sub, &mut csub, 16u32)
                                    }
                                    Option::None => self.alloc_fresh_adt(cd, ext_env),
                                }
                            }
                            Option::Some(Resolution::Def(DefKind::Law, _)) => {
                                let exp_is_law_ref = match expected {
                                    Option::Some(et) => match self.arena.tys.get(self.normalize_proj(et, 16u32)) {
                                        Option::Some(t) => match &t.kind {
                                            TyKind::Adt { def, .. } => self.is_lang_def("law_ref", *def, ext_env),
                                            _ => false,
                                        },
                                        Option::None => false,
                                    },
                                    Option::None => false,
                                };
                                if exp_is_law_ref {
                                    match expected {
                                        Option::Some(et) => et,
                                        Option::None => self.alloc_prim(PrimTy::Prop),
                                    }
                                } else {
                                    self.alloc_prim(PrimTy::Prop)
                                }
                            }
                            Option::Some(Resolution::Def(_, did)) => {
                                let exp_is_law_ref = match expected {
                                    Option::Some(et) => match self.arena.tys.get(self.normalize_proj(et, 16u32)) {
                                        Option::Some(t) => match &t.kind {
                                            TyKind::Adt { def, .. } => self.is_lang_def("law_ref", *def, ext_env),
                                            _ => false,
                                        },
                                        Option::None => false,
                                    },
                                    Option::None => false,
                                };
                                if exp_is_law_ref {
                                    match expected {
                                        Option::Some(et) => et,
                                        Option::None => self.fresh_ty_var_safe(),
                                    }
                                } else {
                                    let cd = ext_env.canonical_def(*did);
                                    match self.lookup_variant_parent(cd, ext_env) {
                                        Option::Some(ed) => self.alloc_fresh_adt(ext_env.canonical_def(ed), ext_env),
                                        Option::None => match self.lookup_const_ty(cd, ext_env) {
                                            Option::Some(ct) => ct,
                                            Option::None => {
                                                // If expected is a first-class `GhostFn` (e.g. passing a `ghost fn`
                                                // by name to a higher-order spec combinator like `weakens_syscall`,
                                                // `Set::filter`, `Seq::new`), synthesize its `GhostFn { params, ret }` type.
                                                let exp_is_ghost_fn = match expected {
                                                    Option::Some(et) => match self.arena.tys.get(self.normalize_proj(et, 16u32)) {
                                                        Option::Some(t) => match &t.kind {
                                                            TyKind::GhostFn { .. } => true,
                                                            _ => false,
                                                        },
                                                        Option::None => false,
                                                    },
                                                    Option::None => false,
                                                };
                                                if exp_is_ghost_fn {
                                                    let mut f_params: Vec<TyId> = Vec::new();
                                                    let mut f_ret: Option<TyId> = Option::None;
                                                    if let Option::Some(sig) = table.fn_sigs.get(&cd) {
                                                        for pi in 0usize..sig.param_tys.len() { f_params.push(sig.param_tys[pi]); }
                                                        f_ret = Option::Some(sig.exec_ret_ty);
                                                    } else if let Option::Some(sig) = table.fn_sigs.get(did) {
                                                        for pi in 0usize..sig.param_tys.len() { f_params.push(sig.param_tys[pi]); }
                                                        f_ret = Option::Some(sig.exec_ret_ty);
                                                    } else if self.ensure_ext_fn_sig(cd, ext_env) {
                                                        if let Option::Some(sig) = self.ext_fn_sig_cache.get(&cd) {
                                                            for pi in 0usize..sig.param_tys.len() { f_params.push(sig.param_tys[pi]); }
                                                            f_ret = Option::Some(sig.exec_ret_ty);
                                                        } else if let Option::Some(sig) = self.imported_fn_sigs.get(&cd) {
                                                            for pi in 0usize..sig.param_tys.len() { f_params.push(sig.param_tys[pi]); }
                                                            f_ret = Option::Some(sig.exec_ret_ty);
                                                        }
                                                    }
                                                    match f_ret {
                                                        Option::Some(fr) => {
                                                            let mut sub: HashMap<u32, TyId> = HashMap::new();
                                                            let mut csub: HashMap<u32, ConstVal> = HashMap::new();
                                                            let mut inst_ps: Vec<TyId> = Vec::with_capacity(f_params.len());
                                                            for pi in 0usize..f_params.len() {
                                                                inst_ps.push(self.instantiate_ty(f_params[pi], &mut sub, &mut csub, 16u32));
                                                            }
                                                            let inst_r = self.instantiate_ty(fr, &mut sub, &mut csub, 16u32);
                                                            self.alloc_ty(TyKind::GhostFn { params: inst_ps, ret: inst_r })
                                                        }
                                                        Option::None => self.fresh_ty_var_safe(),
                                                    }
                                                } else {
                                                    match table.fn_sigs.get(&cd) {
                                                        Option::Some(sig) => sig.exec_ret_ty,
                                                        Option::None => self.fresh_ty_var_safe(),
                                                    }
                                                }
                                            }
                                        },
                                    }
                                }
                            }
                            _ => self.fresh_ty_var_safe(),
                        }
                    }
                }
                ExprKind::QualPath(_) => match res_map.expr_res.get(&eid) {
                    Option::Some(Resolution::Local(lid)) => match table.local_tys.get(lid) {
                        Option::Some(lt) => *lt,
                        Option::None => {
                            let tv = self.fresh_ty_var_safe();
                            let _ = table.local_tys.insert(*lid, tv);
                            tv
                        }
                    },
                    Option::Some(Resolution::Def(DefKind::Const, did)) => {
                        let cd = ext_env.canonical_def(*did);
                        match self.lookup_const_ty(cd, ext_env) {
                            Option::Some(ct) => ct,
                            Option::None => self.fresh_ty_var_safe(),
                        }
                    }
                    Option::Some(Resolution::Def(_, did)) => {
                        let cd = ext_env.canonical_def(*did);
                        match self.lookup_variant_parent(cd, ext_env) {
                            Option::Some(ed) => self.alloc_fresh_adt(ext_env.canonical_def(ed), ext_env),
                            Option::None => match table.fn_sigs.get(&cd) {
                                Option::Some(sig) => sig.exec_ret_ty,
                                Option::None => self.fresh_ty_var_safe(),
                            },
                        }
                    }
                    _ => self.fresh_ty_var_safe(),
                },
                ExprKind::Tuple(args) => {
                    let mut has_ghost_part = false;
                    let mut exec_count = 0usize;
                    for i in 0usize..args.len() {
                        if args[i].is_ghost {
                            has_ghost_part = true;
                        } else {
                            exec_count += 1usize;
                        }
                    }
                    let mut exp_elems: Vec<TyId> = Vec::new();
                    match expected {
                        Option::Some(et) => {
                            let ret = self.normalize_proj(et, 16u32);
                            match self.arena.tys.get(ret) {
                                Option::Some(t) => match &t.kind {
                                    TyKind::Tuple(ts) => {
                                        for i in 0usize..ts.len() {
                                            exp_elems.push(ts[i]);
                                        }
                                    }
                                    _ => {}
                                },
                                Option::None => {}
                            }
                        }
                        Option::None => {}
                    }
                    let mut out: Vec<TyId> = Vec::with_capacity(args.len());
                    let mut exec_out: Vec<TyId> = Vec::with_capacity(exec_count);
                    let mut exec_idx = 0usize;
                    for i in 0usize..args.len() {
                        let e_exp = if has_ghost_part && !is_ghost {
                            if args[i].is_ghost {
                                Option::None
                            } else if exec_count == 1usize && exp_elems.len() == 0usize {
                                expected
                            } else if exec_idx < exp_elems.len() {
                                Option::Some(exp_elems[exec_idx])
                            } else {
                                Option::None
                            }
                        } else if i < exp_elems.len() {
                            Option::Some(exp_elems[i])
                        } else {
                            Option::None
                        };
                        let at = self.check_expr(
                            args[i].expr,
                            e_exp,
                            is_ghost || args[i].is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                        out.push(at);
                        if !args[i].is_ghost {
                            exec_out.push(at);
                            exec_idx += 1usize;
                        }
                    }
                    if has_ghost_part && !is_ghost && exp_elems.len() != args.len() {
                        if exec_out.len() == 0usize {
                            self.alloc_unit()
                        } else if exec_out.len() == 1usize {
                            exec_out[0usize]
                        } else {
                            self.alloc_ty(TyKind::Tuple(exec_out))
                        }
                    } else {
                        self.alloc_ty(TyKind::Tuple(out))
                    }
                }
                ExprKind::Array(es) => {
                    let elem_ty = self.fresh_ty_var_safe();
                    for i in 0usize..es.len() {
                        let _ = self.check_expr(
                            es[i],
                            Option::Some(elem_ty),
                            is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                    }
                    if !is_ghost {
                        self.require_sized(elem_ty, expr.span);
                    }
                    self.alloc_ty(TyKind::Array { elem: elem_ty, len: ConstVal::U64(es.len() as u64) })
                }
                ExprKind::Repeat { elem, count } => {
                    let et = self.check_expr(
                        *elem,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let usize_ty = self.alloc_prim(PrimTy::Int(IntTy::Usize));
                    let _ = self.check_expr(
                        *count,
                        Option::Some(usize_ty),
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    if !is_ghost {
                        self.require_sized(et, expr.span);
                    }
                    let len = self.eval_const_expr(*count, ast, res_map, const_param_map, ext_env);
                    self.alloc_ty(TyKind::Array { elem: et, len })
                }
                ExprKind::StructLit { fields, base, .. } => {
                    for i in 0usize..fields.len() {
                        match &fields[i] {
                            FieldInitAst::Field { is_ghost: fg, name, value, .. } => match value {
                                Option::Some(ve) => {
                                    let _ = self.check_expr(
                                        *ve,
                                        Option::None,
                                        is_ghost || *fg,
                                        false,
                                        enclosing,
                                        ast,
                                        res_map,
                                        param_index_map,
                                        const_param_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                }
                                Option::None => {
                                    let nm = self.span_ident(*name);
                                    if !nm.is_empty() {
                                        if let Option::Some(lid) = self.active_local_by_name.get(&nm) {
                                            let _ = table.shorthand_field_locals.insert(
                                                (name.file.index(), name.lo, name.hi),
                                                *lid,
                                            );
                                        }
                                    }
                                }
                            },
                            FieldInitAst::Splice(_) => {}
                        }
                    }
                    match base {
                        Option::Some(be) => {
                            let _ = self.check_expr(
                                *be,
                                expected,
                                is_ghost,
                                false,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                        }
                        Option::None => {}
                    }
                    match res_map.expr_res.get(&eid) {
                        Option::Some(Resolution::SelfType(_)) => match self.current_self_ty {
                            Option::Some(st) => st,
                            Option::None => self.fresh_ty_var_safe(),
                        },
                        Option::Some(Resolution::Def(_, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            let adt_def = match self.lookup_variant_parent(cd, ext_env) {
                                Option::Some(ed) => ext_env.canonical_def(ed),
                                Option::None => cd,
                            };
                            match self.lookup_type_alias(adt_def, ext_env) {
                                Option::Some(ta) => {
                                    let mut sub: HashMap<u32, TyId> = HashMap::new();
                                    let mut csub: HashMap<u32, ConstVal> = HashMap::new();
                                    self.instantiate_ty(ta.aliased, &mut sub, &mut csub, 16u32)
                                }
                                Option::None => self.alloc_fresh_adt(adt_def, ext_env),
                            }
                        }
                        _ => self.fresh_ty_var_safe(),
                    }
                }
                ExprKind::Field { base, member, .. } => {
                    let bt = self.check_expr(
                        *base,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let fname = self.span_ident(*member);
                    if fname.is_empty() {
                        self.fresh_ty_var_safe()
                    } else {
                        let mut cur = self.normalize_proj(bt, 16u32);
                        for _ in 0u32..4u32 {
                            let next_ref = match self.arena.tys.get(cur) {
                                Option::Some(t) => match &t.kind {
                                    TyKind::Ref { inner, .. } => Option::Some(*inner),
                                    _ => Option::None,
                                },
                                Option::None => Option::None,
                            };
                            match next_ref {
                                Option::Some(inn) => { cur = self.normalize_proj(inn, 16u32); }
                                Option::None => break,
                            }
                        }
                        let mut found_ty: Option<TyId> = Option::None;
                        for hop in 0u32..3u32 {
                            let mut adt_proj: Option<(DefId, Vec<GenericArgTy>)> = Option::None;
                            if let Option::Some(t) = self.arena.tys.get(cur) {
                                if let TyKind::Adt { def, args } = &t.kind {
                                    let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                                    for ai in 0usize..args.len() {
                                        ca.push(clone_generic_arg(&args[ai], 16u32));
                                    }
                                    adt_proj = Option::Some((*def, ca));
                                }
                            }
                            match adt_proj {
                                Option::Some((def, args)) => {
                                    if let Option::Some(ft) = self.lookup_named_field(def, fname.as_str(), ext_env) {
                                        found_ty = Option::Some(self.subst_ty(ft, args.as_slice()));
                                        break;
                                    }
                                    if hop < 2u32 {
                                        if let Option::Some(dt) = self.lookup_deref_target(def, ext_env) {
                                            cur = self.subst_ty(dt, args.as_slice());
                                            cur = self.normalize_proj(cur, 16u32);
                                            continue;
                                        }
                                    }
                                    break;
                                }
                                Option::None => break,
                            }
                        }
                        match found_ty {
                            Option::Some(ft) => ft,
                            Option::None => self.fresh_ty_var_safe(),
                        }
                    }
                }
                ExprKind::TupleIndex { base, index, .. } => {
                    let bt = self.check_expr(
                        *base,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let mut rbt = self.normalize_proj(bt, 16u32);
                    // Auto-deref `&T` / `&mut T` for tuple and tuple-struct field projections (`self.0`).
                    for _ in 0u32..4u32 {
                        let next_ref = match self.arena.tys.get(rbt) {
                            Option::Some(t) => match &t.kind {
                                TyKind::Ref { inner, .. } => Option::Some(*inner),
                                _ => Option::None,
                            },
                            Option::None => Option::None,
                        };
                        match next_ref {
                            Option::Some(inn) => { rbt = self.normalize_proj(inn, 16u32); }
                            Option::None => break,
                        }
                    }
                    let mut tuple_res: Option<TyId> = Option::None;
                    let mut adt_proj: Option<(DefId, Vec<GenericArgTy>)> = Option::None;
                    match self.arena.tys.get(rbt) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Tuple(ts) => {
                                if (*index as usize) < ts.len() {
                                    tuple_res = Option::Some(ts[*index as usize]);
                                } else {
                                    tuple_res = Option::Some(self.alloc_ty(TyKind::Error));
                                }
                            }
                            TyKind::Adt { def, args } => {
                                let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                                for ai in 0usize..args.len() {
                                    ca.push(clone_generic_arg(&args[ai], 16u32));
                                }
                                adt_proj = Option::Some((*def, ca));
                            }
                            _ => {}
                        },
                        Option::None => {}
                    }
                    match tuple_res {
                        Option::Some(tr) => tr,
                        Option::None => match adt_proj {
                            Option::Some((def, args)) => {
                                match self.lookup_tuple_fields(def, false, ext_env) {
                                    Option::Some(fs) => {
                                        if (*index as usize) < fs.len() {
                                            self.subst_ty(fs[*index as usize], args.as_slice())
                                        } else {
                                            self.fresh_ty_var_safe()
                                        }
                                    }
                                    Option::None => self.fresh_ty_var_safe(),
                                }
                            }
                            Option::None => self.fresh_ty_var_safe(),
                        },
                    }
                }
                ExprKind::Call { callee, args } => {
                    let mut callee_param_tys: Vec<TyId> = Vec::new();
                    let mut callee_ret: Option<TyId> = Option::None;
                    let mut raw_params: Vec<TyId> = Vec::new();
                    let mut raw_ret: Option<TyId> = Option::None;
                    let mut sig_self_param: Option<TyId> = Option::None;
                    match res_map.expr_res.get(callee) {
                        Option::Some(Resolution::Def(DefKind::Variant, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            if let Option::Some(ed) = self.lookup_variant_parent(cd, ext_env) {
                                let ced = ext_env.canonical_def(ed);
                                let arity = self.lookup_adt_arity(ced, ext_env);
                                let mut adt_args: Vec<GenericArgTy> = Vec::with_capacity(arity);
                                for ai in 0usize..arity {
                                    adt_args.push(GenericArgTy::Type(self.alloc_ty(TyKind::Param {
                                        index: u32::truncate(ai),
                                        span: expr.span,
                                    })));
                                }
                                raw_ret = Option::Some(self.alloc_ty(TyKind::Adt { def: ced, args: adt_args }));
                                if let Option::Some(fs) = self.lookup_tuple_fields(cd, true, ext_env) {
                                    for fi in 0usize..fs.len() {
                                        raw_params.push(fs[fi]);
                                    }
                                }
                            }
                        }
                        Option::Some(Resolution::Def(DefKind::Struct, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            let arity = self.lookup_adt_arity(cd, ext_env);
                            let mut adt_args: Vec<GenericArgTy> = Vec::with_capacity(arity);
                            for ai in 0usize..arity {
                                adt_args.push(GenericArgTy::Type(self.alloc_ty(TyKind::Param {
                                    index: u32::truncate(ai),
                                    span: expr.span,
                                })));
                            }
                            raw_ret = Option::Some(self.alloc_ty(TyKind::Adt { def: cd, args: adt_args }));
                            if let Option::Some(fs) = self.lookup_tuple_fields(cd, false, ext_env) {
                                for fi in 0usize..fs.len() {
                                    raw_params.push(fs[fi]);
                                }
                            }
                        }
                        Option::Some(Resolution::Def(_, did)) => {
                            let cd = ext_env.canonical_def(*did);
                            let mut found_sig = false;
                            if let Option::Some(sig) = table.fn_sigs.get(&cd) {
                                found_sig = true;
                                sig_self_param = sig.self_param_ty;
                                for i in 0usize..sig.param_tys.len() {
                                    raw_params.push(sig.param_tys[i]);
                                }
                                raw_ret = Option::Some(sig.exec_ret_ty);
                            } else if let Option::Some(sig) = table.fn_sigs.get(did) {
                                found_sig = true;
                                sig_self_param = sig.self_param_ty;
                                for i in 0usize..sig.param_tys.len() {
                                    raw_params.push(sig.param_tys[i]);
                                }
                                raw_ret = Option::Some(sig.exec_ret_ty);
                            } else if self.ensure_ext_fn_sig(cd, ext_env) {
                                if let Option::Some(sig) = self.ext_fn_sig_cache.get(&cd) {
                                    found_sig = true;
                                    sig_self_param = sig.self_param_ty;
                                    for i in 0usize..sig.param_tys.len() {
                                        raw_params.push(sig.param_tys[i]);
                                    }
                                    raw_ret = Option::Some(sig.exec_ret_ty);
                                } else if let Option::Some(sig) = self.imported_fn_sigs.get(&cd) {
                                    found_sig = true;
                                    sig_self_param = sig.self_param_ty;
                                    for i in 0usize..sig.param_tys.len() {
                                        raw_params.push(sig.param_tys[i]);
                                    }
                                    raw_ret = Option::Some(sig.exec_ret_ty);
                                }
                            }
                            if !found_sig {
                                // Fallback: check if `cd` is a tuple variant or tuple struct resolved via re-export.
                                if let Option::Some(ed) = self.lookup_variant_parent(cd, ext_env) {
                                    let ced = ext_env.canonical_def(ed);
                                    let arity = self.lookup_adt_arity(ced, ext_env);
                                    let mut adt_args: Vec<GenericArgTy> = Vec::with_capacity(arity);
                                    for ai in 0usize..arity {
                                        adt_args.push(GenericArgTy::Type(self.alloc_ty(TyKind::Param {
                                            index: u32::truncate(ai),
                                            span: expr.span,
                                        })));
                                    }
                                    raw_ret = Option::Some(self.alloc_ty(TyKind::Adt { def: ced, args: adt_args }));
                                    if let Option::Some(fs) = self.lookup_tuple_fields(cd, true, ext_env) {
                                        for fi in 0usize..fs.len() {
                                            raw_params.push(fs[fi]);
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                    // Fallback for associated trait calls on generic type params (e.g. `K::quote_ty(b)`):
                    // when `res_map.expr_res` had no Def for the callee path, look up a unique trait method by name.
                    if raw_ret.is_none() {
                        let assoc_name = match ast.exprs.get(*callee) {
                            Option::Some(ce) => match &ce.kind {
                                ExprKind::Path(tp) => if tp.segs.len() >= 2usize {
                                    match tp.segs[tp.segs.len() - 1usize].kind {
                                        PathSegKind::Ident(sp) => self.span_ident(sp),
                                        _ => String::new(),
                                    }
                                } else {
                                    String::new()
                                },
                                ExprKind::QualPath(qp) => if qp.segs.len() >= 1usize {
                                    match qp.segs[qp.segs.len() - 1usize].kind {
                                        PathSegKind::Ident(sp) => self.span_ident(sp),
                                        _ => String::new(),
                                    }
                                } else {
                                    String::new()
                                },
                                _ => String::new(),
                            },
                            Option::None => String::new(),
                        };
                        if !assoc_name.is_empty() {
                            if let Option::Some((tr_ret, _, _)) = self.lookup_trait_method_sig(
                                Option::None,
                                assoc_name.as_str(),
                                ext_env,
                                table,
                            ) {
                                raw_ret = Option::Some(self.strip_assoc_projs(tr_ret, 16u32));
                            }
                        }
                    }
                    // Include UFCS `self` parameter when called as `Type::method(self_arg, ..)`.
                    let mut all_raw_params: Vec<TyId> = Vec::with_capacity(raw_params.len() + 1usize);
                    if let Option::Some(sp_ty) = sig_self_param {
                        if args.len() == raw_params.len() + 1usize {
                            all_raw_params.push(sp_ty);
                        }
                    }
                    for i in 0usize..raw_params.len() {
                        all_raw_params.push(raw_params[i]);
                    }
                    let mut call_subst: HashMap<u32, TyId> = HashMap::new();
                    let mut call_const_subst: HashMap<u32, ConstVal> = HashMap::new();
                    let callee_param_kinds: Option<Vec<u8>> = match res_map.expr_res.get(callee) {
                        Option::Some(Resolution::Def(_, did)) => self.lookup_fn_param_kinds(*did, ext_env),
                        _ => Option::None,
                    };
                    // Seed `call_subst` / `call_const_subst` from explicit turbofish arguments on
                    // `callee` (`ExprKind::Path` or `ExprKind::QualPath`), skipping effect/const args
                    // accurately using `callee_param_kinds` and seeding `Self` on `QualPath`.
                    if let Option::Some(ce) = ast.exprs.get(*callee) {
                        match &ce.kind {
                            ExprKind::Path(tp) => {
                                let mut t_idx: u32 = 0u32;
                                let mut c_idx: u32 = 0u32;
                                for si in 0usize..tp.segs.len() {
                                    if let Option::Some(gargs) = &tp.segs[si].args {
                                        let is_method_seg = si > 0usize && tp.segs[0usize].args.is_none();
                                        let is_last_seg = si + 1usize == tp.segs.len();
                                        if !is_method_seg {
                                            for gi in 0usize..gargs.len() {
                                                let pk_opt: Option<u8> = if is_last_seg {
                                                    match &callee_param_kinds {
                                                        Option::Some(ks) => if gi < ks.len() {
                                                            Option::Some(ks[gi])
                                                        } else {
                                                            Option::None
                                                        },
                                                        Option::None => Option::None,
                                                    }
                                                } else {
                                                    Option::None
                                                };
                                                if pk_opt == Option::Some(2u8) || pk_opt == Option::Some(3u8) {
                                                    continue;
                                                }
                                                if pk_opt == Option::Some(1u8) {
                                                    match &gargs[gi] {
                                                        GenericArgAst::TypeOrRow(its, _) => {
                                                            if its.len() == 1usize {
                                                                match res_map.type_res.get(&its[0usize]) {
                                                                    Option::Some(Resolution::Def(DefKind::GenericConstParam, cdid)) => {
                                                                        let ci = match const_param_map.get(cdid) {
                                                                            Option::Some(v) => *v,
                                                                            Option::None => cdid.index,
                                                                        };
                                                                        let _ = call_const_subst.insert(c_idx, ConstVal::Param(ci));
                                                                    }
                                                                    Option::Some(Resolution::Def(DefKind::Const, cdid)) => {
                                                                        if let Option::Some(cv) = self.lookup_const_val(*cdid, ext_env) {
                                                                            let _ = call_const_subst.insert(c_idx, cv);
                                                                        }
                                                                    }
                                                                    _ => {}
                                                                }
                                                            }
                                                        }
                                                        GenericArgAst::Const(ConstArgAst::Int { neg: false, lit, .. }) => {
                                                            if let Option::Some(v) = lit.value_u64 {
                                                                let _ = call_const_subst.insert(c_idx, ConstVal::U64(v));
                                                            }
                                                        }
                                                        GenericArgAst::Const(ConstArgAst::Bool(b, _)) => {
                                                            let _ = call_const_subst.insert(c_idx, ConstVal::Bool(*b));
                                                        }
                                                        _ => {}
                                                    }
                                                    c_idx = c_idx.wrapping_add(1u32);
                                                    continue;
                                                }
                                                if let GenericArgAst::TypeOrRow(its, _) = &gargs[gi] {
                                                    if its.len() == 1usize {
                                                        let is_non_type = if pk_opt == Option::Some(0u8) {
                                                            false
                                                        } else {
                                                            match res_map.type_res.get(&its[0usize]) {
                                                                Option::Some(Resolution::Def(
                                                                    DefKind::GenericConstParam
                                                                    | DefKind::Const
                                                                    | DefKind::GenericEffectParam
                                                                    | DefKind::Effect
                                                                    | DefKind::EffectAlias,
                                                                    _,
                                                                ))
                                                                | Option::Some(Resolution::BuiltinEffect(_)) => true,
                                                                _ => false,
                                                            }
                                                        };
                                                        if !is_non_type {
                                                            let lt = self.lower_type(
                                                                its[0usize],
                                                                ast,
                                                                res_map,
                                                                param_index_map,
                                                                const_param_map,
                                                                ext_env,
                                                                limit - 1u32,
                                                            );
                                                            let _ = call_subst.insert(t_idx, lt);
                                                            t_idx = t_idx.wrapping_add(1u32);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            ExprKind::QualPath(qp) => {
                                let q_self = self.lower_type(
                                    qp.self_ty,
                                    ast,
                                    res_map,
                                    param_index_map,
                                    const_param_map,
                                    ext_env,
                                    limit - 1u32,
                                );
                                let _ = call_subst.insert(u32::MAX, q_self);
                                let mut t_idx: u32 = 0u32;
                                let mut c_idx: u32 = 0u32;
                                for si in 0usize..qp.segs.len() {
                                    if let Option::Some(gargs) = &qp.segs[si].args {
                                        let is_last_seg = si + 1usize == qp.segs.len();
                                        for gi in 0usize..gargs.len() {
                                            let pk_opt: Option<u8> = if is_last_seg {
                                                match &callee_param_kinds {
                                                    Option::Some(ks) => if gi < ks.len() {
                                                        Option::Some(ks[gi])
                                                    } else {
                                                        Option::None
                                                    },
                                                    Option::None => Option::None,
                                                }
                                            } else {
                                                Option::None
                                            };
                                            if pk_opt == Option::Some(2u8) || pk_opt == Option::Some(3u8) {
                                                continue;
                                            }
                                            if pk_opt == Option::Some(1u8) {
                                                c_idx = c_idx.wrapping_add(1u32);
                                                continue;
                                            }
                                            if let GenericArgAst::TypeOrRow(its, _) = &gargs[gi] {
                                                if its.len() == 1usize {
                                                    let is_non_type = if pk_opt == Option::Some(0u8) {
                                                        false
                                                    } else {
                                                        match res_map.type_res.get(&its[0usize]) {
                                                            Option::Some(Resolution::Def(
                                                                DefKind::GenericConstParam
                                                                | DefKind::Const
                                                                | DefKind::GenericEffectParam
                                                                | DefKind::Effect
                                                                | DefKind::EffectAlias,
                                                                _,
                                                            ))
                                                            | Option::Some(Resolution::BuiltinEffect(_)) => true,
                                                            _ => false,
                                                        }
                                                    };
                                                    if !is_non_type {
                                                        let lt = self.lower_type(
                                                            its[0usize],
                                                            ast,
                                                            res_map,
                                                            param_index_map,
                                                            const_param_map,
                                                            ext_env,
                                                            limit - 1u32,
                                                        );
                                                        let _ = call_subst.insert(t_idx, lt);
                                                        t_idx = t_idx.wrapping_add(1u32);
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    for i in 0usize..all_raw_params.len() {
                        callee_param_tys.push(self.instantiate_ty(all_raw_params[i], &mut call_subst, &mut call_const_subst, 16u32));
                    }
                    if let Option::Some(rr) = raw_ret {
                        callee_ret = Option::Some(self.instantiate_ty(rr, &mut call_subst, &mut call_const_subst, 16u32));
                    }
                    let ct = self.check_expr(
                        *callee,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    for i in 0usize..args.len() {
                        let pexp = if i < callee_param_tys.len() {
                            Option::Some(callee_param_tys[i])
                        } else {
                            Option::None
                        };
                        let _ = self.check_expr(
                            args[i].expr,
                            pexp,
                            is_ghost || args[i].is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                    }
                    match callee_ret {
                        Option::Some(rt) => rt,
                        Option::None => match self.arena.tys.get(self.normalize_proj(ct, 16u32)) {
                            Option::Some(t) => match &t.kind {
                                TyKind::GhostFn { ret, .. } => *ret,
                                _ => self.fresh_ty_var_safe(),
                            },
                            Option::None => self.fresh_ty_var_safe(),
                        },
                    }
                }
                ExprKind::MethodCall { receiver, method, args, .. } => {
                    let recv_ty = self.check_expr(
                        *receiver,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    for i in 0usize..args.len() {
                        let _ = self.check_expr(
                            args[i].expr,
                            Option::None,
                            is_ghost || args[i].is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                    }
                    let mname = self.span_ident(*method);
                    self.resolve_method_call_ret(eid, recv_ty, mname.as_str(), ext_env, table)
                }
                ExprKind::Index { base, index } => {
                    let bt = self.check_expr(
                        *base,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let rbt = self.normalize_proj(bt, 16u32);
                    let mut is_seq_like = false;
                    let mut seq_adt_ty: Option<TyId> = Option::None;
                    let mut adt_idx_lookup: Option<(DefId, Vec<GenericArgTy>)> = Option::None;
                    let mut elem_opt = match self.arena.tys.get(rbt) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Slice(e) => {
                                is_seq_like = true;
                                Option::Some(*e)
                            }
                            TyKind::Array { elem, .. } => {
                                is_seq_like = true;
                                Option::Some(*elem)
                            }
                            TyKind::Adt { def, args } => {
                                if self.is_lang_def("seq", *def, ext_env) {
                                    is_seq_like = true;
                                    seq_adt_ty = Option::Some(rbt);
                                    if args.len() >= 1usize {
                                        match &args[0usize] {
                                            GenericArgTy::Type(e) => Option::Some(*e),
                                            _ => Option::None,
                                        }
                                    } else {
                                        Option::None
                                    }
                                } else {
                                    let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                                    for ai in 0usize..args.len() {
                                        ca.push(clone_generic_arg(&args[ai], 16u32));
                                    }
                                    adt_idx_lookup = Option::Some((*def, ca));
                                    Option::None
                                }
                            }
                            TyKind::Ref { inner, .. } => {
                                let rinner = self.normalize_proj(*inner, 16u32);
                                match self.arena.tys.get(rinner) {
                                    Option::Some(it) => match &it.kind {
                                        TyKind::Slice(e) => {
                                            is_seq_like = true;
                                            Option::Some(*e)
                                        }
                                        TyKind::Array { elem, .. } => {
                                            is_seq_like = true;
                                            Option::Some(*elem)
                                        }
                                        TyKind::Adt { def, args } => {
                                            if self.is_lang_def("seq", *def, ext_env) {
                                                is_seq_like = true;
                                                seq_adt_ty = Option::Some(rinner);
                                                if args.len() >= 1usize {
                                                    match &args[0usize] {
                                                        GenericArgTy::Type(e) => Option::Some(*e),
                                                        _ => Option::None,
                                                    }
                                                } else {
                                                    Option::None
                                                }
                                            } else {
                                                let mut ca: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                                                for ai in 0usize..args.len() {
                                                    ca.push(clone_generic_arg(&args[ai], 16u32));
                                                }
                                                adt_idx_lookup = Option::Some((*def, ca));
                                                Option::None
                                            }
                                        }
                                        _ => Option::None,
                                    },
                                    Option::None => Option::None,
                                }
                            }
                            _ => Option::None,
                        },
                        Option::None => Option::None,
                    };
                    if elem_opt.is_none() {
                        if let Option::Some((def, args)) = adt_idx_lookup {
                            if let Option::Some(ot) = self.lookup_index_output(def, ext_env) {
                                elem_opt = Option::Some(self.subst_ty(ot, args.as_slice()));
                            }
                        }
                    }
                    let is_range_idx = match ast.exprs.get(*index) {
                        Option::Some(ie) => match &ie.kind {
                            ExprKind::Range { .. } => true,
                            _ => false,
                        },
                        Option::None => false,
                    };
                    let base_is_infer = match self.arena.tys.get(rbt) {
                        Option::Some(t) => match &t.kind {
                            TyKind::Infer(_) => true,
                            _ => false,
                        },
                        Option::None => false,
                    };
                    let idx_is_unsuffixed_int = match ast.exprs.get(*index) {
                        Option::Some(ie) => match &ie.kind {
                            ExprKind::Lit(LitAst::Int { data, .. }) => data.suffix == IntSuffix::None,
                            _ => false,
                        },
                        Option::None => false,
                    };
                    let idx_exp_opt = if is_range_idx || (!is_seq_like && !(base_is_infer && idx_is_unsuffixed_int)) {
                        Option::None
                    } else if is_ghost {
                        Option::Some(self.alloc_prim(PrimTy::Nat))
                    } else {
                        Option::Some(self.alloc_prim(PrimTy::Int(IntTy::Usize)))
                    };
                    let _ = self.check_expr(
                        *index,
                        idx_exp_opt,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    if is_range_idx {
                        match seq_adt_ty {
                            Option::Some(st) => st,
                            Option::None => match elem_opt {
                                Option::Some(e) => self.alloc_ty(TyKind::Slice(e)),
                                Option::None => self.fresh_ty_var_safe(),
                            },
                        }
                    } else {
                        match elem_opt {
                            Option::Some(e) => e,
                            Option::None => self.fresh_ty_var_safe(),
                        }
                    }
                }
                ExprKind::Try(inner) => {
                    let op_ty = self.check_expr(
                        *inner,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    match self.decompose_try_shape(op_ty, ext_env) {
                        Option::Some(op_shape) => {
                            // Unify residuals structurally before invoking pure `decide_try_operator`
                            // so equal types allocated at distinct `TyId`s match while mismatched
                            // residuals (`Result<T, u8>` vs `Result<T, u16>`) are still strictly rejected.
                            let checked_shape = match enclosing.ret_try_shape {
                                Option::Some(ret_shape) => {
                                    if !(enclosing.is_closure && enclosing.ret_is_open_infer)
                                        && !enclosing.has_ghost_ret_parts
                                    {
                                        match self.unify(ret_shape.residual_ty, op_shape.residual_ty, expr.span) {
                                            Result::Ok(()) => TryShape {
                                                ok_ty: op_shape.ok_ty,
                                                residual_ty: ret_shape.residual_ty,
                                            },
                                            Result::Err(_) => op_shape,
                                        }
                                    } else {
                                        op_shape
                                    }
                                }
                                Option::None => op_shape,
                            };
                            let decision = decide_try_operator(checked_shape, enclosing);
                            let _ = table.try_decisions.insert(eid, decision);
                            match decision {
                                TryDecision::EarlyReturn { ok_ty, .. }
                                | TryDecision::PerformFail { ok_ty, .. } => ok_ty,
                                TryDecision::ErrTryGhostResult => {
                                    emit_type_diag(
                                        "try-ghost-result",
                                        DiagSeverity::Error,
                                        "`?` cannot early-return from a function returning both a `Try` type and `ghost` tuple results",
                                        Option::Some(expr.span),
                                        Option::Some("match explicitly on the `Try` value instead of using `?`"),
                                    );
                                    self.alloc_ty(TyKind::Error)
                                }
                                TryDecision::ErrOpenClosureRet => {
                                    emit_type_diag(
                                        "try-open-closure",
                                        DiagSeverity::Error,
                                        "`?` inside a closure requires a fixed return type before row inference",
                                        Option::Some(expr.span),
                                        Option::Some("annotate the closure with `-> T`"),
                                    );
                                    self.alloc_ty(TyKind::Error)
                                }
                                TryDecision::ErrResidualMismatch { .. } => {
                                    emit_type_diag(
                                        "try-residual-mismatch",
                                        DiagSeverity::Error,
                                        "residual error type of `?` does not match enclosing return type (no implicit `From` conversion)",
                                        Option::Some(expr.span),
                                        Option::Some("convert the error explicitly before applying `?`"),
                                    );
                                    self.alloc_ty(TyKind::Error)
                                }
                            }
                        }
                        Option::None => {
                            if enclosing.is_closure && enclosing.ret_is_open_infer {
                                let _ = table.try_decisions.insert(eid, TryDecision::ErrOpenClosureRet);
                                emit_type_diag(
                                    "try-open-closure",
                                    DiagSeverity::Error,
                                    "`?` inside a closure requires a fixed return type before row inference",
                                    Option::Some(expr.span),
                                    Option::Some("annotate the closure with `-> T`"),
                                );
                            }
                            self.fresh_ty_var_safe()
                        }
                    }
                }
                ExprKind::Unary { op, operand } => {
                    let ot = self.check_expr(
                        *operand,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    match op {
                        UnOp::Neg => {
                            if is_ghost {
                                match self.prim_of(ot) {
                                    Option::Some(p) => {
                                        if is_numeric_prim(p) {
                                            self.alloc_prim(PrimTy::GhostInt)
                                        } else {
                                            ot
                                        }
                                    }
                                    Option::None => ot,
                                }
                            } else {
                                ot
                            }
                        }
                        UnOp::Not => ot,
                        UnOp::Deref => match self.arena.tys.get(self.normalize_proj(ot, 16u32)) {
                            Option::Some(t) => match &t.kind {
                                TyKind::Ref { inner, .. } | TyKind::RawPtr { inner, .. } => *inner,
                                _ => self.fresh_ty_var_safe(),
                            },
                            Option::None => self.fresh_ty_var_safe(),
                        },
                        UnOp::Ref => self.alloc_ty(TyKind::Ref {
                            is_mut: false,
                            is_static: false,
                            fallback_lifetime: Option::None,
                            inner: ot,
                        }),
                        UnOp::RefMut => self.alloc_ty(TyKind::Ref {
                            is_mut: true,
                            is_static: false,
                            fallback_lifetime: Option::None,
                            inner: ot,
                        }),
                    }
                }
                ExprKind::Binary { op, lhs, rhs } => self.check_binary_expr(
                    *op,
                    *lhs,
                    *rhs,
                    is_ghost,
                    enclosing,
                    expr.span,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                ),
                ExprKind::Cast { expr: inner, .. } => {
                    let from_ty = self.check_expr(
                        *inner,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let to_prim = match res_map.expr_res.get(&eid) {
                        Option::Some(Resolution::PrimTy(p)) => prim_ty_name_to_prim(*p),
                        _ => Option::None,
                    };
                    match (self.prim_of(from_ty), to_prim) {
                        (Option::Some(fp), Option::Some(tp)) => {
                            match check_as_cast(fp, tp, is_ghost) {
                                CastCheck::Lossless => {}
                                CastCheck::GhostIntToNat => {
                                    self.ghost_wf_notes.push(GhostWfNote {
                                        expr: *inner,
                                        is_nat_nonneg: true,
                                        span: expr.span,
                                    });
                                }
                                CastCheck::Refused(CastFixit::NarrowOrTruncate) => {
                                    emit_type_diag(
                                        "narrowing-cast",
                                        DiagSeverity::Error,
                                        "`as` only performs lossless casts",
                                        Option::Some(expr.span),
                                        Option::Some("use `T::narrow(x)` or `T::truncate(x)`"),
                                    );
                                }
                                CastCheck::Refused(CastFixit::CastSigned) => {
                                    emit_type_diag(
                                        "sign-cast",
                                        DiagSeverity::Error,
                                        "`as` refuses same-width unsigned-to-signed casts",
                                        Option::Some(expr.span),
                                        Option::Some("use `x.cast_signed()`"),
                                    );
                                }
                                CastCheck::Refused(CastFixit::CastUnsigned) => {
                                    emit_type_diag(
                                        "sign-cast",
                                        DiagSeverity::Error,
                                        "`as` refuses same-width signed-to-unsigned casts",
                                        Option::Some(expr.span),
                                        Option::Some("use `x.cast_unsigned()`"),
                                    );
                                }
                                CastCheck::Refused(CastFixit::Incompatible) => {
                                    emit_type_diag(
                                        "invalid-cast",
                                        DiagSeverity::Error,
                                        "incompatible types in `as` cast",
                                        Option::Some(expr.span),
                                        Option::None,
                                    );
                                }
                            }
                            self.alloc_prim(tp)
                        }
                        (_, Option::Some(tp)) => self.alloc_prim(tp),
                        _ => self.fresh_ty_var_safe(),
                    }
                }
                ExprKind::Range { lo, hi, .. } => {
                    let lo_ty = match lo {
                        Option::Some(le) => Option::Some(self.check_expr(
                            *le,
                            Option::None,
                            is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        )),
                        Option::None => Option::None,
                    };
                    let hi_ty = match hi {
                        Option::Some(he) => Option::Some(self.check_expr(
                            *he,
                            if is_ghost { Option::None } else { lo_ty },
                            is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        )),
                        Option::None => Option::None,
                    };
                    let elem_ty = match (lo_ty, hi_ty) {
                        (Option::Some(lt), _) => self.normalize_proj(lt, 16u32),
                        (Option::None, Option::Some(ht)) => self.normalize_proj(ht, 16u32),
                        (Option::None, Option::None) => self.fresh_ty_var_safe(),
                    };
                    let _ = self.range_elem_tys.insert(eid, elem_ty);
                    self.fresh_ty_var_safe()
                }
                ExprKind::Return(val) => {
                    let ret_exp = if !enclosing.ret_is_open_infer {
                        self.current_exec_ret_ty
                    } else {
                        Option::None
                    };
                    match val {
                        Option::Some(ve) => {
                            let _ = self.check_expr(
                                *ve,
                                ret_exp,
                                is_ghost,
                                false,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                        }
                        Option::None => {}
                    }
                    self.alloc_prim(PrimTy::Never)
                }
                ExprKind::Break { value: val, .. } | ExprKind::Resume(val) => {
                    match val {
                        Option::Some(ve) => {
                            let _ = self.check_expr(
                                *ve,
                                Option::None,
                                is_ghost,
                                false,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                        }
                        Option::None => {}
                    }
                    self.alloc_prim(PrimTy::Never)
                }
                ExprKind::Continue { .. } => self.alloc_prim(PrimTy::Never),
                ExprKind::Closure { params, body, .. } => {
                    let mut p_tys: Vec<TyId> = Vec::with_capacity(params.len());
                    for i in 0usize..params.len() {
                        let pty = match params[i].ty {
                            Option::Some(tid) => {
                                let t = self.lower_type(tid, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                                if !is_ghost && !params[i].is_ghost {
                                    self.require_sized(t, params[i].span);
                                }
                                t
                            }
                            Option::None => self.fresh_ty_var_safe(),
                        };
                        self.check_pat(
                            params[i].pat,
                            pty,
                            is_ghost || params[i].is_ghost,
                            ast,
                            res_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                        p_tys.push(pty);
                    }
                    let expected_closure_ret: Option<TyId> = match expected {
                        Option::Some(et) => match self.arena.tys.get(self.normalize_proj(et, 16u32)) {
                            Option::Some(t) => match &t.kind {
                                TyKind::GhostFn { ret, .. } => Option::Some(*ret),
                                _ => Option::None,
                            },
                            Option::None => Option::None,
                        },
                        Option::None => Option::None,
                    };
                    let saved_ret_ty = self.current_exec_ret_ty;
                    let closure_ty = match body {
                        ClosureBody::TypedBlock { ret, row, clauses, body: bid } => {
                            let (exec_ret, has_ghost_parts) = self.lower_ret_type(
                                ret,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                limit - 1u32,
                            );
                            let try_shape = self.decompose_try_shape(exec_ret, ext_env);
                            let inner_ctx = EnclosingRetCtx {
                                is_closure: true,
                                ret_is_open_infer: false,
                                has_ghost_ret_parts: has_ghost_parts,
                                ret_try_shape: try_shape,
                                header_span: expr.span,
                            };
                            self.current_exec_ret_ty = Option::Some(exec_ret);
                            self.check_clauses(*clauses, inner_ctx, ast, res_map, param_index_map, const_param_map, ext_env, table, limit - 1u32);
                            let _ = self.check_block(
                                *bid,
                                Option::Some(exec_ret),
                                is_ghost,
                                inner_ctx,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            let eff_row = match row {
                                Option::Some(r) => self.lower_row(r, res_map),
                                Option::None => EffectRow::empty(),
                            };
                            if is_ghost {
                                self.alloc_ty(TyKind::GhostFn { params: p_tys, ret: exec_ret })
                            } else {
                                self.alloc_ty(TyKind::Closure {
                                    def: DefId::new(CrateId::LOCAL, eid.index()),
                                    args: Vec::new(),
                                    kind: ClosureKind::FnOnce,
                                    has_explicit_ret: true,
                                    row: eff_row,
                                })
                            }
                        }
                        ClosureBody::Expr(be) => {
                            let (ret_exp, is_open, try_shape) = match expected_closure_ret {
                                Option::Some(rt) => (Option::Some(rt), false, self.decompose_try_shape(rt, ext_env)),
                                Option::None => (Option::None, true, Option::None),
                            };
                            let inner_ctx = EnclosingRetCtx {
                                is_closure: true,
                                ret_is_open_infer: is_open,
                                has_ghost_ret_parts: false,
                                ret_try_shape: try_shape,
                                header_span: expr.span,
                            };
                            self.current_exec_ret_ty = ret_exp;
                            let body_ty = self.check_expr(
                                *be,
                                ret_exp,
                                is_ghost,
                                false,
                                inner_ctx,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            if is_ghost {
                                let g_ret = match ret_exp {
                                    Option::Some(rt) => rt,
                                    Option::None => body_ty,
                                };
                                self.alloc_ty(TyKind::GhostFn { params: p_tys, ret: g_ret })
                            } else {
                                self.alloc_ty(TyKind::Closure {
                                    def: DefId::new(CrateId::LOCAL, eid.index()),
                                    args: Vec::new(),
                                    kind: ClosureKind::FnOnce,
                                    has_explicit_ret: !is_open,
                                    row: EffectRow::empty(),
                                })
                            }
                        }
                        ClosureBody::Assign { lhs, rhs, .. } => {
                            let unit_ty = self.alloc_unit();
                            let inner_ctx = EnclosingRetCtx {
                                is_closure: true,
                                ret_is_open_infer: false,
                                has_ghost_ret_parts: false,
                                ret_try_shape: Option::None,
                                header_span: expr.span,
                            };
                            self.current_exec_ret_ty = Option::Some(unit_ty);
                            let lt = self.check_expr(
                                *lhs,
                                Option::None,
                                is_ghost,
                                false,
                                inner_ctx,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            let _ = self.check_expr(
                                *rhs,
                                Option::Some(lt),
                                is_ghost,
                                false,
                                inner_ctx,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            if is_ghost {
                                self.alloc_ty(TyKind::GhostFn { params: p_tys, ret: unit_ty })
                            } else {
                                self.alloc_ty(TyKind::Closure {
                                    def: DefId::new(CrateId::LOCAL, eid.index()),
                                    args: Vec::new(),
                                    kind: ClosureKind::FnMut,
                                    has_explicit_ret: false,
                                    row: EffectRow::empty(),
                                })
                            }
                        }
                    };
                    self.current_exec_ret_ty = saved_ret_ty;
                    closure_ty
                }
                ExprKind::Block(bid) => self.check_block(
                    *bid,
                    expected,
                    is_ghost,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                ),
                ExprKind::Labeled { body, .. } => self.check_expr(
                    *body,
                    expected,
                    is_ghost,
                    false,
                    enclosing,
                    ast,
                    res_map,
                    param_index_map,
                    const_param_map,
                    ext_env,
                    table,
                    limit - 1u32,
                ),
                ExprKind::If { cond, then_block, else_expr } => {
                    let bool_ty = self.alloc_prim(PrimTy::Bool);
                    let cond_exp = if is_ghost { Option::None } else { Option::Some(bool_ty) };
                    let _ = self.check_expr(
                        *cond,
                        cond_exp,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    match else_expr {
                        Option::Some(ee) => {
                            let tt = self.check_block(
                                *then_block,
                                expected,
                                is_ghost,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            match expected {
                                Option::Some(exp) => {
                                    let _ = self.check_expr(
                                        *ee,
                                        Option::Some(exp),
                                        is_ghost,
                                        false,
                                        enclosing,
                                        ast,
                                        res_map,
                                        param_index_map,
                                        const_param_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                    exp
                                }
                                Option::None => {
                                    if self.prim_of(tt) == Option::Some(PrimTy::Never) {
                                        self.check_expr(
                                            *ee,
                                            Option::None,
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        )
                                    } else if is_ghost && self.prim_of(tt) == Option::Some(PrimTy::Bool) {
                                        let et = self.check_expr(
                                            *ee,
                                            Option::None,
                                            true,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        if self.prim_of(et) == Option::Some(PrimTy::Prop) {
                                            et
                                        } else {
                                            self.coerce_or_unify(et, tt, true, *ee, expr.span);
                                            tt
                                        }
                                    } else {
                                        let _ = self.check_expr(
                                            *ee,
                                            Option::Some(tt),
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        tt
                                    }
                                }
                            }
                        }
                        Option::None => {
                            let unit_ty = self.alloc_unit();
                            let _ = self.check_block(
                                *then_block,
                                Option::Some(unit_ty),
                                is_ghost,
                                enclosing,
                                ast,
                                res_map,
                                param_index_map,
                                const_param_map,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                            unit_ty
                        }
                    }
                }
                ExprKind::CondLet { pat, scrutinee } => {
                    let st = self.check_expr(
                        *scrutinee,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    self.check_pat(*pat, st, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                    self.alloc_prim(PrimTy::Bool)
                }
                ExprKind::Match { scrutinee, arms } => {
                    let st = self.check_expr(
                        *scrutinee,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let mut arm_ty = match expected {
                        Option::Some(et) => et,
                        Option::None => self.fresh_ty_var_safe(),
                    };
                    let mut all_arms_diverge = arms.len() > 0u32;
                    for i in 0u32..arms.len() {
                        match ast.arms.get(arms.at(i)) {
                            Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                                self.check_pat(*pat, st, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                                match guard {
                                    Option::Some(ge) => {
                                        let bt = self.alloc_prim(PrimTy::Bool);
                                        let _ = self.check_expr(
                                            *ge,
                                            Option::Some(bt),
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                    }
                                    Option::None => {}
                                }
                                match body {
                                    ArmBody::Expr(be) => {
                                        let ghost_bool_open = is_ghost
                                            && expected.is_none()
                                            && self.prim_of(arm_ty) == Option::Some(PrimTy::Bool);
                                        let bt = self.check_expr(
                                            *be,
                                            if ghost_bool_open { Option::None } else { Option::Some(arm_ty) },
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        if self.prim_of(bt) != Option::Some(PrimTy::Never) {
                                            all_arms_diverge = false;
                                        }
                                        if ghost_bool_open {
                                            if self.prim_of(bt) == Option::Some(PrimTy::Prop) {
                                                arm_ty = bt;
                                            } else {
                                                self.coerce_or_unify(bt, arm_ty, true, *be, expr.span);
                                            }
                                        }
                                        arm_ty = self.normalize_proj(arm_ty, 16u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        all_arms_diverge = false;
                                        let lt = self.check_expr(
                                            *lhs,
                                            Option::None,
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        let _ = self.check_expr(
                                            *rhs,
                                            Option::Some(lt),
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        let u = self.alloc_unit();
                                        self.coerce_or_unify(u, arm_ty, is_ghost, eid, expr.span);
                                        arm_ty = self.normalize_proj(arm_ty, 16u32);
                                    }
                                }
                            }
                            _ => { all_arms_diverge = false; }
                        }
                    }
                    self.check_match_enum_exhaustiveness(st, *arms, expr.span, ast, res_map, ext_env, table);
                    if all_arms_diverge {
                        self.alloc_prim(PrimTy::Never)
                    } else {
                        arm_ty
                    }
                }
                ExprKind::Loop { clauses, body } => {
                    self.check_clauses(*clauses, enclosing, ast, res_map, param_index_map, const_param_map, ext_env, table, limit - 1u32);
                    let unit_ty = self.alloc_unit();
                    let _ = self.check_block(
                        *body,
                        Option::Some(unit_ty),
                        is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    match expected {
                        Option::Some(et) => et,
                        Option::None => unit_ty,
                    }
                }
                ExprKind::While { cond, clauses, body } => {
                    let bt = self.alloc_prim(PrimTy::Bool);
                    let _ = self.check_expr(
                        *cond,
                        Option::Some(bt),
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    self.check_clauses(*clauses, enclosing, ast, res_map, param_index_map, const_param_map, ext_env, table, limit - 1u32);
                    let unit_ty = self.alloc_unit();
                    let _ = self.check_block(
                        *body,
                        Option::Some(unit_ty),
                        is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    unit_ty
                }
                ExprKind::For { pat, iter_expr, clauses, body, .. } => {
                    let iter_ty = self.check_expr(
                        *iter_expr,
                        Option::None,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    let elem_ty = match self.range_elem_tys.get(iter_expr) {
                        Option::Some(et) => *et,
                        Option::None => {
                            let r_iter = self.resolve_ty(iter_ty);
                            let mut inferred_opt: Option<TyId> = Option::None;
                            if let Option::Some(node) = self.arena.tys.get(r_iter) {
                                match &node.kind {
                                    TyKind::Array { elem, .. } | TyKind::Slice(elem) => {
                                        inferred_opt = Option::Some(*elem);
                                    }
                                    TyKind::Ref { is_mut, inner, .. } => {
                                        let r_in = self.resolve_ty(*inner);
                                        if let Option::Some(inode) = self.arena.tys.get(r_in) {
                                            match &inode.kind {
                                                TyKind::Array { elem, .. } | TyKind::Slice(elem) => {
                                                    let el = *elem;
                                                    let im = *is_mut;
                                                    inferred_opt = Option::Some(self.arena.alloc(TyKind::Ref {
                                                        is_mut: im,
                                                        inner: el,
                                                        loan: LoanVarId::from_raw(0u32),
                                                    }));
                                                }
                                                _ => {}
                                            }
                                        }
                                    }
                                    TyKind::Adt { args, .. } => {
                                        for ai in 0usize..args.len() {
                                            if let GenericArgTy::Type(t0) = &args[ai] {
                                                inferred_opt = Option::Some(*t0);
                                                break;
                                            }
                                        }
                                    }
                                    _ => {}
                                }
                            }
                            match inferred_opt {
                                Option::Some(et) => et,
                                Option::None => self.fresh_ty_var_safe(),
                            }
                        }
                    };
                    self.check_pat(*pat, elem_ty, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                    self.check_clauses(*clauses, enclosing, ast, res_map, param_index_map, const_param_map, ext_env, table, limit - 1u32);
                    let unit_ty = self.alloc_unit();
                    let _ = self.check_block(
                        *body,
                        Option::Some(unit_ty),
                        is_ghost,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    unit_ty
                }
                ExprKind::Handle { scrutinee, invariants, arms } => {
                    let st = self.check_expr(
                        *scrutinee,
                        expected,
                        is_ghost,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    self.check_clauses(*invariants, enclosing, ast, res_map, param_index_map, const_param_map, ext_env, table, limit - 1u32);
                    for i in 0u32..arms.len() {
                        match ast.handler_arms.get(arms.at(i)) {
                            Option::Some(arm) => {
                                for p in 0usize..arm.params.len() {
                                    let pty = self.fresh_ty_var_safe();
                                    self.check_pat(arm.params[p], pty, is_ghost, ast, res_map, ext_env, table, limit - 1u32);
                                }
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        let _ = self.check_expr(
                                            *be,
                                            Option::Some(st),
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        let lt = self.check_expr(
                                            *lhs,
                                            Option::None,
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        let _ = self.check_expr(
                                            *rhs,
                                            Option::Some(lt),
                                            is_ghost,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    st
                }
                ExprKind::Quant { binders, body, .. } => {
                    let mut all_bounded = true;
                    for i in 0usize..binders.len() {
                        match &binders[i] {
                            QuantBinder::Bounded { pat, domain, .. } => {
                                let _ = self.check_expr(
                                    *domain,
                                    Option::None,
                                    true,
                                    false,
                                    enclosing,
                                    ast,
                                    res_map,
                                    param_index_map,
                                    const_param_map,
                                    ext_env,
                                    table,
                                    limit - 1u32,
                                );
                                let et = match self.range_elem_tys.get(domain) {
                                    Option::Some(t) => *t,
                                    Option::None => self.fresh_ty_var_safe(),
                                };
                                self.check_pat(*pat, et, true, ast, res_map, ext_env, table, limit - 1u32);
                            }
                            QuantBinder::Typed { pat, ty, .. } => {
                                all_bounded = false;
                                let bt = self.lower_type(*ty, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                                self.check_pat(*pat, bt, true, ast, res_map, ext_env, table, limit - 1u32);
                            }
                        }
                    }
                    let want_bool = all_bounded && match expected {
                        Option::Some(et) => self.prim_of(et) == Option::Some(PrimTy::Bool),
                        Option::None => false,
                    };
                    let body_exp = if want_bool {
                        Option::Some(self.alloc_prim(PrimTy::Bool))
                    } else if !all_bounded {
                        Option::Some(self.alloc_prim(PrimTy::Prop))
                    } else {
                        Option::None
                    };
                    let body_ty = self.check_block(
                        *body,
                        body_exp,
                        true,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    if all_bounded && self.prim_of(body_ty) != Option::Some(PrimTy::Prop) {
                        self.alloc_prim(PrimTy::Bool)
                    } else {
                        self.alloc_prim(PrimTy::Prop)
                    }
                }
                ExprKind::Calc { start, steps } => {
                    let st = self.check_expr(
                        *start,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                    for i in 0usize..steps.len() {
                        let _ = self.check_expr(
                            steps[i].rhs,
                            Option::Some(st),
                            true,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            param_index_map,
                            const_param_map,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                    }
                    self.alloc_ty(TyKind::Proof { prop_expr: eid })
                }
                ExprKind::Induction { arms, .. } => {
                    for i in 0u32..arms.len() {
                        match ast.ind_arms.get(arms.at(i)) {
                            Option::Some(arm) => {
                                for p in 0usize..arm.params.len() {
                                    let pty = self.fresh_ty_var_safe();
                                    self.check_pat(arm.params[p], pty, true, ast, res_map, ext_env, table, limit - 1u32);
                                }
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        let _ = self.check_expr(
                                            *be,
                                            Option::None,
                                            true,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        let _ = self.check_expr(
                                            *lhs,
                                            Option::None,
                                            true,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                        let _ = self.check_expr(
                                            *rhs,
                                            Option::None,
                                            true,
                                            false,
                                            enclosing,
                                            ast,
                                            res_map,
                                            param_index_map,
                                            const_param_map,
                                            ext_env,
                                            table,
                                            limit - 1u32,
                                        );
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    self.alloc_ty(TyKind::Proof { prop_expr: eid })
                }
                ExprKind::Quote { .. } | ExprKind::ByExpr(_) => {
                    match expected {
                        Option::Some(et) => et,
                        Option::None => self.fresh_ty_var_safe(),
                    }
                }
            },
        };

        let sp = match ast.exprs.get(eid) {
            Option::Some(e) => e.span,
            Option::None => Span::DUMMY,
        };
        match expected {
            Option::Some(exp) => {
                self.coerce_or_unify(synth, exp, is_ghost, eid, sp);
            }
            Option::None => {}
        }
        let final_ty = self.normalize_proj(synth, 16u32);
        let _ = table.expr_tys.insert(eid, final_ty);
        final_ty
    }

    fn check_clauses(
        &mut self,
        clauses: IdRange<crate::parse::Clause>,
        enclosing: EnclosingRetCtx,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        for i in 0u32..clauses.len() {
            match ast.clauses.get(clauses.at(i)) {
                Option::Some(cl) => {
                    let _ = self.check_expr(
                        cl.expr,
                        Option::None,
                        true,
                        false,
                        enclosing,
                        ast,
                        res_map,
                        param_index_map,
                        const_param_map,
                        ext_env,
                        table,
                        limit - 1u32,
                    );
                }
                Option::None => {}
            }
        }
    }

    fn lower_ret_type(
        &mut self,
        ret: &RetTypeAst,
        ast: &AstArena,
        res_map: &ResolveMap,
        param_index_map: &HashMap<DefId, u32>,
        const_param_map: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
        limit: u32,
    ) -> (TyId, bool) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return (self.alloc_unit(), false);
        }
        match ret {
            RetTypeAst::Unnamed(tid) => {
                let t = self.lower_type(*tid, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                (t, false)
            }
            RetTypeAst::Named(parts, _) => {
                let mut exec_parts: Vec<TyId> = Vec::new();
                let mut has_ghost = false;
                for i in 0usize..parts.len() {
                    let pt = self.lower_type(parts[i].ty, ast, res_map, param_index_map, const_param_map, ext_env, limit - 1u32);
                    if parts[i].is_ghost {
                        has_ghost = true;
                    } else {
                        exec_parts.push(pt);
                    }
                }
                let exec_ty = if exec_parts.len() == 0usize {
                    self.alloc_unit()
                } else if exec_parts.len() == 1usize {
                    exec_parts[0usize]
                } else {
                    self.alloc_ty(TyKind::Tuple(exec_parts))
                };
                (exec_ty, has_ghost)
            }
        }
    }

    fn decl_ident_def(&self, ident: DeclIdent) -> Option<DefId> {
        match ident {
            DeclIdent::Ident(sp) => match self.span_to_def.get(&(sp.file.index(), sp.lo, sp.hi)) {
                Option::Some(d) => Option::Some(*d),
                Option::None => Option::None,
            },
            DeclIdent::Splice(_) => Option::None,
        }
    }

    fn collect_generic_param_is_const(generics: &[GenericParamAst]) -> Vec<bool> with Alloc {
        let mut out: Vec<bool> = Vec::new();
        for i in 0usize..generics.len() {
            match &generics[i] {
                GenericParamAst::Type { .. } => out.push(false),
                GenericParamAst::Const { .. } => out.push(true),
                _ => {}
            }
        }
        out
    }

    fn count_type_params(generics: &[GenericParamAst]) -> usize {
        let mut n = 0usize;
        for i in 0usize..generics.len() {
            if let GenericParamAst::Type { .. } = &generics[i] {
                n += 1usize;
            }
        }
        n
    }

    fn apply_relaxed_bound(implicit: &mut ImplicitBounds, tp: &TypePathAst) {
        // Closed two-element set of relaxed implicit bounds in v2:
        // `?Sized` (5 bytes) relaxes `Sized`; `?Discard` (7 bytes) relaxes `Discard`.
        let mut is_discard = false;
        if tp.segs.len() > 0usize {
            let last = tp.segs.len() - 1usize;
            if let PathSegKind::Ident(sp) = tp.segs[last].kind {
                if sp.hi >= sp.lo && (sp.hi - sp.lo) == 7u32 {
                    is_discard = true;
                }
            }
        }
        if is_discard {
            implicit.discard = false;
        } else {
            implicit.sized = false;
        }
    }

    fn collect_generic_param_kinds(generics: &[GenericParamAst]) -> Option<Vec<u8>> with Alloc {
        let mut has_non_type = false;
        for i in 0usize..generics.len() {
            match &generics[i] {
                GenericParamAst::Type { .. } => {}
                _ => { has_non_type = true; }
            }
        }
        if !has_non_type {
            return Option::None;
        }
        let mut out: Vec<u8> = Vec::with_capacity(generics.len());
        for i in 0usize..generics.len() {
            match &generics[i] {
                GenericParamAst::Type { .. } => out.push(0u8),
                GenericParamAst::Const { .. } => out.push(1u8),
                GenericParamAst::Effect { .. } => out.push(2u8),
                GenericParamAst::Label(_) => out.push(3u8),
                GenericParamAst::Splice(_) => out.push(4u8),
            }
        }
        Option::Some(out)
    }

    fn record_fn_param_kinds(&mut self, def: DefId, generics: &[GenericParamAst]) with Alloc {
        if let Option::Some(ks) = TypeChecker::collect_generic_param_kinds(generics) {
            if !self.fn_param_kinds.contains_key(&def) {
                self.fn_param_kind_keys.push(def);
            }
            let _ = self.fn_param_kinds.insert(def, ks);
        }
    }

    fn setup_generic_bounds_with_parent(
        &mut self,
        parent_generics: Option<&[GenericParamAst]>,
        generics: &[GenericParamAst],
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
    ) -> (HashMap<DefId, u32>, HashMap<DefId, u32>) with Alloc {
        self.param_bounds = HashMap::new();
        self.param_assoc_eq_bounds = HashMap::new();
        self.current_param_trait_names = HashMap::new();
        self.const_param_tys = HashMap::new();
        let mut param_map: HashMap<DefId, u32> = HashMap::new();
        let mut param_name_map: HashMap<String, u32> = HashMap::new();
        let mut const_map: HashMap<DefId, u32> = HashMap::new();
        let mut type_idx = 0u32;
        let mut const_idx = 0u32;
        if let Option::Some(pgs) = parent_generics {
            for i in 0usize..pgs.len() {
                match &pgs[i] {
                    GenericParamAst::Type { name, bounds, span, .. } => {
                        let mut implicit = ImplicitBounds::TYPE_PARAM;
                        let mut p_tnames: Vec<String> = Vec::new();
                        for j in 0usize..bounds.len() {
                            match &bounds[j] {
                                BoundAst::Relaxed(tp, _) => {
                                    TypeChecker::apply_relaxed_bound(&mut implicit, tp);
                                }
                                BoundAst::Trait { path, .. } => {
                                    if path.segs.len() > 0usize {
                                        if let PathSegKind::Ident(bsp) = path.segs[path.segs.len() - 1usize].kind {
                                            let tn = self.span_ident(bsp);
                                            if !tn.is_empty() {
                                                p_tnames.push(tn);
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        if p_tnames.len() > 0usize {
                            let _ = self.current_param_trait_names.insert(type_idx, p_tnames);
                        }
                        let _ = self.param_bounds.insert(type_idx, implicit);
                        if let Option::Some(did) = self.span_to_def.get(&(span.file.index(), span.lo, span.hi)) {
                            let _ = param_map.insert(*did, type_idx);
                        }
                        let pname = self.span_ident(*name);
                        if !pname.is_empty() {
                            let _ = param_name_map.insert(pname, type_idx);
                        }
                        type_idx = type_idx.wrapping_add(1u32);
                    }
                    GenericParamAst::Const { span, ty, .. } => {
                        if let Option::Some(did) = self.span_to_def.get(&(span.file.index(), span.lo, span.hi)) {
                            let d = *did;
                            let _ = const_map.insert(d, const_idx);
                            let ct = self.lower_type(*ty, ast, res_map, &param_map, &const_map, ext_env, 16u32);
                            let _ = self.const_param_tys.insert(d, ct);
                        }
                        const_idx = const_idx.wrapping_add(1u32);
                    }
                    _ => {}
                }
            }
        }
        for i in 0usize..generics.len() {
            match &generics[i] {
                GenericParamAst::Type { name, bounds, span, .. } => {
                    let mut implicit = ImplicitBounds::TYPE_PARAM;
                    let mut p_tnames: Vec<String> = Vec::new();
                    for j in 0usize..bounds.len() {
                        match &bounds[j] {
                            BoundAst::Relaxed(tp, _) => {
                                TypeChecker::apply_relaxed_bound(&mut implicit, tp);
                            }
                            BoundAst::Trait { path, .. } => {
                                if path.segs.len() > 0usize {
                                    if let PathSegKind::Ident(bsp) = path.segs[path.segs.len() - 1usize].kind {
                                        let tn = self.span_ident(bsp);
                                        if !tn.is_empty() {
                                            p_tnames.push(tn);
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    if p_tnames.len() > 0usize {
                        let _ = self.current_param_trait_names.insert(type_idx, p_tnames);
                    }
                    let _ = self.param_bounds.insert(type_idx, implicit);
                    if let Option::Some(did) = self.span_to_def.get(&(span.file.index(), span.lo, span.hi)) {
                        let _ = param_map.insert(*did, type_idx);
                    }
                    let pname = self.span_ident(*name);
                    if !pname.is_empty() {
                        let _ = param_name_map.insert(pname, type_idx);
                    }
                    type_idx = type_idx.wrapping_add(1u32);
                }
                GenericParamAst::Const { span, ty, .. } => {
                    if let Option::Some(did) = self.span_to_def.get(&(span.file.index(), span.lo, span.hi)) {
                        let d = *did;
                        let _ = const_map.insert(d, const_idx);
                        let ct = self.lower_type(*ty, ast, res_map, &param_map, &const_map, ext_env, 16u32);
                        let _ = self.const_param_tys.insert(d, ct);
                    }
                    const_idx = const_idx.wrapping_add(1u32);
                }
                _ => {}
            }
        }
        // Second pass over generic param bounds to collect associated-type equality constraints
        // (e.g. `I: Iterator<Item = &T>`, `U: IntoIter<Item = Self::Item>`).
        let mut b_idx = 0u32;
        if let Option::Some(pgs) = parent_generics {
            for i in 0usize..pgs.len() {
                if let GenericParamAst::Type { bounds, .. } = &pgs[i] {
                    self.collect_assoc_eq_from_bounds(
                        b_idx,
                        bounds.as_slice(),
                        ast,
                        res_map,
                        &param_map,
                        &param_name_map,
                        &const_map,
                        ext_env,
                    );
                    b_idx = b_idx.wrapping_add(1u32);
                }
            }
        }
        for i in 0usize..generics.len() {
            if let GenericParamAst::Type { bounds, .. } = &generics[i] {
                self.collect_assoc_eq_from_bounds(
                    b_idx,
                    bounds.as_slice(),
                    ast,
                    res_map,
                    &param_map,
                    &param_name_map,
                    &const_map,
                    ext_env,
                );
                b_idx = b_idx.wrapping_add(1u32);
            }
        }
        (param_map, const_map)
    }

    fn record_fn_sig(table: &mut TypeTable, def: DefId, sig: FnSigTy) with Alloc {
        if !table.fn_sigs.contains_key(&def) {
            table.fn_sig_keys.push(def);
        }
        let _ = table.fn_sigs.insert(def, sig);
    }

    fn compute_self_param_ty(&mut self, f: &FnItem) -> Option<TyId> with Alloc {
        match (f.params.self_param, self.current_self_ty) {
            (Option::Some(sp), Option::Some(st)) => {
                if sp.is_ref {
                    Option::Some(self.alloc_ty(TyKind::Ref {
                        is_mut: sp.is_mut,
                        is_static: sp.label.is_some(),
                        fallback_lifetime: Option::None,
                        inner: st,
                    }))
                } else {
                    Option::Some(st)
                }
            }
            _ => Option::None,
        }
    }

    /// Pass 1a: Pre-collects all `ItemKind::TypeAlias` declarations across files and inline `mod`s
    /// so earlier items in the same file group always see expanded aliases.
    fn collect_item_type_aliases(
        &mut self,
        iid: ItemId,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match ast.items.get(iid) {
            Option::None => {}
            Option::Some(it) => match &it.kind {
                ItemKind::TypeAlias(ta) => {
                    if let Option::Some(aliased_tid) = ta.aliased {
                        let def_id = match res_map.def_for_item(iid) {
                            Option::Some(d) => d,
                            Option::None => DefId::new(CrateId::LOCAL, iid.index()),
                        };
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            ta.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let aliased = self.lower_type(aliased_tid, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                        let pcount = TypeChecker::count_type_params(ta.generics.as_slice());
                        if !self.type_aliases.contains_key(&def_id) {
                            self.type_alias_keys.push(def_id);
                        }
                        let _ = self.type_aliases.insert(def_id, TypeAliasSig { def: def_id, param_count: pcount, aliased });
                    }
                }
                ItemKind::Mod(m) => {
                    if let Option::Some(ib) = &m.inline_body {
                        for i in 0u32..ib.items.len() {
                            self.collect_item_type_aliases(ib.items.at(i), ast, res_map, ext_env, limit - 1u32);
                        }
                    }
                }
                _ => {}
            },
        }
    }

    fn setup_trait_header_context(
        &mut self,
        tr: &TraitItem,
        record_exports: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
    ) with Alloc {
        self.current_trait_assoc_defs.clear();
        self.current_trait_supertrait_names.clear();
        self.self_assoc_eq_bounds.clear();
        let tname = self.decl_ident_name(tr.name);
        for mi in 0usize..tr.members.len() {
            if let TraitMemberKind::AssocType { name, .. } = &tr.members[mi].kind {
                if let Option::Some(ad) = self.decl_ident_def(*name) {
                    let aname = self.decl_ident_name(*name);
                    if !aname.is_empty() {
                        let _ = self.current_trait_assoc_defs.insert(aname.clone(), ad);
                        if record_exports && !tname.is_empty() {
                            let tkey = (tname.clone(), aname);
                            if !self.trait_name_assoc.contains_key(&tkey) {
                                self.trait_name_assoc_keys.push((tkey.0.clone(), tkey.1.clone()));
                            }
                            let _ = self.trait_name_assoc.insert(tkey, ad);
                        }
                    }
                }
            }
        }
        for si in 0usize..tr.supertraits.len() {
            if let BoundAst::Trait { path, .. } = &tr.supertraits[si] {
                if path.segs.len() > 0usize {
                    if let PathSegKind::Ident(sp) = path.segs[path.segs.len() - 1usize].kind {
                        let st_name = self.span_ident(sp);
                        if !st_name.is_empty() {
                            self.current_trait_supertrait_names.push(st_name);
                        }
                    }
                }
            }
        }
        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
            Option::None,
            tr.generics.as_slice(),
            ast,
            res_map,
            ext_env,
        );
        let mut pname_map: HashMap<String, u32> = HashMap::new();
        let mut ti: u32 = 0u32;
        for gi in 0usize..tr.generics.len() {
            if let GenericParamAst::Type { name, .. } = &tr.generics[gi] {
                let nm = self.span_ident(*name);
                if !nm.is_empty() {
                    let _ = pname_map.insert(nm, ti);
                }
                ti = ti.wrapping_add(1u32);
            }
        }
        self.collect_assoc_eq_from_bounds(
            u32::MAX,
            tr.supertraits.as_slice(),
            ast,
            res_map,
            &pmap,
            &pname_map,
            &cmap,
            ext_env,
        );
        if record_exports {
            for mi in 0usize..tr.members.len() {
                if let TraitMemberKind::AssocType { name, bounds, .. } = &tr.members[mi].kind {
                    if let Option::Some(ad) = self.decl_ident_def(*name) {
                        for bi in 0usize..bounds.len() {
                            if let BoundAst::Trait { path, .. } = &bounds[bi] {
                                for psi in 0usize..path.segs.len() {
                                    if let Option::Some(gargs) = &path.segs[psi].args {
                                        for gi in 0usize..gargs.len() {
                                            if let GenericArgAst::Assoc { name: bname, rhs, .. } = &gargs[gi] {
                                                if rhs.len() == 1usize {
                                                    let bn = self.span_ident(*bname);
                                                    if !bn.is_empty() {
                                                        if let Option::Some(rhs_ty) = self.lower_bound_assoc_ty(
                                                            rhs[0usize],
                                                            ast,
                                                            res_map,
                                                            &pmap,
                                                            &pname_map,
                                                            &cmap,
                                                            ext_env,
                                                            16u32,
                                                        ) {
                                                            let bkey = (ad, bn.clone());
                                                            if !self.assoc_ty_bound_eq.contains_key(&bkey) {
                                                                self.assoc_ty_bound_eq_keys.push((ad, bn));
                                                            }
                                                            let _ = self.assoc_ty_bound_eq.insert(bkey, rhs_ty);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn collect_item_decl(
        &mut self,
        iid: ItemId,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match ast.items.get(iid) {
            Option::None => {}
            Option::Some(it) => {
                let def_id = match res_map.def_for_item(iid) {
                    Option::Some(d) => d,
                    Option::None => DefId::new(CrateId::LOCAL, iid.index()),
                };
                let is_ghost = it.mods.ghost_span.is_some();
                let is_linear = it.mods.linear_span.is_some();
                if is_linear {
                    self.mark_linear_def(def_id);
                }
                if is_ghost {
                    self.mark_ghost_def(def_id);
                    self.mark_copy_def(def_id);
                }
                // Record `#[derive(...)]` `Copy` marker on structs/enums via `#[lang("copy")]`.
                for ai in 0u32..it.meta.attrs.len() {
                    let aid = it.meta.attrs.at(ai);
                    if let Option::Some(a) = ast.attrs.get(aid) {
                        if let Option::Some(args) = &a.args {
                            for gi in 0usize..args.len() {
                                match &args[gi] {
                                    AttrArgAst::Pos(eid) => {
                                        let mut matched_copy = false;
                                        if let Option::Some(Resolution::Def(_, d)) = res_map.expr_res.get(eid) {
                                            if self.is_lang_def("copy", *d, ext_env) {
                                                matched_copy = true;
                                            } else if let Option::Some(copy_d) = self.copy_trait_def {
                                                if *d == copy_d {
                                                    matched_copy = true;
                                                }
                                            }
                                        }
                                        if !matched_copy {
                                            if let Option::Some(ae) = ast.exprs.get(*eid) {
                                                if let ExprKind::Path(tp) = &ae.kind {
                                                    if tp.segs.len() > 0usize {
                                                        if let PathSegKind::Ident(sp) = tp.segs[tp.segs.len() - 1usize].kind {
                                                            let aname = self.span_ident(sp);
                                                            if !aname.is_empty() {
                                                                let ckey = String::from_str("copy");
                                                                if let Option::Some(ds) = self.local_lang_defs.get(&ckey) {
                                                                    for di in 0usize..ds.len() {
                                                                        if let Option::Some(nm) = self.def_names.get(&ds[di]) {
                                                                            if nm.as_str() == aname.as_str() { matched_copy = true; }
                                                                        }
                                                                    }
                                                                }
                                                                if !matched_copy {
                                                                    if let Option::Some(ds) = ext_env.lang_defs.get(&ckey) {
                                                                        for di in 0usize..ds.len() {
                                                                            if let Option::Some(nm) = ext_env.def_names.get(&ds[di]) {
                                                                                if nm.as_str() == aname.as_str() { matched_copy = true; }
                                                                            }
                                                                        }
                                                                    }
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                        if matched_copy {
                                            self.mark_copy_def(def_id);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                match &it.kind {
                    ItemKind::TypeAlias(ta) => {
                        if let Option::Some(aliased_tid) = ta.aliased {
                            let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                                Option::None,
                                ta.generics.as_slice(),
                                ast,
                                res_map,
                                ext_env,
                            );
                            let aliased = self.lower_type(aliased_tid, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                            let pcount = TypeChecker::count_type_params(ta.generics.as_slice());
                            if !self.type_aliases.contains_key(&def_id) {
                                self.type_alias_keys.push(def_id);
                            }
                            let _ = self.type_aliases.insert(def_id, TypeAliasSig { def: def_id, param_count: pcount, aliased });
                        }
                    }
                    ItemKind::Const(c) => {
                        let pmap: HashMap<DefId, u32> = HashMap::new();
                        let cmap: HashMap<DefId, u32> = HashMap::new();
                        let ct = self.lower_type(c.ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                        if !self.const_tys.contains_key(&def_id) {
                            self.const_ty_keys.push(def_id);
                        }
                        let _ = self.const_tys.insert(def_id, ct);
                        let cv = self.eval_const_expr(c.value, ast, res_map, &cmap, ext_env);
                        match cv {
                            ConstVal::U64(_) | ConstVal::I64(_) | ConstVal::Bool(_) => {
                                if !self.const_vals.contains_key(&def_id) {
                                    self.const_val_keys.push(def_id);
                                }
                                let _ = self.const_vals.insert(def_id, cv);
                            }
                            _ => {}
                        }
                    }
                    ItemKind::Struct(s) => {
                        let pcount = TypeChecker::count_type_params(s.generics.as_slice());
                        if !self.adt_arity.contains_key(&def_id) {
                            self.adt_arity_keys.push(def_id);
                        }
                        let _ = self.adt_arity.insert(def_id, pcount);
                        let pflags = TypeChecker::collect_generic_param_is_const(s.generics.as_slice());
                        if pflags.len() > 0usize {
                            let _ = self.adt_param_is_const.insert(def_id, pflags);
                        }
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            s.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let mut f_tys: Vec<TyId> = Vec::new();
                        let mut tuple_f_tys: Vec<TyId> = Vec::new();
                        let mut is_tuple_struct = false;
                        match &s.body {
                            StructBodyAst::Record(fs) => {
                                for i in 0usize..fs.len() {
                                    match &fs[i] {
                                        FieldDeclAst::Field { is_ghost: fg, name, ty, .. } => {
                                            let lt = self.lower_type(*ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                                            let fname = self.decl_ident_name(*name);
                                            if !fname.is_empty() {
                                                let fk = (def_id, fname.clone());
                                                if !self.adt_named_fields.contains_key(&fk) {
                                                    self.adt_named_field_keys.push((def_id, fname));
                                                }
                                                let _ = self.adt_named_fields.insert(fk, lt);
                                            }
                                            if !(*fg) {
                                                f_tys.push(lt);
                                            }
                                        }
                                        FieldDeclAst::Splice(_) => {}
                                    }
                                }
                            }
                            StructBodyAst::Tuple(fs) => {
                                is_tuple_struct = true;
                                for i in 0usize..fs.len() {
                                    let lt = self.lower_type(fs[i].ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                                    tuple_f_tys.push(lt);
                                    if !fs[i].is_ghost {
                                        f_tys.push(lt);
                                    }
                                }
                            }
                            StructBodyAst::Unit => {}
                        }
                        if !self.adt_fields.contains_key(&def_id) {
                            self.adt_field_keys.push(def_id);
                        }
                        let _ = self.adt_fields.insert(def_id, f_tys);
                        if is_tuple_struct {
                            if !self.struct_tuple_fields.contains_key(&def_id) {
                                self.struct_tuple_field_keys.push(def_id);
                            }
                            let _ = self.struct_tuple_fields.insert(def_id, tuple_f_tys);
                        }
                    }
                    ItemKind::Enum(en) => {
                        let pcount = TypeChecker::count_type_params(en.generics.as_slice());
                        if !self.adt_arity.contains_key(&def_id) {
                            self.adt_arity_keys.push(def_id);
                        }
                        let _ = self.adt_arity.insert(def_id, pcount);
                        let pflags = TypeChecker::collect_generic_param_is_const(en.generics.as_slice());
                        if pflags.len() > 0usize {
                            let _ = self.adt_param_is_const.insert(def_id, pflags);
                        }
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            en.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let mut all_fields: Vec<TyId> = Vec::new();
                        let mut var_defs: Vec<DefId> = Vec::new();
                        for vi in 0usize..en.variants.len() {
                            let vdef = match self.decl_ident_def(en.variants[vi].name) {
                                Option::Some(d) => d,
                                Option::None => DefId::new(def_id.krate, def_id.index.wrapping_add(u32::truncate(vi + 1usize))),
                            };
                            let mut vt_fields: Vec<TyId> = Vec::new();
                            let mut is_tuple_var = false;
                            match &en.variants[vi].body {
                                StructBodyAst::Record(fs) => {
                                    for i in 0usize..fs.len() {
                                        match &fs[i] {
                                            FieldDeclAst::Field { is_ghost: fg, name, ty, .. } => {
                                                let lt = self.lower_type(*ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                                                let fname = self.decl_ident_name(*name);
                                                if !fname.is_empty() {
                                                    let fk = (vdef, fname.clone());
                                                    if !self.adt_named_fields.contains_key(&fk) {
                                                        self.adt_named_field_keys.push((vdef, fname));
                                                    }
                                                    let _ = self.adt_named_fields.insert(fk, lt);
                                                }
                                                if !(*fg) {
                                                    all_fields.push(lt);
                                                }
                                            }
                                            FieldDeclAst::Splice(_) => {}
                                        }
                                    }
                                }
                                StructBodyAst::Tuple(fs) => {
                                    is_tuple_var = true;
                                    for i in 0usize..fs.len() {
                                        let lt = self.lower_type(fs[i].ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                                        vt_fields.push(lt);
                                        if !fs[i].is_ghost {
                                            all_fields.push(lt);
                                        }
                                    }
                                }
                                StructBodyAst::Unit => {}
                            }
                            var_defs.push(vdef);
                            if !self.variant_parent.contains_key(&vdef) {
                                self.variant_parent_keys.push(vdef);
                            }
                            let _ = self.variant_parent.insert(vdef, def_id);
                            if is_tuple_var {
                                if !self.variant_tuple_fields.contains_key(&vdef) {
                                    self.variant_tuple_field_keys.push(vdef);
                                }
                                let _ = self.variant_tuple_fields.insert(vdef, vt_fields);
                            }
                        }
                        if !self.adt_fields.contains_key(&def_id) {
                            self.adt_field_keys.push(def_id);
                        }
                        let _ = self.adt_fields.insert(def_id, all_fields);
                        if !self.enum_variants.contains_key(&def_id) {
                            self.enum_variant_keys.push(def_id);
                        }
                        let _ = self.enum_variants.insert(def_id, var_defs);
                    }
                    ItemKind::Fn(f) => {
                        self.record_fn_param_kinds(def_id, f.generics.as_slice());
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            f.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let sig = self.build_fn_sig(def_id, f, is_ghost, false, ast, res_map, &pmap, &cmap, ext_env);
                        TypeChecker::record_fn_sig(table, def_id, sig);
                    }
                    ItemKind::Law(l) => {
                        self.record_fn_param_kinds(def_id, l.generics.as_slice());
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            l.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let mut param_tys: Vec<TyId> = Vec::with_capacity(l.params.params.len());
                        let mut param_is_ghost: Vec<bool> = Vec::with_capacity(l.params.params.len());
                        for i in 0usize..l.params.params.len() {
                            param_tys.push(self.lower_type(l.params.params[i].ty, ast, res_map, &pmap, &cmap, ext_env, 32u32));
                            param_is_ghost.push(true);
                        }
                        let ret_ty = self.alloc_prim(PrimTy::Prop);
                        let row = match &l.row {
                            Option::Some(r) => self.lower_row(r, res_map),
                            Option::None => EffectRow::empty(),
                        };
                        TypeChecker::record_fn_sig(
                            table,
                            def_id,
                            FnSigTy {
                                def: def_id,
                                param_tys,
                                param_is_ghost,
                                exec_ret_ty: ret_ty,
                                ghost_ret_tys: Vec::new(),
                                effect_row: row,
                                has_self_ref: false,
                                has_self_mut_ref: false,
                                self_param_ty: Option::None,
                                is_ghost_fn: true,
                                is_law: true,
                            },
                        );
                    }
                    ItemKind::Trait(tr) => {
                        let saved_self = self.current_self_ty;
                        let trait_self = self.alloc_ty(TyKind::Param { index: u32::MAX, span: it.span });
                        self.current_self_ty = Option::Some(trait_self);
                        self.setup_trait_header_context(tr, true, ast, res_map, ext_env);
                        for mi in 0usize..tr.members.len() {
                            if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                                if let Option::Some(md) = self.decl_ident_def(f.name) {
                                    self.record_fn_param_kinds(md, f.generics.as_slice());
                                    let (mpmap, mcmap) = self.setup_generic_bounds_with_parent(
                                        Option::Some(tr.generics.as_slice()),
                                        f.generics.as_slice(),
                                        ast,
                                        res_map,
                                        ext_env,
                                    );
                                    let mg = is_ghost || tr.members[mi].mods.ghost_span.is_some();
                                    let sig = self.build_fn_sig(md, f, mg, false, ast, res_map, &mpmap, &mcmap, ext_env);
                                    TypeChecker::record_fn_sig(table, md, sig);
                                    if let Option::Some(mname) = self.def_names.get(&md) {
                                        let key = (def_id, mname.clone());
                                        if let Option::Some(sref) = table.fn_sigs.get(&md) {
                                            let mut p_copy: Vec<TyId> = Vec::with_capacity(sref.param_tys.len());
                                            for pi in 0usize..sref.param_tys.len() { p_copy.push(sref.param_tys[pi]); }
                                            let mut pg_copy: Vec<bool> = Vec::with_capacity(sref.param_is_ghost.len());
                                            for pi in 0usize..sref.param_is_ghost.len() { pg_copy.push(sref.param_is_ghost[pi]); }
                                            let mut gr_copy: Vec<TyId> = Vec::with_capacity(sref.ghost_ret_tys.len());
                                            for pi in 0usize..sref.ghost_ret_tys.len() { gr_copy.push(sref.ghost_ret_tys[pi]); }
                                            let sig_dup = FnSigTy {
                                                def: sref.def,
                                                param_tys: p_copy,
                                                param_is_ghost: pg_copy,
                                                exec_ret_ty: sref.exec_ret_ty,
                                                ghost_ret_tys: gr_copy,
                                                effect_row: sref.effect_row.clone_row(),
                                                has_self_ref: sref.has_self_ref,
                                                has_self_mut_ref: sref.has_self_mut_ref,
                                                self_param_ty: sref.self_param_ty,
                                                is_ghost_fn: sref.is_ghost_fn,
                                                is_law: sref.is_law,
                                            };
                                            if !table.trait_methods.contains_key(&key) {
                                                table.trait_method_keys.push((def_id, mname.clone()));
                                            }
                                            let _ = table.trait_methods.insert(key, sig_dup);
                                            self.record_local_trait_method_name(mname.clone(), def_id);
                                        }
                                    }
                                }
                            }
                        }
                        self.current_trait_assoc_defs.clear();
                        self.current_trait_supertrait_names.clear();
                        self.self_assoc_eq_bounds.clear();
                        self.current_self_ty = saved_self;
                    }
                    ItemKind::Effect(ef) => {
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            ef.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        for mi in 0usize..ef.members.len() {
                            match &ef.members[mi].kind {
                                EffectMemberKind::Op(op) => {
                                    if let Option::Some(od) = self.decl_ident_def(op.name) {
                                        let mut param_tys: Vec<TyId> = Vec::with_capacity(op.params.params.len());
                                        let mut param_is_ghost: Vec<bool> = Vec::with_capacity(op.params.params.len());
                                        for pi in 0usize..op.params.params.len() {
                                            param_tys.push(self.lower_type(op.params.params[pi].ty, ast, res_map, &pmap, &cmap, ext_env, 32u32));
                                            param_is_ghost.push(op.params.params[pi].is_ghost);
                                        }
                                        let (exec_ret_ty, _) = match &op.ret {
                                            Option::Some(r) => self.lower_ret_type(r, ast, res_map, &pmap, &cmap, ext_env, 32u32),
                                            Option::None => (self.alloc_unit(), false),
                                        };
                                        let op_name = self.decl_ident_name(op.name);
                                        let mut p_copy: Vec<TyId> = Vec::with_capacity(param_tys.len());
                                        for pi in 0usize..param_tys.len() { p_copy.push(param_tys[pi]); }
                                        let mut pg_copy: Vec<bool> = Vec::with_capacity(param_is_ghost.len());
                                        for pi in 0usize..param_is_ghost.len() { pg_copy.push(param_is_ghost[pi]); }
                                        TypeChecker::record_fn_sig(
                                            table,
                                            od,
                                            FnSigTy {
                                                def: od,
                                                param_tys,
                                                param_is_ghost,
                                                exec_ret_ty,
                                                ghost_ret_tys: Vec::new(),
                                                effect_row: EffectRow::empty(),
                                                has_self_ref: false,
                                                has_self_mut_ref: false,
                                                self_param_ty: Option::None,
                                                is_ghost_fn: false,
                                                is_law: false,
                                            },
                                        );
                                        if !op_name.is_empty() {
                                            let key = (def_id, op_name.clone());
                                            if !table.inherent_methods.contains_key(&key) {
                                                table.inherent_method_keys.push((def_id, op_name));
                                            }
                                            let _ = table.inherent_methods.insert(
                                                key,
                                                FnSigTy {
                                                    def: od,
                                                    param_tys: p_copy,
                                                    param_is_ghost: pg_copy,
                                                    exec_ret_ty,
                                                    ghost_ret_tys: Vec::new(),
                                                    effect_row: EffectRow::empty(),
                                                    has_self_ref: false,
                                                    has_self_mut_ref: false,
                                                    self_param_ty: Option::None,
                                                    is_ghost_fn: false,
                                                    is_law: false,
                                                },
                                            );
                                        }
                                    }
                                }
                                EffectMemberKind::GhostFn { func, .. } => {
                                    if let Option::Some(fd) = self.decl_ident_def(func.name) {
                                        self.record_fn_param_kinds(fd, func.generics.as_slice());
                                        let (fpmap, fcmap) = self.setup_generic_bounds_with_parent(
                                            Option::Some(ef.generics.as_slice()),
                                            func.generics.as_slice(),
                                            ast,
                                            res_map,
                                            ext_env,
                                        );
                                        let sig = self.build_fn_sig(fd, func, true, false, ast, res_map, &fpmap, &fcmap, ext_env);
                                        TypeChecker::record_fn_sig(table, fd, sig);
                                        let fname = self.decl_ident_name(func.name);
                                        if !fname.is_empty() {
                                            if let Option::Some(sref) = table.fn_sigs.get(&fd) {
                                                let mut p_copy: Vec<TyId> = Vec::with_capacity(sref.param_tys.len());
                                                for pi in 0usize..sref.param_tys.len() { p_copy.push(sref.param_tys[pi]); }
                                                let mut pg_copy: Vec<bool> = Vec::with_capacity(sref.param_is_ghost.len());
                                                for pi in 0usize..sref.param_is_ghost.len() { pg_copy.push(sref.param_is_ghost[pi]); }
                                                let mut gr_copy: Vec<TyId> = Vec::with_capacity(sref.ghost_ret_tys.len());
                                                for pi in 0usize..sref.ghost_ret_tys.len() { gr_copy.push(sref.ghost_ret_tys[pi]); }
                                                let key = (def_id, fname.clone());
                                                if !table.inherent_methods.contains_key(&key) {
                                                    table.inherent_method_keys.push((def_id, fname));
                                                }
                                                let _ = table.inherent_methods.insert(
                                                    key,
                                                    FnSigTy {
                                                        def: sref.def,
                                                        param_tys: p_copy,
                                                        param_is_ghost: pg_copy,
                                                        exec_ret_ty: sref.exec_ret_ty,
                                                        ghost_ret_tys: gr_copy,
                                                        effect_row: sref.effect_row.clone_row(),
                                                        has_self_ref: sref.has_self_ref,
                                                        has_self_mut_ref: sref.has_self_mut_ref,
                                                        self_param_ty: sref.self_param_ty,
                                                        is_ghost_fn: sref.is_ghost_fn,
                                                        is_law: sref.is_law,
                                                    },
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    ItemKind::Impl(im) => {
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            im.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let self_ty = self.lower_type(im.self_ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                        let self_def = match res_map.type_res.get(&im.self_ty) {
                            Option::Some(Resolution::Def(_, sd)) => Option::Some(ext_env.canonical_def(*sd)),
                            _ => Option::None,
                        };
                        let self_key = match self_def {
                            Option::Some(sd) => Option::Some(sd),
                            Option::None => match self.arena.tys.get(self_ty) {
                                Option::Some(st) => match TypeChecker::builtin_self_key(&st.kind) {
                                    Option::Some(bk) => Option::Some(bk),
                                    Option::None => self.ref_self_key(self_ty),
                                },
                                Option::None => Option::None,
                            },
                        };
                        // If `self_ty` expanded through a `#[prim]` type alias (e.g. `impl u32`), use its
                        // canonical builtin key so `x.wrapping_add(...)` resolves identically whether
                        // `u32` came from a `PrimTy` or `DefKind::PrimType`.
                        let method_self_key = match self.arena.tys.get(self_ty) {
                            Option::Some(st) => match TypeChecker::builtin_self_key(&st.kind) {
                                Option::Some(bk) => Option::Some(bk),
                                Option::None => match self.ref_self_key(self_ty) {
                                    Option::Some(rk) => Option::Some(rk),
                                    Option::None => self_key,
                                },
                            },
                            Option::None => self_key,
                        };
                        let saved_self = self.current_self_ty;
                        self.current_self_ty = Option::Some(self_ty);
                        let mut impl_is_ghost = is_ghost || self.ty_is_ghost(self_ty, ext_env);
                        match im.trait_ty {
                            Option::Some(tt) => match res_map.type_res.get(&tt) {
                                Option::Some(Resolution::Def(_, trait_def)) => {
                                    let ctd = ext_env.canonical_def(*trait_def);
                                    if self.is_ghost_def(ctd, ext_env) {
                                        impl_is_ghost = true;
                                    }
                                    if let Option::Some(sd) = self_def {
                                        if self.is_lang_def("copy", ctd, ext_env) {
                                            self.mark_copy_def(sd);
                                        }
                                        if !self.trait_impl_pairs.contains_key(&(sd, ctd)) {
                                            self.trait_impl_pair_keys.push((sd, ctd));
                                        }
                                        let _ = self.trait_impl_pairs.insert((sd, ctd), true);
                                    }
                                    let is_deref_impl = self.is_lang_def("deref", ctd, ext_env);
                                    let is_index_impl = self.is_lang_def("index", ctd, ext_env);
                                    let mut assoc_tys: Vec<(DefId, TyId)> = Vec::new();
                                    let mut drop_row: Option<EffectRow> = Option::None;
                                    for mi in 0usize..im.members.len() {
                                        match &im.members[mi].kind {
                                            ImplMemberKind::AssocTyDef { ty, .. } => {
                                                let lt = self.lower_type(*ty, ast, res_map, &pmap, &cmap, ext_env, 32u32);
                                                let adef = DefId::new(ctd.krate, u32::truncate(mi));
                                                assoc_tys.push((adef, lt));
                                                match self_def {
                                                    Option::Some(sd) => {
                                                        let ak = (sd, ctd, adef);
                                                        if !self.assoc_ty_bindings.contains_key(&ak) {
                                                            self.assoc_ty_binding_keys.push(ak);
                                                        }
                                                        let _ = self.assoc_ty_bindings.insert(ak, lt);
                                                        if is_deref_impl {
                                                            if !self.adt_deref_target.contains_key(&sd) {
                                                                self.adt_deref_target_keys.push(sd);
                                                            }
                                                            let _ = self.adt_deref_target.insert(sd, lt);
                                                        }
                                                        if is_index_impl {
                                                            let is_slice_out = match self.arena.tys.get(lt) {
                                                                Option::Some(ot) => match &ot.kind {
                                                                    TyKind::Slice(_) | TyKind::Prim(PrimTy::Str) => true,
                                                                    _ => false,
                                                                },
                                                                Option::None => false,
                                                            };
                                                            if !is_slice_out && !self.adt_index_output.contains_key(&sd) {
                                                                self.adt_index_output_keys.push(sd);
                                                                let _ = self.adt_index_output.insert(sd, lt);
                                                            }
                                                        }
                                                    }
                                                    Option::None => {}
                                                }
                                            }
                                            ImplMemberKind::AssocEffDef { explicit_empty, .. } => {
                                                let row = if *explicit_empty {
                                                    EffectRow::empty()
                                                } else {
                                                    EffectRow::empty()
                                                };
                                                drop_row = Option::Some(row);
                                            }
                                            _ => {}
                                        }
                                    }
                                    match (self_def, &drop_row) {
                                        (Option::Some(sd), Option::Some(dr)) => {
                                            if self.is_lang_def("drop", ctd, ext_env) {
                                                if !self.drop_impl_rows.contains_key(&sd) {
                                                    self.drop_impl_row_keys.push(sd);
                                                }
                                                let _ = self.drop_impl_rows.insert(sd, dr.clone_row());
                                            }
                                        }
                                        _ => {}
                                    }
                                    self.trait_impls.push(TraitImplEntry {
                                        trait_def: ctd,
                                        self_def,
                                        self_ty,
                                        assoc_tys,
                                        drop_row,
                                    });
                                }
                                _ => {}
                            },
                            Option::None => {}
                        }
                        // Collect all inherent and trait impl method signatures (`table.fn_sigs` + `inherent_methods`).
                        for mi in 0usize..im.members.len() {
                            if let ImplMemberKind::Fn(f) = &im.members[mi].kind {
                                let (md_opt, mname_str) = match self.decl_ident_def(f.name) {
                                    Option::Some(md) => {
                                        let nm = match self.def_names.get(&md) {
                                            Option::Some(s) => s.clone(),
                                            Option::None => self.decl_ident_name(f.name),
                                        };
                                        (Option::Some(md), nm)
                                    }
                                    Option::None => {
                                        // Built-in impls (`impl [T]`, `impl str`, `impl *const T`, `impl *mut T`)
                                        // do not receive a resolver `DefInfo`; synthesize a stable method DefId.
                                        let nm = self.decl_ident_name(f.name);
                                        if method_self_key.is_some() && !nm.is_empty() {
                                            let synth = DefId::new(CrateId::LOCAL, self.next_synth_method_def);
                                            self.next_synth_method_def = self.next_synth_method_def.wrapping_add(1u32);
                                            (Option::Some(synth), nm)
                                        } else {
                                            (Option::None, nm)
                                        }
                                    }
                                };
                                if let Option::Some(md) = md_opt {
                                    self.record_fn_param_kinds(md, f.generics.as_slice());
                                    let (mpmap, mcmap) = self.setup_generic_bounds_with_parent(
                                        Option::Some(im.generics.as_slice()),
                                        f.generics.as_slice(),
                                        ast,
                                        res_map,
                                        ext_env,
                                    );
                                    let mg = impl_is_ghost || im.members[mi].mods.ghost_span.is_some();
                                    let sig = self.build_fn_sig(md, f, mg, false, ast, res_map, &mpmap, &mcmap, ext_env);
                                    TypeChecker::record_fn_sig(table, md, sig);
                                    let mut record_keys: Vec<DefId> = Vec::new();
                                    if let Option::Some(sd) = method_self_key {
                                        record_keys.push(sd);
                                    }
                                    if let Option::Some(sk) = self_key {
                                        let dup = record_keys.len() > 0usize && record_keys[0usize] == sk;
                                        if !dup {
                                            record_keys.push(sk);
                                        }
                                    }
                                    if !mname_str.is_empty() {
                                        for rki in 0usize..record_keys.len() {
                                            let sd = record_keys[rki];
                                            let key = (sd, mname_str.clone());
                                            let should_record = im.trait_ty.is_none() || !table.inherent_methods.contains_key(&key);
                                            if should_record {
                                                if let Option::Some(sref) = table.fn_sigs.get(&md) {
                                                    let mut p_copy: Vec<TyId> = Vec::with_capacity(sref.param_tys.len());
                                                    for pi in 0usize..sref.param_tys.len() { p_copy.push(sref.param_tys[pi]); }
                                                    let mut pg_copy: Vec<bool> = Vec::with_capacity(sref.param_is_ghost.len());
                                                    for pi in 0usize..sref.param_is_ghost.len() { pg_copy.push(sref.param_is_ghost[pi]); }
                                                    let mut gr_copy: Vec<TyId> = Vec::with_capacity(sref.ghost_ret_tys.len());
                                                    for pi in 0usize..sref.ghost_ret_tys.len() { gr_copy.push(sref.ghost_ret_tys[pi]); }
                                                    let sig_dup = FnSigTy {
                                                        def: sref.def,
                                                        param_tys: p_copy,
                                                        param_is_ghost: pg_copy,
                                                        exec_ret_ty: sref.exec_ret_ty,
                                                        ghost_ret_tys: gr_copy,
                                                        effect_row: sref.effect_row.clone_row(),
                                                        has_self_ref: sref.has_self_ref,
                                                        has_self_mut_ref: sref.has_self_mut_ref,
                                                        self_param_ty: sref.self_param_ty,
                                                        is_ghost_fn: sref.is_ghost_fn,
                                                        is_law: sref.is_law,
                                                    };
                                                    if !table.inherent_methods.contains_key(&key) {
                                                        table.inherent_method_keys.push((sd, mname_str.clone()));
                                                    }
                                                    let _ = table.inherent_methods.insert(key, sig_dup);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.current_self_ty = saved_self;
                    }
                    ItemKind::Mod(m) => match &m.inline_body {
                        Option::Some(ib) => {
                            for i in 0u32..ib.items.len() {
                                self.collect_item_decl(ib.items.at(i), ast, res_map, ext_env, table, limit - 1u32);
                            }
                        }
                        Option::None => {}
                    },
                    _ => {}
                }
            }
        }
    }

    fn build_fn_sig(
        &mut self,
        def: DefId,
        f: &FnItem,
        is_ghost_fn: bool,
        is_law: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        pmap: &HashMap<DefId, u32>,
        cmap: &HashMap<DefId, u32>,
        ext_env: &WorkspaceTypeEnv,
    ) -> FnSigTy with Alloc {
        let mut param_tys: Vec<TyId> = Vec::with_capacity(f.params.params.len());
        let mut param_is_ghost: Vec<bool> = Vec::with_capacity(f.params.params.len());
        for i in 0usize..f.params.params.len() {
            let pt = self.lower_type(f.params.params[i].ty, ast, res_map, pmap, cmap, ext_env, 32u32);
            param_tys.push(pt);
            param_is_ghost.push(is_ghost_fn || f.params.params[i].is_ghost);
        }
        let (exec_ret_ty, ghost_ret_tys) = match &f.tail.ret {
            Option::None => (self.alloc_unit(), Vec::new()),
            Option::Some(RetTypeAst::Unnamed(tid)) => {
                (self.lower_type(*tid, ast, res_map, pmap, cmap, ext_env, 32u32), Vec::new())
            }
            Option::Some(RetTypeAst::Named(parts, _)) => {
                let mut ep: Vec<TyId> = Vec::new();
                let mut gp: Vec<TyId> = Vec::new();
                for i in 0usize..parts.len() {
                    let pt = self.lower_type(parts[i].ty, ast, res_map, pmap, cmap, ext_env, 32u32);
                    if parts[i].is_ghost {
                        gp.push(pt);
                    } else {
                        ep.push(pt);
                    }
                }
                let et = if ep.len() == 0usize {
                    self.alloc_unit()
                } else if ep.len() == 1usize {
                    ep[0usize]
                } else {
                    self.alloc_ty(TyKind::Tuple(ep))
                };
                (et, gp)
            }
        };
        let (has_self_ref, has_self_mut_ref) = match f.params.self_param {
            Option::Some(sp) => (sp.is_ref && !sp.is_mut, sp.is_ref && sp.is_mut),
            Option::None => (false, false),
        };
        let self_param_ty = self.compute_self_param_ty(f);
        let effect_row = match &f.tail.row {
            Option::Some(r) => self.lower_row(r, res_map),
            Option::None => EffectRow::empty(),
        };
        FnSigTy {
            def,
            param_tys,
            param_is_ghost,
            exec_ret_ty,
            ghost_ret_tys,
            effect_row,
            has_self_ref,
            has_self_mut_ref,
            self_param_ty,
            is_ghost_fn,
            is_law,
        }
    }

    fn check_fn_item(
        &mut self,
        f: &FnItem,
        parent_generics: Option<&[GenericParamAst]>,
        is_ghost_fn: bool,
        span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        self.shorthand_field_tys.clear();
        self.active_local_by_name.clear();
        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
            parent_generics,
            f.generics.as_slice(),
            ast,
            res_map,
            ext_env,
        );
        if let Option::Some(bid) = f.body {
            self.record_fn_param_trait_bounds(
                bid,
                parent_generics,
                f.generics.as_slice(),
                f.tail.where_preds.as_slice(),
                ast,
                res_map,
                &pmap,
                &cmap,
                ext_env,
                table,
            );
        }
        let saved_self_param = self.current_self_param_ty;
        let saved_exec_ret = self.current_exec_ret_ty;
        self.current_self_param_ty = self.compute_self_param_ty(f);
        for i in 0usize..f.params.params.len() {
            let pty = self.lower_type(f.params.params[i].ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
            let pg = is_ghost_fn || f.params.params[i].is_ghost;
            if !pg {
                self.require_sized(pty, f.params.params[i].span);
            }
            self.check_pat(f.params.params[i].pat, pty, pg, ast, res_map, ext_env, table, limit - 1u32);
        }
        let (exec_ret_ty, has_ghost_parts) = match &f.tail.ret {
            Option::Some(r) => self.lower_ret_type(r, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32),
            Option::None => (self.alloc_unit(), false),
        };
        if !is_ghost_fn {
            self.require_sized(exec_ret_ty, span);
        }
        let try_shape = self.decompose_try_shape(exec_ret_ty, ext_env);
        let enclosing = EnclosingRetCtx {
            is_closure: false,
            ret_is_open_infer: false,
            has_ghost_ret_parts: has_ghost_parts,
            ret_try_shape: try_shape,
            header_span: span,
        };
        self.current_exec_ret_ty = Option::Some(exec_ret_ty);
        // Bind named return variables `-> (r: T, ghost g: G)` for contract clause typechecking.
        if let Option::Some(RetTypeAst::Named(parts, _)) = &f.tail.ret {
            for pi in 0usize..parts.len() {
                let rname = self.span_ident(parts[pi].name);
                if !rname.is_empty() {
                    let rty = self.lower_type(parts[pi].ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
                    let _ = self.shorthand_field_tys.insert(rname, rty);
                }
            }
        }
        self.check_clauses(f.tail.clauses, enclosing, ast, res_map, &pmap, &cmap, ext_env, table, limit - 1u32);
        self.shorthand_field_tys.clear();
        let body_is_ghost = is_ghost_fn || self.prim_of(exec_ret_ty) == Option::Some(PrimTy::Prop);
        match f.body {
            Option::Some(bid) => {
                let _ = self.check_block(
                    bid,
                    Option::Some(exec_ret_ty),
                    body_is_ghost,
                    enclosing,
                    ast,
                    res_map,
                    &pmap,
                    &cmap,
                    ext_env,
                    table,
                    limit - 1u32,
                );
            }
            Option::None => {}
        }
        self.current_self_param_ty = saved_self_param;
        self.current_exec_ret_ty = saved_exec_ret;
    }

    fn check_law_item(
        &mut self,
        l: &LawItem,
        parent_generics: Option<&[GenericParamAst]>,
        span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        self.shorthand_field_tys.clear();
        self.active_local_by_name.clear();
        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
            parent_generics,
            l.generics.as_slice(),
            ast,
            res_map,
            ext_env,
        );
        for i in 0usize..l.params.params.len() {
            let pty = self.lower_type(l.params.params[i].ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
            self.check_pat(l.params.params[i].pat, pty, true, ast, res_map, ext_env, table, limit - 1u32);
        }
        let enclosing = EnclosingRetCtx {
            is_closure: false,
            ret_is_open_infer: false,
            has_ghost_ret_parts: false,
            ret_try_shape: Option::None,
            header_span: span,
        };
        self.check_clauses(l.clauses, enclosing, ast, res_map, &pmap, &cmap, ext_env, table, limit - 1u32);
        match &l.body {
            LawBody::Block(bid) => {
                let _ = self.check_block(
                    *bid,
                    Option::None,
                    true,
                    enclosing,
                    ast,
                    res_map,
                    &pmap,
                    &cmap,
                    ext_env,
                    table,
                    limit - 1u32,
                );
            }
            LawBody::None | LawBody::ByCall(_) => {}
        }
    }

    fn check_item_body(
        &mut self,
        iid: ItemId,
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
        table: &mut TypeTable,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match ast.items.get(iid) {
            Option::None => {}
            Option::Some(it) => {
                let is_ghost = it.mods.ghost_span.is_some();
                match &it.kind {
                    ItemKind::Fn(f) => {
                        self.check_fn_item(f, Option::None, is_ghost, it.span, ast, res_map, ext_env, table, limit - 1u32);
                    }
                    ItemKind::Law(l) => {
                        self.check_law_item(l, Option::None, it.span, ast, res_map, ext_env, table, limit - 1u32);
                    }
                    ItemKind::Struct(s) => {
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            s.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        match &s.body {
                            StructBodyAst::Record(fs) => {
                                for i in 0usize..fs.len() {
                                    match &fs[i] {
                                        FieldDeclAst::Field { is_ghost: fg, ty, span, .. } => {
                                            let ft = self.lower_type(*ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
                                            if !is_ghost && !(*fg) {
                                                self.require_sized(ft, *span);
                                            }
                                        }
                                        FieldDeclAst::Splice(_) => {}
                                    }
                                }
                            }
                            StructBodyAst::Tuple(fs) => {
                                for i in 0usize..fs.len() {
                                    let ft = self.lower_type(fs[i].ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
                                    if !is_ghost && !fs[i].is_ghost {
                                        self.require_sized(ft, fs[i].span);
                                    }
                                }
                            }
                            StructBodyAst::Unit => {}
                        }
                        let saved_self_ty = self.current_self_ty;
                        let saved_self_param = self.current_self_param_ty;
                        if let Option::Some(sdef) = res_map.item_defs.get(&iid) {
                            let mut sargs: Vec<GenericArgTy> = Vec::new();
                            let mut ti: u32 = 0u32;
                            let mut ci: u32 = 0u32;
                            for gi in 0usize..s.generics.len() {
                                match &s.generics[gi] {
                                    GenericParamAst::Type { span: gsp, .. } => {
                                        sargs.push(GenericArgTy::Type(self.alloc_ty(TyKind::Param { index: ti, span: *gsp })));
                                        ti = ti.wrapping_add(1u32);
                                    }
                                    GenericParamAst::Const { .. } => {
                                        sargs.push(GenericArgTy::Const(ConstVal::Param(ci)));
                                        ci = ci.wrapping_add(1u32);
                                    }
                                    _ => {}
                                }
                            }
                            let sty = self.alloc_ty(TyKind::Adt { def: *sdef, args: sargs });
                            self.current_self_ty = Option::Some(sty);
                            self.current_self_param_ty = Option::Some(sty);
                        }
                        let enclosing = EnclosingRetCtx {
                            is_closure: false,
                            ret_is_open_infer: false,
                            has_ghost_ret_parts: false,
                            ret_try_shape: Option::None,
                            header_span: it.span,
                        };
                        for i in 0usize..s.invariants.len() {
                            let _ = self.check_block(
                                s.invariants[i].body,
                                Option::None,
                                true,
                                enclosing,
                                ast,
                                res_map,
                                &pmap,
                                &cmap,
                                ext_env,
                                table,
                                limit - 1u32,
                            );
                        }
                        self.current_self_ty = saved_self_ty;
                        self.current_self_param_ty = saved_self_param;
                    }
                    ItemKind::Trait(tr) => {
                        let saved_self = self.current_self_ty;
                        self.current_self_ty = Option::Some(self.alloc_ty(TyKind::Param { index: u32::MAX, span: it.span }));
                        self.setup_trait_header_context(tr, false, ast, res_map, ext_env);
                        for i in 0usize..tr.members.len() {
                            match &tr.members[i].kind {
                                TraitMemberKind::Fn(f) => {
                                    let mg = is_ghost || tr.members[i].mods.ghost_span.is_some();
                                    self.check_fn_item(
                                        f,
                                        Option::Some(tr.generics.as_slice()),
                                        mg,
                                        tr.members[i].span,
                                        ast,
                                        res_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                }
                                TraitMemberKind::Law(l) => {
                                    self.check_law_item(
                                        l,
                                        Option::Some(tr.generics.as_slice()),
                                        tr.members[i].span,
                                        ast,
                                        res_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                }
                                _ => {}
                            }
                        }
                        self.current_trait_assoc_defs.clear();
                        self.current_trait_supertrait_names.clear();
                        self.self_assoc_eq_bounds.clear();
                        self.current_self_ty = saved_self;
                    }
                    ItemKind::Impl(im) => {
                        let (pmap, cmap) = self.setup_generic_bounds_with_parent(
                            Option::None,
                            im.generics.as_slice(),
                            ast,
                            res_map,
                            ext_env,
                        );
                        let self_ty = self.lower_type(im.self_ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
                        let saved_self = self.current_self_ty;
                        self.current_self_ty = Option::Some(self_ty);
                        let mut impl_is_ghost = is_ghost || self.ty_is_ghost(self_ty, ext_env);
                        if let Option::Some(tt) = im.trait_ty {
                            if let Option::Some(Resolution::Def(_, td)) = res_map.type_res.get(&tt) {
                                if self.is_ghost_def(ext_env.canonical_def(*td), ext_env) {
                                    impl_is_ghost = true;
                                }
                            }
                        }
                        for i in 0usize..im.members.len() {
                            match &im.members[i].kind {
                                ImplMemberKind::Fn(f) => {
                                    let mg = impl_is_ghost || im.members[i].mods.ghost_span.is_some();
                                    self.check_fn_item(
                                        f,
                                        Option::Some(im.generics.as_slice()),
                                        mg,
                                        im.members[i].span,
                                        ast,
                                        res_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                }
                                ImplMemberKind::Law(l) => {
                                    self.check_law_item(
                                        l,
                                        Option::Some(im.generics.as_slice()),
                                        im.members[i].span,
                                        ast,
                                        res_map,
                                        ext_env,
                                        table,
                                        limit - 1u32,
                                    );
                                }
                                _ => {}
                            }
                        }
                        self.current_self_ty = saved_self;
                    }
                    ItemKind::Effect(ef) => {
                        for i in 0usize..ef.members.len() {
                            if let EffectMemberKind::GhostFn { func, .. } = &ef.members[i].kind {
                                self.check_fn_item(
                                    func,
                                    Option::Some(ef.generics.as_slice()),
                                    true,
                                    ef.members[i].span,
                                    ast,
                                    res_map,
                                    ext_env,
                                    table,
                                    limit - 1u32,
                                );
                            }
                        }
                    }
                    ItemKind::Const(c) => {
                        let pmap: HashMap<DefId, u32> = HashMap::new();
                        let cmap: HashMap<DefId, u32> = HashMap::new();
                        let ct = self.lower_type(c.ty, ast, res_map, &pmap, &cmap, ext_env, limit - 1u32);
                        if !is_ghost {
                            self.require_sized(ct, it.span);
                        }
                        let enclosing = EnclosingRetCtx {
                            is_closure: false,
                            ret_is_open_infer: false,
                            has_ghost_ret_parts: false,
                            ret_try_shape: Option::None,
                            header_span: it.span,
                        };
                        let _ = self.check_expr(
                            c.value,
                            Option::Some(ct),
                            is_ghost,
                            false,
                            enclosing,
                            ast,
                            res_map,
                            &pmap,
                            &cmap,
                            ext_env,
                            table,
                            limit - 1u32,
                        );
                    }
                    ItemKind::Mod(m) => match &m.inline_body {
                        Option::Some(ib) => {
                            for i in 0u32..ib.items.len() {
                                self.check_item_body(ib.items.at(i), ast, res_map, ext_env, table, limit - 1u32);
                            }
                        }
                        Option::None => {}
                    },
                    _ => {}
                }
            }
        }
    }

    fn instantiate_const(
        &mut self,
        c: ConstVal,
        const_subst: &mut HashMap<u32, ConstVal>,
    ) -> ConstVal with Alloc {
        match c {
            ConstVal::Param(idx) => match const_subst.get(&idx) {
                Option::Some(v) => *v,
                Option::None => {
                    let fv = self.fresh_const_var_safe();
                    let _ = const_subst.insert(idx, fv);
                    fv
                }
            },
            other => other,
        }
    }

    /// Instantiates generic `TyKind::Param` and `ConstVal::Param` indices in `ty` with fresh inference variables.
    fn instantiate_ty(
        &mut self,
        ty: TyId,
        subst: &mut HashMap<u32, TyId>,
        const_subst: &mut HashMap<u32, ConstVal>,
        limit: u32,
    ) -> TyId with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return ty;
        }
        let next = limit - 1u32;
        let mut tag: u8 = 0u8;
        let mut param_idx: u32 = 0u32;
        let mut is_mut_flag = false;
        let mut is_static_flag = false;
        let mut fb_lt: Option<u32> = Option::None;
        let mut inner_id = ty;
        let mut arr_len = ConstVal::U64(0u64);
        let mut adt_def = DefId::new(CrateId::LOCAL, 0u32);
        let mut sub_tys: Vec<TyId> = Vec::new();
        let mut adt_args_copy: Vec<GenericArgTy> = Vec::new();
        let mut ret_id = ty;
        let mut proj_info: Option<(TraitRef, DefId)> = Option::None;
        match self.arena.tys.get(ty) {
            Option::None => return ty,
            Option::Some(t) => match &t.kind {
                TyKind::Param { index, .. } => {
                    tag = 1u8;
                    param_idx = *index;
                }
                TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                    tag = 2u8;
                    is_mut_flag = *is_mut;
                    is_static_flag = *is_static;
                    fb_lt = *fallback_lifetime;
                    inner_id = *inner;
                }
                TyKind::RawPtr { is_mut, inner } => {
                    tag = 3u8;
                    is_mut_flag = *is_mut;
                    inner_id = *inner;
                }
                TyKind::Slice(e) => {
                    tag = 4u8;
                    inner_id = *e;
                }
                TyKind::Array { elem, len } => {
                    tag = 5u8;
                    inner_id = *elem;
                    arr_len = *len;
                }
                TyKind::Tuple(ts) => {
                    tag = 6u8;
                    for i in 0usize..ts.len() { sub_tys.push(ts[i]); }
                }
                TyKind::Adt { def, args } => {
                    if args.len() > 0usize {
                        tag = 7u8;
                        adt_def = *def;
                        for i in 0usize..args.len() {
                            adt_args_copy.push(clone_generic_arg(&args[i], 16u32));
                        }
                    }
                }
                TyKind::GhostFn { params, ret } => {
                    tag = 8u8;
                    for i in 0usize..params.len() { sub_tys.push(params[i]); }
                    ret_id = *ret;
                }
                TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                    tag = 9u8;
                    inner_id = *self_ty;
                    proj_info = Option::Some((clone_trait_ref(trait_ref), *assoc_def));
                }
                _ => {}
            },
        }
        if tag == 1u8 {
            return match subst.get(&param_idx) {
                Option::Some(v) => *v,
                Option::None => {
                    let fv = self.fresh_ty_var_safe();
                    let _ = subst.insert(param_idx, fv);
                    fv
                }
            };
        }
        if tag == 2u8 {
            let ni = self.instantiate_ty(inner_id, subst, const_subst, next);
            return if ni == inner_id { ty } else { self.alloc_ty(TyKind::Ref { is_mut: is_mut_flag, is_static: is_static_flag, fallback_lifetime: fb_lt, inner: ni }) };
        }
        if tag == 3u8 {
            let ni = self.instantiate_ty(inner_id, subst, const_subst, next);
            return if ni == inner_id { ty } else { self.alloc_ty(TyKind::RawPtr { is_mut: is_mut_flag, inner: ni }) };
        }
        if tag == 4u8 {
            let ne = self.instantiate_ty(inner_id, subst, const_subst, next);
            return if ne == inner_id { ty } else { self.alloc_ty(TyKind::Slice(ne)) };
        }
        if tag == 5u8 {
            let ne = self.instantiate_ty(inner_id, subst, const_subst, next);
            let nl = self.instantiate_const(arr_len, const_subst);
            return if ne == inner_id && nl == arr_len { ty } else { self.alloc_ty(TyKind::Array { elem: ne, len: nl }) };
        }
        if tag == 6u8 {
            let mut out: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            let mut changed = false;
            for i in 0usize..sub_tys.len() {
                let nt = self.instantiate_ty(sub_tys[i], subst, const_subst, next);
                if nt != sub_tys[i] { changed = true; }
                out.push(nt);
            }
            return if !changed { ty } else { self.alloc_ty(TyKind::Tuple(out)) };
        }
        if tag == 7u8 {
            let mut out: Vec<GenericArgTy> = Vec::with_capacity(adt_args_copy.len());
            let mut changed = false;
            for i in 0usize..adt_args_copy.len() {
                match &adt_args_copy[i] {
                    GenericArgTy::Type(at) => {
                        let nt = self.instantiate_ty(*at, subst, const_subst, next);
                        if nt != *at { changed = true; }
                        out.push(GenericArgTy::Type(nt));
                    }
                    GenericArgTy::Const(c) => {
                        let nc = self.instantiate_const(*c, const_subst);
                        if nc != *c { changed = true; }
                        out.push(GenericArgTy::Const(nc));
                    }
                    other => {
                        out.push(clone_generic_arg(other, 16u32));
                    }
                }
            }
            return if !changed { ty } else { self.alloc_ty(TyKind::Adt { def: adt_def, args: out }) };
        }
        if tag == 8u8 {
            let mut out: Vec<TyId> = Vec::with_capacity(sub_tys.len());
            for i in 0usize..sub_tys.len() {
                out.push(self.instantiate_ty(sub_tys[i], subst, const_subst, next));
            }
            let nr = self.instantiate_ty(ret_id, subst, const_subst, next);
            return self.alloc_ty(TyKind::GhostFn { params: out, ret: nr });
        }
        if tag == 9u8 {
            if let Option::Some((tr, ad)) = proj_info {
                let ns = self.instantiate_ty(inner_id, subst, const_subst, next);
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(tr.args.len());
                for i in 0usize..tr.args.len() {
                    match &tr.args[i] {
                        GenericArgTy::Type(at) => {
                            nargs.push(GenericArgTy::Type(self.instantiate_ty(*at, subst, const_subst, next)));
                        }
                        GenericArgTy::Const(c) => {
                            nargs.push(GenericArgTy::Const(self.instantiate_const(*c, const_subst)));
                        }
                        other => {
                            nargs.push(clone_generic_arg(other, 16u32));
                        }
                    }
                }
                let proj = self.alloc_ty(TyKind::AssocProj {
                    self_ty: ns,
                    trait_ref: TraitRef { def: tr.def, args: nargs },
                    assoc_def: ad,
                });
                return self.normalize_proj_mut(proj, 16u32);
            }
        }
        ty
    }

    /// Runs full type inference, trait/associated-type unification, `?` residual checking,
    /// lossless `as` verification, contracted-closure header verification, and scrutinee-enum
    /// pattern resolution across all files of the crate with O(1) read-only access to
    /// previously checked dependency crates in `ext_env`.
    pub fn check_crate_with_env(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        ext_env: &WorkspaceTypeEnv,
    ) -> (table: TypeTable) with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        // Pass 0: Index `res_map.defs` spans, names, `ghost`/`linear` flags, and `#[lang(..)]` keys in O(defs).
        self.sized_trait_def = res_map.lang_item("sized");
        self.discard_trait_def = res_map.lang_item("discard");
        self.copy_trait_def = res_map.lang_item("copy");
        self.drop_trait_def = res_map.lang_item("drop");
        self.try_trait_def = res_map.lang_item("try");
        self.result_def = res_map.lang_item("result");
        self.option_def = res_map.lang_item("option");
        self.seq_def = res_map.lang_item("seq");

        if let Option::Some(d) = self.sized_trait_def { self.record_local_lang_def(String::from_str("sized"), d); }
        if let Option::Some(d) = self.discard_trait_def { self.record_local_lang_def(String::from_str("discard"), d); }
        if let Option::Some(d) = self.copy_trait_def { self.record_local_lang_def(String::from_str("copy"), d); }
        if let Option::Some(d) = self.drop_trait_def { self.record_local_lang_def(String::from_str("drop"), d); }
        if let Option::Some(d) = self.try_trait_def { self.record_local_lang_def(String::from_str("try"), d); }
        if let Option::Some(d) = self.result_def { self.record_local_lang_def(String::from_str("result"), d); }
        if let Option::Some(d) = self.option_def { self.record_local_lang_def(String::from_str("option"), d); }
        if let Option::Some(d) = self.seq_def { self.record_local_lang_def(String::from_str("seq"), d); }

        for i in 0usize..res_map.defs.len() {
            let di = &res_map.defs[i];
            let sk = (di.span.file.index(), di.span.lo, di.span.hi);
            let _ = self.span_to_def.insert(sk, di.id);
            if !di.name.is_empty() {
                if !self.def_names.contains_key(&di.id) {
                    self.def_name_keys.push(di.id);
                }
                let _ = self.def_names.insert(di.id, di.name.clone());
                if di.kind == DefKind::AssocType {
                    if !self.assoc_def_names.contains_key(&di.id) {
                        self.assoc_def_name_keys.push(di.id);
                    }
                    let _ = self.assoc_def_names.insert(di.id, di.name.clone());
                }
            }
            if di.is_ghost {
                self.mark_ghost_def(di.id);
            }
            if di.is_linear {
                self.mark_linear_def(di.id);
            }
            if let Option::Some(lk) = &di.lang_key {
                self.record_local_lang_def(lk.clone(), di.id);
            }
            if di.kind == DefKind::PrimType {
                if let Option::Some(prim) = prim_def_name_to_prim(di.name.as_str()) {
                    let pty = self.alloc_prim(prim);
                    if !self.type_aliases.contains_key(&di.id) {
                        self.type_alias_keys.push(di.id);
                    }
                    let _ = self.type_aliases.insert(
                        di.id,
                        TypeAliasSig { def: di.id, param_count: 0usize, aliased: pty },
                    );
                }
            }
        }

        // Mirror external associated-type names and equality rules (small O(assoc_types) tables)
        // without adding them to local `*_keys` export lists.
        let mut ext_assoc_names: Vec<(DefId, String)> = Vec::new();
        ext_env.assoc_def_names.for_each(|ad, nm| {
            ext_assoc_names.push((*ad, nm.clone()));
        });
        for i in 0usize..ext_assoc_names.len() {
            if !self.assoc_def_names.contains_key(&ext_assoc_names[i].0) {
                let _ = self.assoc_def_names.insert(ext_assoc_names[i].0, ext_assoc_names[i].1.clone());
            }
        }
        let mut ext_assoc_eqs: Vec<(DefId, String, TyId)> = Vec::new();
        ext_env.assoc_ty_bound_eq.for_each(|k, t| {
            ext_assoc_eqs.push((k.0, k.1.clone(), *t));
        });
        for i in 0usize..ext_assoc_eqs.len() {
            let lbt = self.import_ext_ty(ext_assoc_eqs[i].2, ext_env);
            let _ = self.assoc_ty_bound_eq.insert((ext_assoc_eqs[i].0, ext_assoc_eqs[i].1.clone()), lbt);
        }

        let mut table = TypeTable {
            arena: TyArena::new(),
            fn_sigs: HashMap::new(),
            expr_tys: HashMap::new(),
            pat_tys: HashMap::new(),
            local_tys: HashMap::new(),
            try_decisions: HashMap::new(),
            resolved_pat_variants: HashMap::new(),
            drop_rows: HashMap::new(),
            copy_defs: HashMap::new(),
            ghost_defs: HashMap::new(),
            linear_defs: HashMap::new(),
            fn_sig_keys: Vec::new(),
            copy_def_keys: Vec::new(),
            ghost_def_keys: Vec::new(),
            linear_def_keys: Vec::new(),
            type_aliases: HashMap::new(),
            type_alias_keys: Vec::new(),
            adt_arity: HashMap::new(),
            adt_arity_keys: Vec::new(),
            adt_param_is_const: HashMap::new(),
            adt_fields: HashMap::new(),
            adt_field_keys: Vec::new(),
            struct_tuple_fields: HashMap::new(),
            struct_tuple_field_keys: Vec::new(),
            enum_variants: HashMap::new(),
            enum_variant_keys: Vec::new(),
            variant_parent: HashMap::new(),
            variant_parent_keys: Vec::new(),
            variant_tuple_fields: HashMap::new(),
            variant_tuple_field_keys: Vec::new(),
            inherent_methods: HashMap::new(),
            inherent_method_keys: Vec::new(),
            trait_methods: HashMap::new(),
            trait_method_keys: Vec::new(),
            trait_impl_pairs: HashMap::new(),
            trait_impl_pair_keys: Vec::new(),
            assoc_ty_bindings: HashMap::new(),
            assoc_ty_binding_keys: Vec::new(),
            drop_impl_rows: HashMap::new(),
            drop_impl_row_keys: Vec::new(),
            const_tys: HashMap::new(),
            const_ty_keys: Vec::new(),
            const_vals: HashMap::new(),
            const_val_keys: Vec::new(),
            def_names: HashMap::new(),
            def_name_keys: Vec::new(),
            adt_named_fields: HashMap::new(),
            adt_named_field_keys: Vec::new(),
            adt_index_output: HashMap::new(),
            adt_index_output_keys: Vec::new(),
            adt_deref_target: HashMap::new(),
            adt_deref_target_keys: Vec::new(),
            assoc_ty_bound_eq: HashMap::new(),
            assoc_ty_bound_eq_keys: Vec::new(),
            assoc_def_names: HashMap::new(),
            assoc_def_name_keys: Vec::new(),
            trait_name_assoc: HashMap::new(),
            trait_name_assoc_keys: Vec::new(),
            fn_param_kinds: HashMap::new(),
            fn_param_kind_keys: Vec::new(),
            resolved_method_defs: HashMap::new(),
            method_self_passing: HashMap::new(),
            fn_copy_params: HashMap::new(),
            fn_borrow_callable_params: HashMap::new(),
            shorthand_field_locals: HashMap::new(),
        };

        // Pass 1a: Pre-collect all `ItemKind::TypeAlias` declarations across files and inline `mod`s
        // before Pass 1b lowers signatures, running twice so reverse-ordered alias chains expand cleanly.
        for _ta_pass in 0u32..2u32 {
            for fi in 0usize..files.len() {
                let items = files[fi].items;
                for i in 0u32..items.len() {
                    self.collect_item_type_aliases(items.at(i), ast, res_map, ext_env, 64u32);
                }
            }
        }

        // Pass 1b: Collect consts, structs, enums, traits, effects, trait impls, and fn/method/law signatures.
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for i in 0u32..items.len() {
                self.collect_item_decl(items.at(i), ast, res_map, ext_env, &mut table, 64u32);
            }
        }

        // Pass 2: Bidirectional type checking across all item bodies, contracts, closures, and patterns.
        for fi in 0usize..files.len() {
            let items = files[fi].items;
            for i in 0u32..items.len() {
                self.check_item_body(items.at(i), ast, res_map, ext_env, &mut table, 64u32);
            }
        }

        // Pass 3: Finalize integer literal variables (`Nat` in ghost, `u32` on shift RHS, error elsewhere).
        self.finalize_int_vars();

        // Pass 4: Verify deferred trait & `Sized` obligations.
        for i in 0usize..self.obligations.len() {
            if !self.check_trait_obligation(&self.obligations[i]) {
                emit_type_diag(
                    "trait-bound-unsatisfied",
                    DiagSeverity::Error,
                    "type does not satisfy required trait bound",
                    Option::Some(self.obligations[i].span),
                    Option::None,
                );
            }
        }

        // Pass 5: Deeply resolve all unified `Infer`/`IntInfer`/`ConstVal::Infer` variables inside
        // `table.local_tys`, `table.expr_tys`, `table.pat_tys`, `table.fn_sigs`, `inherent_methods`,
        // and `trait_methods` BEFORE dropping `self.ty_subst`/`int_ty_subst` so downstream passes
        // (`loans.tl`, `borrow.tl`, `lower_hir.tl`) always see concrete types.
        let mut resolve_memo: HashMap<TyId, TyId> = HashMap::new();
        let mut local_pairs: Vec<(LocalId, TyId)> = Vec::new();
        table.local_tys.for_each(|lid, tid| {
            local_pairs.push((*lid, *tid));
        });
        for i in 0usize..local_pairs.len() {
            let resolved = self.resolve_ty_deep(local_pairs[i].1, &mut resolve_memo, 32u32);
            if resolved != local_pairs[i].1 {
                let _ = table.local_tys.insert(local_pairs[i].0, resolved);
            }
        }
        let mut expr_pairs: Vec<(ExprId, TyId)> = Vec::new();
        table.expr_tys.for_each(|eid, tid| {
            expr_pairs.push((*eid, *tid));
        });
        for i in 0usize..expr_pairs.len() {
            let resolved = self.resolve_ty_deep(expr_pairs[i].1, &mut resolve_memo, 32u32);
            if resolved != expr_pairs[i].1 {
                let _ = table.expr_tys.insert(expr_pairs[i].0, resolved);
            }
        }
        let mut pat_pairs: Vec<(PatId, TyId)> = Vec::new();
        table.pat_tys.for_each(|pid, tid| {
            pat_pairs.push((*pid, *tid));
        });
        for i in 0usize..pat_pairs.len() {
            let resolved = self.resolve_ty_deep(pat_pairs[i].1, &mut resolve_memo, 32u32);
            if resolved != pat_pairs[i].1 {
                let _ = table.pat_tys.insert(pat_pairs[i].0, resolved);
            }
        }

        // Cache structural `T::Drop` rows and mirror referenced cross-crate `Copy`/`Ghost`/`Linear` ADTs
        // into `self.copy_defs`/`ghost_defs`/`linear_defs` so `BorrowChecker` gets all cross-crate markers in O(1).
        let n_tys = self.arena.tys.len();
        let mut ext_copy_hits: Vec<DefId> = Vec::new();
        let mut ext_ghost_hits: Vec<DefId> = Vec::new();
        let mut ext_linear_hits: Vec<DefId> = Vec::new();
        for idx in 0usize..n_tys {
            let tid: TyId = Id::from_raw(u32::truncate(idx));
            if let Option::Some(t) = self.arena.tys.get(tid) {
                if let TyKind::Adt { def, .. } = &t.kind {
                    if ext_env.is_copy(*def) && !self.copy_defs.contains_key(def) {
                        ext_copy_hits.push(*def);
                    }
                    if ext_env.is_ghost(*def) && !self.ghost_defs.contains_key(def) {
                        ext_ghost_hits.push(*def);
                    }
                    if ext_env.is_linear(*def) && !self.linear_defs.contains_key(def) {
                        ext_linear_hits.push(*def);
                    }
                }
            }
        }
        for i in 0usize..ext_copy_hits.len() {
            self.mark_copy_def(ext_copy_hits[i]);
        }
        for i in 0usize..ext_ghost_hits.len() {
            self.mark_ghost_def(ext_ghost_hits[i]);
        }
        for i in 0usize..ext_linear_hits.len() {
            self.mark_linear_def(ext_linear_hits[i]);
        }
        for idx in 0usize..n_tys {
            let tid: TyId = Id::from_raw(u32::truncate(idx));
            let row = self.compute_drop_row(tid);
            let _ = table.drop_rows.insert(tid, row);
        }

        // Transfer populated tables into `TypeTable` without copying.
        table.arena = replace(&mut self.arena, TyArena::new());
        table.copy_defs = replace(&mut self.copy_defs, HashMap::new());
        table.copy_def_keys = replace(&mut self.copy_def_keys, Vec::new());
        table.ghost_defs = replace(&mut self.ghost_defs, HashMap::new());
        table.ghost_def_keys = replace(&mut self.ghost_def_keys, Vec::new());
        table.linear_defs = replace(&mut self.linear_defs, HashMap::new());
        table.linear_def_keys = replace(&mut self.linear_def_keys, Vec::new());
        table.type_aliases = replace(&mut self.type_aliases, HashMap::new());
        table.type_alias_keys = replace(&mut self.type_alias_keys, Vec::new());
        table.adt_arity = replace(&mut self.adt_arity, HashMap::new());
        table.adt_arity_keys = replace(&mut self.adt_arity_keys, Vec::new());
        table.adt_fields = replace(&mut self.adt_fields, HashMap::new());
        table.adt_field_keys = replace(&mut self.adt_field_keys, Vec::new());
        table.struct_tuple_fields = replace(&mut self.struct_tuple_fields, HashMap::new());
        table.struct_tuple_field_keys = replace(&mut self.struct_tuple_field_keys, Vec::new());
        table.enum_variants = replace(&mut self.enum_variants, HashMap::new());
        table.enum_variant_keys = replace(&mut self.enum_variant_keys, Vec::new());
        table.variant_parent = replace(&mut self.variant_parent, HashMap::new());
        table.variant_parent_keys = replace(&mut self.variant_parent_keys, Vec::new());
        table.variant_tuple_fields = replace(&mut self.variant_tuple_fields, HashMap::new());
        table.variant_tuple_field_keys = replace(&mut self.variant_tuple_field_keys, Vec::new());
        table.trait_impl_pairs = replace(&mut self.trait_impl_pairs, HashMap::new());
        table.trait_impl_pair_keys = replace(&mut self.trait_impl_pair_keys, Vec::new());
        table.assoc_ty_bindings = replace(&mut self.assoc_ty_bindings, HashMap::new());
        table.assoc_ty_binding_keys = replace(&mut self.assoc_ty_binding_keys, Vec::new());
        table.drop_impl_rows = replace(&mut self.drop_impl_rows, HashMap::new());
        table.drop_impl_row_keys = replace(&mut self.drop_impl_row_keys, Vec::new());
        table.const_tys = replace(&mut self.const_tys, HashMap::new());
        table.const_ty_keys = replace(&mut self.const_ty_keys, Vec::new());
        table.const_vals = replace(&mut self.const_vals, HashMap::new());
        table.const_val_keys = replace(&mut self.const_val_keys, Vec::new());
        table.def_names = replace(&mut self.def_names, HashMap::new());
        table.def_name_keys = replace(&mut self.def_name_keys, Vec::new());
        table.adt_named_fields = replace(&mut self.adt_named_fields, HashMap::new());
        table.adt_named_field_keys = replace(&mut self.adt_named_field_keys, Vec::new());
        table.adt_index_output = replace(&mut self.adt_index_output, HashMap::new());
        table.adt_index_output_keys = replace(&mut self.adt_index_output_keys, Vec::new());
        table.adt_deref_target = replace(&mut self.adt_deref_target, HashMap::new());
        table.adt_deref_target_keys = replace(&mut self.adt_deref_target_keys, Vec::new());
        table.assoc_ty_bound_eq = replace(&mut self.assoc_ty_bound_eq, HashMap::new());
        table.assoc_ty_bound_eq_keys = replace(&mut self.assoc_ty_bound_eq_keys, Vec::new());
        table.assoc_def_names = replace(&mut self.assoc_def_names, HashMap::new());
        table.assoc_def_name_keys = replace(&mut self.assoc_def_name_keys, Vec::new());
        table.trait_name_assoc = replace(&mut self.trait_name_assoc, HashMap::new());
        table.trait_name_assoc_keys = replace(&mut self.trait_name_assoc_keys, Vec::new());
        table.fn_param_kinds = replace(&mut self.fn_param_kinds, HashMap::new());
        table.fn_param_kind_keys = replace(&mut self.fn_param_kind_keys, Vec::new());
        table
    }

    /// Runs full type inference, trait/associated-type unification, `?` residual checking,
    /// lossless `as` verification, contracted-closure header verification, and scrutinee-enum
    /// pattern resolution across all files of the crate (standalone backwards-compatible wrapper).
    pub fn check_crate(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
    ) -> (table: TypeTable) with Diag + Alloc
        requires files.len() > 0usize
        ensures true
    {
        let empty_env = WorkspaceTypeEnv::new();
        self.check_crate_with_env(files, ast, res_map, &empty_env)
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Narrowing `u64 as u8` is always refused with `CastFixit::NarrowOrTruncate`.
#[simp]
pub law u64_as_u8_refused(is_ghost: bool)
    ensures check_as_cast(PrimTy::Int(IntTy::U64), PrimTy::Int(IntTy::U8), is_ghost)
        == CastCheck::Refused(CastFixit::NarrowOrTruncate)
    by simp([check_as_cast, IntTy::is_signed, IntTy::bits]);

/// Widening `u8 as u64` and `bool as Nat` are always lossless in both exec and ghost modes.
#[simp]
pub law lossless_widenings(is_ghost: bool)
    ensures check_as_cast(PrimTy::Int(IntTy::U8), PrimTy::Int(IntTy::U64), is_ghost) == CastCheck::Lossless
        && check_as_cast(PrimTy::Bool, PrimTy::Nat, is_ghost) == CastCheck::Lossless
        && check_as_cast(PrimTy::Int(IntTy::U64), PrimTy::Int(IntTy::Usize), is_ghost) == CastCheck::Lossless
    by simp([check_as_cast, IntTy::is_signed, IntTy::bits]);

/// Ghost `Int as Nat` is accepted with the `0 <= e` well-formedness obligation.
#[simp]
pub law ghost_int_as_nat_obligation()
    ensures check_as_cast(PrimTy::GhostInt, PrimTy::Nat, true) == CastCheck::GhostIntToNat
    by simp([check_as_cast]);

/// Pairing a `Try` exec return type with `ghost` tuple results always refuses `?` with
/// `TryDecision::ErrTryGhostResult` (`error[try-ghost-result]`).
#[simp]
pub law try_with_ghost_results_refused(op: TryShape, ret_shape: TryShape, sp: Span)
    ensures decide_try_operator(
        op,
        EnclosingRetCtx {
            is_closure: false,
            ret_is_open_infer: false,
            has_ghost_ret_parts: true,
            ret_try_shape: Option::Some(ret_shape),
            header_span: sp,
        },
    ) == TryDecision::ErrTryGhostResult
    by simp([decide_try_operator]);

/// On a non-`Try` enclosing return type, `e?` always performs `Fail<residual_ty>`.
#[simp]
pub law try_in_non_try_fn_performs_fail(op: TryShape, has_ghost: bool, sp: Span)
    ensures decide_try_operator(
        op,
        EnclosingRetCtx {
            is_closure: false,
            ret_is_open_infer: false,
            has_ghost_ret_parts: has_ghost,
            ret_try_shape: Option::None,
            header_span: sp,
        },
    ) == (TryDecision::PerformFail { ok_ty: op.ok_ty, residual_ty: op.residual_ty })
    by simp([decide_try_operator]);

/// `[T]` and `str` are unconditionally `!Sized`.
#[simp]
pub law slice_and_str_unsized(elem: TyId)
    ensures is_known_sized(&TyKind::Slice(elem)) == Option::Some(false)
        && is_known_sized(&TyKind::Prim(PrimTy::Str)) == Option::Some(false)
    by simp([is_known_sized]);
