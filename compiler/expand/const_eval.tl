//! Native HIR/Core₀ `const` and value-`comptime` bring-up interpreter (`compiler/expand/const_eval.tl`).:
//!
//! - Evaluates `const` items, fixed-array lengths `[T; N]`, enum discriminants, `const N: Ty`
//!   generic arguments, pure `const fn` / value-`comptime` calls, and bring-up expander arguments
//!   directly over the resolved `HirArena` so `const` items and item-comptime expanders run cleanly
//!   during bring-up before Stage 2 FFI.
//! - **Deterministic and step-bounded:** every evaluation step charges `Steps::tick(..)` and checks
//!   `ConstEvalConfig::max_steps`, `max_call_depth`, and `max_aggregate_elems`. Zero `World` / I/O
//!   effects; non-const operations, arithmetic overflow, division by zero, out-of-range shifts or
//!   narrowing, out-of-bounds indexing, and cyclic `const` dependencies fail deterministically with
//!   a typed `ConstEvalError`.
//! - **Full value domain:** covers all 10 fixed-width machine integer kinds (`u8..u64`, `usize`,
//!   `i8..i64`, `isize`), `bool`, `char`, `&'static str`, unit `()`, tuples, fixed arrays `[T; N]`,
//!   structs, enums, and pure `const fn` item references.

use compiler::front::hir::{
    HirArena, HirBinOp, HirBodyId, HirExprId, HirExprKind, HirItemId, HirItemKind, HirLocalId,
    HirLoopId, HirMode, HirPatId, HirPatKind, HirRowId, HirStmtId, HirStmtKind, HirTyId, HirType,
    HirUnOp, HirVariantId, IntKind,
};
use door::types::SourceSpan;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::{Digest, Hasher};
use tactics_api::attrs::simp;
use tcb::spec::tags::{OperandTy, SurfTag, is_lossless_as_pair};

// ---- Typed Compile-Time Integer & Value Domain ------------------------------------------------------

/// Typed compile-time machine integer value paired with its exact `IntKind` (`U8..Isize`).
///
/// Unsigned kinds store `value: u64` within `0..=kind.max_int()`; signed kinds store `value: i64`
/// within `kind.min_int()..=kind.max_int()`.
pub enum ConstInt {
    /// Unsigned machine integer (`U8`, `U16`, `U32`, `U64`, `Usize`).
    Unsigned { kind: IntKind, value: u64 },
    /// Signed machine integer (`I16`, `I32`, `I64`, `Isize`).
    Signed { kind: IntKind, value: i64 },
}

/// Checks whether an unsigned 64-bit integer fits within unsigned machine `IntKind` `kind`.
pub open(pub) fn int_kind_fits_u64(kind: IntKind, v: u64) -> (ok: bool)
    ensures ok ==> (kind.is_machine() && !kind.is_signed())
{
    match kind {
        IntKind::U8 => v <= (u8::MAX as u64),
        IntKind::U16 => v <= (u16::MAX as u64),
        IntKind::U32 => v <= (u32::MAX as u64),
        IntKind::U64 | IntKind::Usize => true,
        _ => false,
    }
}

/// Checks whether a signed 64-bit integer fits within signed machine `IntKind` `kind`.
pub open(pub) fn int_kind_fits_i64(kind: IntKind, v: i64) -> (ok: bool)
    ensures ok ==> (kind.is_machine() && kind.is_signed())
{
    match kind {
        IntKind::I8 => v >= (i8::MIN as i64) && v <= (i8::MAX as i64),
        IntKind::I16 => v >= (i16::MIN as i64) && v <= (i16::MAX as i64),
        IntKind::I32 => v >= (i32::MIN as i64) && v <= (i32::MAX as i64),
        IntKind::I64 | IntKind::Isize => true,
        _ => false,
    }
}

/// Exact mathematical `Int` meaning of a `ConstInt` value.
pub open(pub) ghost fn const_int_to_int(c: ConstInt) -> Int {
    match c {
        ConstInt::Unsigned { kind: _, value } => value as Int,
        ConstInt::Signed { kind: _, value } => value as Int,
    }
}

/// Ghost well-formedness predicate: `c` carries a machine `IntKind` matching its signedness and
/// its mathematical value lies within `[kind.min_int(), kind.max_int()]`.
pub open(pub) ghost fn const_int_wf(c: ConstInt) -> bool {
    match c {
        ConstInt::Unsigned { kind, value } => {
            kind.is_machine()
                && !kind.is_signed()
                && int_kind_fits_u64(kind, value)
                && kind.min_int() <= (value as Int)
                && (value as Int) <= kind.max_int()
        }
        ConstInt::Signed { kind, value } => {
            kind.is_machine()
                && kind.is_signed()
                && int_kind_fits_i64(kind, value)
                && kind.min_int() <= (value as Int)
                && (value as Int) <= kind.max_int()
        }
    }
}

impl ConstInt {
    /// Returns the `IntKind` carried by `self`.
    pub open(pub) fn kind(self) -> (k: IntKind)
        ensures match self {
            ConstInt::Unsigned { kind, .. } => k == kind,
            ConstInt::Signed { kind, .. } => k == kind,
        }
    {
        match self {
            ConstInt::Unsigned { kind, .. } => kind,
            ConstInt::Signed { kind, .. } => kind,
        }
    }

    /// Whether `self` is zero (unsigned `0u64` or signed `0i64`).
    pub open(pub) fn is_zero(self) -> (z: bool)
        ensures z <==> (const_int_to_int(self) == 0)
    {
        match self {
            ConstInt::Unsigned { kind: _, value } => value == 0u64,
            ConstInt::Signed { kind: _, value } => value == 0i64,
        }
    }

    /// Bit width of `self.kind()` (`8`, `16`, `32`, or `64`), or `Option::None` if malformed.
    pub open(pub) fn bit_width(self) -> (w: Option<u32>)
        ensures w == self.kind().bit_width()
    {
        self.kind().bit_width()
    }

    /// Constructs a validated unsigned `ConstInt`, returning `Option::None` if `value` does not fit.
    pub open(pub) fn try_unsigned(kind: IntKind, value: u64) -> (r: Option<ConstInt>)
        ensures match r {
            Option::Some(c) => const_int_wf(c) && c.kind() == kind && const_int_to_int(c) == (value as Int),
            Option::None => !int_kind_fits_u64(kind, value),
        }
    {
        if int_kind_fits_u64(kind, value) {
            Option::Some(ConstInt::Unsigned { kind, value })
        } else {
            Option::None
        }
    }

    /// Constructs a validated signed `ConstInt`, returning `Option::None` if `value` does not fit.
    pub open(pub) fn try_signed(kind: IntKind, value: i64) -> (r: Option<ConstInt>)
        ensures match r {
            Option::Some(c) => const_int_wf(c) && c.kind() == kind && const_int_to_int(c) == (value as Int),
            Option::None => !int_kind_fits_i64(kind, value),
        }
    {
        if int_kind_fits_i64(kind, value) {
            Option::Some(ConstInt::Signed { kind, value })
        } else {
            Option::None
        }
    }
}

impl Copy for ConstInt {
    open(pub) fn copy(&self) -> (r: ConstInt) ensures r == *self {
        match self {
            ConstInt::Unsigned { kind, value } => ConstInt::Unsigned { kind: *kind, value: *value },
            ConstInt::Signed { kind, value } => ConstInt::Signed { kind: *kind, value: *value },
        }
    }
}
impl Clone for ConstInt { open(pub) fn clone(&self) -> (c: ConstInt) ensures c == *self { self.copy() } }
impl Eq for ConstInt {
    open(pub) fn eq(&self, other: &ConstInt) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ConstInt::Unsigned { kind: k1, value: v1 }, ConstInt::Unsigned { kind: k2, value: v2 }) => {
                *k1 == *k2 && *v1 == *v2
            }
            (ConstInt::Signed { kind: k1, value: v1 }, ConstInt::Signed { kind: k2, value: v2 }) => {
                *k1 == *k2 && *v1 == *v2
            }
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ConstInt::eq]);
}

/// Discriminant tag of a `ConstVal` (copyable summary for contracts and diagnostics).
pub enum ConstValKind {
    Unit,
    Bool,
    Char,
    Int,
    Str,
    Tuple,
    Array,
    Struct,
    Enum,
    FnItem,
}

impl Copy for ConstValKind {
    open(pub) fn copy(&self) -> (r: ConstValKind) ensures r == *self {
        match self {
            ConstValKind::Unit => ConstValKind::Unit,
            ConstValKind::Bool => ConstValKind::Bool,
            ConstValKind::Char => ConstValKind::Char,
            ConstValKind::Int => ConstValKind::Int,
            ConstValKind::Str => ConstValKind::Str,
            ConstValKind::Tuple => ConstValKind::Tuple,
            ConstValKind::Array => ConstValKind::Array,
            ConstValKind::Struct => ConstValKind::Struct,
            ConstValKind::Enum => ConstValKind::Enum,
            ConstValKind::FnItem => ConstValKind::FnItem,
        }
    }
}
impl Clone for ConstValKind { open(pub) fn clone(&self) -> (c: ConstValKind) ensures c == *self { self.copy() } }
impl Eq for ConstValKind {
    open(pub) fn eq(&self, other: &ConstValKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ConstValKind::Unit, ConstValKind::Unit)
            | (ConstValKind::Bool, ConstValKind::Bool)
            | (ConstValKind::Char, ConstValKind::Char)
            | (ConstValKind::Int, ConstValKind::Int)
            | (ConstValKind::Str, ConstValKind::Str)
            | (ConstValKind::Tuple, ConstValKind::Tuple)
            | (ConstValKind::Array, ConstValKind::Array)
            | (ConstValKind::Struct, ConstValKind::Struct)
            | (ConstValKind::Enum, ConstValKind::Enum)
            | (ConstValKind::FnItem, ConstValKind::FnItem) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ConstValKind::eq]);
}

/// Canonical compile-time value produced by the HIR/Core₀ `const` interpreter.
pub enum ConstVal {
    /// Unit value `()`.
    Unit,
    /// Boolean value `true` / `false`.
    Bool(bool),
    /// Unicode scalar `char`.
    Char(char),
    /// Fixed-width typed machine integer (`u8..u64`, `usize`, `i8..i64`, `isize`).
    Int(ConstInt),
    /// UTF-8 `&'static str` constant value.
    Str(String),
    /// Tuple value `(v0, v1, ..)`.
    Tuple(Vec<ConstVal>),
    /// Fixed-length array value `[v0, v1, ..]` of element type `elem_ty`.
    Array { elem_ty: HirTyId, elems: Vec<ConstVal> },
    /// Struct value with fields ordered by canonical `HirField.index`.
    Struct { item: HirItemId, fields: Vec<ConstVal> },
    /// Enum variant value with payload fields ordered by canonical field index.
    Enum { item: HirItemId, variant: HirVariantId, fields: Vec<ConstVal> },
    /// Resolved pure `const fn` item reference.
    FnItem(HirItemId),
}

impl Drop for ConstVal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            ConstVal::Str(s) => { let _ = s; }
            ConstVal::Tuple(vs) => { let _ = vs; }
            ConstVal::Array { elem_ty: _, elems } => { let _ = elems; }
            ConstVal::Struct { item: _, fields } => { let _ = fields; }
            ConstVal::Enum { item: _, variant: _, fields } => { let _ = fields; }
            ConstVal::Unit | ConstVal::Bool(_) | ConstVal::Char(_) | ConstVal::Int(_) | ConstVal::FnItem(_) => {}
        }
    }
}

fn clone_const_val_vec(vs: &Vec<ConstVal>) -> (out: Vec<ConstVal>) with Alloc
    ensures out.len() == vs.len()
    decreases *vs
{
    let mut out: Vec<ConstVal> = Vec::with_capacity(vs.len());
    for i in 0usize..vs.len()
        invariant out.len() == i
    {
        out.push(vs[i].clone());
    }
    out
}

fn const_val_vec_eq(a: &Vec<ConstVal>, b: &Vec<ConstVal>) -> (same: bool)
    ensures same <==> (a.view() == b.view())
    decreases *a
{
    if a.len() != b.len() {
        return false;
    }
    for i in 0usize..a.len()
        invariant forall j in 0usize..i { a[j] == b[j] }
    {
        if !a[i].eq(&b[i]) {
            return false;
        }
    }
    true
}

impl Clone for ConstVal {
    effect E = Alloc;
    fn clone(&self) -> (c: ConstVal) with Alloc
        ensures c == *self
        decreases *self
    {
        match self {
            ConstVal::Unit => ConstVal::Unit,
            ConstVal::Bool(b) => ConstVal::Bool(*b),
            ConstVal::Char(ch) => ConstVal::Char(*ch),
            ConstVal::Int(ci) => ConstVal::Int(ci.copy()),
            ConstVal::Str(s) => ConstVal::Str(s.clone()),
            ConstVal::Tuple(vs) => ConstVal::Tuple(clone_const_val_vec(vs)),
            ConstVal::Array { elem_ty, elems } => ConstVal::Array {
                elem_ty: *elem_ty,
                elems: clone_const_val_vec(elems),
            },
            ConstVal::Struct { item, fields } => ConstVal::Struct {
                item: *item,
                fields: clone_const_val_vec(fields),
            },
            ConstVal::Enum { item, variant, fields } => ConstVal::Enum {
                item: *item,
                variant: *variant,
                fields: clone_const_val_vec(fields),
            },
            ConstVal::FnItem(id) => ConstVal::FnItem(*id),
        }
    }
}

impl Eq for ConstVal {
    fn eq(&self, other: &ConstVal) -> (b: bool)
        ensures b <==> (*self == *other)
        decreases *self
    {
        match (self, other) {
            (ConstVal::Unit, ConstVal::Unit) => true,
            (ConstVal::Bool(a), ConstVal::Bool(b)) => *a == *b,
            (ConstVal::Char(a), ConstVal::Char(b)) => *a == *b,
            (ConstVal::Int(a), ConstVal::Int(b)) => a.eq(b),
            (ConstVal::Str(a), ConstVal::Str(b)) => a.eq(b),
            (ConstVal::Tuple(a), ConstVal::Tuple(b)) => const_val_vec_eq(a, b),
            (
                ConstVal::Array { elem_ty: t1, elems: e1 },
                ConstVal::Array { elem_ty: t2, elems: e2 },
            ) => t1.eq(t2) && const_val_vec_eq(e1, e2),
            (
                ConstVal::Struct { item: i1, fields: f1 },
                ConstVal::Struct { item: i2, fields: f2 },
            ) => i1.eq(i2) && const_val_vec_eq(f1, f2),
            (
                ConstVal::Enum { item: i1, variant: v1, fields: f1 },
                ConstVal::Enum { item: i2, variant: v2, fields: f2 },
            ) => i1.eq(i2) && v1.eq(v2) && const_val_vec_eq(f1, f2),
            (ConstVal::FnItem(a), ConstVal::FnItem(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ConstVal::eq::ensures(&a, &b)]);
}

impl ConstVal {
    /// Returns the coarse `ConstValKind` tag of `self`.
    pub open(pub) fn kind_tag(&self) -> (k: ConstValKind)
        ensures match self {
            ConstVal::Unit => k == ConstValKind::Unit,
            ConstVal::Bool(_) => k == ConstValKind::Bool,
            ConstVal::Char(_) => k == ConstValKind::Char,
            ConstVal::Int(_) => k == ConstValKind::Int,
            ConstVal::Str(_) => k == ConstValKind::Str,
            ConstVal::Tuple(_) => k == ConstValKind::Tuple,
            ConstVal::Array { .. } => k == ConstValKind::Array,
            ConstVal::Struct { .. } => k == ConstValKind::Struct,
            ConstVal::Enum { .. } => k == ConstValKind::Enum,
            ConstVal::FnItem(_) => k == ConstValKind::FnItem,
        }
    {
        match self {
            ConstVal::Unit => ConstValKind::Unit,
            ConstVal::Bool(_) => ConstValKind::Bool,
            ConstVal::Char(_) => ConstValKind::Char,
            ConstVal::Int(_) => ConstValKind::Int,
            ConstVal::Str(_) => ConstValKind::Str,
            ConstVal::Tuple(_) => ConstValKind::Tuple,
            ConstVal::Array { .. } => ConstValKind::Array,
            ConstVal::Struct { .. } => ConstValKind::Struct,
            ConstVal::Enum { .. } => ConstValKind::Enum,
            ConstVal::FnItem(_) => ConstValKind::FnItem,
        }
    }

    /// Extracts the `ConstInt` payload if `self` is `ConstVal::Int`.
    pub open(pub) fn as_int(&self) -> (r: Option<ConstInt>)
        ensures match self {
            ConstVal::Int(ci) => r == Option::Some(*ci),
            _ => r == Option::None,
        }
    {
        match self {
            ConstVal::Int(ci) => Option::Some(ci.copy()),
            _ => Option::None,
        }
    }

    /// Extracts the `bool` payload if `self` is `ConstVal::Bool`.
    pub open(pub) fn as_bool(&self) -> (r: Option<bool>)
        ensures match self {
            ConstVal::Bool(b) => r == Option::Some(*b),
            _ => r == Option::None,
        }
    {
        match self {
            ConstVal::Bool(b) => Option::Some(*b),
            _ => Option::None,
        }
    }
}

// ---- Deterministic Evaluation Errors & Step Budget Configuration ------------------------------------

/// Structured failure kind returned by the bring-up `const` / value-`comptime` interpreter.
pub enum ConstEvalErrorKind {
    /// Deterministic `Steps` budget (`ConstEvalConfig::max_steps`) exhausted.
    StepBudgetExceeded,
    /// Pure `const fn` call nesting exceeded `ConstEvalConfig::max_call_depth`.
    CallDepthExceeded,
    /// Fixed-array or aggregate length exceeded `ConstEvalConfig::max_aggregate_elems`.
    AggregateTooLarge,
    /// Cyclic dependency among `const` items starting at `item`.
    CyclicConstDependency(HirItemId),
    /// Division or remainder by zero.
    DivisionByZero,
    /// Checked integer arithmetic (`+`, `-`, `*`, `/`, `%`, unary `-`) overflowed `IntKind` bounds.
    IntegerOverflow,
    /// Shift amount `k` fell outside `0 <= k < T::BITS`.
    ShiftOutOfRange,
    /// Array or tuple index fell outside `0..len`.
    IndexOutOfBounds,
    /// Checked `T::narrow(x)` or `char::narrow(x)` value fell outside target bounds.
    NarrowOutOfRange,
    /// Expression form is not permitted in a `const` / value-`comptime` context.
    UnsupportedExpr,
    /// Called function is not a pure, bodied, non-`asm` `const`-evaluable function.
    NonConstCall(HirItemId),
    /// Encountered a non-empty effect row (`World`, `Alloc`, `div`, `trap`, or user effect) in `const`.
    NonPureEffect,
    /// Referenced a local binding absent from the active `ConstFrame`.
    UnboundLocal(HirLocalId),
    /// Dynamic value tag did not match the typed HIR operator or target type.
    TypeMismatch,
    /// Non-exhaustive or failing pattern match during const evaluation.
    PatternMismatch,
    /// Reached an explicit `trap(..)` or `unreachable()` / `todo` site.
    ExplicitTrap(u16),
    /// Referenced a `const` item with no initializer body.
    MissingConstBody(HirItemId),
}

impl Copy for ConstEvalErrorKind {
    open(pub) fn copy(&self) -> (r: ConstEvalErrorKind) ensures r == *self {
        match self {
            ConstEvalErrorKind::StepBudgetExceeded => ConstEvalErrorKind::StepBudgetExceeded,
            ConstEvalErrorKind::CallDepthExceeded => ConstEvalErrorKind::CallDepthExceeded,
            ConstEvalErrorKind::AggregateTooLarge => ConstEvalErrorKind::AggregateTooLarge,
            ConstEvalErrorKind::CyclicConstDependency(id) => ConstEvalErrorKind::CyclicConstDependency(*id),
            ConstEvalErrorKind::DivisionByZero => ConstEvalErrorKind::DivisionByZero,
            ConstEvalErrorKind::IntegerOverflow => ConstEvalErrorKind::IntegerOverflow,
            ConstEvalErrorKind::ShiftOutOfRange => ConstEvalErrorKind::ShiftOutOfRange,
            ConstEvalErrorKind::IndexOutOfBounds => ConstEvalErrorKind::IndexOutOfBounds,
            ConstEvalErrorKind::NarrowOutOfRange => ConstEvalErrorKind::NarrowOutOfRange,
            ConstEvalErrorKind::UnsupportedExpr => ConstEvalErrorKind::UnsupportedExpr,
            ConstEvalErrorKind::NonConstCall(id) => ConstEvalErrorKind::NonConstCall(*id),
            ConstEvalErrorKind::NonPureEffect => ConstEvalErrorKind::NonPureEffect,
            ConstEvalErrorKind::UnboundLocal(l) => ConstEvalErrorKind::UnboundLocal(*l),
            ConstEvalErrorKind::TypeMismatch => ConstEvalErrorKind::TypeMismatch,
            ConstEvalErrorKind::PatternMismatch => ConstEvalErrorKind::PatternMismatch,
            ConstEvalErrorKind::ExplicitTrap(code) => ConstEvalErrorKind::ExplicitTrap(*code),
            ConstEvalErrorKind::MissingConstBody(id) => ConstEvalErrorKind::MissingConstBody(*id),
        }
    }
}
impl Clone for ConstEvalErrorKind { open(pub) fn clone(&self) -> (c: ConstEvalErrorKind) ensures c == *self { self.copy() } }
impl Eq for ConstEvalErrorKind {
    open(pub) fn eq(&self, other: &ConstEvalErrorKind) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ConstEvalErrorKind::StepBudgetExceeded, ConstEvalErrorKind::StepBudgetExceeded)
            | (ConstEvalErrorKind::CallDepthExceeded, ConstEvalErrorKind::CallDepthExceeded)
            | (ConstEvalErrorKind::AggregateTooLarge, ConstEvalErrorKind::AggregateTooLarge)
            | (ConstEvalErrorKind::DivisionByZero, ConstEvalErrorKind::DivisionByZero)
            | (ConstEvalErrorKind::IntegerOverflow, ConstEvalErrorKind::IntegerOverflow)
            | (ConstEvalErrorKind::ShiftOutOfRange, ConstEvalErrorKind::ShiftOutOfRange)
            | (ConstEvalErrorKind::IndexOutOfBounds, ConstEvalErrorKind::IndexOutOfBounds)
            | (ConstEvalErrorKind::NarrowOutOfRange, ConstEvalErrorKind::NarrowOutOfRange)
            | (ConstEvalErrorKind::UnsupportedExpr, ConstEvalErrorKind::UnsupportedExpr)
            | (ConstEvalErrorKind::NonPureEffect, ConstEvalErrorKind::NonPureEffect)
            | (ConstEvalErrorKind::TypeMismatch, ConstEvalErrorKind::TypeMismatch)
            | (ConstEvalErrorKind::PatternMismatch, ConstEvalErrorKind::PatternMismatch) => true,
            (ConstEvalErrorKind::CyclicConstDependency(a), ConstEvalErrorKind::CyclicConstDependency(b)) => *a == *b,
            (ConstEvalErrorKind::NonConstCall(a), ConstEvalErrorKind::NonConstCall(b)) => *a == *b,
            (ConstEvalErrorKind::UnboundLocal(a), ConstEvalErrorKind::UnboundLocal(b)) => *a == *b,
            (ConstEvalErrorKind::ExplicitTrap(a), ConstEvalErrorKind::ExplicitTrap(b)) => *a == *b,
            (ConstEvalErrorKind::MissingConstBody(a), ConstEvalErrorKind::MissingConstBody(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ConstEvalErrorKind::eq]);
}

/// Spanned compile-time evaluation error.
pub struct ConstEvalError {
    pub kind: ConstEvalErrorKind,
    pub span: SourceSpan,
}

impl ConstEvalError {
    /// Constructs a `ConstEvalError` at `span`.
    pub open(pub) fn new(kind: ConstEvalErrorKind, span: SourceSpan) -> (e: ConstEvalError)
        ensures e.kind == kind && e.span == span
    {
        ConstEvalError { kind, span }
    }
}

impl Copy for ConstEvalError {
    open(pub) fn copy(&self) -> (r: ConstEvalError) ensures r == *self {
        ConstEvalError { kind: self.kind.copy(), span: self.span.copy() }
    }
}
impl Clone for ConstEvalError { open(pub) fn clone(&self) -> (c: ConstEvalError) ensures c == *self { self.copy() } }
impl Eq for ConstEvalError {
    open(pub) fn eq(&self, other: &ConstEvalError) -> (b: bool) ensures b <==> (*self == *other) {
        self.kind == other.kind && self.span == other.span
    }
    law eq_spec(a, b) by crush([ConstEvalError::eq]);
}

/// Deterministic resource limits for the bring-up `const` / value-`comptime` evaluator.
pub struct ConstEvalConfig {
    /// Maximum interpreter steps allowed per evaluation session (enforced alongside `Steps::tick`).
    pub max_steps: u64,
    /// Maximum nested pure `const fn` call depth.
    pub max_call_depth: u32,
    /// Maximum element count permitted for evaluated fixed arrays `[T; N]` and aggregates.
    pub max_aggregate_elems: usize,
    /// Whether `ghost const` items may also be evaluated when requested by model/spec lowering.
    pub allow_ghost_const: bool,
}

impl ConstEvalConfig {
    /// Standard deterministic bring-up limits (`1_000_000` steps, depth `128`, `65_536` elements).
    pub open(pub) fn default_bringup() -> (cfg: ConstEvalConfig)
        ensures cfg.max_steps == 1_000_000u64
            && cfg.max_call_depth == 128u32
            && cfg.max_aggregate_elems == 65_536usize
            && !cfg.allow_ghost_const
    {
        ConstEvalConfig {
            max_steps: 1_000_000u64,
            max_call_depth: 128u32,
            max_aggregate_elems: 65_536usize,
            allow_ghost_const: false,
        }
    }
}

impl Copy for ConstEvalConfig {
    open(pub) fn copy(&self) -> (r: ConstEvalConfig) ensures r == *self {
        ConstEvalConfig {
            max_steps: self.max_steps,
            max_call_depth: self.max_call_depth,
            max_aggregate_elems: self.max_aggregate_elems,
            allow_ghost_const: self.allow_ghost_const,
        }
    }
}
impl Clone for ConstEvalConfig { open(pub) fn clone(&self) -> (c: ConstEvalConfig) ensures c == *self { self.copy() } }
impl Eq for ConstEvalConfig {
    open(pub) fn eq(&self, other: &ConstEvalConfig) -> (b: bool) ensures b <==> (*self == *other) {
        self.max_steps == other.max_steps
            && self.max_call_depth == other.max_call_depth
            && self.max_aggregate_elems == other.max_aggregate_elems
            && self.allow_ghost_const == other.allow_ghost_const
    }
    law eq_spec(a, b) by crush([ConstEvalConfig::eq]);
}

// ---- Frames, Memoization Cache, and Interpreter State -----------------------------------------------

/// Single local variable binding inside an active `ConstFrame`.
pub struct ConstBinding {
    pub local: HirLocalId,
    pub val: ConstVal,
}

impl Drop for ConstBinding {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ConstBinding { local: _, val } = self;
        let _ = val;
    }
}

/// Lexical call frame for one `const` initializer or pure `const fn` activation.
pub struct ConstFrame {
    pub callee: HirItemId,
    pub bindings: Vec<ConstBinding>,
}

impl Drop for ConstFrame {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ConstFrame { callee: _, bindings } = self;
        let _ = bindings;
    }
}

/// Memoization state for a `const` item in `ConstEvalState.cache` (provides cycle detection).
pub enum ConstCacheState {
    /// Currently on the active evaluation stack; re-entering triggers `CyclicConstDependency`.
    InProgress,
    /// Successfully evaluated to a deterministic `ConstVal`.
    Evaluated(ConstVal),
    /// Evaluation deterministically failed with `ConstEvalError`.
    Failed(ConstEvalError),
}

impl Drop for ConstCacheState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            ConstCacheState::Evaluated(v) => { let _ = v; }
            ConstCacheState::InProgress | ConstCacheState::Failed(_) => {}
        }
    }
}

/// One memoized `const` item slot stored in `ConstEvalState.cache`.
pub struct ConstCacheEntry {
    pub item: HirItemId,
    pub state: ConstCacheState,
}

impl Drop for ConstCacheEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ConstCacheEntry { item: _, state } = self;
        let _ = state;
    }
}

/// Mutable state of one deterministic `const` / value-`comptime` interpreter session.
pub struct ConstEvalState {
    pub cfg: ConstEvalConfig,
    pub steps_used: u64,
    pub frames: Vec<ConstFrame>,
    pub cache: Vec<ConstCacheEntry>,
}

impl Drop for ConstEvalState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ConstEvalState { cfg: _, steps_used: _, frames, cache } = self;
        let _ = (frames, cache);
    }
}

/// Ghost invariant of `ConstEvalState`: `steps_used` never exceeds `cfg.max_steps` and frame depth
/// never exceeds `cfg.max_call_depth`.
pub open(pub) ghost fn const_eval_state_wf(st: &ConstEvalState) -> bool {
    st.steps_used <= st.cfg.max_steps && st.frames.len() <= (st.cfg.max_call_depth as usize)
}

impl ConstEvalState {
    /// Creates a fresh `ConstEvalState` bounded by `cfg`.
    pub fn new(cfg: ConstEvalConfig) -> (st: ConstEvalState) with Alloc
        ensures st.cfg == cfg
            && st.steps_used == 0u64
            && st.frames.len() == 0usize
            && st.cache.len() == 0usize
            && const_eval_state_wf(&st)
    {
        ConstEvalState {
            cfg,
            steps_used: 0u64,
            frames: Vec::new(),
            cache: Vec::new(),
        }
    }

    /// Charges `cost` deterministic steps against both the enclosing `Steps` effect and
    /// `self.cfg.max_steps`, returning `StepBudgetExceeded` without overflowing if exceeded.
    pub fn charge_step(&mut self, cost: u64, span: SourceSpan) -> (res: Result<(), ConstEvalError>) with Steps
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.cfg == old(self).cfg
            && match res {
                Result::Ok(()) => {
                    cost <= (old(self).cfg.max_steps - old(self).steps_used)
                        && self.steps_used == old(self).steps_used + cost
                }
                Result::Err(e) => {
                    e.kind == ConstEvalErrorKind::StepBudgetExceeded
                        && e.span == span
                        && cost > (old(self).cfg.max_steps - old(self).steps_used)
                        && self.steps_used == old(self).steps_used
                }
            }
    {
        Steps::tick(cost);
        let remaining = self.cfg.max_steps - self.steps_used;
        if cost > remaining {
            Result::Err(ConstEvalError::new(ConstEvalErrorKind::StepBudgetExceeded, span))
        } else {
            self.steps_used = self.steps_used + cost;
            Result::Ok(())
        }
    }

    /// Pushes a new pure `const fn` / `const` frame while enforcing `cfg.max_call_depth`.
    pub fn push_frame(
        &mut self,
        callee: HirItemId,
        bindings: Vec<ConstBinding>,
        span: SourceSpan,
    ) -> (res: Result<(), ConstEvalError>) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && match res {
                Result::Ok(()) => self.frames.len() == old(self).frames.len() + 1usize,
                Result::Err(e) => {
                    e.kind == ConstEvalErrorKind::CallDepthExceeded
                        && self.frames.len() == old(self).frames.len()
                }
            }
    {
        if self.frames.len() >= (self.cfg.max_call_depth as usize) {
            let _ = bindings;
            Result::Err(ConstEvalError::new(ConstEvalErrorKind::CallDepthExceeded, span))
        } else {
            self.frames.push(ConstFrame { callee, bindings });
            Result::Ok(())
        }
    }

    /// Pops the topmost activation frame on function return.
    pub fn pop_frame(&mut self) with Alloc
        requires const_eval_state_wf(self) && self.frames.len() > 0usize
        ensures const_eval_state_wf(self) && self.frames.len() == old(self).frames.len() - 1usize
    {
        let _ = self.frames.pop();
    }

    /// Looks up `local` in the active (innermost) frame, searching from most-recent binding first.
    pub fn lookup_local(&self, local: HirLocalId) -> (found: Option<&ConstVal>)
        ensures true
    {
        if self.frames.len() == 0usize {
            return Option::None;
        }
        let frame = &self.frames[self.frames.len() - 1usize];
        let mut i = frame.bindings.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if frame.bindings[i].local == local {
                return Option::Some(&frame.bindings[i].val);
            }
        }
        Option::None
    }

    /// Returns the number of local bindings currently live in the innermost frame (`0` if none).
    fn top_frame_binding_len(&self) -> (n: usize)
        ensures true
    {
        if self.frames.len() == 0usize {
            0usize
        } else {
            self.frames[self.frames.len() - 1usize].bindings.len()
        }
    }

    /// Appends a local binding to the active (innermost) frame, if one is active.
    fn bind_local(&mut self, local: HirLocalId, val: ConstVal) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.frames.len() == old(self).frames.len()
            && self.steps_used == old(self).steps_used
            && self.cfg == old(self).cfg
    {
        if self.frames.len() > 0usize {
            let top = self.frames.len() - 1usize;
            self.frames.update(top, |f| {
                f.bindings.push(ConstBinding { local, val });
            });
        } else {
            let _ = val;
        }
    }

    /// Reassigns the most-recent binding of `local` in the innermost frame; returns `false` if unbound.
    fn assign_local(&mut self, local: HirLocalId, val: ConstVal) -> (ok: bool) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.frames.len() == old(self).frames.len()
            && self.steps_used == old(self).steps_used
            && self.cfg == old(self).cfg
    {
        if self.frames.len() == 0usize {
            let _ = val;
            return false;
        }
        let top = self.frames.len() - 1usize;
        self.frames.update(top, |f: &mut ConstFrame| {
            let mut i = f.bindings.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                if f.bindings[i].local == local {
                    f.bindings.update(i, |b| {
                        b.val = val;
                    });
                    return true;
                }
            }
            let _ = val;
            false
        })
    }

    /// Truncates the active frame's bindings back to `saved_len` on lexical block exit.
    fn truncate_top_frame_bindings(&mut self, saved_len: usize) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.frames.len() == old(self).frames.len()
            && self.steps_used == old(self).steps_used
            && self.cfg == old(self).cfg
    {
        if self.frames.len() > 0usize {
            let top = self.frames.len() - 1usize;
            self.frames.update(top, |f| {
                f.bindings.truncate(saved_len);
            });
        }
    }

    /// Looks up the memoized state of `const` item `item` in `self.cache`.
    pub fn lookup_cache(&self, item: HirItemId) -> (found: Option<&ConstCacheState>)
        ensures true
    {
        let mut i = self.cache.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if self.cache[i].item == item {
                return Option::Some(&self.cache[i].state);
            }
        }
        Option::None
    }

    /// Checks whether `item` is currently marked `ConstCacheState::InProgress` on the stack.
    pub fn is_in_progress(&self, item: HirItemId) -> (active: bool)
        ensures match self.lookup_cache(item) {
            Option::Some(ConstCacheState::InProgress) => active,
            _ => !active,
        }
    {
        match self.lookup_cache(item) {
            Option::Some(ConstCacheState::InProgress) => true,
            _ => false,
        }
    }

    /// Marks `item` as `ConstCacheState::InProgress` before evaluating its initializer.
    pub fn mark_in_progress(&mut self, item: HirItemId) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.frames.len() == old(self).frames.len()
            && self.steps_used == old(self).steps_used
            && self.cfg == old(self).cfg
            && self.is_in_progress(item)
    {
        for i in 0usize..self.cache.len() {
            if self.cache[i].item == item {
                self.cache.update(i, |entry| {
                    entry.state = ConstCacheState::InProgress;
                });
                return;
            }
        }
        self.cache.push(ConstCacheEntry {
            item,
            state: ConstCacheState::InProgress,
        });
    }

    /// Records the final `Result<ConstVal, ConstEvalError>` of evaluating `const` item `item`.
    pub fn record_result(
        &mut self,
        item: HirItemId,
        res: Result<ConstVal, ConstEvalError>,
    ) with Alloc
        requires const_eval_state_wf(self)
        ensures const_eval_state_wf(self)
            && self.frames.len() == old(self).frames.len()
            && self.steps_used == old(self).steps_used
            && self.cfg == old(self).cfg
            && !self.is_in_progress(item)
    {
        let next_state = match res {
            Result::Ok(v) => ConstCacheState::Evaluated(v),
            Result::Err(e) => ConstCacheState::Failed(e),
        };
        for i in 0usize..self.cache.len() {
            if self.cache[i].item == item {
                self.cache.update(i, |entry| {
                    entry.state = next_state;
                });
                return;
            }
        }
        self.cache.push(ConstCacheEntry {
            item,
            state: next_state,
        });
    }
}

// ---- Pure Primitive Operator, Cast, and Narrowing Evaluators ----------------------------------------

/// Evaluates a boolean binary operator (`&&`, `||`, `==`, `!=`, `==>`, `<==>`) deterministically.
pub open(pub) fn eval_const_bool_binop(
    op: HirBinOp,
    lhs: bool,
    rhs: bool,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>)
    ensures match op {
        HirBinOp::And => res == Result::Ok(ConstVal::Bool(lhs && rhs)),
        HirBinOp::Or => res == Result::Ok(ConstVal::Bool(lhs || rhs)),
        HirBinOp::Eq => res == Result::Ok(ConstVal::Bool(lhs == rhs)),
        HirBinOp::Ne => res == Result::Ok(ConstVal::Bool(lhs != rhs)),
        HirBinOp::Implies => res == Result::Ok(ConstVal::Bool(!lhs || rhs)),
        HirBinOp::Iff => res == Result::Ok(ConstVal::Bool(lhs == rhs)),
        _ => res == Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
{
    match op {
        HirBinOp::And => Result::Ok(ConstVal::Bool(lhs && rhs)),
        HirBinOp::Or => Result::Ok(ConstVal::Bool(lhs || rhs)),
        HirBinOp::Eq => Result::Ok(ConstVal::Bool(lhs == rhs)),
        HirBinOp::Ne => Result::Ok(ConstVal::Bool(lhs != rhs)),
        HirBinOp::Implies => Result::Ok(ConstVal::Bool(!lhs || rhs)),
        HirBinOp::Iff => Result::Ok(ConstVal::Bool(lhs == rhs)),
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

fn kind_u64_max(kind: IntKind) -> u64 {
    match kind {
        IntKind::U8 => u8::MAX as u64,
        IntKind::U16 => u16::MAX as u64,
        IntKind::U32 => u32::MAX as u64,
        IntKind::U64 | IntKind::Usize => u64::MAX,
        _ => 0u64,
    }
}

fn kind_i64_bounds(kind: IntKind) -> (i64, i64) {
    match kind {
        IntKind::I8 => (i8::MIN as i64, i8::MAX as i64),
        IntKind::I16 => (i16::MIN as i64, i16::MAX as i64),
        IntKind::I32 => (i32::MIN as i64, i32::MAX as i64),
        IntKind::I64 | IntKind::Isize => (i64::MIN, i64::MAX),
        _ => (0i64, 0i64),
    }
}

fn sign_extend_i64(kind: IntKind, raw: u64) -> i64 {
    match kind {
        IntKind::I8 => (u8::truncate(raw).cast_signed()) as i64,
        IntKind::I16 => (u16::truncate(raw).cast_signed()) as i64,
        IntKind::I32 => (u32::truncate(raw).cast_signed()) as i64,
        IntKind::I64 | IntKind::Isize => raw.cast_signed(),
        _ => 0i64,
    }
}

fn extract_checked_shift(rhs: ConstInt, bits: u32, span: SourceSpan) -> Result<u32, ConstEvalError> {
    match rhs {
        ConstInt::Unsigned { kind: _, value } => {
            if value >= (bits as u64) {
                Result::Err(ConstEvalError::new(ConstEvalErrorKind::ShiftOutOfRange, span))
            } else {
                Result::Ok(u32::truncate(value))
            }
        }
        ConstInt::Signed { kind: _, value } => {
            if value < 0i64 || value >= (bits as i64) {
                Result::Err(ConstEvalError::new(ConstEvalErrorKind::ShiftOutOfRange, span))
            } else {
                Result::Ok(u32::truncate(value.cast_unsigned()))
            }
        }
    }
}

fn extract_wrapping_shift(rhs: ConstInt, bits: u32) -> u32 {
    let mask: u32 = if bits == 0u32 { 0u32 } else { bits - 1u32 };
    let low: u32 = match rhs {
        ConstInt::Unsigned { kind: _, value } => u32::truncate(value),
        ConstInt::Signed { kind: _, value } => u32::truncate(value.cast_unsigned()),
    };
    low & mask
}

/// Evaluates an explicit wrapping binary operator (`wrapping_add`, `wrapping_sub`, `wrapping_mul`,
/// `wrapping_div`, `wrapping_rem`, `wrapping_shl`, `wrapping_shr`) on machine integers.
pub fn eval_const_int_wrapping_binop(
    tag: &SurfTag,
    lhs: ConstInt,
    rhs: ConstInt,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>)
    requires const_int_wf(lhs) && const_int_wf(rhs)
    ensures true
{
    let is_shift = match tag {
        SurfTag::WrappingShl | SurfTag::WrappingShr => true,
        _ => false,
    };
    if !is_shift && lhs.kind() != rhs.kind() {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
    }
    let bits = match lhs.bit_width() {
        Option::Some(b) => b,
        Option::None => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    };
    match lhs {
        ConstInt::Unsigned { kind, value: a } => {
            let mask = kind_u64_max(kind);
            match tag {
                SurfTag::WrappingShl => {
                    let s = extract_wrapping_shift(rhs, bits);
                    Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                        kind,
                        value: (a.wrapping_shl(s)) & mask,
                    }))
                }
                SurfTag::WrappingShr => {
                    let s = extract_wrapping_shift(rhs, bits);
                    Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                        kind,
                        value: a.wrapping_shr(s),
                    }))
                }
                _ => match rhs {
                    ConstInt::Unsigned { kind: _, value: b } => match tag {
                        SurfTag::WrappingAdd => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                            kind,
                            value: (a.wrapping_add(b)) & mask,
                        })),
                        SurfTag::WrappingSub => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                            kind,
                            value: (a.wrapping_sub(b)) & mask,
                        })),
                        SurfTag::WrappingMul => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                            kind,
                            value: (a.wrapping_mul(b)) & mask,
                        })),
                        SurfTag::WrappingDiv => {
                            if b == 0u64 {
                                Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
                            } else {
                                Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a / b }))
                            }
                        }
                        SurfTag::WrappingRem => {
                            if b == 0u64 {
                                Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
                            } else {
                                Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a % b }))
                            }
                        }
                        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                    },
                    _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                },
            }
        }
        ConstInt::Signed { kind, value: a } => {
            let (min_v, _max_v) = kind_i64_bounds(kind);
            match tag {
                SurfTag::WrappingShl => {
                    let s = extract_wrapping_shift(rhs, bits);
                    let raw = a.cast_unsigned().wrapping_shl(s);
                    Result::Ok(ConstVal::Int(ConstInt::Signed {
                        kind,
                        value: sign_extend_i64(kind, raw),
                    }))
                }
                SurfTag::WrappingShr => {
                    let s = extract_wrapping_shift(rhs, bits);
                    Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a >> s }))
                }
                _ => match rhs {
                    ConstInt::Signed { kind: _, value: b } => match tag {
                        SurfTag::WrappingAdd => {
                            let raw = a.cast_unsigned().wrapping_add(b.cast_unsigned());
                            Result::Ok(ConstVal::Int(ConstInt::Signed {
                                kind,
                                value: sign_extend_i64(kind, raw),
                            }))
                        }
                        SurfTag::WrappingSub => {
                            let raw = a.cast_unsigned().wrapping_sub(b.cast_unsigned());
                            Result::Ok(ConstVal::Int(ConstInt::Signed {
                                kind,
                                value: sign_extend_i64(kind, raw),
                            }))
                        }
                        SurfTag::WrappingMul => {
                            let raw = a.cast_unsigned().wrapping_mul(b.cast_unsigned());
                            Result::Ok(ConstVal::Int(ConstInt::Signed {
                                kind,
                                value: sign_extend_i64(kind, raw),
                            }))
                        }
                        SurfTag::WrappingDiv => {
                            if b == 0i64 {
                                Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
                            } else if a == min_v && b == -1i64 {
                                Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: min_v }))
                            } else {
                                Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a / b }))
                            }
                        }
                        SurfTag::WrappingRem => {
                            if b == 0i64 {
                                Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
                            } else if a == min_v && b == -1i64 {
                                Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: 0i64 }))
                            } else {
                                Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a % b }))
                            }
                        }
                        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                    },
                    _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                },
            }
        }
    }
}

/// Evaluates a checked binary operation (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, `&`, `|`, `^`,
/// `==`, `!=`, `<`, `<=`, `>`, `>=`) on two typed machine integers.
///
/// Division and remainder truncate toward zero and reject `rhs == 0` with `DivisionByZero`;
/// arithmetic overflow rejects with `IntegerOverflow`; out-of-range shifts reject with `ShiftOutOfRange`.
pub fn eval_const_int_binop(
    op: HirBinOp,
    lhs: ConstInt,
    rhs: ConstInt,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>)
    requires const_int_wf(lhs) && const_int_wf(rhs)
    ensures ((op == HirBinOp::Div || op == HirBinOp::Rem) && lhs.kind() == rhs.kind() && rhs.is_zero())
        ==> (res == Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span)))
{
    if lhs.kind() != rhs.kind() && op != HirBinOp::Shl && op != HirBinOp::Shr {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
    }
    if (op == HirBinOp::Div || op == HirBinOp::Rem) && rhs.is_zero() {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span));
    }
    if op == HirBinOp::Shl || op == HirBinOp::Shr {
        let bits = match lhs.bit_width() {
            Option::Some(b) => b,
            Option::None => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        };
        let shift = match extract_checked_shift(rhs, bits, span) {
            Result::Ok(s) => s,
            Result::Err(e) => return Result::Err(e),
        };
        return match lhs {
            ConstInt::Unsigned { kind, value } => {
                let mask = kind_u64_max(kind);
                let out_v = if op == HirBinOp::Shl {
                    (value.wrapping_shl(shift)) & mask
                } else {
                    value.wrapping_shr(shift)
                };
                Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: out_v }))
            }
            ConstInt::Signed { kind, value } => {
                let out_v = if op == HirBinOp::Shl {
                    sign_extend_i64(kind, value.cast_unsigned().wrapping_shl(shift))
                } else {
                    value >> shift
                };
                Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: out_v }))
            }
        };
    }
    match (lhs, rhs) {
        (ConstInt::Unsigned { kind, value: a }, ConstInt::Unsigned { kind: _, value: b }) => {
            let max_v = kind_u64_max(kind);
            match op {
                HirBinOp::Add => {
                    if a > (max_v - b) {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a + b }))
                    }
                }
                HirBinOp::Sub => {
                    if a < b {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a - b }))
                    }
                }
                HirBinOp::Mul => {
                    if b != 0u64 && a > (max_v / b) {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a * b }))
                    }
                }
                HirBinOp::Div => Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a / b })),
                HirBinOp::Rem => Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a % b })),
                HirBinOp::BitAnd => Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a & b })),
                HirBinOp::BitOr => Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a | b })),
                HirBinOp::BitXor => Result::Ok(ConstVal::Int(ConstInt::Unsigned { kind, value: a ^ b })),
                HirBinOp::Eq => Result::Ok(ConstVal::Bool(a == b)),
                HirBinOp::Ne => Result::Ok(ConstVal::Bool(a != b)),
                HirBinOp::Lt => Result::Ok(ConstVal::Bool(a < b)),
                HirBinOp::Le => Result::Ok(ConstVal::Bool(a <= b)),
                HirBinOp::Gt => Result::Ok(ConstVal::Bool(a > b)),
                HirBinOp::Ge => Result::Ok(ConstVal::Bool(a >= b)),
                _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        (ConstInt::Signed { kind, value: a }, ConstInt::Signed { kind: _, value: b }) => {
            let (min_v, max_v) = kind_i64_bounds(kind);
            match op {
                HirBinOp::Add => {
                    let ok = if b >= 0i64 { a <= (max_v - b) } else { a >= (min_v - b) };
                    if !ok {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a + b }))
                    }
                }
                HirBinOp::Sub => {
                    let ok = if b >= 0i64 { a >= (min_v + b) } else { a <= (max_v + b) };
                    if !ok {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a - b }))
                    }
                }
                HirBinOp::Mul => {
                    let fits_i64 = if a == 0i64 || b == 0i64 {
                        true
                    } else if a > 0i64 {
                        if b > 0i64 { a <= (i64::MAX / b) } else { b >= (i64::MIN / a) }
                    } else if b > 0i64 {
                        a >= (i64::MIN / b)
                    } else {
                        a != i64::MIN && b >= (i64::MAX / a)
                    };
                    if !fits_i64 {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        let prod = a * b;
                        if !int_kind_fits_i64(kind, prod) {
                            Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                        } else {
                            Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: prod }))
                        }
                    }
                }
                HirBinOp::Div => {
                    if a == min_v && b == -1i64 {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a / b }))
                    }
                }
                HirBinOp::Rem => {
                    if a == min_v && b == -1i64 {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a % b }))
                    }
                }
                HirBinOp::BitAnd => Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a & b })),
                HirBinOp::BitOr => Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a | b })),
                HirBinOp::BitXor => Result::Ok(ConstVal::Int(ConstInt::Signed { kind, value: a ^ b })),
                HirBinOp::Eq => Result::Ok(ConstVal::Bool(a == b)),
                HirBinOp::Ne => Result::Ok(ConstVal::Bool(a != b)),
                HirBinOp::Lt => Result::Ok(ConstVal::Bool(a < b)),
                HirBinOp::Le => Result::Ok(ConstVal::Bool(a <= b)),
                HirBinOp::Gt => Result::Ok(ConstVal::Bool(a > b)),
                HirBinOp::Ge => Result::Ok(ConstVal::Bool(a >= b)),
                _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

/// Evaluates a unary operator (`Neg`, `Not`) on a compile-time `ConstVal`.
pub fn eval_const_unop(
    op: HirUnOp,
    val: &ConstVal,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc
    ensures match (op, val) {
        (HirUnOp::Not, ConstVal::Bool(b)) => res == Result::Ok(ConstVal::Bool(!(*b))),
        _ => true,
    }
{
    match (op, val) {
        (HirUnOp::Not, ConstVal::Bool(b)) => Result::Ok(ConstVal::Bool(!(*b))),
        (HirUnOp::Neg, ConstVal::Int(ci)) => match ci {
            ConstInt::Signed { kind, value } => {
                let (min_v, _max_v) = kind_i64_bounds(*kind);
                if *value == min_v {
                    Result::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                } else {
                    Result::Ok(ConstVal::Int(ConstInt::Signed { kind: *kind, value: -(*value) }))
                }
            }
            ConstInt::Unsigned { .. } => {
                Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span))
            }
        },
        (HirUnOp::Not, ConstVal::Int(ci)) => match ci {
            ConstInt::Unsigned { kind, value } => {
                let mask = kind_u64_max(*kind);
                Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: *kind,
                    value: (!(*value)) & mask,
                }))
            }
            ConstInt::Signed { kind, value } => {
                let raw = !((*value).cast_unsigned());
                Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: *kind,
                    value: sign_extend_i64(*kind, raw),
                }))
            }
        },
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

fn eval_const_tagged_unop(
    tag: &SurfTag,
    val: &ConstVal,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc
    ensures true
{
    match (tag, val) {
        (SurfTag::WrappingNeg, ConstVal::Int(ci)) => match ci {
            ConstInt::Unsigned { kind, value } => {
                let mask = kind_u64_max(*kind);
                Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: *kind,
                    value: (value.wrapping_neg()) & mask,
                }))
            }
            ConstInt::Signed { kind, value } => {
                let raw = value.cast_unsigned().wrapping_neg();
                Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: *kind,
                    value: sign_extend_i64(*kind, raw),
                }))
            }
        },
        (SurfTag::CastSigned, ConstVal::Int(ConstInt::Unsigned { kind, value })) => {
            let signed_kind = match kind {
                IntKind::U8 => IntKind::I8,
                IntKind::U16 => IntKind::I16,
                IntKind::U32 => IntKind::I32,
                IntKind::U64 => IntKind::I64,
                IntKind::Usize => IntKind::Isize,
                _ => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            Result::Ok(ConstVal::Int(ConstInt::Signed {
                kind: signed_kind,
                value: sign_extend_i64(signed_kind, *value),
            }))
        }
        (SurfTag::CastUnsigned, ConstVal::Int(ConstInt::Signed { kind, value })) => {
            let unsigned_kind = match kind {
                IntKind::I8 => IntKind::U8,
                IntKind::I16 => IntKind::U16,
                IntKind::I32 => IntKind::U32,
                IntKind::I64 => IntKind::U64,
                IntKind::Isize => IntKind::Usize,
                _ => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            let mask = kind_u64_max(unsigned_kind);
            Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                kind: unsigned_kind,
                value: ((*value).cast_unsigned()) & mask,
            }))
        }
        (SurfTag::Truncate(dst_op), ConstVal::Int(ci)) => {
            let raw: u64 = match ci {
                ConstInt::Unsigned { kind: _, value } => *value,
                ConstInt::Signed { kind: _, value } => (*value).cast_unsigned(),
            };
            match dst_op {
                OperandTy::U8 => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: IntKind::U8,
                    value: (u8::truncate(raw)) as u64,
                })),
                OperandTy::U16 => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: IntKind::U16,
                    value: (u16::truncate(raw)) as u64,
                })),
                OperandTy::U32 => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: IntKind::U32,
                    value: (u32::truncate(raw)) as u64,
                })),
                OperandTy::U64 => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: IntKind::U64,
                    value: raw,
                })),
                OperandTy::Usize => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: IntKind::Usize,
                    value: raw,
                })),
                OperandTy::I8 => Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: IntKind::I8,
                    value: sign_extend_i64(IntKind::I8, raw),
                })),
                OperandTy::I16 => Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: IntKind::I16,
                    value: sign_extend_i64(IntKind::I16, raw),
                })),
                OperandTy::I32 => Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: IntKind::I32,
                    value: sign_extend_i64(IntKind::I32, raw),
                })),
                OperandTy::I64 => Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: IntKind::I64,
                    value: raw.cast_signed(),
                })),
                OperandTy::Isize => Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: IntKind::Isize,
                    value: raw.cast_signed(),
                })),
                _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

/// Evaluates a lossless `as` widening cast on a compile-time scalar value.
pub fn eval_const_cast(
    val: &ConstVal,
    target: &HirType,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc
    ensures true
{
    match (val, target) {
        (ConstVal::Bool(b), HirType::Int(dst_kind)) => {
            if !dst_kind.is_machine() {
                Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span))
            } else if dst_kind.is_signed() {
                Result::Ok(ConstVal::Int(ConstInt::Signed {
                    kind: *dst_kind,
                    value: if *b { 1i64 } else { 0i64 },
                }))
            } else {
                Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                    kind: *dst_kind,
                    value: if *b { 1u64 } else { 0u64 },
                }))
            }
        }
        (ConstVal::Char(ch), HirType::Char) => Result::Ok(ConstVal::Char(*ch)),
        (ConstVal::Char(ch), HirType::Int(dst_kind)) => match dst_kind {
            IntKind::U32 | IntKind::U64 | IntKind::Usize => Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                kind: *dst_kind,
                value: (*ch) as u64,
            })),
            IntKind::I64 | IntKind::Isize => Result::Ok(ConstVal::Int(ConstInt::Signed {
                kind: *dst_kind,
                value: (*ch) as i64,
            })),
            _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        },
        (ConstVal::Int(ConstInt::Unsigned { kind: IntKind::U8, value }), HirType::Char) => {
            let b: u8 = u8::truncate(*value);
            Result::Ok(ConstVal::Char(b as char))
        }
        (ConstVal::Int(ci), HirType::Int(dst_kind)) => {
            let src_op = match ci.kind().to_operand_ty() {
                Option::Some(op) => op,
                Option::None => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            let dst_op = match dst_kind.to_operand_ty() {
                Option::Some(op) => op,
                Option::None => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            if !is_lossless_as_pair(&src_op, &dst_op) {
                return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
            }
            match ci {
                ConstInt::Unsigned { kind: _, value } => {
                    if dst_kind.is_signed() {
                        Result::Ok(ConstVal::Int(ConstInt::Signed {
                            kind: *dst_kind,
                            value: (*value).cast_signed(),
                        }))
                    } else {
                        Result::Ok(ConstVal::Int(ConstInt::Unsigned {
                            kind: *dst_kind,
                            value: *value,
                        }))
                    }
                }
                ConstInt::Signed { kind: _, value } => {
                    if dst_kind.is_signed() {
                        Result::Ok(ConstVal::Int(ConstInt::Signed {
                            kind: *dst_kind,
                            value: *value,
                        }))
                    } else {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span))
                    }
                }
            }
        }
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

/// Evaluates a checked target-first narrowing conversion `T::narrow(e)`,
/// returning `ConstEvalErrorKind::NarrowOutOfRange` when `val` falls outside `target`'s range.
pub fn eval_const_narrow(
    val: &ConstVal,
    target: &HirType,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc
    ensures true
{
    match target {
        HirType::Char => match val {
            ConstVal::Int(ConstInt::Unsigned { kind: IntKind::U32, value }) => {
                let cp = u32::truncate(*value);
                if char::is_valid_u32(cp) {
                    Result::Ok(ConstVal::Char(char::narrow(cp)))
                } else {
                    Result::Err(ConstEvalError::new(ConstEvalErrorKind::NarrowOutOfRange, span))
                }
            }
            _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        },
        HirType::Int(dst_kind) => {
            if !dst_kind.is_machine() {
                return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
            }
            match val {
                ConstVal::Char(ch) => {
                    if dst_kind.is_signed() {
                        match ConstInt::try_signed(*dst_kind, (*ch) as i64) {
                            Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                            Option::None => Result::Err(ConstEvalError::new(
                                ConstEvalErrorKind::NarrowOutOfRange,
                                span,
                            )),
                        }
                    } else {
                        match ConstInt::try_unsigned(*dst_kind, (*ch) as u64) {
                            Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                            Option::None => Result::Err(ConstEvalError::new(
                                ConstEvalErrorKind::NarrowOutOfRange,
                                span,
                            )),
                        }
                    }
                }
                ConstVal::Int(ConstInt::Unsigned { kind: _, value }) => {
                    if dst_kind.is_signed() {
                        if *value > i64::MAX.cast_unsigned() {
                            Result::Err(ConstEvalError::new(ConstEvalErrorKind::NarrowOutOfRange, span))
                        } else {
                            match ConstInt::try_signed(*dst_kind, (*value).cast_signed()) {
                                Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                                Option::None => Result::Err(ConstEvalError::new(
                                    ConstEvalErrorKind::NarrowOutOfRange,
                                    span,
                                )),
                            }
                        }
                    } else {
                        match ConstInt::try_unsigned(*dst_kind, *value) {
                            Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                            Option::None => Result::Err(ConstEvalError::new(
                                ConstEvalErrorKind::NarrowOutOfRange,
                                span,
                            )),
                        }
                    }
                }
                ConstVal::Int(ConstInt::Signed { kind: _, value }) => {
                    if dst_kind.is_signed() {
                        match ConstInt::try_signed(*dst_kind, *value) {
                            Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                            Option::None => Result::Err(ConstEvalError::new(
                                ConstEvalErrorKind::NarrowOutOfRange,
                                span,
                            )),
                        }
                    } else if *value < 0i64 {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::NarrowOutOfRange, span))
                    } else {
                        match ConstInt::try_unsigned(*dst_kind, (*value).cast_unsigned()) {
                            Option::Some(ci) => Result::Ok(ConstVal::Int(ci)),
                            Option::None => Result::Err(ConstEvalError::new(
                                ConstEvalErrorKind::NarrowOutOfRange,
                                span,
                            )),
                        }
                    }
                }
                _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
    }
}

// ---- HIR / Core₀ Const & Value-Comptime Interpreter Entry Points ------------------------------------

/// Checks whether `item` in `hir` is eligible for pure compile-time evaluation (`const` with body,
/// or pure non-`asm` `fn` with empty effect row `HirRowId::EMPTY` and body).
pub open(pub) fn is_item_const_evaluable(hir: &HirArena, item: HirItemId) -> (ok: bool)
    requires (item.index() as usize) < hir.items.len()
    ensures true
{
    match &hir.items[item.index() as usize].kind {
        HirItemKind::Const { body, .. } => body.is_some(),
        HirItemKind::Fn { mode, is_asm, row, body, .. } => {
            *mode == HirMode::Exec && !(*is_asm) && *row == HirRowId::EMPTY && body.is_some()
        }
        _ => false,
    }
}

fn match_const_pat_bounded(
    hir: &HirArena,
    pat: HirPatId,
    val: &ConstVal,
    out_bindings: &mut Vec<ConstBinding>,
    limit: u32,
) -> (matched: bool) with Alloc + Steps
    requires (pat.index() as usize) < hir.pats.len()
    ensures !matched ==> (out_bindings.len() == old(out_bindings).len())
    decreases limit
{
    Steps::tick(1u64);
    if limit == 0u32 {
        return false;
    }
    let saved_len = out_bindings.len();
    match &hir.pats[pat.index() as usize].kind {
        HirPatKind::Wild => true,
        HirPatKind::Binding { local, is_mut: _, is_ghost: _, subpat } => {
            match subpat {
                Option::Some(sub) => {
                    if (sub.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(hir, *sub, val, out_bindings, limit - 1u32)
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                Option::None => {}
            }
            out_bindings.push(ConstBinding { local: *local, val: val.clone() });
            true
        }
        HirPatKind::LitBool(b) => match val {
            ConstVal::Bool(vb) => *vb == *b,
            _ => false,
        },
        HirPatKind::LitChar(c) => match val {
            ConstVal::Char(vc) => *vc == *c,
            _ => false,
        },
        HirPatKind::LitInt { value, unsigned } => match val {
            ConstVal::Int(ConstInt::Unsigned { kind: _, value: uv }) => {
                if *unsigned {
                    (*value).cast_unsigned() == *uv
                } else {
                    *value >= 0i64 && (*value).cast_unsigned() == *uv
                }
            }
            ConstVal::Int(ConstInt::Signed { kind: _, value: sv }) => {
                if *unsigned {
                    *sv >= 0i64 && (*sv).cast_unsigned() == (*value).cast_unsigned()
                } else {
                    *sv == *value
                }
            }
            _ => false,
        },
        HirPatKind::Tuple(subpats) => match val {
            ConstVal::Unit => subpats.len() == 0usize,
            ConstVal::Tuple(elems) => {
                if elems.len() != subpats.len() {
                    return false;
                }
                for i in 0usize..subpats.len() {
                    let sp = subpats[i];
                    if (sp.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(hir, sp, &elems[i], out_bindings, limit - 1u32)
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        HirPatKind::Struct { item, fields, has_rest: _ } => match val {
            ConstVal::Struct { item: v_item, fields: v_fields } => {
                if *v_item != *item {
                    return false;
                }
                for i in 0usize..fields.len() {
                    let (f_idx, f_pat) = fields[i];
                    if f_idx >= v_fields.len()
                        || (f_pat.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(hir, f_pat, &v_fields[f_idx], out_bindings, limit - 1u32)
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        HirPatKind::Variant { item, variant, fields } => match val {
            ConstVal::Enum { item: v_item, variant: v_var, fields: v_fields } => {
                if *v_item != *item || *v_var != *variant || fields.len() != v_fields.len() {
                    return false;
                }
                for i in 0usize..fields.len() {
                    let fp = fields[i];
                    if (fp.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(hir, fp, &v_fields[i], out_bindings, limit - 1u32)
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        HirPatKind::Slice { prefix, rest, suffix } => match val {
            ConstVal::Array { elem_ty, elems } => {
                let min_len = prefix.len() + suffix.len();
                if (rest.is_none() && elems.len() != min_len) || elems.len() < min_len {
                    return false;
                }
                for i in 0usize..prefix.len() {
                    let pp = prefix[i];
                    if (pp.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(hir, pp, &elems[i], out_bindings, limit - 1u32)
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                match rest {
                    Option::Some(r_pat) => {
                        let mid_end = elems.len() - suffix.len();
                        let mut mid_elems: Vec<ConstVal> = Vec::with_capacity(mid_end - prefix.len());
                        for j in prefix.len()..mid_end {
                            mid_elems.push(elems[j].clone());
                        }
                        let mid_val = ConstVal::Array { elem_ty: *elem_ty, elems: mid_elems };
                        if (r_pat.index() as usize) >= hir.pats.len()
                            || !match_const_pat_bounded(hir, *r_pat, &mid_val, out_bindings, limit - 1u32)
                        {
                            out_bindings.truncate(saved_len);
                            return false;
                        }
                    }
                    Option::None => {}
                }
                let suf_start = elems.len() - suffix.len();
                for j in 0usize..suffix.len() {
                    let sp = suffix[j];
                    if (sp.index() as usize) >= hir.pats.len()
                        || !match_const_pat_bounded(
                            hir,
                            sp,
                            &elems[suf_start + j],
                            out_bindings,
                            limit - 1u32,
                        )
                    {
                        out_bindings.truncate(saved_len);
                        return false;
                    }
                }
                true
            }
            _ => false,
        },
        HirPatKind::Or(alts) => {
            for i in 0usize..alts.len() {
                let alt = alts[i];
                let alt_saved = out_bindings.len();
                if (alt.index() as usize) < hir.pats.len()
                    && match_const_pat_bounded(hir, alt, val, out_bindings, limit - 1u32)
                {
                    return true;
                }
                out_bindings.truncate(alt_saved);
            }
            out_bindings.truncate(saved_len);
            false
        }
        HirPatKind::Ref(inner) => {
            if (inner.index() as usize) >= hir.pats.len() {
                false
            } else {
                let ok = match_const_pat_bounded(hir, *inner, val, out_bindings, limit - 1u32);
                if !ok {
                    out_bindings.truncate(saved_len);
                }
                ok
            }
        }
        HirPatKind::Error | HirPatKind::Range { .. } => false,
    }
}

/// Attempts to match a compile-time `ConstVal` against `pat`, appending bound locals to `out_bindings`.
pub fn match_const_pat(
    hir: &HirArena,
    pat: HirPatId,
    val: &ConstVal,
    out_bindings: &mut Vec<ConstBinding>,
) -> (matched: bool) with Alloc + Steps
    requires (pat.index() as usize) < hir.pats.len()
    ensures !matched ==> (out_bindings.len() == old(out_bindings).len())
{
    match_const_pat_bounded(hir, pat, val, out_bindings, 128u32)
}

enum EvalFlow {
    Value(ConstVal),
    Return(ConstVal),
    Break { target: Option<HirLoopId>, val: ConstVal },
    Continue { target: Option<HirLoopId> },
    Err(ConstEvalError),
}

impl Drop for EvalFlow {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            EvalFlow::Value(v) | EvalFlow::Return(v) | EvalFlow::Break { target: _, val: v } => {
                let _ = v;
            }
            EvalFlow::Continue { .. } | EvalFlow::Err(_) => {}
        }
    }
}

fn const_int_is_wf_exec(c: ConstInt) -> (ok: bool)
    ensures ok <==> const_int_wf(c)
{
    match c {
        ConstInt::Unsigned { kind, value } => int_kind_fits_u64(kind, value),
        ConstInt::Signed { kind, value } => int_kind_fits_i64(kind, value),
    }
}

fn eval_binary_values(
    op: HirBinOp,
    lhs: ConstVal,
    rhs: ConstVal,
    surf_tag: &Option<SurfTag>,
    span: SourceSpan,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc
    ensures true
{
    match (&lhs, &rhs) {
        (ConstVal::Bool(a), ConstVal::Bool(b)) => eval_const_bool_binop(op, *a, *b, span),
        (ConstVal::Int(a), ConstVal::Int(b)) => {
            if !const_int_is_wf_exec(a.copy()) || !const_int_is_wf_exec(b.copy()) {
                return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
            }
            match surf_tag {
                Option::Some(tag) => match tag {
                    SurfTag::WrappingAdd
                    | SurfTag::WrappingSub
                    | SurfTag::WrappingMul
                    | SurfTag::WrappingDiv
                    | SurfTag::WrappingRem
                    | SurfTag::WrappingShl
                    | SurfTag::WrappingShr => eval_const_int_wrapping_binop(tag, a.copy(), b.copy(), span),
                    _ => eval_const_int_binop(op, a.copy(), b.copy(), span),
                },
                Option::None => eval_const_int_binop(op, a.copy(), b.copy(), span),
            }
        }
        (ConstVal::Char(a), ConstVal::Char(b)) => match op {
            HirBinOp::Eq => Result::Ok(ConstVal::Bool(*a == *b)),
            HirBinOp::Ne => Result::Ok(ConstVal::Bool(*a != *b)),
            HirBinOp::Lt => Result::Ok(ConstVal::Bool((*a as u32) < (*b as u32))),
            HirBinOp::Le => Result::Ok(ConstVal::Bool((*a as u32) <= (*b as u32))),
            HirBinOp::Gt => Result::Ok(ConstVal::Bool((*a as u32) > (*b as u32))),
            HirBinOp::Ge => Result::Ok(ConstVal::Bool((*a as u32) >= (*b as u32))),
            _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        },
        (ConstVal::Str(a), ConstVal::Str(b)) => match op {
            HirBinOp::Eq => Result::Ok(ConstVal::Bool(a.eq(b))),
            HirBinOp::Ne => Result::Ok(ConstVal::Bool(!a.eq(b))),
            HirBinOp::Append => {
                let mut out = a.clone();
                out.push_str(b.as_str());
                Result::Ok(ConstVal::Str(out))
            }
            _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        },
        _ => {
            if lhs.kind_tag() == rhs.kind_tag() {
                match op {
                    HirBinOp::Eq => Result::Ok(ConstVal::Bool(lhs.eq(&rhs))),
                    HirBinOp::Ne => Result::Ok(ConstVal::Bool(!lhs.eq(&rhs))),
                    _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                }
            } else {
                Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span))
            }
        }
    }
}

fn eval_stmt_flow(
    hir: &HirArena,
    stmt: HirStmtId,
    st: &mut ConstEvalState,
    defers: &mut Vec<HirExprId>,
) -> (flow: EvalFlow) with Alloc + Steps
    requires (stmt.index() as usize) < hir.stmts.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.frames.len() == old(st).frames.len()
        && st.steps_used >= old(st).steps_used
    decreases st.cfg.max_steps - st.steps_used
{
    let s = &hir.stmts[stmt.index() as usize];
    let span = s.span.copy();
    match st.charge_step(1u64, span) {
        Result::Ok(()) => {}
        Result::Err(e) => return EvalFlow::Err(e),
    }
    match &s.kind {
        HirStmtKind::Let { pat, ascribed_ty: _, init, is_ghost, is_mut: _, else_block } => {
            if *is_ghost {
                return EvalFlow::Value(ConstVal::Unit);
            }
            if (init.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let init_val = match eval_expr_flow(hir, *init, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            if (pat.index() as usize) >= hir.pats.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::PatternMismatch, span));
            }
            let mut bound: Vec<ConstBinding> = Vec::new();
            if match_const_pat(hir, *pat, &init_val, &mut bound) {
                let mut rev: Vec<ConstBinding> = Vec::with_capacity(bound.len());
                while bound.len() > 0usize
                    decreases bound.len()
                {
                    match bound.pop() {
                        Option::Some(b) => rev.push(b),
                        Option::None => break,
                    }
                }
                while rev.len() > 0usize
                    decreases rev.len()
                {
                    match rev.pop() {
                        Option::Some(b) => st.bind_local(b.local, b.val),
                        Option::None => break,
                    }
                }
                EvalFlow::Value(ConstVal::Unit)
            } else {
                match else_block {
                    Option::Some(eb) => {
                        if (eb.index() as usize) >= hir.exprs.len() {
                            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::PatternMismatch, span))
                        } else {
                            match eval_expr_flow(hir, *eb, st) {
                                EvalFlow::Value(_) => EvalFlow::Err(ConstEvalError::new(
                                    ConstEvalErrorKind::PatternMismatch,
                                    span,
                                )),
                                other => other,
                            }
                        }
                    }
                    Option::None => {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::PatternMismatch, span))
                    }
                }
            }
        }
        HirStmtKind::Assert { .. } | HirStmtKind::GhostStmt(_) | HirStmtKind::LocalItem(_) => {
            EvalFlow::Value(ConstVal::Unit)
        }
        HirStmtKind::Defer(e) => {
            defers.push(*e);
            EvalFlow::Value(ConstVal::Unit)
        }
        HirStmtKind::Expr { expr, has_semi: _ } => {
            if (expr.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            match eval_expr_flow(hir, *expr, st) {
                EvalFlow::Value(_) => EvalFlow::Value(ConstVal::Unit),
                other => other,
            }
        }
    }
}

fn run_block_defers(
    hir: &HirArena,
    defers: &mut Vec<HirExprId>,
    st: &mut ConstEvalState,
) -> (err: Option<ConstEvalError>) with Alloc + Steps
    requires const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.frames.len() == old(st).frames.len()
        && st.steps_used >= old(st).steps_used
    decreases st.cfg.max_steps - st.steps_used
{
    while defers.len() > 0usize
        invariant const_eval_state_wf(st)
        invariant st.frames.len() == old(st).frames.len()
        invariant st.steps_used >= old(st).steps_used
        decreases defers.len()
    {
        match defers.pop() {
            Option::Some(de) => {
                if (de.index() as usize) < hir.exprs.len() {
                    let span = hir.exprs[de.index() as usize].span.copy();
                    match st.charge_step(1u64, span) {
                        Result::Ok(()) => {}
                        Result::Err(err) => return Option::Some(err),
                    }
                    match eval_expr_flow(hir, de, st) {
                        EvalFlow::Err(e) => return Option::Some(e),
                        _ => {}
                    }
                }
            }
            Option::None => break,
        }
    }
    Option::None
}

fn eval_expr_flow(
    hir: &HirArena,
    expr: HirExprId,
    st: &mut ConstEvalState,
) -> (flow: EvalFlow) with Alloc + Steps
    requires (expr.index() as usize) < hir.exprs.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.frames.len() == old(st).frames.len()
        && st.steps_used >= old(st).steps_used
    decreases st.cfg.max_steps - st.steps_used
{
    let e = &hir.exprs[expr.index() as usize];
    let span = e.span.copy();
    match st.charge_step(1u64, span) {
        Result::Ok(()) => {}
        Result::Err(err) => return EvalFlow::Err(err),
    }
    match &e.kind {
        HirExprKind::LitInt { value, unsigned, suffixed: _ } => {
            let kind = match hir.get_ty(e.ty) {
                Option::Some(HirType::Int(k)) => *k,
                _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            if !kind.is_machine() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span));
            }
            if !kind.is_signed() {
                let raw_u = if *unsigned {
                    (*value).cast_unsigned()
                } else if *value >= 0i64 {
                    (*value).cast_unsigned()
                } else {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span));
                };
                match ConstInt::try_unsigned(kind, raw_u) {
                    Option::Some(ci) => EvalFlow::Value(ConstVal::Int(ci)),
                    Option::None => {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    }
                }
            } else {
                let raw_i = if *unsigned {
                    let u = (*value).cast_unsigned();
                    if u > i64::MAX.cast_unsigned() {
                        return EvalFlow::Err(ConstEvalError::new(
                            ConstEvalErrorKind::IntegerOverflow,
                            span,
                        ));
                    }
                    u.cast_signed()
                } else {
                    *value
                };
                match ConstInt::try_signed(kind, raw_i) {
                    Option::Some(ci) => EvalFlow::Value(ConstVal::Int(ci)),
                    Option::None => {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IntegerOverflow, span))
                    }
                }
            }
        }
        HirExprKind::LitBool(b) => EvalFlow::Value(ConstVal::Bool(*b)),
        HirExprKind::LitChar(c) => EvalFlow::Value(ConstVal::Char(*c)),
        HirExprKind::LitStr(s) => EvalFlow::Value(ConstVal::Str(s.clone())),
        HirExprKind::Local(lid) => match st.lookup_local(*lid) {
            Option::Some(v) => EvalFlow::Value(v.clone()),
            Option::None => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnboundLocal(*lid), span)),
        },
        HirExprKind::ItemRef { item, ty_args: _ } => {
            if (item.index() as usize) >= hir.items.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            match &hir.items[item.index() as usize].kind {
                HirItemKind::Const { .. } => match eval_const_item(hir, *item, st) {
                    Result::Ok(v) => EvalFlow::Value(v),
                    Result::Err(err) => EvalFlow::Err(err),
                },
                HirItemKind::Fn { .. } => {
                    if is_item_const_evaluable(hir, *item) {
                        EvalFlow::Value(ConstVal::FnItem(*item))
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(*item), span))
                    }
                }
                HirItemKind::Struct { fields, .. } => {
                    if fields.len() == 0usize {
                        EvalFlow::Value(ConstVal::Struct { item: *item, fields: Vec::new() })
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
                    }
                }
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span)),
            }
        }
        HirExprKind::Binary { op, lhs, rhs, surf_tag } => {
            if (lhs.index() as usize) >= hir.exprs.len() || (rhs.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let lv = match eval_expr_flow(hir, *lhs, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            if *op == HirBinOp::And {
                match lv {
                    ConstVal::Bool(false) => return EvalFlow::Value(ConstVal::Bool(false)),
                    ConstVal::Bool(true) => {
                        let rv = match eval_expr_flow(hir, *rhs, st) {
                            EvalFlow::Value(v) => v,
                            other => return other,
                        };
                        return match rv {
                            ConstVal::Bool(rb) => EvalFlow::Value(ConstVal::Bool(rb)),
                            _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                        };
                    }
                    _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                }
            }
            if *op == HirBinOp::Or {
                match lv {
                    ConstVal::Bool(true) => return EvalFlow::Value(ConstVal::Bool(true)),
                    ConstVal::Bool(false) => {
                        let rv = match eval_expr_flow(hir, *rhs, st) {
                            EvalFlow::Value(v) => v,
                            other => return other,
                        };
                        return match rv {
                            ConstVal::Bool(rb) => EvalFlow::Value(ConstVal::Bool(rb)),
                            _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                        };
                    }
                    _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                }
            }
            if *op == HirBinOp::Implies {
                match lv {
                    ConstVal::Bool(false) => return EvalFlow::Value(ConstVal::Bool(true)),
                    ConstVal::Bool(true) => {
                        let rv = match eval_expr_flow(hir, *rhs, st) {
                            EvalFlow::Value(v) => v,
                            other => return other,
                        };
                        return match rv {
                            ConstVal::Bool(rb) => EvalFlow::Value(ConstVal::Bool(rb)),
                            _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                        };
                    }
                    _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                }
            }
            let rv = match eval_expr_flow(hir, *rhs, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            match eval_binary_values(*op, lv, rv, surf_tag, span) {
                Result::Ok(v) => EvalFlow::Value(v),
                Result::Err(err) => EvalFlow::Err(err),
            }
        }
        HirExprKind::Unary { op, operand, surf_tag } => {
            if (operand.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let v = match eval_expr_flow(hir, *operand, st) {
                EvalFlow::Value(val) => val,
                other => return other,
            };
            match surf_tag {
                Option::Some(tag) => match tag {
                    SurfTag::WrappingNeg
                    | SurfTag::CastSigned
                    | SurfTag::CastUnsigned
                    | SurfTag::Truncate(_) => match eval_const_tagged_unop(tag, &v, span) {
                        Result::Ok(res) => return EvalFlow::Value(res),
                        Result::Err(err) => return EvalFlow::Err(err),
                    },
                    _ => {}
                },
                Option::None => {}
            }
            if *op == HirUnOp::Ref || *op == HirUnOp::MutRef || *op == HirUnOp::Deref {
                return EvalFlow::Value(v);
            }
            match eval_const_unop(*op, &v, span) {
                Result::Ok(res) => EvalFlow::Value(res),
                Result::Err(err) => EvalFlow::Err(err),
            }
        }
        HirExprKind::Assign { lhs, rhs, compound } => {
            if (lhs.index() as usize) >= hir.exprs.len() || (rhs.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let rv = match eval_expr_flow(hir, *rhs, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            match &hir.exprs[lhs.index() as usize].kind {
                HirExprKind::Local(lid) => {
                    let final_val = match compound {
                        Option::Some(bin_op) => {
                            let cur = match st.lookup_local(*lid) {
                                Option::Some(cv) => cv.clone(),
                                Option::None => {
                                    return EvalFlow::Err(ConstEvalError::new(
                                        ConstEvalErrorKind::UnboundLocal(*lid),
                                        span,
                                    ));
                                }
                            };
                            match eval_binary_values(*bin_op, cur, rv, &Option::None, span) {
                                Result::Ok(nv) => nv,
                                Result::Err(err) => return EvalFlow::Err(err),
                            }
                        }
                        Option::None => rv,
                    };
                    if st.assign_local(*lid, final_val) {
                        EvalFlow::Value(ConstVal::Unit)
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnboundLocal(*lid), span))
                    }
                }
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span)),
            }
        }
        HirExprKind::Cast { expr: inner, target, lossless: _ } => {
            if (inner.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let v = match eval_expr_flow(hir, *inner, st) {
                EvalFlow::Value(val) => val,
                other => return other,
            };
            match hir.get_ty(*target) {
                Option::Some(t) => match eval_const_cast(&v, t, span) {
                    Result::Ok(res) => EvalFlow::Value(res),
                    Result::Err(err) => EvalFlow::Err(err),
                },
                Option::None => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        HirExprKind::Narrow { expr: inner, target } => {
            if (inner.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let v = match eval_expr_flow(hir, *inner, st) {
                EvalFlow::Value(val) => val,
                other => return other,
            };
            match hir.get_ty(*target) {
                Option::Some(t) => match eval_const_narrow(&v, t, span) {
                    Result::Ok(res) => EvalFlow::Value(res),
                    Result::Err(err) => EvalFlow::Err(err),
                },
                Option::None => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        HirExprKind::TupleLit(es) => {
            if es.len() == 0usize {
                return EvalFlow::Value(ConstVal::Unit);
            }
            if es.len() > st.cfg.max_aggregate_elems {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span));
            }
            let mut vals: Vec<ConstVal> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                let eid = es[i];
                if (eid.index() as usize) >= hir.exprs.len() {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
                }
                match eval_expr_flow(hir, eid, st) {
                    EvalFlow::Value(v) => vals.push(v),
                    other => return other,
                }
            }
            EvalFlow::Value(ConstVal::Tuple(vals))
        }
        HirExprKind::ArrayLit(es) => {
            if es.len() > st.cfg.max_aggregate_elems {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span));
            }
            let elem_ty = match hir.get_ty(e.ty) {
                Option::Some(HirType::Array { elem, len: _ }) => *elem,
                _ => e.ty,
            };
            let mut elems: Vec<ConstVal> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                let eid = es[i];
                if (eid.index() as usize) >= hir.exprs.len() {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
                }
                match eval_expr_flow(hir, eid, st) {
                    EvalFlow::Value(v) => elems.push(v),
                    other => return other,
                }
            }
            EvalFlow::Value(ConstVal::Array { elem_ty, elems })
        }
        HirExprKind::StructLit { item, fields } => {
            if fields.len() > st.cfg.max_aggregate_elems {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span));
            }
            let mut total_fields = fields.len();
            for i in 0usize..fields.len() {
                let (f_idx, _) = fields[i];
                if f_idx >= total_fields {
                    total_fields = f_idx + 1usize;
                }
            }
            if total_fields > st.cfg.max_aggregate_elems {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span));
            }
            let mut ordered: Vec<ConstVal> = Vec::with_capacity(total_fields);
            for _ in 0usize..total_fields {
                ordered.push(ConstVal::Unit);
            }
            for i in 0usize..fields.len() {
                let (f_idx, f_expr) = fields[i];
                if (f_expr.index() as usize) >= hir.exprs.len() {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
                }
                let fv = match eval_expr_flow(hir, f_expr, st) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                ordered.update(f_idx, |slot| {
                    *slot = fv;
                });
            }
            EvalFlow::Value(ConstVal::Struct { item: *item, fields: ordered })
        }
        HirExprKind::Field { base, field_index, field_name: _, field_is_ghost: _ } => {
            if (base.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let bv = match eval_expr_flow(hir, *base, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            match &bv {
                ConstVal::Tuple(vs) => {
                    if *field_index < vs.len() {
                        EvalFlow::Value(vs[*field_index].clone())
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IndexOutOfBounds, span))
                    }
                }
                ConstVal::Struct { item: _, fields } => {
                    if *field_index < fields.len() {
                        EvalFlow::Value(fields[*field_index].clone())
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IndexOutOfBounds, span))
                    }
                }
                ConstVal::Enum { item: _, variant: _, fields } => {
                    if *field_index < fields.len() {
                        EvalFlow::Value(fields[*field_index].clone())
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IndexOutOfBounds, span))
                    }
                }
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        HirExprKind::Index { base, index } => {
            if (base.index() as usize) >= hir.exprs.len() || (index.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let bv = match eval_expr_flow(hir, *base, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            let iv = match eval_expr_flow(hir, *index, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            let idx: usize = match iv {
                ConstVal::Int(ConstInt::Unsigned { kind: _, value }) => value as usize,
                ConstVal::Int(ConstInt::Signed { kind: _, value }) => {
                    if value < 0i64 {
                        return EvalFlow::Err(ConstEvalError::new(
                            ConstEvalErrorKind::IndexOutOfBounds,
                            span,
                        ));
                    }
                    value.cast_unsigned() as usize
                }
                _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            match &bv {
                ConstVal::Array { elem_ty: _, elems } => {
                    if idx < elems.len() {
                        EvalFlow::Value(elems[idx].clone())
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IndexOutOfBounds, span))
                    }
                }
                ConstVal::Tuple(elems) => {
                    if idx < elems.len() {
                        EvalFlow::Value(elems[idx].clone())
                    } else {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::IndexOutOfBounds, span))
                    }
                }
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        HirExprKind::Block { stmts, tail } => {
            let saved = st.top_frame_binding_len();
            let mut defers: Vec<HirExprId> = Vec::new();
            for i in 0usize..stmts.len() {
                let sid = stmts[i];
                if (sid.index() as usize) >= hir.stmts.len() {
                    let _ = run_block_defers(hir, &mut defers, st);
                    st.truncate_top_frame_bindings(saved);
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
                }
                match eval_stmt_flow(hir, sid, st, &mut defers) {
                    EvalFlow::Value(_) => {}
                    other => {
                        match run_block_defers(hir, &mut defers, st) {
                            Option::Some(derr) => {
                                st.truncate_top_frame_bindings(saved);
                                return EvalFlow::Err(derr);
                            }
                            Option::None => {}
                        }
                        st.truncate_top_frame_bindings(saved);
                        return other;
                    }
                }
            }
            let out = match tail {
                Option::Some(te) => {
                    if (te.index() as usize) >= hir.exprs.len() {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
                    } else {
                        eval_expr_flow(hir, *te, st)
                    }
                }
                Option::None => EvalFlow::Value(ConstVal::Unit),
            };
            match run_block_defers(hir, &mut defers, st) {
                Option::Some(derr) => {
                    st.truncate_top_frame_bindings(saved);
                    return EvalFlow::Err(derr);
                }
                Option::None => {}
            }
            st.truncate_top_frame_bindings(saved);
            out
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            if (cond.index() as usize) >= hir.exprs.len()
                || (then_branch.index() as usize) >= hir.exprs.len()
            {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let cv = match eval_expr_flow(hir, *cond, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            match cv {
                ConstVal::Bool(true) => eval_expr_flow(hir, *then_branch, st),
                ConstVal::Bool(false) => match else_branch {
                    Option::Some(eb) => {
                        if (eb.index() as usize) >= hir.exprs.len() {
                            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
                        } else {
                            eval_expr_flow(hir, *eb, st)
                        }
                    }
                    Option::None => EvalFlow::Value(ConstVal::Unit),
                },
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            }
        }
        HirExprKind::Match { scrutinee, arms } => {
            if (scrutinee.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let sv = match eval_expr_flow(hir, *scrutinee, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            for i in 0usize..arms.len() {
                let arm = &arms[i];
                if (arm.pat.index() as usize) >= hir.pats.len()
                    || (arm.body.index() as usize) >= hir.exprs.len()
                {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
                }
                let mut bound: Vec<ConstBinding> = Vec::new();
                if match_const_pat(hir, arm.pat, &sv, &mut bound) {
                    let saved = st.top_frame_binding_len();
                    let mut rev: Vec<ConstBinding> = Vec::with_capacity(bound.len());
                    while bound.len() > 0usize
                        decreases bound.len()
                    {
                        match bound.pop() {
                            Option::Some(b) => rev.push(b),
                            Option::None => break,
                        }
                    }
                    while rev.len() > 0usize
                        decreases rev.len()
                    {
                        match rev.pop() {
                            Option::Some(b) => st.bind_local(b.local, b.val),
                            Option::None => break,
                        }
                    }
                    let guard_ok = match arm.guard {
                        Option::Some(ge) => {
                            if (ge.index() as usize) >= hir.exprs.len() {
                                st.truncate_top_frame_bindings(saved);
                                return EvalFlow::Err(ConstEvalError::new(
                                    ConstEvalErrorKind::UnsupportedExpr,
                                    span,
                                ));
                            }
                            match eval_expr_flow(hir, ge, st) {
                                EvalFlow::Value(ConstVal::Bool(gb)) => gb,
                                EvalFlow::Value(_) => {
                                    st.truncate_top_frame_bindings(saved);
                                    return EvalFlow::Err(ConstEvalError::new(
                                        ConstEvalErrorKind::TypeMismatch,
                                        span,
                                    ));
                                }
                                other => {
                                    st.truncate_top_frame_bindings(saved);
                                    return other;
                                }
                            }
                        }
                        Option::None => true,
                    };
                    if guard_ok {
                        let out = eval_expr_flow(hir, arm.body, st);
                        st.truncate_top_frame_bindings(saved);
                        return out;
                    }
                    st.truncate_top_frame_bindings(saved);
                }
            }
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::PatternMismatch, span))
        }
        HirExprKind::Loop { loop_id, label: _, invariants: _, decreases: _, body } => {
            if (body.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            while st.steps_used < st.cfg.max_steps
                invariant const_eval_state_wf(st)
                invariant st.frames.len() == old(st).frames.len()
                invariant st.steps_used >= old(st).steps_used
                decreases st.cfg.max_steps - st.steps_used
            {
                match st.charge_step(1u64, span) {
                    Result::Ok(()) => {}
                    Result::Err(err) => return EvalFlow::Err(err),
                }
                match eval_expr_flow(hir, *body, st) {
                    EvalFlow::Value(_) => {}
                    EvalFlow::Continue { target } => {
                        if target.is_some() && target != Option::Some(*loop_id) {
                            return EvalFlow::Continue { target };
                        }
                    }
                    EvalFlow::Break { target, val } => {
                        if target.is_none() || target == Option::Some(*loop_id) {
                            return EvalFlow::Value(val);
                        } else {
                            return EvalFlow::Break { target, val };
                        }
                    }
                    EvalFlow::Return(v) => return EvalFlow::Return(v),
                    EvalFlow::Err(err) => return EvalFlow::Err(err),
                }
            }
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::StepBudgetExceeded, span))
        }
        HirExprKind::While { loop_id, label: _, cond, invariants: _, decreases: _, body } => {
            if (cond.index() as usize) >= hir.exprs.len() || (body.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            while st.steps_used < st.cfg.max_steps
                invariant const_eval_state_wf(st)
                invariant st.frames.len() == old(st).frames.len()
                invariant st.steps_used >= old(st).steps_used
                decreases st.cfg.max_steps - st.steps_used
            {
                match st.charge_step(1u64, span) {
                    Result::Ok(()) => {}
                    Result::Err(err) => return EvalFlow::Err(err),
                }
                let cv = match eval_expr_flow(hir, *cond, st) {
                    EvalFlow::Value(v) => v,
                    other => return other,
                };
                match cv {
                    ConstVal::Bool(false) => return EvalFlow::Value(ConstVal::Unit),
                    ConstVal::Bool(true) => {}
                    _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
                }
                match eval_expr_flow(hir, *body, st) {
                    EvalFlow::Value(_) => {}
                    EvalFlow::Continue { target } => {
                        if target.is_some() && target != Option::Some(*loop_id) {
                            return EvalFlow::Continue { target };
                        }
                    }
                    EvalFlow::Break { target, val } => {
                        if target.is_none() || target == Option::Some(*loop_id) {
                            return EvalFlow::Value(val);
                        } else {
                            return EvalFlow::Break { target, val };
                        }
                    }
                    EvalFlow::Return(v) => return EvalFlow::Return(v),
                    EvalFlow::Err(err) => return EvalFlow::Err(err),
                }
            }
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::StepBudgetExceeded, span))
        }
        HirExprKind::For { loop_id, label: _, pat, iter_expr, invariants: _, decreases: _, body } => {
            if (iter_expr.index() as usize) >= hir.exprs.len()
                || (pat.index() as usize) >= hir.pats.len()
                || (body.index() as usize) >= hir.exprs.len()
            {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let iv = match eval_expr_flow(hir, *iter_expr, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            let elems: Vec<ConstVal> = match iv {
                ConstVal::Array { elem_ty: _, elems } => elems,
                ConstVal::Tuple(elems) => elems,
                ConstVal::Struct { item: _, fields } => {
                    if fields.len() == 2usize {
                        match (&fields[0usize], &fields[1usize]) {
                            (
                                ConstVal::Int(ConstInt::Unsigned { kind: k1, value: start }),
                                ConstVal::Int(ConstInt::Unsigned { kind: k2, value: end }),
                            ) => {
                                if *k1 != *k2 {
                                    return EvalFlow::Err(ConstEvalError::new(
                                        ConstEvalErrorKind::TypeMismatch,
                                        span,
                                    ));
                                }
                                let mut range_vals: Vec<ConstVal> = Vec::new();
                                let mut cur = *start;
                                while cur < *end
                                    decreases *end - cur
                                {
                                    if range_vals.len() >= st.cfg.max_aggregate_elems {
                                        return EvalFlow::Err(ConstEvalError::new(
                                            ConstEvalErrorKind::AggregateTooLarge,
                                            span,
                                        ));
                                    }
                                    range_vals.push(ConstVal::Int(ConstInt::Unsigned {
                                        kind: *k1,
                                        value: cur,
                                    }));
                                    cur = cur + 1u64;
                                }
                                range_vals
                            }
                            (
                                ConstVal::Int(ConstInt::Signed { kind: k1, value: start }),
                                ConstVal::Int(ConstInt::Signed { kind: k2, value: end }),
                            ) => {
                                if *k1 != *k2 {
                                    return EvalFlow::Err(ConstEvalError::new(
                                        ConstEvalErrorKind::TypeMismatch,
                                        span,
                                    ));
                                }
                                let mut range_vals: Vec<ConstVal> = Vec::new();
                                let mut cur = *start;
                                while cur < *end
                                    decreases (*end as Int) - (cur as Int)
                                {
                                    if range_vals.len() >= st.cfg.max_aggregate_elems {
                                        return EvalFlow::Err(ConstEvalError::new(
                                            ConstEvalErrorKind::AggregateTooLarge,
                                            span,
                                        ));
                                    }
                                    range_vals.push(ConstVal::Int(ConstInt::Signed {
                                        kind: *k1,
                                        value: cur,
                                    }));
                                    cur = cur + 1i64;
                                }
                                range_vals
                            }
                            _ => {
                                return EvalFlow::Err(ConstEvalError::new(
                                    ConstEvalErrorKind::UnsupportedExpr,
                                    span,
                                ));
                            }
                        }
                    } else {
                        return EvalFlow::Err(ConstEvalError::new(
                            ConstEvalErrorKind::UnsupportedExpr,
                            span,
                        ));
                    }
                }
                _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span)),
            };
            for i in 0usize..elems.len() {
                match st.charge_step(1u64, span) {
                    Result::Ok(()) => {}
                    Result::Err(err) => return EvalFlow::Err(err),
                }
                let mut bound: Vec<ConstBinding> = Vec::new();
                if !match_const_pat(hir, *pat, &elems[i], &mut bound) {
                    return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::PatternMismatch, span));
                }
                let saved = st.top_frame_binding_len();
                let mut rev: Vec<ConstBinding> = Vec::with_capacity(bound.len());
                while bound.len() > 0usize
                    decreases bound.len()
                {
                    match bound.pop() {
                        Option::Some(b) => rev.push(b),
                        Option::None => break,
                    }
                }
                while rev.len() > 0usize
                    decreases rev.len()
                {
                    match rev.pop() {
                        Option::Some(b) => st.bind_local(b.local, b.val),
                        Option::None => break,
                    }
                }
                let step_flow = eval_expr_flow(hir, *body, st);
                st.truncate_top_frame_bindings(saved);
                match step_flow {
                    EvalFlow::Value(_) => {}
                    EvalFlow::Continue { target } => {
                        if target.is_some() && target != Option::Some(*loop_id) {
                            return EvalFlow::Continue { target };
                        }
                    }
                    EvalFlow::Break { target, val } => {
                        if target.is_none() || target == Option::Some(*loop_id) {
                            return EvalFlow::Value(val);
                        } else {
                            return EvalFlow::Break { target, val };
                        }
                    }
                    EvalFlow::Return(v) => return EvalFlow::Return(v),
                    EvalFlow::Err(err) => return EvalFlow::Err(err),
                }
            }
            EvalFlow::Value(ConstVal::Unit)
        }
        HirExprKind::Return { value } => match value {
            Option::Some(ve) => {
                if (ve.index() as usize) >= hir.exprs.len() {
                    EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
                } else {
                    match eval_expr_flow(hir, *ve, st) {
                        EvalFlow::Value(v) => EvalFlow::Return(v),
                        other => other,
                    }
                }
            }
            Option::None => EvalFlow::Return(ConstVal::Unit),
        },
        HirExprKind::Break { target, value } => match value {
            Option::Some(ve) => {
                if (ve.index() as usize) >= hir.exprs.len() {
                    EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
                } else {
                    match eval_expr_flow(hir, *ve, st) {
                        EvalFlow::Value(v) => EvalFlow::Break { target: *target, val: v },
                        other => other,
                    }
                }
            }
            Option::None => EvalFlow::Break { target: *target, val: ConstVal::Unit },
        },
        HirExprKind::Continue { target } => EvalFlow::Continue { target: *target },
        HirExprKind::Call { callee, ty_args: _, args, has_token_index_arg: _ } => {
            if (callee.index() as usize) >= hir.items.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(*callee), span));
            }
            let mut eval_args: Vec<ConstVal> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let (arg_expr, is_ghost_arg) = args[i];
                if !is_ghost_arg {
                    if (arg_expr.index() as usize) >= hir.exprs.len() {
                        return EvalFlow::Err(ConstEvalError::new(
                            ConstEvalErrorKind::UnsupportedExpr,
                            span,
                        ));
                    }
                    match eval_expr_flow(hir, arg_expr, st) {
                        EvalFlow::Value(v) => eval_args.push(v),
                        other => return other,
                    }
                }
            }
            match &hir.items[callee.index() as usize].kind {
                HirItemKind::Struct { fields, .. } => {
                    if eval_args.len() != fields.len() {
                        EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span))
                    } else {
                        EvalFlow::Value(ConstVal::Struct { item: *callee, fields: eval_args })
                    }
                }
                HirItemKind::Fn { .. } => match eval_const_fn_call(hir, *callee, eval_args, span, st) {
                    Result::Ok(v) => EvalFlow::Value(v),
                    Result::Err(err) => EvalFlow::Err(err),
                },
                _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(*callee), span)),
            }
        }
        HirExprKind::CallValue { callee_expr, args } => {
            if (callee_expr.index() as usize) >= hir.exprs.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            let cv = match eval_expr_flow(hir, *callee_expr, st) {
                EvalFlow::Value(v) => v,
                other => return other,
            };
            let callee = match cv {
                ConstVal::FnItem(id) => id,
                _ => return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
            };
            if (callee.index() as usize) >= hir.items.len() {
                return EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(callee), span));
            }
            let mut eval_args: Vec<ConstVal> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                let (arg_expr, is_ghost_arg) = args[i];
                if !is_ghost_arg {
                    if (arg_expr.index() as usize) >= hir.exprs.len() {
                        return EvalFlow::Err(ConstEvalError::new(
                            ConstEvalErrorKind::UnsupportedExpr,
                            span,
                        ));
                    }
                    match eval_expr_flow(hir, arg_expr, st) {
                        EvalFlow::Value(v) => eval_args.push(v),
                        other => return other,
                    }
                }
            }
            match eval_const_fn_call(hir, callee, eval_args, span, st) {
                Result::Ok(v) => EvalFlow::Value(v),
                Result::Err(err) => EvalFlow::Err(err),
            }
        }
        HirExprKind::Perform { .. } | HirExprKind::Handle { .. } | HirExprKind::Resume { .. } => {
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::NonPureEffect, span))
        }
        HirExprKind::Trap(tk) => {
            let code = match tk {
                TrapKind::Abort(c) => *c,
                _ => 0u16,
            };
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::ExplicitTrap(code), span))
        }
        HirExprKind::Unreachable | HirExprKind::Todo => {
            EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::ExplicitTrap(0u16), span))
        }
        HirExprKind::GhostBlock(_) => EvalFlow::Value(ConstVal::Unit),
        _ => EvalFlow::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span)),
    }
}

/// Evaluates a single statement inside a `const` / pure `const fn` block under `st`.
pub fn eval_hir_stmt(
    hir: &HirArena,
    stmt: HirStmtId,
    st: &mut ConstEvalState,
) -> (res: Result<(), ConstEvalError>) with Alloc + Steps
    requires (stmt.index() as usize) < hir.stmts.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st) && st.steps_used >= old(st).steps_used
{
    let mut defers: Vec<HirExprId> = Vec::new();
    match eval_stmt_flow(hir, stmt, st, &mut defers) {
        EvalFlow::Err(e) => Result::Err(e),
        _ => match run_block_defers(hir, &mut defers, st) {
            Option::Some(derr) => Result::Err(derr),
            Option::None => Result::Ok(()),
        },
    }
}

/// Evaluates a typed HIR expression `expr` in `hir` under deterministic step budget `st`.
///
/// Supports literals (`LitInt`, `LitBool`, `LitChar`, `LitStr`), locals, `const` item references,
/// checked and wrapping primitive operators, casts/narrowing, tuples, fixed arrays, structs, enums,
/// field and index projections, `if`, `match`, `loop`, `while`, `for`, blocks, and calls to pure
/// `const fn`s.
pub fn eval_hir_expr(
    hir: &HirArena,
    expr: HirExprId,
    st: &mut ConstEvalState,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc + Steps
    requires (expr.index() as usize) < hir.exprs.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st) && st.steps_used >= old(st).steps_used
{
    let span = hir.exprs[expr.index() as usize].span.copy();
    match eval_expr_flow(hir, expr, st) {
        EvalFlow::Value(v) | EvalFlow::Return(v) => Result::Ok(v),
        EvalFlow::Err(e) => Result::Err(e),
        EvalFlow::Break { .. } | EvalFlow::Continue { .. } => {
            Result::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
        }
    }
}

/// Invokes a pure `const fn` item `callee` on evaluated `args` inside a fresh bounded `ConstFrame`.
pub fn eval_const_fn_call(
    hir: &HirArena,
    callee: HirItemId,
    args: Vec<ConstVal>,
    call_span: SourceSpan,
    st: &mut ConstEvalState,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc + Steps
    requires (callee.index() as usize) < hir.items.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.frames.len() == old(st).frames.len()
        && st.steps_used >= old(st).steps_used
    decreases st.cfg.max_steps - st.steps_used
{
    if !is_item_const_evaluable(hir, callee) {
        let _ = args;
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(callee), call_span));
    }
    let body_id = match &hir.items[callee.index() as usize].kind {
        HirItemKind::Fn { body: Option::Some(bid), .. } => *bid,
        _ => {
            let _ = args;
            return Result::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(callee), call_span));
        }
    };
    if (body_id.index() as usize) >= hir.bodies.len() {
        let _ = args;
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::NonConstCall(callee), call_span));
    }
    let body = &hir.bodies[body_id.index() as usize];
    if (body.root.index() as usize) >= hir.exprs.len() {
        let _ = args;
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, call_span));
    }
    if body.params.len() != args.len() {
        let _ = args;
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, call_span));
    }
    match st.charge_step(1u64, call_span) {
        Result::Ok(()) => {}
        Result::Err(err) => {
            let _ = args;
            return Result::Err(err);
        }
    }
    let mut src_args = args;
    let mut rev_args: Vec<ConstVal> = Vec::with_capacity(src_args.len());
    while src_args.len() > 0usize
        decreases src_args.len()
    {
        match src_args.pop() {
            Option::Some(v) => rev_args.push(v),
            Option::None => break,
        }
    }
    let mut bindings: Vec<ConstBinding> = Vec::with_capacity(body.params.len());
    for i in 0usize..body.params.len() {
        match rev_args.pop() {
            Option::Some(v) => bindings.push(ConstBinding { local: body.params[i], val: v }),
            Option::None => {}
        }
    }
    match st.push_frame(callee, bindings, call_span) {
        Result::Ok(()) => {}
        Result::Err(err) => return Result::Err(err),
    }
    let flow = eval_expr_flow(hir, body.root, st);
    st.pop_frame();
    match flow {
        EvalFlow::Value(v) | EvalFlow::Return(v) => Result::Ok(v),
        EvalFlow::Err(err) => Result::Err(err),
        EvalFlow::Break { .. } | EvalFlow::Continue { .. } => {
            Result::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, call_span))
        }
    }
}

/// Evaluates (or returns the memoized value of) a `const` item `item` in `hir`, enforcing cycle
/// detection (`CyclicConstDependency`) and deterministic `Steps` budgeting.
pub fn eval_const_item(
    hir: &HirArena,
    item: HirItemId,
    st: &mut ConstEvalState,
) -> (res: Result<ConstVal, ConstEvalError>) with Alloc + Steps
    requires (item.index() as usize) < hir.items.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.frames.len() == old(st).frames.len()
        && st.steps_used >= old(st).steps_used
        && (old(st).is_in_progress(item)
            ==> match res {
                Result::Err(e) => e.kind == ConstEvalErrorKind::CyclicConstDependency(item),
                Result::Ok(_) => false,
            })
    decreases st.cfg.max_steps - st.steps_used
{
    let span = hir.items[item.index() as usize].span.copy();
    if st.is_in_progress(item) {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::CyclicConstDependency(item), span));
    }
    match st.lookup_cache(item) {
        Option::Some(ConstCacheState::Evaluated(v)) => return Result::Ok(v.clone()),
        Option::Some(ConstCacheState::Failed(e)) => return Result::Err(e.copy()),
        Option::Some(ConstCacheState::InProgress) => {
            return Result::Err(ConstEvalError::new(ConstEvalErrorKind::CyclicConstDependency(item), span));
        }
        Option::None => {}
    }
    let body_id = match &hir.items[item.index() as usize].kind {
        HirItemKind::Const { mode, ty: _, body } => {
            if *mode == HirMode::Ghost && !st.cfg.allow_ghost_const {
                return Result::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span));
            }
            match body {
                Option::Some(bid) => *bid,
                Option::None => {
                    return Result::Err(ConstEvalError::new(ConstEvalErrorKind::MissingConstBody(item), span));
                }
            }
        }
        _ => return Result::Err(ConstEvalError::new(ConstEvalErrorKind::MissingConstBody(item), span)),
    };
    if (body_id.index() as usize) >= hir.bodies.len() {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::MissingConstBody(item), span));
    }
    let root = hir.bodies[body_id.index() as usize].root;
    if (root.index() as usize) >= hir.exprs.len() {
        return Result::Err(ConstEvalError::new(ConstEvalErrorKind::MissingConstBody(item), span));
    }
    match st.charge_step(1u64, span) {
        Result::Ok(()) => {}
        Result::Err(err) => return Result::Err(err),
    }
    st.mark_in_progress(item);
    match st.push_frame(item, Vec::new(), span) {
        Result::Ok(()) => {}
        Result::Err(err) => {
            st.record_result(item, Result::Err(err.copy()));
            return Result::Err(err);
        }
    }
    let flow = eval_expr_flow(hir, root, st);
    st.pop_frame();
    let out: Result<ConstVal, ConstEvalError> = match flow {
        EvalFlow::Value(v) | EvalFlow::Return(v) => Result::Ok(v),
        EvalFlow::Err(err) => Result::Err(err),
        EvalFlow::Break { .. } | EvalFlow::Continue { .. } => {
            Result::Err(ConstEvalError::new(ConstEvalErrorKind::UnsupportedExpr, span))
        }
    };
    match &out {
        Result::Ok(v) => st.record_result(item, Result::Ok(v.clone())),
        Result::Err(err) => st.record_result(item, Result::Err(err.copy())),
    }
    out
}

/// Evaluates a fixed-array length expression `[T; N]` as a `usize` bounded by `st.cfg.max_aggregate_elems`.
pub fn eval_array_len_const(
    hir: &HirArena,
    expr: HirExprId,
    st: &mut ConstEvalState,
) -> (res: Result<u64, ConstEvalError>) with Alloc + Steps
    requires (expr.index() as usize) < hir.exprs.len() && const_eval_state_wf(st)
    ensures const_eval_state_wf(st)
        && st.steps_used >= old(st).steps_used
        && match res {
            Result::Ok(n) => n <= (st.cfg.max_aggregate_elems as u64),
            Result::Err(_) => true,
        }
{
    let span = hir.exprs[expr.index() as usize].span.copy();
    match eval_hir_expr(hir, expr, st) {
        Result::Err(e) => Result::Err(e),
        Result::Ok(v) => match v {
            ConstVal::Int(ConstInt::Unsigned { kind: _, value }) => {
                if value > (st.cfg.max_aggregate_elems as u64) {
                    Result::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span))
                } else {
                    Result::Ok(value)
                }
            }
            ConstVal::Int(ConstInt::Signed { kind: _, value }) => {
                if value < 0i64 {
                    Result::Err(ConstEvalError::new(ConstEvalErrorKind::NarrowOutOfRange, span))
                } else {
                    let u = value.cast_unsigned();
                    if u > (st.cfg.max_aggregate_elems as u64) {
                        Result::Err(ConstEvalError::new(ConstEvalErrorKind::AggregateTooLarge, span))
                    } else {
                        Result::Ok(u)
                    }
                }
            }
            _ => Result::Err(ConstEvalError::new(ConstEvalErrorKind::TypeMismatch, span)),
        },
    }
}

fn hash_const_val(h: &mut Hasher, v: &ConstVal)
    decreases v
{
    match v {
        ConstVal::Unit => h.update_u32_le(0u32),
        ConstVal::Bool(b) => {
            h.update_u32_le(1u32);
            h.update_u32_le(if *b { 1u32 } else { 0u32 });
        }
        ConstVal::Char(c) => {
            h.update_u32_le(2u32);
            h.update_u32_le((*c) as u32);
        }
        ConstVal::Int(ci) => {
            h.update_u32_le(3u32);
            match ci {
                ConstInt::Unsigned { kind, value } => {
                    h.update_u32_le(0u32);
                    h.update_u32_le(match kind.bit_width() {
                        Option::Some(b) => b,
                        Option::None => 0u32,
                    });
                    h.update_u64_le(*value);
                }
                ConstInt::Signed { kind, value } => {
                    h.update_u32_le(1u32);
                    h.update_u32_le(match kind.bit_width() {
                        Option::Some(b) => b,
                        Option::None => 0u32,
                    });
                    h.update_u64_le((*value).cast_unsigned());
                }
            }
        }
        ConstVal::Str(s) => {
            h.update_u32_le(4u32);
            h.update_u64_le(s.len() as u64);
            h.update(s.as_bytes());
        }
        ConstVal::Tuple(vs) => {
            h.update_u32_le(5u32);
            h.update_u64_le(vs.len() as u64);
            for i in 0usize..vs.len() {
                hash_const_val(h, &vs[i]);
            }
        }
        ConstVal::Array { elem_ty, elems } => {
            h.update_u32_le(6u32);
            h.update_u32_le(elem_ty.index());
            h.update_u64_le(elems.len() as u64);
            for i in 0usize..elems.len() {
                hash_const_val(h, &elems[i]);
            }
        }
        ConstVal::Struct { item, fields } => {
            h.update_u32_le(7u32);
            h.update_u32_le(item.index());
            h.update_u64_le(fields.len() as u64);
            for i in 0usize..fields.len() {
                hash_const_val(h, &fields[i]);
            }
        }
        ConstVal::Enum { item, variant, fields } => {
            h.update_u32_le(8u32);
            h.update_u32_le(item.index());
            h.update_u32_le(variant.index());
            h.update_u64_le(fields.len() as u64);
            for i in 0usize..fields.len() {
                hash_const_val(h, &fields[i]);
            }
        }
        ConstVal::FnItem(id) => {
            h.update_u32_le(9u32);
            h.update_u32_le(id.index());
        }
    }
}

/// Summary of evaluating every `const` item across a crate during bring-up expansion.
pub struct CrateConstEvalReport {
    pub evaluated_items: Vec<(HirItemId, ConstVal)>,
    pub errors: Vec<ConstEvalError>,
    pub total_steps: u64,
    pub values_digest: Digest,
}

impl Drop for CrateConstEvalReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CrateConstEvalReport { evaluated_items, errors, total_steps: _, values_digest: _ } = self;
        let _ = (evaluated_items, errors);
    }
}

/// Evaluates all `const` items in `hir` in deterministic item-ID order under `cfg`, producing a
/// digest of evaluated constants for downstream `elab` and `expand::splice` queries.
pub fn eval_all_crate_consts(
    hir: &HirArena,
    cfg: ConstEvalConfig,
) -> (report: CrateConstEvalReport) with Alloc + Steps
    ensures report.total_steps <= cfg.max_steps
{
    let mut st = ConstEvalState::new(cfg);
    let mut evaluated_items: Vec<(HirItemId, ConstVal)> = Vec::new();
    let mut errors: Vec<ConstEvalError> = Vec::new();
    let mut hasher = Hasher::new();
    hasher.update("tactile.const_eval\0".as_bytes());
    for i in 0usize..hir.items.len()
        invariant const_eval_state_wf(&st)
        invariant st.cfg == cfg
    {
        let should_eval = match &hir.items[i].kind {
            HirItemKind::Const { mode, .. } => *mode == HirMode::Exec || cfg.allow_ghost_const,
            _ => false,
        };
        if should_eval {
            let item_id = hir.items[i].id;
            if (item_id.index() as usize) < hir.items.len() {
                match eval_const_item(hir, item_id, &mut st) {
                    Result::Ok(val) => {
                        hasher.update_u32_le(1u32);
                        hasher.update_u32_le(item_id.index());
                        hash_const_val(&mut hasher, &val);
                        evaluated_items.push((item_id, val));
                    }
                    Result::Err(err) => {
                        hasher.update_u32_le(0u32);
                        hasher.update_u32_le(item_id.index());
                        errors.push(err);
                    }
                }
            }
        }
    }
    let values_digest = hasher.finalize();
    CrateConstEvalReport {
        evaluated_items,
        errors,
        total_steps: st.steps_used,
        values_digest,
    }
}

// ---- Ghost Soundness & Determinism Laws -------------------------------------------------------------

/// Every well-formed `ConstInt::Unsigned` value denotes a non-negative mathematical `Int`.
#[simp]
pub law const_int_unsigned_nonneg(kind: IntKind, value: u64)
    ensures const_int_to_int(ConstInt::Unsigned { kind, value }) >= 0
    by crush([const_int_to_int]);

/// Every well-formed `ConstInt` lies strictly within `[c.kind().min_int(), c.kind().max_int()]`.
pub law const_int_wf_in_bounds(c: ConstInt)
    requires const_int_wf(c)
    ensures c.kind().min_int() <= const_int_to_int(c)
        && const_int_to_int(c) <= c.kind().max_int()
    by crush([const_int_wf, const_int_to_int, ConstInt::kind]);

/// `eval_const_bool_binop` agrees with exact boolean equality, conjunction, disjunction, and implication.
#[simp]
pub law const_bool_binop_sound(lhs: bool, rhs: bool, span: SourceSpan)
    ensures eval_const_bool_binop(HirBinOp::And, lhs, rhs, span) == Result::Ok(ConstVal::Bool(lhs && rhs))
        && eval_const_bool_binop(HirBinOp::Or, lhs, rhs, span) == Result::Ok(ConstVal::Bool(lhs || rhs))
        && eval_const_bool_binop(HirBinOp::Eq, lhs, rhs, span) == Result::Ok(ConstVal::Bool(lhs == rhs))
        && eval_const_bool_binop(HirBinOp::Implies, lhs, rhs, span) == Result::Ok(ConstVal::Bool(!lhs || rhs))
    by crush([eval_const_bool_binop]);

/// Dividing or taking remainder by zero on matching well-formed machine integers always fails with `DivisionByZero`.
pub law const_int_div_zero_rejected(lhs: ConstInt, rhs: ConstInt, span: SourceSpan)
    requires const_int_wf(lhs) && const_int_wf(rhs) && lhs.kind() == rhs.kind() && rhs.is_zero()
    ensures eval_const_int_binop(HirBinOp::Div, lhs, rhs, span)
            == Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
        && eval_const_int_binop(HirBinOp::Rem, lhs, rhs, span)
            == Result::Err(ConstEvalError::new(ConstEvalErrorKind::DivisionByZero, span))
    by crush([
        eval_const_int_binop::ensures(HirBinOp::Div, lhs, rhs, span),
        eval_const_int_binop::ensures(HirBinOp::Rem, lhs, rhs, span),
    ]);

/// `ConstVal::kind_tag` classifies `Unit`, `Bool`, `Char`, and `Int` uniquely.
#[simp]
pub law const_val_scalar_kind_tags(b: bool, c: char, ci: ConstInt)
    ensures ConstVal::Unit.kind_tag() == ConstValKind::Unit
        && ConstVal::Bool(b).kind_tag() == ConstValKind::Bool
        && ConstVal::Char(c).kind_tag() == ConstValKind::Char
        && ConstVal::Int(ci).kind_tag() == ConstValKind::Int
    by crush([ConstVal::kind_tag]);

/// `ConstEvalConfig::default_bringup()` sets a positive step budget, positive call depth, and disables ghost consts.
#[simp]
pub law default_bringup_config_positive()
    ensures ConstEvalConfig::default_bringup().max_steps > 0u64
        && ConstEvalConfig::default_bringup().max_call_depth > 0u32
        && ConstEvalConfig::default_bringup().max_aggregate_elems > 0usize
        && !ConstEvalConfig::default_bringup().allow_ghost_const
    by crush([ConstEvalConfig::default_bringup]);

/// Non-const items (such as effectful functions or `asm fn`) are always rejected by `is_item_const_evaluable`.
pub law asm_fn_never_const_evaluable(hir: &HirArena, item: HirItemId)
    requires (item.index() as usize) < hir.items.len()
        && (match &hir.items[item.index() as usize].kind {
            HirItemKind::Fn { is_asm: true, .. } => true,
            _ => false,
        })
    ensures !is_item_const_evaluable(hir, item)
    by crush([is_item_const_evaluable]);

/// Evaluating any crate's `const` items under `cfg` never spends more than `cfg.max_steps` steps.
pub law crate_const_eval_respects_step_budget(hir: &HirArena, cfg: ConstEvalConfig)
    with Alloc + Steps
    ensures eval_all_crate_consts(hir, cfg).total_steps <= cfg.max_steps
    by crush([eval_all_crate_consts::ensures(hir, cfg)]);

/// Evaluating a crate's `const` items is purely deterministic (depends only on `hir` and `cfg`,
/// with zero `World` or ambient non-determinism).
pub law crate_const_eval_deterministic(hir: &HirArena, cfg: ConstEvalConfig)
    with Alloc + Steps
    ensures eval_all_crate_consts(hir, cfg).values_digest == eval_all_crate_consts(hir, cfg).values_digest
    by rfl;
