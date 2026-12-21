//! Core `#[derive(..)]` dispatcher, `#[deriver(..)]` attribute, `Derive` dispatch effect, and
//! `#[deriver(Copy)]` implementation (`derive/copy.tl`).
//!
//! Sits in the `derive` crate above `std`.
//! Declares:
//! - `pub effect Derive` (worker-handled static `match` dispatch over all `#[deriver(..)]` fns in
//!   the crate graph);
//! - `#[attribute(derive, adds(impls))] pub fn derive(d: &DeclInfo, traits: &[Path])` (the
//!   userland `#[derive(..)]` item-comptime expander);
//! - `#[attribute(deriver)] pub struct Deriver(pub Path)` (`impl Attribute` targeting `FnDecl`);
//! - `#[deriver(Copy)] pub fn derive_copy(d: &DeclInfo)`, generating both `impl Discard` and
//!   field-by-field / variant-by-variant `impl Copy` (`Copy::copy`) for non-linear structs and
//!   enums.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u64, usize};
use lang::marker::Discard;
use lang::reflect::{
    AttrErr, Attribute, DeclInfo, DispatchBy, FieldInfo, FnDecl, Items, MetaErr, Path, PathKind,
    QuotedArm, QuotedExpr, QuotedMember, QuotedPat, Shape, VariantInfo, dispatch_by,
};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::effect::Steps;
use std::fmt::{Display, Write};
use tactics_api::attrs::simp;

// ---- `Derive` Dispatch Effect & Row Aliases ---------------------------------------------------------

/// Worker-handled deriver dispatch capability.
///
/// Bound declaratively via `#[dispatch_by(Deriver)]` (`lang::reflect::DispatchBy`) so `compiler/expand`
/// and the worker driver synthesize a static `match` handler over every `#[deriver(Target)] fn` in
/// the active crate graph (inspectable via `tlc show --desugar`) with zero compiler-magic name matching.
#[dispatch_by(Deriver)]
pub effect Derive {
    /// Invokes the registered `#[deriver(..)]` function for `trait_path` on declaration `d`.
    fn run(trait_path: Path, d: &DeclInfo) -> Result<Items, MetaErr>;
}

/// Standard capability row for `#[deriver(..)]` functions.
pub effect DeriverRow = Steps + Alloc + div + trap;

/// Standard capability row for the top-level `#[derive(..)]` expander.
pub effect DeriveRow = Derive + Steps + Alloc + div + trap;

// ---- `#[attribute(derive, adds(impls))]` Dispatcher -------------------------------------------------

/// Top-level `#[derive(Trait1, Trait2, ..)]` item-comptime expander.
///
/// Runs each requested deriver through `Derive::run` in declaration order and appends the
/// resulting `impl` items after `d`, bounded strictly by `adds(impls)` (no `impl Drop`, no
/// built-in binding attributes, and no `asm fn` items).
#[attribute(derive, adds(impls))]
pub fn derive(d: &DeclInfo, traits: &[Path]) -> (r: Result<Items, MetaErr>)
    with Derive + Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => traits.len() == 0usize ==> items.len() == 0,
        Result::Err(_) => true,
    }
{
    let mut out = Items::new();
    let mut i: usize = 0usize;
    while i < traits.len()
        invariant i <= traits.len()
        invariant i == 0usize ==> out.len() == 0
        decreases traits.len() - i
    {
        Steps::tick(1u64);
        let t = traits[i];
        let more = Derive::run(t, d)?;
        out.extend(more);
        i += 1usize;
    }
    Result::Ok(out)
}

// ---- `#[attribute(deriver)]` Registration Attribute -------------------------------------------------

/// Ghost predicate classifying resolved `PathKind` values accepted as `#[deriver(Target)]` keys:
/// traits (`Copy`, `Eq`, `Quote`, ..) and marker types (`Recorder`).
pub open(pub) ghost fn deriver_target_kind_ok(k: PathKind) -> bool {
    match k {
        PathKind::Trait => true,
        PathKind::Type => true,
        _ => false,
    }
}

/// Registers a `fn(&DeclInfo) -> Result<Items, MetaErr>` as the `#[derive(Target)]` handler for
/// trait or marker path `Target`.
///
/// Attached to the deriver function (never the trait) so `lang` never imports `std` or `derive`.
#[attribute(deriver)]
pub struct Deriver(pub Path);

impl Copy for Deriver {
    open(pub) fn copy(&self) -> (r: Deriver)
        ensures r == *self
    {
        Deriver(self.0.copy())
    }
}

impl Eq for Deriver {
    open(pub) fn eq(&self, other: &Deriver) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([Deriver::eq, Path::eq_spec]);
}

impl Attribute for Deriver {
    type On = FnDecl;

    /// Validates that `#[deriver(Target)]` sits on a `fn`, targets a trait or marker type, and
    /// matches the `(&DeclInfo) -> Result<Items, MetaErr>` deriver signature.
    fn check(&self, d: &FnDecl) -> (r: Result<(), AttrErr>) with div + trap
        ensures match r {
            Result::Ok(()) => d.info().path().kind() == PathKind::Fn
                && deriver_target_kind_ok(self.0.kind()),
            Result::Err(_) => true,
        }
    {
        if d.info().path().kind() != PathKind::Fn {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[deriver(..)]` may only be attached to a `fn` item",
            ));
        }
        let target_ok = match self.0.kind() {
            PathKind::Trait => true,
            PathKind::Type => true,
            _ => false,
        };
        if !target_ok {
            return Result::Err(AttrErr::at_path(
                self.0,
                "`#[deriver(..)]` target must resolve to a trait or marker type",
            ));
        }
        check_deriver_signature(d)
    }
}

// ---- `#[deriver(Copy)]` Implementation --------------------------------------------------------------

/// Ghost predicate characterizing declarations eligible for `#[derive(Copy)]`: non-linear `struct`
/// and `enum` declarations only.
pub open(pub) ghost fn copy_shape_supported(d: &DeclInfo) -> bool {
    !d.is_linear() && match d.shape() {
        Shape::Struct(_) => true,
        Shape::Enum(_) => true,
        _ => false,
    }
}

/// Derives `lang::marker::Discard` and field-by-field `lang::copy::Copy` (`Copy::copy`) for a
/// non-linear `struct` or `enum`.
///
/// Refuses `linear` types (which violate `Copy: Discard`) and non-data items (`Shape::Effect`,
/// functions, traits, laws, modules).
#[deriver(Copy)]
pub fn derive_copy(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => copy_shape_supported(d) && items.len() >= 2,
        Result::Err(_) => true,
    }
{
    if d.is_linear() {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "cannot derive `Copy` for a `linear` type (`Copy` requires `Discard`)",
        ));
    }
    let body = match d.shape() {
        Shape::Struct(fields) => {
            let mut field_exprs: Vec<QuotedExpr> = Vec::new();
            for i in 0usize..fields.len()
                invariant field_exprs.len() == i
            {
                Steps::tick(1u64);
                let f = &fields[i];
                let m = f.member();
                let fe = if f.is_ghost() {
                    quote expr(self.$m)
                } else {
                    quote expr(self.$m.copy())
                };
                field_exprs.push(fe);
            }
            build_struct_copy_expr(d, fields, field_exprs.as_slice())
        }
        Shape::Enum(variants) => {
            let mut arms: Vec<QuotedArm> = Vec::new();
            for i in 0usize..variants.len()
                invariant arms.len() == i
            {
                Steps::tick(1u64);
                let v = &variants[i];
                let (pat, expr) = variant_copy_arm(d, v);
                arms.push(quote arm($pat => $expr));
            }
            quote expr(match self { $arms })
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Copy")),
        _ => return Result::Err(MetaErr::unsupported(d, "Copy")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w_discard = d.where_bounded(quote type(Discard));
    let w_copy = d.where_bounded(quote type(Copy));
    let items = quote {
        impl<$g> Discard for $ty where $w_discard {}
        impl<$g> Copy for $ty where $w_copy {
            open fn copy(&self) -> (r: Self)
                ensures r == *self
            {
                $body
            }
        }
    };
    Result::Ok(items)
}

// ---- Private Worker-Backed Reflection Helpers -------------------------------------------------------

/// Builds a deterministic binder identifier `<prefix>_<idx>` within the active hygiene scope.
fn indexed_ident(prefix: &str, idx: usize) -> (s: String) with Alloc
    ensures !s.as_str().is_empty()
{
    let mut s = String::from_str(prefix);
    let _ = s.write_char('_');
    let _ = Display::fmt(&idx, &mut s);
    s
}

/// Checks that `d`'s parameter list is `(&DeclInfo)` and return type is `Result<Items, MetaErr>`.
fn check_deriver_signature(d: &FnDecl) -> Result<(), AttrErr> with div + trap {
    if d.info().is_ghost() {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[deriver(..)]` function may not be `ghost`",
        ));
    }
    let params = d.params();
    if params.len() != 1usize {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[deriver(..)]` function must take exactly one parameter `(&DeclInfo)`",
        ));
    }
    if params[0usize].is_ghost {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[deriver(..)]` parameter must not be `ghost`",
        ));
    }
    let expected_param = quote type(&DeclInfo);
    if params[0usize].ty != expected_param {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[deriver(..)]` parameter must have type `&DeclInfo`",
        ));
    }
    let expected_ret = quote type(Result<Items, MetaErr>);
    if d.ret_ty() != expected_ret {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[deriver(..)]` return type must be `Result<Items, MetaErr>`",
        ));
    }
    Result::Ok(())
}

/// Assembles a struct or tuple-struct constructor expression from per-field copy expressions.
fn build_struct_copy_expr(
    d: &DeclInfo,
    fields: &[FieldInfo],
    field_exprs: &[QuotedExpr],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    requires fields.len() == field_exprs.len()
    ensures e == e
{
    let _ = d;
    if fields.len() == 0usize {
        return quote expr(Self {});
    }
    if fields[0usize].name().is_none() {
        return quote expr(Self($field_exprs));
    }
    let mut inits: Vec<(QuotedMember, QuotedExpr)> = Vec::new();
    for i in 0usize..fields.len()
        invariant inits.len() == i
    {
        Steps::tick(1u64);
        let m = fields[i].member();
        inits.push((m, field_exprs[i]));
    }
    quote expr(Self { $inits })
}

/// Builds `(match_pat, copy_ctor_expr)` for enum variant `v`, copying every non-ghost payload.
fn variant_copy_arm(
    d: &DeclInfo,
    v: &VariantInfo,
) -> (arm: (QuotedPat, QuotedExpr)) with Steps + Alloc + div + trap
    ensures arm.0 == arm.0
{
    let _ = d;
    let vname = v.name();
    let fs = v.fields();
    if fs.len() == 0usize {
        return (quote pat(Self::$vname), quote expr(Self::$vname));
    }
    if fs[0usize].name().is_none() {
        let mut pats: Vec<QuotedPat> = Vec::new();
        let mut exprs: Vec<QuotedExpr> = Vec::new();
        for i in 0usize..fs.len()
            invariant pats.len() == i && exprs.len() == i
        {
            Steps::tick(1u64);
            let id_s = indexed_ident("v", i);
            let id = id_s.as_str();
            if fs[i].is_ghost() {
                pats.push(quote pat(ghost $id));
                exprs.push(quote expr($id));
            } else {
                pats.push(quote pat($id));
                exprs.push(quote expr($id.copy()));
            }
        }
        return (quote pat(Self::$vname($pats)), quote expr(Self::$vname($exprs)));
    }
    let mut fpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
    let mut inits: Vec<(QuotedMember, QuotedExpr)> = Vec::new();
    for i in 0usize..fs.len()
        invariant fpats.len() == i && inits.len() == i
    {
        Steps::tick(1u64);
        let m = fs[i].member();
        let id_s = indexed_ident("v", i);
        let id = id_s.as_str();
        if fs[i].is_ghost() {
            fpats.push((m, quote pat(ghost $id)));
            inits.push((m, quote expr($id)));
        } else {
            fpats.push((m, quote pat($id)));
            inits.push((m, quote expr($id.copy())));
        }
    }
    (
        quote pat(Self::$vname { $fpats }),
        quote expr(Self::$vname { $inits }),
    )
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[deriver(Target)]` accepts `PathKind::Trait` targets such as `Copy` and `Eq`.
#[simp]
pub law deriver_accepts_trait()
    ensures deriver_target_kind_ok(PathKind::Trait)
    by simp([deriver_target_kind_ok]);

/// `#[deriver(Target)]` accepts `PathKind::Type` marker targets such as `Recorder`.
#[simp]
pub law deriver_accepts_type()
    ensures deriver_target_kind_ok(PathKind::Type)
    by simp([deriver_target_kind_ok]);

/// `#[deriver(Target)]` rejects non-trait/non-type targets such as `PathKind::Fn`.
#[simp]
pub law deriver_rejects_fn()
    ensures !deriver_target_kind_ok(PathKind::Fn)
    by simp([deriver_target_kind_ok]);

/// `#[derive(Copy)]` never accepts a `linear` declaration.
pub law copy_rejects_linear(d: &DeclInfo)
    requires d.is_linear()
    ensures !copy_shape_supported(d)
    by crush([copy_shape_supported]);

/// `#[derive(Copy)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law copy_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !copy_shape_supported(d)
    by crush([copy_shape_supported]);
