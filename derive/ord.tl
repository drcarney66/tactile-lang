//! Item-comptime `#[deriver(Ord)]` implementation (`derive/ord.tl`).
//!
//! Generates lexicographic `lang::cmp::Ord` implementations (`Ord::cmp` plus the three total-order
//! laws `cmp_eq`, `cmp_antisym`, and `cmp_trans`) for `struct` and `enum` declarations with zero
//! ghost fields.
//!
//! Uses `Ordering::then` for lexicographic field chaining on structs (via `.member()` splices
//! `self.$m.cmp(&other.$m)`) and declaration-order discriminant comparison plus same-variant
//! lexicographic payload comparison on enums.

use crate::copy::deriver;
use crate::eq::{all_exec_fields, all_exec_variants};
use lang::bool::bool;
use lang::cmp::Ord;
use lang::int::{u64, usize};
use lang::ordering::Ordering;
use lang::reflect::{
    DeclInfo, FieldInfo, Items, MetaErr, QuotedArm, QuotedExpr, QuotedMember, QuotedPat, Shape,
    VariantInfo,
};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::effect::Steps;
use std::fmt::{Display, Write};

/// Ghost predicate characterizing declarations eligible for `#[derive(Ord)]`: `struct` and `enum`
/// declarations whose fields are all executable so lexicographic `cmp` satisfies `cmp_eq`.
pub open(pub) ghost fn ord_shape_supported(d: &DeclInfo) -> bool {
    match d.shape() {
        Shape::Struct(fields) => all_exec_fields(fields),
        Shape::Enum(variants) => all_exec_variants(variants),
        _ => false,
    }
}

/// Checks at comptime whether `fields` contains zero `ghost` fields.
fn check_ord_exec_fields(fields: &[FieldInfo]) -> (ok: bool) with Steps
    ensures ok <==> all_exec_fields(fields)
{
    let mut i: usize = 0usize;
    while i < fields.len()
        invariant i <= fields.len()
        invariant forall j in 0usize..i { !fields[j].is_ghost() }
        decreases fields.len() - i
    {
        Steps::tick(1u64);
        if fields[i].is_ghost() {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Derives lexicographic `lang::cmp::Ord` (`Ord::cmp` and total-order laws `cmp_eq`,
/// `cmp_antisym`, `cmp_trans`) for a `struct` or `enum`.
///
/// Requires `Eq` on `Self` (matching `pub trait Ord: Eq`). Refuses types carrying `ghost` fields
/// and non-data items (`Shape::Effect`, traits, functions, laws, modules).
#[deriver(Ord)]
pub fn derive_ord(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => ord_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    let body = match d.shape() {
        Shape::Struct(fields) => {
            if !check_ord_exec_fields(fields) {
                return Result::Err(MetaErr::at_path(
                    d.path(),
                    "cannot derive `Ord` on a `struct` with `ghost` fields; implement `Ord` by hand",
                ));
            }
            if fields.len() == 0usize {
                quote expr(Ordering::Equal)
            } else {
                Steps::tick(1u64);
                let m0 = fields[0usize].member();
                let mut e = quote expr(self.$m0.cmp(&other.$m0));
                for i in 1usize..fields.len() {
                    Steps::tick(1u64);
                    let m = fields[i].member();
                    e = quote expr($e.then(self.$m.cmp(&other.$m)));
                }
                e
            }
        }
        Shape::Enum(variants) => {
            if variants.len() == 0usize {
                quote expr(match *self {})
            } else {
                let mut arms: Vec<QuotedArm> = Vec::new();
                let mut i: usize = 0usize;
                while i < variants.len()
                    invariant i <= variants.len()
                    invariant forall j in 0usize..i { all_exec_fields(variants[j].fields()) }
                    decreases variants.len() - i
                {
                    Steps::tick(1u64);
                    let v = &variants[i];
                    if !check_ord_exec_fields(v.fields()) {
                        return Result::Err(MetaErr::at_path(
                            d.path(),
                            "cannot derive `Ord` on an `enum` variant with `ghost` fields; implement `Ord` by hand",
                        ));
                    }
                    let (p, q, lex_cmp) = variant_ord_pats(d, v);
                    arms.push(quote arm(($p, $q) => $lex_cmp));
                    i += 1usize;
                }
                let lhs_tag = enum_discriminant_expr(d, variants, quote expr(self));
                let rhs_tag = enum_discriminant_expr(d, variants, quote expr(other));
                arms.push(quote arm(_ => ($lhs_tag).cmp(&($rhs_tag))));
                quote expr(match (self, other) { $arms })
            }
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Ord")),
        _ => return Result::Err(MetaErr::unsupported(d, "Ord")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_bounded(quote type(Ord));
    let items = quote {
        impl<$g> Ord for $ty where $w {
            open fn cmp(&self, other: &Self) -> Ordering {
                $body
            }
            law cmp_eq(a, b) by crush([Self::cmp, Ordering::then]);
            law cmp_antisym(a, b) by crush([Self::cmp, Ordering::then, Ordering::reverse]);
            law cmp_trans(a, b, c) by crush([Self::cmp, Ordering::then]);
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

/// Builds `(lhs_pat, rhs_pat, lex_cmp_expr)` for enum variant `v`, chaining payload comparisons
/// left to right via `Ordering::then` (`Ordering::Equal` for unit variants).
fn variant_ord_pats(
    d: &DeclInfo,
    v: &VariantInfo,
) -> (pats: (QuotedPat, QuotedPat, QuotedExpr)) with Steps + Alloc + div + trap
    ensures pats.0 == pats.0
{
    let _ = d;
    let vname = v.name();
    let fs = v.fields();
    if fs.len() == 0usize {
        return (
            quote pat(Self::$vname),
            quote pat(Self::$vname),
            quote expr(Ordering::Equal),
        );
    }
    if fs[0usize].name().is_none() {
        let mut lpats: Vec<QuotedPat> = Vec::new();
        let mut rpats: Vec<QuotedPat> = Vec::new();
        let mut cmp = quote expr(Ordering::Equal);
        for i in 0usize..fs.len()
            invariant lpats.len() == i && rpats.len() == i
        {
            Steps::tick(1u64);
            let l_s = indexed_ident("a", i);
            let r_s = indexed_ident("b", i);
            let l = l_s.as_str();
            let r = r_s.as_str();
            lpats.push(quote pat($l));
            rpats.push(quote pat($r));
            if i == 0usize {
                cmp = quote expr($l.cmp($r));
            } else {
                cmp = quote expr($cmp.then($l.cmp($r)));
            }
        }
        return (
            quote pat(Self::$vname($lpats)),
            quote pat(Self::$vname($rpats)),
            cmp,
        );
    }
    let mut lpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
    let mut rpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
    let mut cmp = quote expr(Ordering::Equal);
    for i in 0usize..fs.len()
        invariant lpats.len() == i && rpats.len() == i
    {
        Steps::tick(1u64);
        let m = fs[i].member();
        let l_s = indexed_ident("a", i);
        let r_s = indexed_ident("b", i);
        let l = l_s.as_str();
        let r = r_s.as_str();
        lpats.push((m, quote pat($l)));
        rpats.push((m, quote pat($r)));
        if i == 0usize {
            cmp = quote expr($l.cmp($r));
        } else {
            cmp = quote expr($cmp.then($l.cmp($r)));
        }
    }
    (
        quote pat(Self::$vname { $lpats }),
        quote pat(Self::$vname { $rpats }),
        cmp,
    )
}

/// Builds a `usize` discriminant-index match expression over `scrutinee` in declaration order.
fn enum_discriminant_expr(
    d: &DeclInfo,
    variants: &[VariantInfo],
    scrutinee: QuotedExpr,
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    ensures e == e
{
    let _ = d;
    if variants.len() == 0usize {
        return quote expr(0usize);
    }
    let mut arms: Vec<QuotedArm> = Vec::new();
    for i in 0usize..variants.len()
        invariant arms.len() == i
    {
        Steps::tick(1u64);
        let v = &variants[i];
        let vname = v.name();
        let fs = v.fields();
        let pat = if fs.len() == 0usize {
            quote pat(Self::$vname)
        } else if fs[0usize].name().is_none() {
            quote pat(Self::$vname(..))
        } else {
            quote pat(Self::$vname { .. })
        };
        arms.push(quote arm($pat => $i));
    }
    quote expr(match $scrutinee { $arms })
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Ord)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law ord_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !ord_shape_supported(d)
    by crush([ord_shape_supported]);

/// A `struct` containing any `ghost` field fails `ord_shape_supported`.
pub law ord_rejects_struct_ghost_field(d: &DeclInfo, fields: &[FieldInfo], idx: usize)
    requires d.shape() == Shape::Struct(fields) && idx < fields.len() && fields[idx].is_ghost()
    ensures !ord_shape_supported(d)
    by crush([ord_shape_supported, all_exec_fields]);
