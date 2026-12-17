//! Item-comptime `#[deriver(Hash)]` implementation (`derive/hash.tl`).
//!
//! Generates pure by-value `std::hash::Hash` implementations (`Hash::hash<H: Hasher>(&self, state:
//! H) -> H`) for `struct` and `enum` declarations.
//!
//! Matches Tactile's pure value-oriented hasher convention (`std/hash.tl`): fields are threaded
//! sequentially through `self.$m.hash($h)` (skipping erased `ghost` fields), and enum variants
//! feed their declaration-order discriminant `usize` via `state.write_usize(..)` before threading
//! non-ghost payload fields. `Hash::hash_congr` is inherited from `std::hash::Hash`.

use crate::copy::deriver;
use lang::bool::bool;
use lang::int::{u64, usize};
use lang::reflect::{
    DeclInfo, Items, MetaErr, QuotedArm, QuotedExpr, QuotedMember, QuotedPat, Shape, VariantInfo,
};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::effect::Steps;
use std::fmt::{Display, Write};
use std::hash::{Hash, Hasher};

/// Ghost predicate characterizing declarations eligible for `#[derive(Hash)]`: `struct` and
/// `enum` declarations (ghost fields are ignored at run time and preserve `Hash::hash_congr`).
pub open(pub) ghost fn hash_shape_supported(d: &DeclInfo) -> bool {
    match d.shape() {
        Shape::Struct(_) => true,
        Shape::Enum(_) => true,
        _ => false,
    }
}

/// Derives pure by-value `std::hash::Hash` for a `struct` or `enum`.
///
/// Threads non-ghost struct fields via `.member()` splices `self.$m.hash($h)` and enum variants
/// via match-arm list splices (`match self { $arms }`). Refuses non-data declarations
/// (`Shape::Effect`, traits, functions, laws, modules).
#[deriver(Hash)]
pub fn derive_hash(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => hash_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    let body = match d.shape() {
        Shape::Struct(fields) => {
            let mut h = quote expr(state);
            for i in 0usize..fields.len() {
                Steps::tick(1u64);
                let f = &fields[i];
                if !f.is_ghost() {
                    let m = f.member();
                    h = quote expr(self.$m.hash($h));
                }
            }
            h
        }
        Shape::Enum(variants) => {
            if variants.len() == 0usize {
                quote expr(match *self {})
            } else {
                let mut arms: Vec<QuotedArm> = Vec::new();
                for i in 0usize..variants.len()
                    invariant arms.len() == i
                {
                    Steps::tick(1u64);
                    let v = &variants[i];
                    let (pat, expr) = variant_hash_arm(d, v, i);
                    arms.push(quote arm($pat => $expr));
                }
                quote expr(match self { $arms })
            }
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Hash")),
        _ => return Result::Err(MetaErr::unsupported(d, "Hash")),
    };
    let g = d.generics();
    let ty = d.self_ty();
    let w = d.where_bounded(quote type(Hash));
    let items = quote {
        impl<$g> Hash for $ty where $w {
            open fn hash<H: Hasher>(&self, state: H) -> H {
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

/// Builds `(match_pat, hash_chain_expr)` for enum variant `v` at declaration index `tag`:
/// starts from `state.write_usize(tag)` and threads every non-ghost payload field through `.hash`.
fn variant_hash_arm(
    d: &DeclInfo,
    v: &VariantInfo,
    tag: usize,
) -> (arm: (QuotedPat, QuotedExpr)) with Steps + Alloc + div + trap
    ensures arm.0 == arm.0
{
    let _ = d;
    let vname = v.name();
    let fs = v.fields();
    let mut h = quote expr(state.write_usize($tag));
    if fs.len() == 0usize {
        return (quote pat(Self::$vname), h);
    }
    if fs[0usize].name().is_none() {
        let mut pats: Vec<QuotedPat> = Vec::new();
        for i in 0usize..fs.len()
            invariant pats.len() == i
        {
            Steps::tick(1u64);
            if fs[i].is_ghost() {
                pats.push(quote pat(_));
            } else {
                let id_s = indexed_ident("v", i);
                let id = id_s.as_str();
                pats.push(quote pat($id));
                h = quote expr($id.hash($h));
            }
        }
        return (quote pat(Self::$vname($pats)), h);
    }
    let mut fpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
    for i in 0usize..fs.len()
        invariant fpats.len() == i
    {
        Steps::tick(1u64);
        let m = fs[i].member();
        if fs[i].is_ghost() {
            fpats.push((m, quote pat(_)));
        } else {
            let id_s = indexed_ident("v", i);
            let id = id_s.as_str();
            fpats.push((m, quote pat($id)));
            h = quote expr($id.hash($h));
        }
    }
    (quote pat(Self::$vname { $fpats }), h)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `#[derive(Hash)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law hash_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !hash_shape_supported(d)
    by crush([hash_shape_supported]);

/// Every `struct` declaration satisfies `hash_shape_supported`.
pub law hash_accepts_struct(d: &DeclInfo)
    requires match d.shape() { Shape::Struct(_) => true, _ => false }
    ensures hash_shape_supported(d)
    by crush([hash_shape_supported]);

/// Every `enum` declaration satisfies `hash_shape_supported`.
pub law hash_accepts_enum(d: &DeclInfo)
    requires match d.shape() { Shape::Enum(_) => true, _ => false }
    ensures hash_shape_supported(d)
    by crush([hash_shape_supported]);
