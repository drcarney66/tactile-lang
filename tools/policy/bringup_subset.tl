//! bring-up subset policy lint enforcing the bring-up no-derive/no-comptime subset
//! (`tools/policy/bringup_subset.tl`).
//!
//! L9 userland policy crate:
//! - Three components must remain inside the bring-up subset with zero
//!   `#[derive(..)]`, zero item/value `comptime`, zero general algebraic `effect` / `ctl` / `handle`
//!   forms, and zero dependencies on `std`, `derive`, `pcb`, `term`, `store`, `door`, or `tactics`:
//!   1. the front end (`compiler/front`) and elaborator (`compiler/elab`);
//!   2. the uncertified producer path (`ir` exec types, `compiler/{inst,lower,opt,obj,link}`, and
//!      `machine/{mir,a64}` isel, RA, and emit, compiled as `--no-certify`);
//!   3. the small bring-up library (`seeds/bringup/std`).
//! - This userland lint enforces the subset on **exactly** those crates (exiting cleanly
//!   with zero diagnostics on all non-bring-up crates).

use compiler::front::hir::{BuiltinAttrKind, HirMode};
use compiler::query::hir::HirItemViewKind;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Steps;
use tactics_api::attrs::simp;
use tools::query::tests::{Diag, ItemId, Queries, lint, metric};

// ---- Canonical Bring-Up Diagnostic Codes ------------------------------------------------------------

/// Diagnostic code for `#[derive(..)]` or item-comptime expanded output in a bring-up crate.
pub const DIAG_CODE_BRINGUP_DERIVE_OR_EXPAND: &'static str = "bringup-no-derive";

/// Diagnostic code for `comptime f(args);` or `#[attribute(.., adds(..))]` in a crate.
pub const DIAG_CODE_BRINGUP_COMPTIME: &'static str = "bringup-no-comptime";

/// Diagnostic code for general `effect` / `effect_alias` declarations outside the bring-up subset.
pub const DIAG_CODE_BRINGUP_EFFECT_DECL: &'static str = "bringup-no-effect-decl";

/// Diagnostic code for proof-only `law` or `ghost` declarations inside the uncertified subset.
pub const DIAG_CODE_BRINGUP_PROOF_FORM: &'static str = "bringup-no-proof-form";

/// Diagnostic code for importing a disallowed crate (`std`, `derive`, `pcb`, `term`, `store`,
/// `door`, `tactics`) instead of `seeds/bringup/std` in a bring-up crate.
pub const DIAG_CODE_BRINGUP_DISALLOWED_DEP: &'static str = "bringup-disallowed-dep";

// ---- Bring-Up Crate & Dependency Allowlists --------------------------------------------------

/// Classification of one bring-up subset violation.
pub enum BringupViolationKind {
    /// Item was produced by `#[derive(..)]` or another item-comptime expander (`is_expanded`).
    ExpandedOrDerivedItem,
    /// Explicit `comptime f(args);` invocation inside a crate.
    ComptimeCallItem,
    /// `#[attribute(name, adds(..))]` expander declaration inside a crate.
    AttrExpanderDecl,
    /// General `effect` or `effect` alias declaration outside the bring-up subset.
    EffectOrAliasDecl,
    /// `law` or proof-only ghost item inside the uncertified `--no-certify` bring-up producer path.
    ProofOnlyGhostOrLawItem,
    /// Dependency on a crate outside `{tcb/spec/prims, lang, seeds/bringup/std, crates}`.
    DisallowedCrateDep,
}

impl BringupViolationKind {
    /// Canonical single-byte discriminant (`0..=5`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 5u8
    {
        match self {
            BringupViolationKind::ExpandedOrDerivedItem => 0u8,
            BringupViolationKind::ComptimeCallItem => 1u8,
            BringupViolationKind::AttrExpanderDecl => 2u8,
            BringupViolationKind::EffectOrAliasDecl => 3u8,
            BringupViolationKind::ProofOnlyGhostOrLawItem => 4u8,
            BringupViolationKind::DisallowedCrateDep => 5u8,
        }
    }

    /// Canonical kebab-case diagnostic code for `self`.
    pub open(pub) fn diag_code(self) -> (code: &'static str)
        ensures !code.is_empty()
    {
        match self {
            BringupViolationKind::ExpandedOrDerivedItem => DIAG_CODE_BRINGUP_DERIVE_OR_EXPAND,
            BringupViolationKind::ComptimeCallItem | BringupViolationKind::AttrExpanderDecl => {
                DIAG_CODE_BRINGUP_COMPTIME
            }
            BringupViolationKind::EffectOrAliasDecl => DIAG_CODE_BRINGUP_EFFECT_DECL,
            BringupViolationKind::ProofOnlyGhostOrLawItem => DIAG_CODE_BRINGUP_PROOF_FORM,
            BringupViolationKind::DisallowedCrateDep => DIAG_CODE_BRINGUP_DISALLOWED_DEP,
        }
    }
}

impl Copy for BringupViolationKind {
    open(pub) fn copy(&self) -> (r: BringupViolationKind)
        ensures r == *self
    {
        match self {
            BringupViolationKind::ExpandedOrDerivedItem => {
                BringupViolationKind::ExpandedOrDerivedItem
            }
            BringupViolationKind::ComptimeCallItem => BringupViolationKind::ComptimeCallItem,
            BringupViolationKind::AttrExpanderDecl => BringupViolationKind::AttrExpanderDecl,
            BringupViolationKind::EffectOrAliasDecl => BringupViolationKind::EffectOrAliasDecl,
            BringupViolationKind::ProofOnlyGhostOrLawItem => {
                BringupViolationKind::ProofOnlyGhostOrLawItem
            }
            BringupViolationKind::DisallowedCrateDep => BringupViolationKind::DisallowedCrateDep,
        }
    }
}

impl Clone for BringupViolationKind {
    open(pub) fn clone(&self) -> (c: BringupViolationKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BringupViolationKind {
    open(pub) fn eq(&self, other: &BringupViolationKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([BringupViolationKind::eq, BringupViolationKind::tag]);
}

/// Exact set of bring-up crates subject to the bring-up no-derive/no-comptime subset.
pub open(pub) fn is_bringup_crate(crate_name: &str) -> (yes: bool)
    ensures true
{
    crate_name == "seeds/bringup/std"
        || crate_name == "compiler/front"
        || crate_name == "compiler/elab"
        || crate_name == "ir"
        || crate_name == "compiler/inst"
        || crate_name == "compiler/lower"
        || crate_name == "compiler/opt"
        || crate_name == "compiler/obj"
        || crate_name == "compiler/link"
        || crate_name == "machine/mir"
        || crate_name == "machine/a64"
}

/// Exact set of dependencies permitted for any bring-up crate.
///
/// Allows `tcb/spec/prims`, `lang`, `seeds/bringup/std`, and lower crates — strictly
/// forbids `std` (v2 std), `derive`, `pcb`, `tactics_api`, `term`, `export`, `kernel`, `store`,
/// `door`, `tactics`, and `tools`.
pub open(pub) fn is_allowed_bringup_dep(dep_crate: &str) -> (allowed: bool)
    ensures (dep_crate == "std"
        || dep_crate == "derive"
        || dep_crate == "pcb"
        || dep_crate == "term"
        || dep_crate == "store"
        || dep_crate == "door"
        || dep_crate == "tactics")
        ==> !allowed
{
    dep_crate == "tcb/spec/prims" || dep_crate == "lang" || is_bringup_crate(dep_crate)
}

// ---- Userland Bring-Up Subset Lints & Metric --------------------------------------------------------

/// Per-item cached lint enforcing the bring-up no-derive/no-comptime subset on bring-up
/// crates.
///
/// Immediately returns an empty `Vec` on every non-bring-up crate (`!is_bringup_crate(q.crate_name())`).
#[lint]
pub fn bringup_subset_item(q: &Queries, item: ItemId) -> (diags: Vec<Diag>)
    with Steps + Alloc + div + trap
    ensures !is_bringup_crate(q.crate_name()) ==> (diags.len() == 0usize)
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if !is_bringup_crate(q.crate_name()) {
        return out;
    }
    if let Option::Some(it) = q.item(item) {
        if it.is_expanded {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_DERIVE_OR_EXPAND),
                String::from_str(
                    "bring-up crate forbids `#[derive(..)]` and item-comptime expanded items",
                ),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "write trait impls by hand in bring-up crates",
            ));
            out.push(d);
        }
        if it.kind == HirItemViewKind::ComptimeCall {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_COMPTIME),
                String::from_str("bring-up crate forbids `comptime` item calls"),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "remove `comptime` from bring-up crates (item comptime runs in native workers from Stage 1 on)",
            ));
            out.push(d);
        }
        if q.attrs().has_builtin_attr(item, BuiltinAttrKind::Attribute) {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_COMPTIME),
                String::from_str(
                    "bring-up crate forbids `#[attribute(..)]` expander/attribute declarations",
                ),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "move library attributes and expanders out of bring-up crates",
            ));
            out.push(d);
        }
        if it.kind == HirItemViewKind::Effect || it.kind == HirItemViewKind::EffectAlias {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_EFFECT_DECL),
                String::from_str(
                    "bring-up crate forbids general `effect` / effect-alias declarations outside the bring-up subset",
                ),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "keep bring-up code inside the bring-up subset over `seeds/bringup/std`",
            ));
            out.push(d);
        }
        if it.kind == HirItemViewKind::Law || it.mode == HirMode::Ghost {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_PROOF_FORM),
                String::from_str(
                    "uncertified bring-up crate forbids proof-only `law` and `ghost` declarations",
                ),
            )
            .with_span(it.span)
            .with_item(it.id)
            .with_help(String::from_str(
                "keep bring-up producer modules exec-only (`--no-certify`); place proofs in certified crates",
            ));
            out.push(d);
        }
    }
    out
}

/// Unit-wide lint enforcing the bring-up subset across all items AND manifest dependencies
/// of a crate.
#[lint]
pub fn bringup_subset_crate(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures !is_bringup_crate(q.crate_name()) ==> (diags.len() == 0usize)
{
    let mut out: Vec<Diag> = Vec::new();
    let crate_name = q.crate_name();
    if !is_bringup_crate(crate_name) {
        return out;
    }
    let items = q.all_items();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let item_diags = bringup_subset_item(q, items[i].id);
        for j in 0usize..item_diags.len() {
            out.push(item_diags[j].clone());
        }
    }
    let deps = q.workspace_deps();
    for k in 0usize..deps.len() {
        Steps::tick(1u64);
        let dep = &deps[k];
        if dep.from_crate.as_str() == crate_name && !is_allowed_bringup_dep(dep.to_crate.as_str()) {
            let d = Diag::error(
                String::from_str(DIAG_CODE_BRINGUP_DISALLOWED_DEP),
                String::from_str(
                    "bring-up crate depends on a crate outside `{tcb/spec/prims, lang, seeds/bringup/std}`",
                ),
            )
            .with_span(dep.span)
            .with_help(String::from_str(
                "depend only on `seeds/bringup/std`, `lang`, `tcb/spec/prims`, and lower bring-up crates",
            ));
            out.push(d);
        }
    }
    out
}

/// Ratchet metric counting bring-up subset violations (`bringup_subset_violations = 0` on
/// crates until the first native Tactile seed is promoted).
#[metric]
pub fn bringup_subset_violations(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures !is_bringup_crate(q.crate_name()) ==> (n == 0u64)
{
    bringup_subset_crate(q).len() as u64
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Non-bring-up crates (such as `std`, `derive`, `tactics`, `tools/policy`) are exempt from the
/// bring-up subset restrictions.
#[simp]
pub law non_bringup_crates_exempt()
    ensures !is_bringup_crate("std")
        && !is_bringup_crate("derive")
        && !is_bringup_crate("pcb")
        && !is_bringup_crate("tactics")
        && !is_bringup_crate("tools/policy")
    by crush([is_bringup_crate]);

/// bring-up crates may depend on `seeds/bringup/std`, `lang`, and `tcb/spec/prims`, and
/// NEVER on `std`, `derive`, `pcb`, `term`, `store`, `door`, or `tactics`.
#[simp]
pub law bringup_dep_boundary()
    ensures is_allowed_bringup_dep("seeds/bringup/std")
        && is_allowed_bringup_dep("lang")
        && is_allowed_bringup_dep("tcb/spec/prims")
        && !is_allowed_bringup_dep("std")
        && !is_allowed_bringup_dep("derive")
        && !is_allowed_bringup_dep("pcb")
        && !is_allowed_bringup_dep("term")
        && !is_allowed_bringup_dep("store")
        && !is_allowed_bringup_dep("door")
        && !is_allowed_bringup_dep("tactics")
    by crush([is_allowed_bringup_dep, is_bringup_crate]);

/// Every `BringupViolationKind` maps to a non-empty kebab-case diagnostic code.
#[simp]
pub law bringup_violation_code_nonempty(k: BringupViolationKind)
    ensures !k.diag_code().is_empty()
    by crush([BringupViolationKind::diag_code]);
