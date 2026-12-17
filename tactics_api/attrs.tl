//! Rule and broadcast-set library attributes for proof automation (`tactics_api/attrs.tl`).
//!
//! L3 crate sitting below `std` (importing `lang` only).
//! Declares ONLY the five rule attributes `#[simp]`, `#[ext]`,
//! `#[elim]`, `#[rule]`, and `#![auto(..)]` / `#[auto(..)]`. No tactic names live here: `by`
//! heads resolve in scope plus the `[proof] tactics` crates listed in `tl.toml` (`default =
//! "tactics::crush"`).

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::reflect::{
    AttrErr, Attribute, ClauseInfo, DeclInfo, Items, LawDecl, MetaErr, ParamInfo, Path, PathKind,
    QuotedExpr, Shape,
};
use lang::result::Result;

/// Registers a `law` as a simplification rewrite rule in its defining module's auto-rule set
/// (`#[simp]`).
///
/// The decorated `law` must state an oriented equation `lhs == rhs`, bi-implication `lhs <==> rhs`,
/// or boolean identity usable by `simp` / `crush` when the module is opted into via `#![auto(..)]`.
#[attribute(simp)]
pub struct Simp;

impl Copy for Simp {
    open(pub) fn copy(&self) -> (r: Simp)
        ensures r == *self
    {
        Simp
    }
}

impl Eq for Simp {
    open(pub) fn eq(&self, _other: &Simp) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([Simp::eq]);
}

impl Attribute for Simp {
    type On = LawDecl;

    /// Validates that `d` is a `law` whose `ensures` clause has simplification rewrite shape.
    fn check(&self, d: &LawDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Law {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[simp]` may only be attached to a `law` item",
            ));
        }
        check_simp_shape(d)
    }
}

/// Registers a `law` as an extensionality principle (`#[ext]`).
///
/// Within their step budgets, `cc` and `crush` backchain active `#[ext]` lemmas (such as
/// `Seq::ext`, `Map::ext`, `Set::ext`, `Multiset::ext`) on equalities between extensional terms
/// and subterms required by congruence.
#[attribute(ext)]
pub struct Ext;

impl Copy for Ext {
    open(pub) fn copy(&self) -> (r: Ext)
        ensures r == *self
    {
        Ext
    }
}

impl Eq for Ext {
    open(pub) fn eq(&self, _other: &Ext) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([Ext::eq]);
}

impl Attribute for Ext {
    type On = LawDecl;

    /// Validates that `d` is a `law` whose `ensures` clause is an equality `a == b` over its type.
    fn check(&self, d: &LawDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Law {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[ext]` may only be attached to a `law` item",
            ));
        }
        check_ext_shape(d)
    }
}

/// Registers a `law` as an elimination / forward-chaining rule (`#[elim]`).
///
/// Marks structural elimination or projection lemmas (for example extracting elementwise facts
/// from a predicate such as `is_sorted` or `forall_range`) for automation in opted-in scopes.
#[attribute(elim)]
pub struct Elim;

impl Copy for Elim {
    open(pub) fn copy(&self) -> (r: Elim)
        ensures r == *self
    {
        Elim
    }
}

impl Eq for Elim {
    open(pub) fn eq(&self, _other: &Elim) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([Elim::eq]);
}

impl Attribute for Elim {
    type On = LawDecl;

    /// Validates that `d` is a `law` whose `requires` and `ensures` clauses have elimination shape.
    fn check(&self, d: &LawDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Law {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[elim]` may only be attached to a `law` item",
            ));
        }
        check_elim_shape(d)
    }
}

/// Opts a module (`#![auto(path, ..)]`) or a single item (`#[auto(path, ..)]`) into the `#[simp]`,
/// `#[ext]`, and `#[elim]` rule sets exported by the named modules.
///
/// Arguments are resolved as `Path` references at `--check` (after the module's `use` items are
/// collected for inner `#![auto(..)]`) and packed into the `&[Path]` slice field.
#[attribute(auto)]
pub struct Auto(pub &[Path]);

impl Copy for Auto {
    open(pub) fn copy(&self) -> (r: Auto) from *self
        ensures r == *self
    {
        Auto(self.0)
    }
}

impl Eq for Auto {
    open(pub) fn eq(&self, other: &Auto) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([Auto::eq]);
}

impl Attribute for Auto {
    type On = DeclInfo;

    /// Validates that `d` is a module or declaration that may own obligations, and that every
    /// argument path in `self.0` resolves to a module (`PathKind::Mod`).
    fn check(&self, d: &DeclInfo) -> (r: Result<(), AttrErr>) with div + trap
        ensures match r {
            Result::Ok(()) => self.0.len() > 0usize
                && forall i in 0usize..self.0.len() { self.0[i].kind() == PathKind::Mod },
            Result::Err(_) => true,
        }
    {
        let target_ok = match d.shape() {
            Shape::Mod(_) | Shape::Fn(_) | Shape::Law(_) | Shape::Impl(_) | Shape::Trait(_) => true,
            _ => false,
        };
        if !target_ok {
            return Result::Err(AttrErr::at_path(
                d.path(),
                "`#[auto(..)]` may only decorate a module, function, law, trait, or impl",
            ));
        }
        if self.0.len() == 0usize {
            return Result::Err(AttrErr::at_path(
                d.path(),
                "`#[auto(..)]` requires at least one module path",
            ));
        }
        let mut i: usize = 0usize;
        while i < self.0.len()
            invariant i <= self.0.len()
            invariant forall j in 0usize..i { self.0[j].kind() == PathKind::Mod }
            decreases self.0.len() - i
        {
            let p = self.0[i];
            if p.kind() != PathKind::Mod {
                return Result::Err(AttrErr::at_path(
                    p,
                    "`#[auto(..)]` arguments must resolve to modules",
                ));
            }
            i += 1usize;
        }
        Result::Ok(())
    }
}

/// Compiler rewrite-rule expander `#[rule]`.
///
/// Validates that the decorated `law` has compiler rewrite-rule shape (an equality over dialect
/// operations under side conditions) and emits its `pcb::Rule` constant and `rule_valid` theorem
/// so optimization and instruction-selection passes may cite it via `law_ref(path)`.
#[attribute(rule, adds(consts, laws))]
pub fn rule(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with div + trap
    ensures match r {
        Result::Ok(items) => items.len() >= 2,
        Result::Err(_) => true,
    }
{
    let Shape::Law(law_decl) = d.shape() else {
        return Result::Err(MetaErr::unsupported(d, "rule"));
    };
    emit_rewrite_rule(d, law_decl)
}

// ---- Pure Clause-Text & Rewrite-Shape Helpers (L3: `lang` only, zero `std`) ------------------------

/// Returns `true` if `b` is an ASCII horizontal or vertical whitespace byte.
fn is_ascii_ws(b: u8) -> (ws: bool)
    ensures ws <==> (b == b' ' || b == b'\t' || b == b'\n' || b == b'\r')
{
    b == b' ' || b == b'\t' || b == b'\n' || b == b'\r'
}

/// Returns `true` if `b` is an ASCII decimal digit `'0'..='9'`.
fn is_ascii_digit(b: u8) -> (d: bool)
    ensures d <==> (b'0' <= b && b <= b'9')
{
    b'0' <= b && b <= b'9'
}

/// Returns `true` if `b` is an identifier continuation byte (`[A-Za-z0-9_]`).
fn is_ident_byte(b: u8) -> (ok: bool)
    ensures true
{
    (b'a' <= b && b <= b'z')
        || (b'A' <= b && b <= b'Z')
        || (b'0' <= b && b <= b'9')
        || b == b'_'
}

/// Trims leading and trailing ASCII whitespace from byte slice `bs`.
fn trim_ascii_ws(bs: &[u8]) -> (out: &[u8]) from bs
    ensures out.len() <= bs.len()
{
    let mut lo: usize = 0usize;
    while lo < bs.len() && is_ascii_ws(bs[lo])
        invariant lo <= bs.len()
        decreases bs.len() - lo
    {
        lo += 1usize;
    }
    let mut hi: usize = bs.len();
    while hi > lo && is_ascii_ws(bs[hi - 1usize])
        invariant lo <= hi && hi <= bs.len()
        decreases hi - lo
    {
        hi -= 1usize;
    }
    &bs[lo..hi]
}

/// Strips matching outer parentheses `( ... )` and surrounding whitespace repeatedly.
fn strip_outer_parens(bs: &[u8]) -> (out: &[u8]) from bs
    ensures out.len() <= bs.len()
{
    let mut cur = trim_ascii_ws(bs);
    while cur.len() >= 2usize && cur[0usize] == b'(' && cur[cur.len() - 1usize] == b')'
        invariant cur.len() <= bs.len()
        decreases cur.len()
    {
        let mut depth: usize = 0usize;
        let mut wraps_all: bool = true;
        let mut i: usize = 0usize;
        while i + 1usize < cur.len()
            invariant i <= cur.len()
            decreases cur.len() - i
        {
            let b = cur[i];
            if b == b'(' || b == b'[' || b == b'{' {
                depth += 1usize;
            } else if b == b')' || b == b']' || b == b'}' {
                if depth > 0usize {
                    depth -= 1usize;
                }
            }
            if depth == 0usize {
                wraps_all = false;
                break;
            }
            i += 1usize;
        }
        if !wraps_all {
            break;
        }
        cur = trim_ascii_ws(&cur[1usize..(cur.len() - 1usize)]);
    }
    cur
}

/// Exact byte-slice equality without importing `std`.
fn bytes_equal(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures eq ==> a.len() == b.len()
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < a.len()
        invariant i <= a.len() && a.len() == b.len()
        decreases a.len() - i
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Finds the parameter index if trimmed slice `expr` is a bare formal parameter name of `params`.
fn find_param_index(expr: &[u8], params: &[ParamInfo]) -> (idx: Option<usize>)
    ensures match idx {
        Option::Some(k) => k < params.len(),
        Option::None => true,
    }
{
    let norm = strip_outer_parens(expr);
    if norm.len() == 0usize {
        return Option::None;
    }
    let mut i: usize = 0usize;
    while i < params.len()
        invariant i <= params.len()
        decreases params.len() - i
    {
        if bytes_equal(norm, params[i].name.as_bytes()) {
            return Option::Some(i);
        }
        i += 1usize;
    }
    Option::None
}

/// Classified top-level binary relation in a `law`'s `ensures` clause.
enum TopRelKind {
    /// Kernel equality `==`.
    Eq,
    /// Propositional bi-implication `<==>`.
    Iff,
}

/// Locates the first top-level (depth-0) `==` or `<==>` operator in `bs`, returning
/// `(kind, op_start, op_end)`. Ignores `==>`, `!=`, `<=`, `>=`, and nested delimiters.
fn find_top_level_eq_or_iff(bs: &[u8]) -> (found: Option<(TopRelKind, usize, usize)>)
    ensures match found {
        Option::Some((_, lo, hi)) => lo < hi && hi <= bs.len(),
        Option::None => true,
    }
{
    let mut depth: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant i <= bs.len()
        decreases bs.len() - i
    {
        let b = bs[i];
        if b == b'(' || b == b'[' || b == b'{' {
            depth += 1usize;
        } else if b == b')' || b == b']' || b == b'}' {
            if depth > 0usize {
                depth -= 1usize;
            }
        } else if depth == 0usize {
            if i + 4usize <= bs.len()
                && bs[i] == b'<'
                && bs[i + 1usize] == b'='
                && bs[i + 2usize] == b'='
                && bs[i + 3usize] == b'>'
            {
                return Option::Some((TopRelKind::Iff, i, i + 4usize));
            }
            if i + 2usize <= bs.len() && bs[i] == b'=' && bs[i + 1usize] == b'=' {
                let prev_ok = i == 0usize
                    || (bs[i - 1usize] != b'!'
                        && bs[i - 1usize] != b'<'
                        && bs[i - 1usize] != b'>'
                        && bs[i - 1usize] != b'=');
                let next_ok = (i + 2usize) == bs.len()
                    || (bs[i + 2usize] != b'>' && bs[i + 2usize] != b'=');
                if prev_ok && next_ok {
                    return Option::Some((TopRelKind::Eq, i, i + 2usize));
                }
            }
        }
        i += 1usize;
    }
    Option::None
}

/// Checks whether trimmed bytes `bs` parse as an unsigned decimal integer literal (with optional
/// integer type suffix such as `u64`), returning its `u64` value when within `u64::MAX`.
fn parse_u64_lit(bs: &[u8]) -> (val: Option<u64>)
    ensures true
{
    let norm = strip_outer_parens(bs);
    if norm.len() == 0usize || !is_ascii_digit(norm[0usize]) {
        return Option::None;
    }
    let mut acc: u64 = 0u64;
    let mut i: usize = 0usize;
    let mut saw_digit: bool = false;
    while i < norm.len()
        invariant i <= norm.len()
        decreases norm.len() - i
    {
        let b = norm[i];
        if is_ascii_digit(b) {
            saw_digit = true;
            let digit = (b - b'0') as u64;
            if acc > ((u64::MAX - digit) / 10u64) {
                return Option::None;
            }
            acc = (acc * 10u64) + digit;
            i += 1usize;
        } else if b == b'_' {
            i += 1usize;
        } else {
            break;
        }
    }
    if !saw_digit {
        return Option::None;
    }
    // Allow optional trailing primitive integer suffix (e.g., `u8`, `u32`, `u64`, `usize`, `i64`).
    while i < norm.len()
        invariant i <= norm.len()
        decreases norm.len() - i
    {
        if !is_ident_byte(norm[i]) {
            return Option::None;
        }
        i += 1usize;
    }
    Option::Some(acc)
}

/// Checks whether `bs` represents a non-trivial head expression (not empty and not a bare param).
fn has_non_bare_head(bs: &[u8], params: &[ParamInfo]) -> (ok: bool)
    ensures true
{
    let norm = strip_outer_parens(bs);
    if norm.len() == 0usize {
        return false;
    }
    match find_param_index(norm, params) {
        Option::Some(_) => false,
        Option::None => true,
    }
}

/// Validates that every clause in `clauses` carries non-empty trimmed expression text.
fn all_clauses_non_empty(clauses: &[ClauseInfo]) -> (ok: bool)
    ensures true
{
    let mut i: usize = 0usize;
    while i < clauses.len()
        invariant i <= clauses.len()
        decreases clauses.len() - i
    {
        if trim_ascii_ws(clauses[i].expr_text.as_bytes()).len() == 0usize {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Builds a closed `QuotedExpr` denoting `n` as a ghost `Nat` literal using binary doubling.
fn quote_nat_lit_expr(n: u64) -> QuotedExpr
    decreases n
{
    if n == 0u64 {
        return quote expr(0);
    }
    if n == 1u64 {
        return quote expr(1);
    }
    let half = quote_nat_lit_expr(n / 2u64);
    if (n & 1u64) == 0u64 {
        quote expr(2 * ($half))
    } else {
        quote expr((2 * ($half)) + 1)
    }
}

/// Builds a closed `QuotedExpr` denoting `n` as a `u64` literal using binary shift-and-or.
fn quote_u64_lit_expr(n: u64) -> QuotedExpr
    decreases n
{
    if n == 0u64 {
        return quote expr(0u64);
    }
    if n == 1u64 {
        return quote expr(1u64);
    }
    let half = quote_u64_lit_expr(n / 2u64);
    if (n & 1u64) == 0u64 {
        quote expr(($half) << 1u32)
    } else {
        quote expr((($half) << 1u32) | 1u64)
    }
}

/// Lowers one side of a `#[rule]` equation into a `QuotedExpr` constructing `pcb::sim::rule::SymPat`.
fn build_sym_pat_expr(expr_bytes: &[u8], params: &[ParamInfo], sym_id: u64) -> QuotedExpr {
    let norm = strip_outer_parens(expr_bytes);
    if let Option::Some(pidx) = find_param_index(norm, params) {
        let q_idx = quote_nat_lit_expr(pidx as u64);
        return quote expr(pcb::sim::rule::SymPat::Var($q_idx));
    }
    if let Option::Some(lit_val) = parse_u64_lit(norm) {
        let q_lit = quote_nat_lit_expr(lit_val);
        return quote expr(pcb::sim::rule::SymPat::Lit($q_lit));
    }
    let q_sym = quote_u64_lit_expr(sym_id);
    let mut vars_expr = quote expr(lang::seq::Seq::empty());
    let mut i: usize = 0usize;
    while i < params.len()
        invariant i <= params.len()
        decreases params.len() - i
    {
        let q_i = quote_nat_lit_expr(i as u64);
        vars_expr = quote expr(($vars_expr).push($q_i));
        i += 1usize;
    }
    quote expr(pcb::sim::rule::SymPat::Calc(pcb::corelang::ext::ExtRef($q_sym), $vars_expr))
}

/// Checks `#[simp]` clause-shape well-formedness (no bare-variable LHS, oriented rewrite head).
fn check_simp_shape(d: &LawDecl) -> Result<(), AttrErr> with div + trap {
    let ensures = d.ensures_clauses();
    if ensures.len() == 0usize {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[simp]` law must declare at least one `ensures` clause",
        ));
    }
    if !all_clauses_non_empty(ensures) {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[simp]` law contains an empty `ensures` clause",
        ));
    }
    let params = d.params();
    let concl = strip_outer_parens(ensures[ensures.len() - 1usize].expr_text.as_bytes());
    if concl.len() == 0usize {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[simp]` law conclusion must not be empty",
        ));
    }
    match find_top_level_eq_or_iff(concl) {
        Option::Some((_, op_lo, op_hi)) => {
            let lhs = strip_outer_parens(&concl[0usize..op_lo]);
            let rhs = strip_outer_parens(&concl[op_hi..concl.len()]);
            if lhs.len() == 0usize || rhs.len() == 0usize {
                return Result::Err(AttrErr::at_path(
                    d.info().path(),
                    "`#[simp]` equation must have non-empty left-hand and right-hand sides",
                ));
            }
            if !has_non_bare_head(lhs, params) {
                return Result::Err(AttrErr::at_path(
                    d.info().path(),
                    "`#[simp]` left-hand side cannot be a bare formal parameter (would match every term)",
                ));
            }
            if bytes_equal(lhs, rhs) {
                return Result::Err(AttrErr::at_path(
                    d.info().path(),
                    "`#[simp]` equation cannot have syntactically identical LHS and RHS",
                ));
            }
            Result::Ok(())
        }
        Option::None => {
            if !has_non_bare_head(concl, params) {
                return Result::Err(AttrErr::at_path(
                    d.info().path(),
                    "`#[simp]` boolean identity cannot be a bare formal parameter",
                ));
            }
            Result::Ok(())
        }
    }
}

/// Checks `#[ext]` clause-shape well-formedness (equality `a == b` with quantified pointwise premises).
fn check_ext_shape(d: &LawDecl) -> Result<(), AttrErr> with div + trap {
    let params = d.params();
    if params.len() < 2usize {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[ext]` law must quantify over at least two values `a`, `b` to equate",
        ));
    }
    let reqs = d.requires_clauses();
    if reqs.len() == 0usize || !all_clauses_non_empty(reqs) {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[ext]` law must declare at least one non-empty pointwise `requires` premise",
        ));
    }
    let ensures = d.ensures_clauses();
    if ensures.len() == 0usize || !all_clauses_non_empty(ensures) {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[ext]` law must declare an `ensures` equality `a == b`",
        ));
    }
    let concl = strip_outer_parens(ensures[ensures.len() - 1usize].expr_text.as_bytes());
    match find_top_level_eq_or_iff(concl) {
        Option::Some((TopRelKind::Eq, op_lo, op_hi)) => {
            let lhs = strip_outer_parens(&concl[0usize..op_lo]);
            let rhs = strip_outer_parens(&concl[op_hi..concl.len()]);
            if lhs.len() == 0usize || rhs.len() == 0usize || bytes_equal(lhs, rhs) {
                return Result::Err(AttrErr::at_path(
                    d.info().path(),
                    "`#[ext]` law conclusion must equate two distinct expressions `a == b`",
                ));
            }
            Result::Ok(())
        }
        _ => Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[ext]` law `ensures` clause must be an equality `a == b`",
        )),
    }
}

/// Checks `#[elim]` clause-shape well-formedness (non-empty premises with head predicate to eliminate).
fn check_elim_shape(d: &LawDecl) -> Result<(), AttrErr> with div + trap {
    let reqs = d.requires_clauses();
    if reqs.len() == 0usize || !all_clauses_non_empty(reqs) {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[elim]` law must declare at least one non-empty `requires` premise to eliminate",
        ));
    }
    let ensures = d.ensures_clauses();
    if ensures.len() == 0usize || !all_clauses_non_empty(ensures) {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[elim]` law must declare at least one non-empty `ensures` conclusion",
        ));
    }
    let params = d.params();
    let mut found_head_pred: bool = false;
    let mut i: usize = 0usize;
    while i < reqs.len()
        invariant i <= reqs.len()
        decreases reqs.len() - i
    {
        if has_non_bare_head(reqs[i].expr_text.as_bytes(), params) {
            found_head_pred = true;
            break;
        }
        i += 1usize;
    }
    if !found_head_pred {
        return Result::Err(AttrErr::at_path(
            d.info().path(),
            "`#[elim]` law requires at least one premise with a non-bare head predicate",
        ));
    }
    Result::Ok(())
}

/// Emits the `pcb::Rule` descriptor constant and `rule_valid` bridge law for a `#[rule] law`.
fn emit_rewrite_rule(d: &DeclInfo, law_decl: &LawDecl) -> (r: Result<Items, MetaErr>) with div + trap
    ensures match r {
        Result::Ok(items) => items.len() >= 2,
        Result::Err(_) => true,
    }
{
    let ensures = law_decl.ensures_clauses();
    if ensures.len() == 0usize || !all_clauses_non_empty(ensures) {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "`#[rule]` law must declare an `ensures lhs == rhs` rewrite equation",
        ));
    }
    let reqs = law_decl.requires_clauses();
    if !all_clauses_non_empty(reqs) {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "`#[rule]` law contains an empty `requires` side condition",
        ));
    }
    let params = law_decl.params();
    let concl = strip_outer_parens(ensures[ensures.len() - 1usize].expr_text.as_bytes());
    let (lhs_bytes, rhs_bytes) = match find_top_level_eq_or_iff(concl) {
        Option::Some((TopRelKind::Eq, op_lo, op_hi)) => {
            let lhs = strip_outer_parens(&concl[0usize..op_lo]);
            let rhs = strip_outer_parens(&concl[op_hi..concl.len()]);
            if lhs.len() == 0usize || rhs.len() == 0usize {
                return Result::Err(MetaErr::at_path(
                    d.path(),
                    "`#[rule]` rewrite equation must have non-empty LHS and RHS",
                ));
            }
            if !has_non_bare_head(lhs, params) {
                return Result::Err(MetaErr::at_path(
                    d.path(),
                    "`#[rule]` left-hand pattern cannot be a bare formal parameter",
                ));
            }
            (lhs, rhs)
        }
        _ => {
            return Result::Err(MetaErr::at_path(
                d.path(),
                "`#[rule]` law `ensures` clause must be an equality `lhs == rhs`",
            ));
        }
    };
    let sym_id = law_decl.law_ref().sym_id();
    let lhs_pat = build_sym_pat_expr(lhs_bytes, params, sym_id);
    let rhs_pat = build_sym_pat_expr(rhs_bytes, params, sym_id ^ 0x5255_4C45_0000_0001u64);
    let side_expr = if reqs.len() > 0usize {
        let q_side = quote_u64_lit_expr(sym_id ^ 0x5349_4445_0000_0002u64);
        quote expr(lang::option::Option::Some(pcb::corelang::ext::ExtRef($q_side)))
    } else {
        quote expr(lang::option::Option::None)
    };
    let items = quote {
        pub ghost const RULE: pcb::sim::rule::Rule = pcb::sim::rule::Rule {
            lhs: $lhs_pat,
            rhs: $rhs_pat,
            side: $side_expr,
        };
        pub law rule_valid_bridge(env: &pcb::sim::rule::SymEnv)
            ensures pcb::sim::rule::rule_valid(env, &RULE)
            by crush;
    };
    Result::Ok(items)
}
