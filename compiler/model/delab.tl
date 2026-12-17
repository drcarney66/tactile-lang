//! Single shared kernel-term delaborator (`compiler/model/delab.tl`).
//!
//! Renders `term::arena::TermId`, `term::lctx::LocalCtx`, and `door::api::Goal` back into canonical
//! Tactile source syntax:
//! - Powers render as `2.pow(64)` (`Nat::pow` / `Int::pow` method form, NEVER `2^64`, which is XOR).
//! - Exact ghost arithmetic renders with `+ - *`, truncating `/` `%`, `div_euclid`/`rem_euclid`,
//!   lossless `as Int`, and target-first narrowing `u8::narrow(x)` (never `.to_int()` or postfix turbofish narrowing).
//! - Quantifiers render exclusively in braced form `forall i in 0..n { P }` / `exists x: Nat { Q }`
//!   (never arrow-body quantifiers).
//! - `returns` renders as `f(x) returns r`.
//! - **Hides internal verification plumbing:** internal `f::Obs`,
//!   `f::ObsSafe`, `f::ObsPost`, proof witness arguments (`Proof[P]`), capability structs, `Alloc`
//!   handles, implicit `fuel: Nat` on callable `f::'l` calls, and `hinv`/`hframe` arguments are
//!   stripped unconditionally from printed output.
//! - Uses `BinderSideTable` display names (disambiguating shadows cleanly), ASCII-only output,
//!   12-hex-digit hash prefixes, and zero `#k` ordinals on obligations.

use door::api::{
    BinderInfo, Build, Env, Goal, LevelId, LevelView, LocalCtx, NatLitView, TermArena,
    TermId, TermView,
};
use door::types::Digest;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::fmt::{Display, FmtError, Write, fmt_u64_dec};
use tactics_api::attrs::simp;
use term::merkle::{hash_name_anon, hash_name_num_step, hash_name_str_step};
use term::names::{Name, NameComponent, NameId, NameNode, NameTable};

// ---- Hidden-Argument Classification & Delaborator Configuration -------------------------------------

/// Canonical short hex digest length printed in Tactile diagnostics and displays.
pub const SHORT_HASH_HEX_LEN: usize = 12usize;

/// Classification of an internal kernel argument stripped by the delaborator.
pub enum HiddenArgKind {
    /// Internal `f::Obs`, `f::ObsSafe`, or `f::ObsPost` bundle (NEVER printed anywhere).
    ObsBundle,
    /// Proof-irrelevant witness argument of type `Proof[P]` (shown only as `// by` with `--proofs`).
    ProofWitness,
    /// Lexical tail-resumptive effect capability record passed above Core₀.
    Capability,
    /// `Alloc` capability / allocator handle.
    Allocator,
    /// Implicit `fuel: Nat` argument on callable `f::'l` calls in source syntax.
    ImplicitFuel,
    /// Loop invariant / framed-clause proof witness (`hinv`, `hframe`).
    LoopInvProof,
}

impl HiddenArgKind {
    /// Canonical single-byte discriminant (`0..=5`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 5u8
    {
        match self {
            HiddenArgKind::ObsBundle => 0u8,
            HiddenArgKind::ProofWitness => 1u8,
            HiddenArgKind::Capability => 2u8,
            HiddenArgKind::Allocator => 3u8,
            HiddenArgKind::ImplicitFuel => 4u8,
            HiddenArgKind::LoopInvProof => 5u8,
        }
    }
}

impl Copy for HiddenArgKind {
    open(pub) fn copy(&self) -> (r: HiddenArgKind)
        ensures r == *self
    {
        match self {
            HiddenArgKind::ObsBundle => HiddenArgKind::ObsBundle,
            HiddenArgKind::ProofWitness => HiddenArgKind::ProofWitness,
            HiddenArgKind::Capability => HiddenArgKind::Capability,
            HiddenArgKind::Allocator => HiddenArgKind::Allocator,
            HiddenArgKind::ImplicitFuel => HiddenArgKind::ImplicitFuel,
            HiddenArgKind::LoopInvProof => HiddenArgKind::LoopInvProof,
        }
    }
}

impl Clone for HiddenArgKind {
    open(pub) fn clone(&self) -> (c: HiddenArgKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for HiddenArgKind {
    open(pub) fn eq(&self, other: &HiddenArgKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([HiddenArgKind::eq, HiddenArgKind::tag]);
}

/// Output context controlling formatting details while keeping one shared delaborator.
pub enum DelabMode {
    /// Multi-line indented body inside `tlc show --model`.
    ModelBody,
    /// Single-line expression for `tlc --leaves` `needs` column.
    LeafExpr,
    /// Diagnostic / LSP hover goal or subterm rendering.
    DiagnosticExpr,
}

impl Copy for DelabMode {
    open(pub) fn copy(&self) -> (r: DelabMode)
        ensures r == *self
    {
        match self {
            DelabMode::ModelBody => DelabMode::ModelBody,
            DelabMode::LeafExpr => DelabMode::LeafExpr,
            DelabMode::DiagnosticExpr => DelabMode::DiagnosticExpr,
        }
    }
}

impl Clone for DelabMode {
    open(pub) fn clone(&self) -> (c: DelabMode)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DelabMode {
    open(pub) fn eq(&self, other: &DelabMode) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (DelabMode::ModelBody, DelabMode::ModelBody)
            | (DelabMode::LeafExpr, DelabMode::LeafExpr)
            | (DelabMode::DiagnosticExpr, DelabMode::DiagnosticExpr) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DelabMode::eq]);
}

/// Configuration for the shared kernel-term delaborator.
///
/// Notice that `hide_obs_bundle` is unconditionally enforced (`true`) by invariant — internal
/// `f::Obs` is NEVER printed in any mode.
pub struct DelabCfg {
    /// Formatting mode (`ModelBody`, `LeafExpr`, `DiagnosticExpr`).
    pub mode: DelabMode,
    /// Hide proof witnesses (`Proof[P]`), capabilities, allocators, and implicit `fuel`/`hinv`.
    pub hide_implicit_plumbing: bool,
    /// Render `Nat.pow a b` / `Int.pow a b` as `a.pow(b)` (always `true`).
    pub method_pow_syntax: bool,
    /// Current indentation width in spaces (used in `DelabMode::ModelBody`).
    pub indent_spaces: usize,
}

impl Copy for DelabCfg {
    open(pub) fn copy(&self) -> (r: DelabCfg)
        ensures r == *self
    {
        DelabCfg {
            mode: self.mode,
            hide_implicit_plumbing: self.hide_implicit_plumbing,
            method_pow_syntax: self.method_pow_syntax,
            indent_spaces: self.indent_spaces,
        }
    }
}

impl Clone for DelabCfg {
    open(pub) fn clone(&self) -> (c: DelabCfg)
        ensures c == *self
    {
        self.copy()
    }
}

impl DelabCfg {
    /// Canonical configuration for `tlc show --model` bodies.
    pub open(pub) fn for_model(indent_spaces: usize) -> (cfg: DelabCfg)
        ensures cfg.mode == DelabMode::ModelBody
            && cfg.hide_implicit_plumbing
            && cfg.method_pow_syntax
            && cfg.indent_spaces == indent_spaces
    {
        DelabCfg {
            mode: DelabMode::ModelBody,
            hide_implicit_plumbing: true,
            method_pow_syntax: true,
            indent_spaces,
        }
    }

    /// Canonical single-line configuration for `tlc --leaves` and diagnostics.
    pub open(pub) fn for_leaf() -> (cfg: DelabCfg)
        ensures cfg.mode == DelabMode::LeafExpr
            && cfg.hide_implicit_plumbing
            && cfg.method_pow_syntax
            && cfg.indent_spaces == 0usize
    {
        DelabCfg {
            mode: DelabMode::LeafExpr,
            hide_implicit_plumbing: true,
            method_pow_syntax: true,
            indent_spaces: 0usize,
        }
    }

    /// Canonical configuration for LSP hover and `error[refuted]`/`error[unproved]` reports.
    pub open(pub) fn for_diagnostic() -> (cfg: DelabCfg)
        ensures cfg.mode == DelabMode::DiagnosticExpr
            && cfg.hide_implicit_plumbing
            && cfg.method_pow_syntax
    {
        DelabCfg {
            mode: DelabMode::DiagnosticExpr,
            hide_implicit_plumbing: true,
            method_pow_syntax: true,
            indent_spaces: 0usize,
        }
    }
}

/// Normative hiding decision:
/// `ObsBundle` is ALWAYS hidden regardless of `cfg`; all other plumbing kinds are hidden whenever
/// `cfg.hide_implicit_plumbing` holds.
pub open(pub) fn should_hide_arg(cfg: &DelabCfg, kind: HiddenArgKind) -> (hide: bool)
    ensures (kind == HiddenArgKind::ObsBundle) ==> hide
    ensures cfg.hide_implicit_plumbing ==> hide
{
    match kind {
        HiddenArgKind::ObsBundle => true,
        _ => cfg.hide_implicit_plumbing,
    }
}

/// Operator precedence level matching the grammar for minimal parenthesization.
pub enum Prec {
    /// Lowest precedence (`forall`, `exists`, `if`, `match`).
    Min,
    /// Bi-implication `<==>`.
    Iff,
    /// Implication `==>`.
    Implies,
    /// Logical OR `||`.
    Or,
    /// Logical AND `&&`.
    And,
    /// Comparisons `==`, `!=`, `<`, `<=`, `>`, `>=`, `returns`.
    Cmp,
    /// Bitwise OR `|`.
    BitOr,
    /// Bitwise XOR `^`.
    BitXor,
    /// Bitwise AND `&`.
    BitAnd,
    /// Shifts `<<`, `>>`.
    Shift,
    /// Additive `+`, `-`, `++`.
    Add,
    /// Multiplicative `*`, `/`, `%`.
    Mul,
    /// Cast `as`.
    Cast,
    /// Prefix unary `!`, `-`, `&`.
    Unary,
    /// Postfix `.field`, `.pow(..)`, `[i]`, `(args)`, atoms.
    Atom,
}

impl Prec {
    /// Numeric binding-power rank (`0..=14`, matching the grammar).
    pub open(pub) fn rank(self) -> (r: u8)
        ensures r <= 14u8
    {
        match self {
            Prec::Min => 0u8,
            Prec::Iff => 1u8,
            Prec::Implies => 2u8,
            Prec::Or => 3u8,
            Prec::And => 4u8,
            Prec::Cmp => 5u8,
            Prec::BitOr => 6u8,
            Prec::BitXor => 7u8,
            Prec::BitAnd => 8u8,
            Prec::Shift => 9u8,
            Prec::Add => 10u8,
            Prec::Mul => 11u8,
            Prec::Cast => 12u8,
            Prec::Unary => 13u8,
            Prec::Atom => 14u8,
        }
    }
}

impl Copy for Prec {
    open(pub) fn copy(&self) -> (r: Prec)
        ensures r == *self
    {
        match self {
            Prec::Min => Prec::Min,
            Prec::Iff => Prec::Iff,
            Prec::Implies => Prec::Implies,
            Prec::Or => Prec::Or,
            Prec::And => Prec::And,
            Prec::Cmp => Prec::Cmp,
            Prec::BitOr => Prec::BitOr,
            Prec::BitXor => Prec::BitXor,
            Prec::BitAnd => Prec::BitAnd,
            Prec::Shift => Prec::Shift,
            Prec::Add => Prec::Add,
            Prec::Mul => Prec::Mul,
            Prec::Cast => Prec::Cast,
            Prec::Unary => Prec::Unary,
            Prec::Atom => Prec::Atom,
        }
    }
}

impl Clone for Prec {
    open(pub) fn clone(&self) -> (c: Prec)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Prec {
    open(pub) fn eq(&self, other: &Prec) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().rank() == other.copy().rank()
    }
    law eq_spec(a, b) by crush([Prec::eq, Prec::rank]);
}

/// Active binder-name stack carried during recursive delaboration of de Bruijn `BVar`s.
pub struct DelabCtx {
    /// Bound variable display names pushed outermost-to-innermost (`BVar(0)` is `binders.last()`).
    pub binders: Vec<String>,
    /// Active configuration.
    pub cfg: DelabCfg,
}

impl Drop for DelabCtx {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DelabCtx { binders, cfg: _ } = self;
        let _ = binders;
    }
}

impl DelabCtx {
    /// Creates a fresh empty `DelabCtx` with configuration `cfg`.
    pub fn new(cfg: DelabCfg) -> (ctx: DelabCtx)
        ensures ctx.binders.len() == 0usize && ctx.cfg == cfg
    {
        DelabCtx {
            binders: Vec::new(),
            cfg,
        }
    }
}

// ---- Private Pure Name/Term Inspection & Surface-Syntax Formatting Helpers --------------------------

/// Allocation-free canonical BLAKE3 Merkle digest of an interned `NameId` in `table`.
fn hash_name_id_pure(table: &NameTable, id: NameId) -> Digest
    requires table.contains_id(id)
    decreases id.index()
{
    match table.node(id) {
        NameNode::Anon => hash_name_anon(),
        NameNode::Str { parent, start, len } => {
            let pd = hash_name_id_pure(table, parent);
            let s = table.str_slice(start, len);
            hash_name_str_step(pd, s.as_bytes())
        }
        NameNode::Num { parent, value } => {
            let pd = hash_name_id_pure(table, parent);
            hash_name_num_step(pd, value)
        }
    }
}

/// Checks whether interned `id` equals the 1-segment kernel name `[a]`.
fn name_is_1(table: &NameTable, id: NameId, a: &str) -> bool {
    if !table.contains_id(id) || table.depth(id) != 1u32 {
        return false;
    }
    match table.node(id) {
        NameNode::Str { parent, start, len } => parent.is_anonymous() && table.str_slice(start, len).eq(a),
        _ => false,
    }
}

/// Checks whether interned `id` equals the 2-segment kernel name `[a, b]`.
fn name_is_2(table: &NameTable, id: NameId, a: &str, b: &str) -> bool {
    if !table.contains_id(id) || table.depth(id) != 2u32 {
        return false;
    }
    match table.node(id) {
        NameNode::Str { parent, start, len } => {
            table.str_slice(start, len).eq(b) && name_is_1(table, parent, a)
        }
        _ => false,
    }
}

/// Returns whether the leaf string component of `id` equals `leaf`.
fn name_leaf_is(table: &NameTable, id: NameId, leaf: &str) -> bool {
    if !table.contains_id(id) {
        return false;
    }
    match table.node(id) {
        NameNode::Str { parent: _, start, len } => table.str_slice(start, len).eq(leaf),
        _ => false,
    }
}

/// Unwraps leading `ForallE` binders in `arena` to inspect the codomain term (`decreases cur.index()`).
fn unwrap_forall_codomain(arena: &TermArena, term: TermId) -> (cod: TermId)
    requires arena.has_term(term)
    ensures arena.has_term(cod) && cod.index() <= term.index()
{
    let mut cur = term;
    while let Option::Some((_, _, body)) = Build::as_forall(arena, cur)
        invariant arena.has_term(cur) && cur.index() <= term.index()
        decreases cur.index()
    {
        if body.index() < cur.index() {
            cur = body;
        } else {
            break;
        }
    }
    cur
}

/// Returns the non-application head of `term` without allocating (`decreases cur.index()`).
fn peel_app_head(arena: &TermArena, term: TermId) -> (head: TermId)
    requires arena.has_term(term)
    ensures arena.has_term(head) && head.index() <= term.index()
{
    let mut cur = term;
    while let Option::Some((fun, _)) = Build::as_app(arena, cur)
        invariant arena.has_term(cur) && cur.index() <= term.index()
        decreases cur.index()
    {
        if fun.index() < cur.index() {
            cur = fun;
        } else {
            break;
        }
    }
    cur
}

/// Checks whether `BVar(depth)` occurs free anywhere inside `term` (O(1) short-circuit via `loose_bvar_bound`).
fn uses_bvar_at(arena: &TermArena, term: TermId, depth: u32) -> bool
    requires arena.has_term(term)
    decreases term.index()
{
    if arena.loose_bvar_bound(term) <= depth {
        return false;
    }
    match Build::term_view(arena, term) {
        TermView::BVar(idx) => idx == depth,
        TermView::FVar(_)
        | TermView::Sort(_)
        | TermView::Const { name: _, levels: _ }
        | TermView::NatLit(_)
        | TermView::StrLit(_) => false,
        TermView::App { fun, arg } => {
            let f_uses = if fun.index() < term.index() { uses_bvar_at(arena, fun, depth) } else { false };
            if f_uses {
                true
            } else if arg.index() < term.index() {
                uses_bvar_at(arena, arg, depth)
            } else {
                false
            }
        }
        TermView::Lam { bi: _, dom, body } | TermView::ForallE { bi: _, dom, body } => {
            let d_uses = if dom.index() < term.index() { uses_bvar_at(arena, dom, depth) } else { false };
            if d_uses {
                true
            } else if body.index() < term.index() && depth < u32::MAX {
                uses_bvar_at(arena, body, depth + 1u32)
            } else {
                false
            }
        }
        TermView::LetE { ty, val, body } => {
            let t_uses = if ty.index() < term.index() { uses_bvar_at(arena, ty, depth) } else { false };
            if t_uses {
                return true;
            }
            let v_uses = if val.index() < term.index() { uses_bvar_at(arena, val, depth) } else { false };
            if v_uses {
                return true;
            }
            if body.index() < term.index() && depth < u32::MAX {
                uses_bvar_at(arena, body, depth + 1u32)
            } else {
                false
            }
        }
        TermView::Proj { struct_name: _, field_idx: _, expr } => {
            if expr.index() < term.index() {
                uses_bvar_at(arena, expr, depth)
            } else {
                false
            }
        }
    }
}

/// Checks whether a kernel constant is a known built-in Lean/Pcb proposition connective.
fn is_kernel_prop_const(table: &NameTable, id: NameId) -> bool {
    name_is_1(table, id, "Eq")
        || name_is_1(table, id, "Ne")
        || name_is_1(table, id, "And")
        || name_is_1(table, id, "Or")
        || name_is_1(table, id, "Not")
        || name_is_1(table, id, "Iff")
        || name_is_1(table, id, "Exists")
        || name_is_1(table, id, "True")
        || name_is_1(table, id, "False")
        || name_is_2(table, id, "LE", "le")
        || name_is_2(table, id, "LT", "lt")
        || name_is_2(table, id, "Pcb", "Proof")
        || name_is_2(table, id, "Pcb", "returns")
}

/// Returns whether `HiddenArgKind` is non-proposition internal plumbing (always stripped from `ForallE` and `LocalCtx`).
fn is_non_prop_plumbing(kind: HiddenArgKind) -> bool {
    match kind {
        HiddenArgKind::ObsBundle
        | HiddenArgKind::Capability
        | HiddenArgKind::Allocator
        | HiddenArgKind::ImplicitFuel
        | HiddenArgKind::LoopInvProof => true,
        HiddenArgKind::ProofWitness => false,
    }
}

/// Formats `n` ASCII spaces for indentation into `out`.
fn write_indent<W: Write>(n: usize, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    for _i in 0usize..n {
        out.write_char(' ')?;
    }
    Result::Ok(())
}

/// Formats an interned `NameId` root-to-leaf using Tactile `::` separators (`decreases id.index()`).
fn write_name_id_v2<W: Write>(
    arena: &TermArena,
    id: NameId,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E
    decreases id.index()
{
    if !arena.has_name(id) {
        return out.write_char('_');
    }
    match arena.names().node(id) {
        NameNode::Anon => out.write_char('_'),
        NameNode::Str { parent, start, len } => {
            if !parent.is_anonymous() && parent.index() < id.index() {
                write_name_id_v2(arena, parent, out)?;
                out.write_str("::")?;
            }
            out.write_str(arena.names().str_slice(start, len))
        }
        NameNode::Num { parent, value } => {
            if !parent.is_anonymous() && parent.index() < id.index() {
                write_name_id_v2(arena, parent, out)?;
                out.write_str("::")?;
            }
            fmt_u64_dec(value, out)
        }
    }
}

/// Formats an owned structured `Name` using Tactile `::` separators.
fn write_owned_name_v2<W: Write>(name: &Name, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let cs = name.components();
    if cs.is_empty() {
        return out.write_char('_');
    }
    for i in 0usize..cs.len() {
        if i > 0usize {
            out.write_str("::")?;
        }
        match &cs[i] {
            NameComponent::Str(s) => out.write_str(s.as_str())?,
            NameComponent::Num(n) => fmt_u64_dec(*n, out)?,
        }
    }
    Result::Ok(())
}

/// Writes one lowercase hex nibble (`0..16`) into `out`.
fn write_hex_nib<W: Write>(nib: u8, out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    let n = nib & 0x0fu8;
    let code: u32 = if n < 10u8 { (b'0' + n) as u32 } else { (b'a' + (n - 10u8)) as u32 };
    match char::from_u32(code) {
        Option::Some(ch) => out.write_char(ch),
        Option::None => out.write_char('0'),
    }
}

/// Writes an ASCII-safe escaped string literal into `out`.
fn write_ascii_str_lit<W: Write>(bs: &[u8], out: &mut W) -> (r: Result<(), FmtError>) with W::E {
    out.write_char('"')?;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == b'"' {
            out.write_str("\\\"")?;
        } else if b == b'\\' {
            out.write_str("\\\\")?;
        } else if b == b'\n' {
            out.write_str("\\n")?;
        } else if b == b'\r' {
            out.write_str("\\r")?;
        } else if b == b'\t' {
            out.write_str("\\t")?;
        } else if 0x20u8 <= b && b <= 0x7eu8 {
            match char::from_u32(b as u32) {
                Option::Some(ch) => out.write_char(ch)?,
                Option::None => out.write_char('?')?,
            }
        } else {
            out.write_str("\\x")?;
            write_hex_nib(b >> 4u32, out)?;
            write_hex_nib(b, out)?;
        }
    }
    out.write_char('"')
}

/// Formats a universe level into `out` (`decreases lvl.index()`).
fn write_level_v2<W: Write>(
    arena: &TermArena,
    lvl: LevelId,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E
    decreases lvl.index()
{
    if !arena.has_level(lvl) {
        return out.write_char('0');
    }
    match Build::level_view(arena, lvl) {
        LevelView::Zero => out.write_char('0'),
        LevelView::Succ(inner) => {
            out.write_str("succ(")?;
            if inner.index() < lvl.index() {
                write_level_v2(arena, inner, out)?;
            } else {
                out.write_char('0')?;
            }
            out.write_char(')')
        }
        LevelView::Max(a, b) => {
            out.write_str("max(")?;
            if a.index() < lvl.index() {
                write_level_v2(arena, a, out)?;
            } else {
                out.write_char('0')?;
            }
            out.write_str(", ")?;
            if b.index() < lvl.index() {
                write_level_v2(arena, b, out)?;
            } else {
                out.write_char('0')?;
            }
            out.write_char(')')
        }
        LevelView::IMax(a, b) => {
            out.write_str("imax(")?;
            if a.index() < lvl.index() {
                write_level_v2(arena, a, out)?;
            } else {
                out.write_char('0')?;
            }
            out.write_str(", ")?;
            if b.index() < lvl.index() {
                write_level_v2(arena, b, out)?;
            } else {
                out.write_char('0')?;
            }
            out.write_char(')')
        }
        LevelView::Param(nid) => write_name_id_v2(arena, nid, out),
    }
}

/// Checks whether candidate display name `cand` already appears in `ctx.binders`.
fn binder_name_in_use(binders: &[String], cand: &str) -> bool {
    for i in 0usize..binders.len() {
        if binders[i].as_str().eq(cand) {
            return true;
        }
    }
    false
}

/// Chooses a clean, shadow-disambiguated ASCII display name from `arena.binder_display_name(term)`.
fn choose_fresh_binder_name(
    arena: &TermArena,
    binders: &[String],
    term: TermId,
) -> (name: String) with Alloc
    requires arena.has_term(term)
{
    let raw_id = arena.binder_display_name(term);
    let mut base = String::new();
    if arena.has_name(raw_id) && !raw_id.is_anonymous() {
        match arena.names().node(raw_id) {
            NameNode::Str { parent: _, start, len } => {
                let s = arena.names().str_slice(start, len);
                if !s.is_empty() {
                    base.push_str(s);
                }
            }
            NameNode::Num { parent: _, value } => {
                base.push('x');
                let _ = fmt_u64_dec(value, &mut base);
            }
            NameNode::Anon => {}
        }
    }
    if base.is_empty() {
        base.push('x');
    }
    if !binder_name_in_use(binders, base.as_str()) {
        return base;
    }
    let limit = binders.len() + 2usize;
    for suffix in 1usize..limit {
        let mut cand = base.clone();
        cand.push('_');
        let _ = fmt_u64_dec(suffix as u64, &mut cand);
        if !binder_name_in_use(binders, cand.as_str()) {
            return cand;
        }
    }
    base
}

/// Classifies a binary kernel constant head into `(operator_str, prec, lhs_prec, rhs_prec, rhs_offset_from_end)`.
fn match_binary_kernel_op(
    table: &NameTable,
    id: NameId,
    argc: usize,
) -> Option<(&'static str, Prec, Prec, Prec, usize)> {
    if argc < 2usize {
        return Option::None;
    }
    if name_is_1(table, id, "Iff") {
        return Option::Some((" <==> ", Prec::Iff, Prec::Implies, Prec::Implies, 2usize));
    }
    if name_is_1(table, id, "Or") || name_is_2(table, id, "Bool", "or") {
        return Option::Some((" || ", Prec::Or, Prec::Cmp, Prec::Cmp, 2usize));
    }
    if name_is_1(table, id, "And") || name_is_2(table, id, "Bool", "and") {
        return Option::Some((" && ", Prec::And, Prec::Cmp, Prec::Cmp, 2usize));
    }
    if name_is_1(table, id, "Eq") || name_is_2(table, id, "BEq", "beq") {
        return Option::Some((" == ", Prec::Cmp, Prec::BitOr, Prec::BitOr, 2usize));
    }
    if name_is_1(table, id, "Ne") {
        return Option::Some((" != ", Prec::Cmp, Prec::BitOr, Prec::BitOr, 2usize));
    }
    if name_is_2(table, id, "LT", "lt")
        || name_is_2(table, id, "Nat", "lt")
        || name_is_2(table, id, "Int", "lt")
    {
        return Option::Some((" < ", Prec::Cmp, Prec::BitOr, Prec::BitOr, 2usize));
    }
    if name_is_2(table, id, "LE", "le")
        || name_is_2(table, id, "Nat", "le")
        || name_is_2(table, id, "Int", "le")
    {
        return Option::Some((" <= ", Prec::Cmp, Prec::BitOr, Prec::BitOr, 2usize));
    }
    if name_is_2(table, id, "Pcb", "returns") {
        return Option::Some((" returns ", Prec::Cmp, Prec::BitOr, Prec::BitOr, 2usize));
    }
    if name_is_2(table, id, "Nat", "add")
        || name_is_2(table, id, "Int", "add")
        || name_is_2(table, id, "HAdd", "hAdd")
    {
        return Option::Some((" + ", Prec::Add, Prec::Add, Prec::Mul, 2usize));
    }
    if name_is_2(table, id, "Nat", "sub")
        || name_is_2(table, id, "Int", "sub")
        || name_is_2(table, id, "HSub", "hSub")
    {
        return Option::Some((" - ", Prec::Add, Prec::Add, Prec::Mul, 2usize));
    }
    if name_is_2(table, id, "Nat", "mul")
        || name_is_2(table, id, "Int", "mul")
        || name_is_2(table, id, "HMul", "hMul")
    {
        return Option::Some((" * ", Prec::Mul, Prec::Mul, Prec::Cast, 2usize));
    }
    if name_is_2(table, id, "Nat", "div")
        || name_is_2(table, id, "Int", "tdiv")
        || name_is_2(table, id, "HDiv", "hDiv")
    {
        return Option::Some((" / ", Prec::Mul, Prec::Mul, Prec::Cast, 2usize));
    }
    if name_is_2(table, id, "Nat", "mod")
        || name_is_2(table, id, "Int", "tmod")
        || name_is_2(table, id, "HMod", "hMod")
    {
        return Option::Some((" % ", Prec::Mul, Prec::Mul, Prec::Cast, 2usize));
    }
    Option::None
}

/// Checks whether the `arg_idx`-th parameter of constant `head_name` is hidden plumbing or implicit in `env`.
fn callee_param_is_hidden(
    env: &Env,
    arena: &TermArena,
    cfg: &DelabCfg,
    head_name: NameId,
    arg_idx: usize,
) -> bool {
    if !arena.has_name(head_name) {
        return false;
    }
    let name_d = hash_name_id_pure(arena.names(), head_name);
    let Option::Some(entry) = env.get_const_by_digest(&name_d) else {
        return false;
    };
    if !arena.has_term(entry.ty) {
        return false;
    }
    let mut cur = entry.ty;
    let mut step: usize = 0usize;
    while let Option::Some((bi, dom, body)) = Build::as_forall(arena, cur)
        invariant arena.has_term(cur)
        decreases cur.index()
    {
        if step == arg_idx {
            if cfg.hide_implicit_plumbing && bi != BinderInfo::Default {
                return true;
            }
            if arena.has_term(dom) {
                if let Option::Some(hk) = classify_hidden_arg(env, arena, dom) {
                    if should_hide_arg(cfg, hk) {
                        return true;
                    }
                }
            }
            return false;
        }
        step += 1usize;
        if body.index() < cur.index() {
            cur = body;
        } else {
            break;
        }
    }
    false
}

/// Recursive structurally-terminating kernel-term delaborator (`decreases term.index()`).
fn delab_term_rec<W: Write>(
    env: &Env,
    arena: &TermArena,
    ctx: &mut DelabCtx,
    term: TermId,
    min_prec: Prec,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires arena.has_term(term)
    decreases term.index()
{
    match Build::term_view(arena, term) {
        TermView::BVar(idx) => {
            let i = idx as usize;
            if i < ctx.binders.len() {
                let slot = (ctx.binders.len() - 1usize) - i;
                out.write_str(ctx.binders[slot].as_str())
            } else {
                out.write_str("v_")?;
                fmt_u64_dec(idx as u64, out)
            }
        }
        TermView::FVar(fv) => Display::fmt(&fv, out),
        TermView::Sort(lvl) => {
            if lvl.is_zero() {
                out.write_str("Prop")
            } else {
                match Build::level_view(arena, lvl) {
                    LevelView::Succ(inner) => {
                        if inner.is_zero() {
                            out.write_str("Type")
                        } else {
                            out.write_str("Sort(")?;
                            write_level_v2(arena, lvl, out)?;
                            out.write_char(')')
                        }
                    }
                    _ => {
                        out.write_str("Sort(")?;
                        write_level_v2(arena, lvl, out)?;
                        out.write_char(')')
                    }
                }
            }
        }
        TermView::Const { name, levels: _ } => write_name_id_v2(arena, name, out),
        TermView::NatLit(NatLitView::Small(v)) => fmt_u64_dec(v, out),
        TermView::NatLit(NatLitView::Big(range)) => {
            let limbs = Build::nat_limbs(arena, range);
            out.write_str("0x")?;
            let mut rem = limbs.len();
            while rem > 0usize
                invariant rem <= limbs.len()
                decreases rem
            {
                rem -= 1usize;
                let w = limbs[rem];
                let mut nibs: u32 = 16u32;
                while nibs > 0u32
                    invariant nibs <= 16u32
                    decreases nibs
                {
                    nibs -= 1u32;
                    write_hex_nib(u8::truncate(w >> (nibs * 4u32)), out)?;
                }
            }
            Result::Ok(())
        }
        TermView::StrLit(range) => {
            let bs = Build::str_bytes(arena, range);
            write_ascii_str_lit(bs, out)
        }
        TermView::Proj { struct_name: _, field_idx, expr } => {
            if expr.index() < term.index() {
                delab_term_rec(env, arena, ctx, expr, Prec::Atom, out)?;
            } else {
                out.write_char('_')?;
            }
            out.write_char('.')?;
            fmt_u64_dec(field_idx as u64, out)
        }
        TermView::LetE { ty: _, val, body } => {
            let need_parens = (ctx.cfg.mode != DelabMode::ModelBody) && (min_prec.rank() > Prec::Min.rank());
            let bname = choose_fresh_binder_name(arena, ctx.binders.as_slice(), term);
            if ctx.cfg.mode == DelabMode::ModelBody {
                out.write_str("let ")?;
                out.write_str(bname.as_str())?;
                out.write_str(" = ")?;
                if val.index() < term.index() {
                    delab_term_rec(env, arena, ctx, val, Prec::Min, out)?;
                } else {
                    out.write_char('_')?;
                }
                out.write_str(";\n")?;
                write_indent(ctx.cfg.indent_spaces, out)?;
                ctx.binders.push(bname);
                let res = if body.index() < term.index() {
                    delab_term_rec(env, arena, ctx, body, Prec::Min, out)
                } else {
                    out.write_char('_')
                };
                let _ = ctx.binders.pop();
                res
            } else {
                if need_parens {
                    out.write_char('(')?;
                }
                out.write_str("{ let ")?;
                out.write_str(bname.as_str())?;
                out.write_str(" = ")?;
                if val.index() < term.index() {
                    delab_term_rec(env, arena, ctx, val, Prec::Min, out)?;
                } else {
                    out.write_char('_')?;
                }
                out.write_str("; ")?;
                ctx.binders.push(bname);
                let res = if body.index() < term.index() {
                    delab_term_rec(env, arena, ctx, body, Prec::Min, out)
                } else {
                    out.write_char('_')
                };
                let _ = ctx.binders.pop();
                res?;
                out.write_str(" }")?;
                if need_parens {
                    out.write_char(')')?;
                }
                Result::Ok(())
            }
        }
        TermView::Lam { bi, dom, body } => {
            let hide_binder = (ctx.cfg.hide_implicit_plumbing && bi != BinderInfo::Default)
                || match classify_hidden_arg(env, arena, dom) {
                    Option::Some(hk) => should_hide_arg(&ctx.cfg, hk),
                    Option::None => false,
                };
            if hide_binder {
                ctx.binders.push(String::from_str("_"));
                let res = if body.index() < term.index() {
                    delab_term_rec(env, arena, ctx, body, min_prec, out)
                } else {
                    out.write_char('_')
                };
                let _ = ctx.binders.pop();
                return res;
            }
            let need_parens = min_prec.rank() > Prec::Min.rank();
            if need_parens {
                out.write_char('(')?;
            }
            let bname = choose_fresh_binder_name(arena, ctx.binders.as_slice(), term);
            out.write_char('|')?;
            out.write_str(bname.as_str())?;
            out.write_str(": ")?;
            if dom.index() < term.index() {
                delab_term_rec(env, arena, ctx, dom, Prec::Min, out)?;
            } else {
                out.write_char('_')?;
            }
            out.write_str("| ")?;
            ctx.binders.push(bname);
            let res = if body.index() < term.index() {
                delab_term_rec(env, arena, ctx, body, Prec::Min, out)
            } else {
                out.write_char('_')
            };
            let _ = ctx.binders.pop();
            res?;
            if need_parens {
                out.write_char(')')?;
            }
            Result::Ok(())
        }
        TermView::ForallE { bi, dom, body } => {
            let hide_plumbing = (ctx.cfg.hide_implicit_plumbing && bi != BinderInfo::Default)
                || match classify_hidden_arg(env, arena, dom) {
                    Option::Some(hk) => is_non_prop_plumbing(hk) && should_hide_arg(&ctx.cfg, hk),
                    Option::None => false,
                };
            if hide_plumbing {
                ctx.binders.push(String::from_str("_"));
                let res = if body.index() < term.index() {
                    delab_term_rec(env, arena, ctx, body, min_prec, out)
                } else {
                    out.write_char('_')
                };
                let _ = ctx.binders.pop();
                return res;
            }
            let dep = if body.index() < term.index() {
                uses_bvar_at(arena, body, 0u32)
            } else {
                false
            };
            if !dep {
                let is_prop_dom = match classify_hidden_arg(env, arena, dom) {
                    Option::Some(HiddenArgKind::ProofWitness) => true,
                    _ => false,
                };
                let need_parens = min_prec.rank() > Prec::Implies.rank();
                if need_parens {
                    out.write_char('(')?;
                }
                if dom.index() < term.index() {
                    delab_term_rec(env, arena, ctx, dom, Prec::Or, out)?;
                } else {
                    out.write_char('_')?;
                }
                if is_prop_dom {
                    out.write_str(" ==> ")?;
                } else {
                    out.write_str(" -> ")?;
                }
                ctx.binders.push(String::from_str("_"));
                let res = if body.index() < term.index() {
                    delab_term_rec(env, arena, ctx, body, Prec::Implies, out)
                } else {
                    out.write_char('_')
                };
                let _ = ctx.binders.pop();
                res?;
                if need_parens {
                    out.write_char(')')?;
                }
                return Result::Ok(());
            }
            // Dependent quantifier: always braced `forall x: T { body }` (NEVER arrow-body).
            let need_parens = min_prec.rank() > Prec::Min.rank();
            if need_parens {
                out.write_char('(')?;
            }
            let bname = choose_fresh_binder_name(arena, ctx.binders.as_slice(), term);
            out.write_str("forall ")?;
            out.write_str(bname.as_str())?;
            out.write_str(": ")?;
            if dom.index() < term.index() {
                delab_term_rec(env, arena, ctx, dom, Prec::Min, out)?;
            } else {
                out.write_char('_')?;
            }
            out.write_str(" { ")?;
            ctx.binders.push(bname);
            let res = if body.index() < term.index() {
                delab_term_rec(env, arena, ctx, body, Prec::Min, out)
            } else {
                out.write_char('_')
            };
            let _ = ctx.binders.pop();
            res?;
            out.write_str(" }")?;
            if need_parens {
                out.write_char(')')?;
            }
            Result::Ok(())
        }
        TermView::App { fun: _, arg: _ } => {
            // Unfold application spine structurally (`decreases cur.index()`).
            let mut rev_args: Vec<TermId> = Vec::new();
            let mut cur = term;
            while let Option::Some((f, a)) = Build::as_app(arena, cur)
                invariant arena.has_term(cur) && cur.index() <= term.index()
                decreases cur.index()
            {
                rev_args.push(a);
                if f.index() < cur.index() {
                    cur = f;
                } else {
                    break;
                }
            }
            let head = cur;
            let mut args: Vec<TermId> = Vec::with_capacity(rev_args.len());
            let mut ri = rev_args.len();
            while ri > 0usize
                invariant ri <= rev_args.len()
                decreases ri
            {
                ri -= 1usize;
                args.push(rev_args[ri]);
            }

            if let Option::Some((head_name, _)) = Build::as_const(arena, head) {
                let table = arena.names();
                let argc = args.len();

                // `Exists T (fun x => body)` -> braced `exists x: T { body }`.
                if name_is_1(table, head_name, "Exists") && argc == 2usize {
                    let lam_arg = args[1usize];
                    if let Option::Some((_, dom, body)) = Build::as_lam(arena, lam_arg) {
                        let need_parens = min_prec.rank() > Prec::Min.rank();
                        if need_parens {
                            out.write_char('(')?;
                        }
                        let bname = choose_fresh_binder_name(arena, ctx.binders.as_slice(), lam_arg);
                        out.write_str("exists ")?;
                        out.write_str(bname.as_str())?;
                        out.write_str(": ")?;
                        if dom.index() < term.index() {
                            delab_term_rec(env, arena, ctx, dom, Prec::Min, out)?;
                        } else {
                            out.write_char('_')?;
                        }
                        out.write_str(" { ")?;
                        ctx.binders.push(bname);
                        let res = if body.index() < term.index() {
                            delab_term_rec(env, arena, ctx, body, Prec::Min, out)
                        } else {
                            out.write_char('_')
                        };
                        let _ = ctx.binders.pop();
                        res?;
                        out.write_str(" }")?;
                        if need_parens {
                            out.write_char(')')?;
                        }
                        return Result::Ok(());
                    }
                }

                // `Nat.pow a b` / `Int.pow a b` / `HPow.hPow .. a b` -> `a.pow(b)` (NEVER `a ^ b`).
                if ctx.cfg.method_pow_syntax
                    && argc >= 2usize
                    && (name_is_2(table, head_name, "Nat", "pow")
                        || name_is_2(table, head_name, "Int", "pow")
                        || name_is_2(table, head_name, "HPow", "hPow"))
                {
                    let base = args[argc - 2usize];
                    let exp = args[argc - 1usize];
                    if base.index() < term.index() {
                        delab_term_rec(env, arena, ctx, base, Prec::Atom, out)?;
                    } else {
                        out.write_char('_')?;
                    }
                    out.write_str(".pow(")?;
                    if exp.index() < term.index() {
                        delab_term_rec(env, arena, ctx, exp, Prec::Min, out)?;
                    } else {
                        out.write_char('_')?;
                    }
                    return out.write_char(')');
                }

                // Euclidean division/remainder: `a.div_euclid(b)`, `a.rem_euclid(b)`.
                if argc >= 2usize && name_is_2(table, head_name, "Int", "ediv") {
                    let lhs = args[argc - 2usize];
                    let rhs = args[argc - 1usize];
                    if lhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, lhs, Prec::Atom, out)?;
                    }
                    out.write_str(".div_euclid(")?;
                    if rhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, rhs, Prec::Min, out)?;
                    }
                    return out.write_char(')');
                }
                if argc >= 2usize && name_is_2(table, head_name, "Int", "emod") {
                    let lhs = args[argc - 2usize];
                    let rhs = args[argc - 1usize];
                    if lhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, lhs, Prec::Atom, out)?;
                    }
                    out.write_str(".rem_euclid(")?;
                    if rhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, rhs, Prec::Min, out)?;
                    }
                    return out.write_char(')');
                }

                // Lossless `Int.ofNat x` -> `x as Int`.
                if argc >= 1usize && name_is_2(table, head_name, "Int", "ofNat") {
                    let operand = args[argc - 1usize];
                    let need_parens = min_prec.rank() > Prec::Cast.rank();
                    if need_parens {
                        out.write_char('(')?;
                    }
                    if operand.index() < term.index() {
                        delab_term_rec(env, arena, ctx, operand, Prec::Cast, out)?;
                    }
                    out.write_str(" as Int")?;
                    if need_parens {
                        out.write_char(')')?;
                    }
                    return Result::Ok(());
                }

                // Unary `!a` and `-a`.
                if argc >= 1usize && (name_is_1(table, head_name, "Not") || name_is_2(table, head_name, "Bool", "not")) {
                    let operand = args[argc - 1usize];
                    let need_parens = min_prec.rank() > Prec::Unary.rank();
                    if need_parens {
                        out.write_char('(')?;
                    }
                    out.write_char('!')?;
                    if operand.index() < term.index() {
                        delab_term_rec(env, arena, ctx, operand, Prec::Unary, out)?;
                    }
                    if need_parens {
                        out.write_char(')')?;
                    }
                    return Result::Ok(());
                }
                if argc >= 1usize && (name_is_2(table, head_name, "Int", "neg") || name_is_2(table, head_name, "Neg", "neg")) {
                    let operand = args[argc - 1usize];
                    let need_parens = min_prec.rank() > Prec::Unary.rank();
                    if need_parens {
                        out.write_char('(')?;
                    }
                    out.write_char('-')?;
                    if operand.index() < term.index() {
                        delab_term_rec(env, arena, ctx, operand, Prec::Unary, out)?;
                    }
                    if need_parens {
                        out.write_char(')')?;
                    }
                    return Result::Ok(());
                }

                // Canonical infix binary operators.
                if let Option::Some((op_str, prec, l_prec, r_prec, tail_n)) =
                    match_binary_kernel_op(table, head_name, argc)
                {
                    let lhs = args[argc - tail_n];
                    let rhs = args[argc - 1usize];
                    let need_parens = min_prec.rank() > prec.rank();
                    if need_parens {
                        out.write_char('(')?;
                    }
                    if lhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, lhs, l_prec, out)?;
                    }
                    out.write_str(op_str)?;
                    if rhs.index() < term.index() {
                        delab_term_rec(env, arena, ctx, rhs, r_prec, out)?;
                    }
                    if need_parens {
                        out.write_char(')')?;
                    }
                    return Result::Ok(());
                }

                // General constant application: strip hidden internal plumbing arguments (`f::Obs`, proofs, caps).
                write_name_id_v2(arena, head_name, out)?;
                let mut visible: Vec<TermId> = Vec::new();
                for ai in 0usize..argc {
                    let a = args[ai];
                    let hidden_by_sig = callee_param_is_hidden(env, arena, &ctx.cfg, head_name, ai);
                    let hidden_by_val = if arena.has_term(a) {
                        match classify_hidden_arg(env, arena, a) {
                            Option::Some(hk) => is_non_prop_plumbing(hk) && should_hide_arg(&ctx.cfg, hk),
                            Option::None => false,
                        }
                    } else {
                        false
                    };
                    if !hidden_by_sig && !hidden_by_val {
                        visible.push(a);
                    }
                }
                if !visible.is_empty() {
                    out.write_char('(')?;
                    for vi in 0usize..visible.len() {
                        if vi > 0usize {
                            out.write_str(", ")?;
                        }
                        if visible[vi].index() < term.index() {
                            delab_term_rec(env, arena, ctx, visible[vi], Prec::Min, out)?;
                        } else {
                            out.write_char('_')?;
                        }
                    }
                    out.write_char(')')?;
                }
                return Result::Ok(());
            }

            // Non-constant head application `(head)(arg0, arg1, ...)`.
            if head.index() < term.index() {
                delab_term_rec(env, arena, ctx, head, Prec::Atom, out)?;
            } else {
                out.write_char('_')?;
            }
            out.write_char('(')?;
            for ai in 0usize..args.len() {
                if ai > 0usize {
                    out.write_str(", ")?;
                }
                if args[ai].index() < term.index() {
                    delab_term_rec(env, arena, ctx, args[ai], Prec::Min, out)?;
                } else {
                    out.write_char('_')?;
                }
            }
            out.write_char(')')
        }
    }
}

// ---- Delaboration Entry Points (backing `door::api::Print`, `--model`, `--leaves`, diagnostics) -----

/// Classifies whether argument `arg_ty` in a kernel application is hidden plumbing (`ObsBundle`,
/// `ProofWitness`, `Capability`, `Allocator`, `ImplicitFuel`, `LoopInvProof`), or visible (`None`).
pub fn classify_hidden_arg(
    env: &Env,
    arena: &TermArena,
    arg_ty: TermId,
) -> (hidden: Option<HiddenArgKind>)
    requires arena.has_term(arg_ty)
    ensures true
{
    let cod = unwrap_forall_codomain(arena, arg_ty);
    let head = peel_app_head(arena, cod);
    match Build::term_view(arena, head) {
        TermView::Sort(lvl) => {
            if lvl.is_zero() {
                Option::Some(HiddenArgKind::ProofWitness)
            } else {
                Option::None
            }
        }
        TermView::Const { name, levels: _ } => {
            let table = arena.names();
            if name_leaf_is(table, name, "Obs")
                || name_leaf_is(table, name, "ObsSafe")
                || name_leaf_is(table, name, "ObsPost")
            {
                return Option::Some(HiddenArgKind::ObsBundle);
            }
            if name_leaf_is(table, name, "InvProof") || name_leaf_is(table, name, "FrameProof") {
                return Option::Some(HiddenArgKind::LoopInvProof);
            }
            if name_is_2(table, name, "Pcb", "Fuel") {
                return Option::Some(HiddenArgKind::ImplicitFuel);
            }
            if name_is_2(table, name, "Pcb", "Alloc") {
                return Option::Some(HiddenArgKind::Allocator);
            }
            if name_is_2(table, name, "Pcb", "Cap") {
                return Option::Some(HiddenArgKind::Capability);
            }
            if is_kernel_prop_const(table, name) {
                return Option::Some(HiddenArgKind::ProofWitness);
            }
            if table.contains_id(name) {
                let nd = hash_name_id_pure(table, name);
                if let Option::Some(entry) = env.get_const_by_digest(&nd) {
                    if arena.has_term(entry.ty) {
                        let entry_cod = unwrap_forall_codomain(arena, entry.ty);
                        if let Option::Some(lvl) = Build::as_sort(arena, entry_cod) {
                            if lvl.is_zero() {
                                return Option::Some(HiddenArgKind::ProofWitness);
                            }
                        }
                    }
                }
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// Delaborates kernel term `term` at minimum binding power `min_prec` into writer `out` using
/// canonical Tactile source syntax (`2.pow(64)`, braced quantifiers, hidden `f::Obs`/capabilities).
pub fn delab_term<W: Write>(
    env: &Env,
    arena: &TermArena,
    ctx: &mut DelabCtx,
    term: TermId,
    min_prec: Prec,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    requires arena.has_term(term)
    ensures true
{
    delab_term_rec(env, arena, ctx, term, min_prec, out)
}

/// Delaborates kernel term `term` into a freshly allocated source-syntax `String`.
pub fn delab_term_to_string(
    env: &Env,
    arena: &TermArena,
    cfg: DelabCfg,
    term: TermId,
) -> (s: String) with Alloc
    requires arena.has_term(term)
    ensures true
{
    let mut out = String::new();
    let mut ctx = DelabCtx::new(cfg);
    let _ = delab_term(env, arena, &mut ctx, term, Prec::Min, &mut out);
    out
}

/// Delaborates a tactic `LocalCtx` into writer `out`, omitting internal `f::Obs`, capability, and
/// allocator entries while preserving user hypothesis labels.
pub fn delab_local_ctx<W: Write>(
    env: &Env,
    arena: &TermArena,
    cfg: DelabCfg,
    lctx: &LocalCtx,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    ensures true
{
    let mut ctx = DelabCtx::new(cfg);
    for i in 0usize..lctx.decls.len() {
        let d = &lctx.decls[i];
        let skip_decl = if arena.has_term(d.ty) {
            match classify_hidden_arg(env, arena, d.ty) {
                Option::Some(hk) => is_non_prop_plumbing(hk) && should_hide_arg(&cfg, hk),
                Option::None => false,
            }
        } else {
            false
        };
        if skip_decl {
            continue;
        }
        if cfg.mode == DelabMode::ModelBody && cfg.indent_spaces > 0usize {
            write_indent(cfg.indent_spaces, out)?;
        }
        if d.name.is_anonymous() {
            Display::fmt(&d.fvar, out)?;
        } else {
            write_owned_name_v2(&d.name, out)?;
        }
        out.write_str(": ")?;
        if arena.has_term(d.ty) {
            delab_term(env, arena, &mut ctx, d.ty, Prec::Min, out)?;
        } else {
            out.write_char('_')?;
        }
        if let Option::Some(val) = d.val {
            out.write_str(" = ")?;
            if arena.has_term(val) {
                delab_term(env, arena, &mut ctx, val, Prec::Min, out)?;
            } else {
                out.write_char('_')?;
            }
        }
        out.write_char('\n')?;
    }
    Result::Ok(())
}

/// Delaborates a full `door::api::Goal` (visible hypotheses + target proposition + optional
/// anchor-based `ObLabel`, zero `#k` ordinals) into writer `out`.
pub fn delab_goal<W: Write>(
    env: &Env,
    arena: &TermArena,
    cfg: DelabCfg,
    goal: &Goal,
    out: &mut W,
) -> (r: Result<(), FmtError>) with W::E + Alloc
    ensures true
{
    if let Option::Some(lbl) = goal.label() {
        out.write_str("obligation ")?;
        lbl.format_label(out)?;
        out.write_char('\n')?;
    }
    delab_local_ctx(env, arena, cfg, goal.ctx(), out)?;
    out.write_str("|- ")?;
    let target = goal.target();
    if arena.has_term(target) {
        let mut ctx = DelabCtx::new(cfg);
        delab_term(env, arena, &mut ctx, target, Prec::Min, out)
    } else {
        out.write_char('_')
    }
}

/// Returns the canonical 1-byte lowercase ASCII hex string for nibble `nib & 0x0f`.
open fn hex_nib_str(nib: u8) -> (s: &'static str)
    ensures s.view().len() == 1
{
    match nib & 0x0fu8 {
        0u8 => "0",
        1u8 => "1",
        2u8 => "2",
        3u8 => "3",
        4u8 => "4",
        5u8 => "5",
        6u8 => "6",
        7u8 => "7",
        8u8 => "8",
        9u8 => "9",
        10u8 => "a",
        11u8 => "b",
        12u8 => "c",
        13u8 => "d",
        14u8 => "e",
        _ => "f",
    }
}

/// Formats a `Digest` using the canonical 12-hex-digit display prefix.
pub fn format_short_hash<W: Write>(d: &Digest, out: &mut W) -> (r: Result<(), FmtError>) with W::E
    ensures match r {
        Result::Ok(()) => out.written().len() == old(out).written().len() + (SHORT_HASH_HEX_LEN as Nat),
        Result::Err(_) => true,
    }
{
    let bs = d.as_bytes();
    for i in 0usize..6usize
        invariant out.written().len() == old(out).written().len() + ((i * 2usize) as Nat)
    {
        let byte = bs[i];
        let hi: u8 = (byte >> 4u32) & 0x0fu8;
        let lo: u8 = byte & 0x0fu8;
        out.write_str(hex_nib_str(hi))?;
        out.write_str(hex_nib_str(lo))?;
    }
    Result::Ok(())
}

// ---- Delaboration Laws ------------------------------------------------------------------------------

/// Internal `f::Obs` bundles are unconditionally hidden in every delaborator configuration.
#[simp]
pub law internal_obs_always_hidden(cfg: &DelabCfg)
    ensures should_hide_arg(cfg, HiddenArgKind::ObsBundle)
    by crush([should_hide_arg]);

/// All standard delaborator configurations hide capabilities, allocators, and proof witnesses and
/// render powers with `.pow(..)`.
#[simp]
pub law standard_delab_cfgs_hide_plumbing(indent: usize)
    ensures DelabCfg::for_model(indent).hide_implicit_plumbing
        && DelabCfg::for_model(indent).method_pow_syntax
        && DelabCfg::for_leaf().hide_implicit_plumbing
        && DelabCfg::for_leaf().method_pow_syntax
        && DelabCfg::for_diagnostic().hide_implicit_plumbing
        && DelabCfg::for_diagnostic().method_pow_syntax
    by crush([DelabCfg::for_model, DelabCfg::for_leaf, DelabCfg::for_diagnostic]);
