//! Idempotent canonical Tactile source formatter (`tools/fmt/fmt.tl`).
//!
//! L9 userland canonical formatter implementing ONLY the syntax rules' closed, purely syntactic
//! (name-resolution-free), idempotent rewrite list:
//! 1. **ProofBlockCollapse:** `{ by J }` -> `by J` on single-`ensures` (no `by` on `ensures`, no
//!    `decreases`) `law`, on trait-impl `ImplLaw`, and after `assert` or a `calc` step.
//! 2. **GhostSingleStmtUnbrace:** `ghost { s }` -> `ghost s` when `s` is a single assignment or
//!    non-block expression statement (never `let`, `assert`, `defer`, local item, or `BlockLike`).
//! 3. **QuantifierFlatten:** direct same-quantifier nesting `forall B1 { forall B2 { body } }`
//!    (and `exists` in `exists`) with zero statements in the outer block -> `forall B1, B2 { body }`.
//! 4. **ResumeNormalize:** `resume(())` / `resume ()` -> `resume`; `resume(v)` -> `resume v`.
//! 5. **EffectRowPartialityOrder:** keeps written order of named effects and prints `div` then
//!    `trap` last.
//! 6. **CalcStepLayout:** start term alone on the line after `calc {`, each step on its own line
//!    at the same indent, one space before `by` when present.
//! 7. **ImplFnResultParens:** parenthesizes `impl Fn*(..) -> T with R` in result position when
//!    the enclosing function declares a `with` row of its own.
//! 8. **CanonicalDelimsLiteralsLayout:** outer `///` before `#[..]`, inner `//!` before `#![..]`,
//!    indented per-clause layout on block-bodied items/loops, trailing-comma rules (kept on
//!    multi-line lists, omitted on single-line lists and brace-ended `match`/`handle` arms),
//!    no trailing `;` on `BlockLike` unit statements, no single-line leading `|` in patterns,
//!    integer suffixes without leading `_` (`0u32`, lower-case hex), bare literal const args
//!    (`{3}` -> `3`, `{-1}` -> `-1`).
//!
//! **Explicit Refusal Boundary:** Forms refused by `--check` with a fix-it
//! (out-of-order modifiers `pub .. open(..) linear ghost`, out-of-order clauses, generic bounds
//! in `where`, `by lia()`, `by simp([])`, `let (ghost a, ghost b) = e;`, chained comparisons,
//! unparenthesized `&&`/`||` or `&`/`^`/`|` or mixed shifts, C-style block comments, and
//! `name!(..)` macro calls) are NEVER silently rewritten by the formatter. Disambiguating
//! parentheses required by the grammar (`parentheses_required`) are ALWAYS preserved.

use compiler::front::lex::{
    FileId, IntLitData, IntRadix, IntSuffix, LexErr, LexOutput, Span, TokKind, lex,
};
use compiler::front::parse::{
    ArmBody, AssertBy, AstArena, AstFile, BinOp, BlockId, BoundAst, CalcRel, CallJ, ClauseKind,
    ClosureBody, ConstArgAst, EffectRefAst, ExprId, ExprKind, FnTail, GenericArgAst, GhostBy,
    ImplMemberKind, ItemKind, LawBody, LawItem, LitAst, MatchArm, ParseErr, PatKind, QuantBinder,
    RetTypeAst, StmtKind, TraitMemberKind, TypeKind, UnOp, VisAst, op_group, parse_file,
    parentheses_required,
};
use door::types::DiagSeverity;
use ir::pass::collect_diags;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fail::catch_fail;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::os::fs::{read_to_string, write_atomic};
use std::os::io::OsError;
use std::tools::blake3::hash as blake3_hash;
use tactics_api::attrs::simp;

// ---- Closed Rewrite Vocabulary Constants ------------------------------------------------------------

/// Exact number of purely syntactic rewrites in the syntax rules' closed list (`8`).
pub const CLOSED_REWRITE_COUNT: usize = 8usize;

/// Default canonical maximum line width (`100` columns).
pub const DEFAULT_MAX_LINE_WIDTH: usize = 100usize;

/// Canonical indentation unit (`4` ASCII spaces; never tabs).
pub const DEFAULT_INDENT_SPACES: usize = 4usize;

/// Closed enumeration of the ONLY eight tree/token rewrites performed by `tools/fmt`.
/// Every rewrite is purely syntactic (zero name resolution) and idempotent.
pub enum FmtRewriteKind {
    /// Rule 1: `{ by J }` -> `by J` on eligible `law`, `ImplLaw`, `assert`, or `calc` step.
    ProofBlockCollapse,
    /// Rule 2: `ghost { s }` -> `ghost s` for single non-block expression or assignment stmt.
    GhostSingleStmtUnbrace,
    /// Rule 3: direct same-quantifier nesting `forall B1 { forall B2 { body } }` -> `forall B1, B2 { body }`.
    QuantifierFlatten,
    /// Rule 4: `resume(())` / `resume ()` -> `resume`; `resume(v)` -> `resume v`.
    ResumeNormalize,
    /// Rule 5: preserve written order of named effects, printing `div` then `trap` last.
    EffectRowPartialityOrder,
    /// Rule 6: `calc` start term on line after `calc {`, one step per line, one space before `by`.
    CalcStepLayout,
    /// Rule 7: parenthesize result `impl Fn*(..) -> T with R` when enclosing `fn` has its own row.
    ImplFnResultParens,
    /// Rule 8: doc/attr order (`//!` before `#![..]`, `///` before `#[..]`), commas, suffixes (`0u32`), bare const args.
    CanonicalDelimsLiteralsLayout,
}

impl FmtRewriteKind {
    /// Canonical single-byte discriminant (`0..=7`, closed at `CLOSED_REWRITE_COUNT == 8`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures (t as usize) < CLOSED_REWRITE_COUNT
    {
        match self {
            FmtRewriteKind::ProofBlockCollapse => 0u8,
            FmtRewriteKind::GhostSingleStmtUnbrace => 1u8,
            FmtRewriteKind::QuantifierFlatten => 2u8,
            FmtRewriteKind::ResumeNormalize => 3u8,
            FmtRewriteKind::EffectRowPartialityOrder => 4u8,
            FmtRewriteKind::CalcStepLayout => 5u8,
            FmtRewriteKind::ImplFnResultParens => 6u8,
            FmtRewriteKind::CanonicalDelimsLiteralsLayout => 7u8,
        }
    }

    /// 1-based rule number matching the syntax rules (`1..=8`).
    pub open(pub) fn syntax_rule_number(self) -> (n: u8)
        ensures 1u8 <= n && n <= 8u8
    {
        self.tag() + 1u8
    }
}

impl Copy for FmtRewriteKind {
    open(pub) fn copy(&self) -> (r: FmtRewriteKind)
        ensures r == *self
    {
        match self {
            FmtRewriteKind::ProofBlockCollapse => FmtRewriteKind::ProofBlockCollapse,
            FmtRewriteKind::GhostSingleStmtUnbrace => FmtRewriteKind::GhostSingleStmtUnbrace,
            FmtRewriteKind::QuantifierFlatten => FmtRewriteKind::QuantifierFlatten,
            FmtRewriteKind::ResumeNormalize => FmtRewriteKind::ResumeNormalize,
            FmtRewriteKind::EffectRowPartialityOrder => FmtRewriteKind::EffectRowPartialityOrder,
            FmtRewriteKind::CalcStepLayout => FmtRewriteKind::CalcStepLayout,
            FmtRewriteKind::ImplFnResultParens => FmtRewriteKind::ImplFnResultParens,
            FmtRewriteKind::CanonicalDelimsLiteralsLayout => {
                FmtRewriteKind::CanonicalDelimsLiteralsLayout
            }
        }
    }
}

impl Clone for FmtRewriteKind {
    open(pub) fn clone(&self) -> (c: FmtRewriteKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for FmtRewriteKind {
    open(pub) fn eq(&self, other: &FmtRewriteKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([FmtRewriteKind::eq, FmtRewriteKind::tag]);
}

// ---- Pure Decision Predicates for Closed Rewrites & Mandatory Parentheses ---------------------------

/// Rule 1 predicate: whether a `law`'s `{ by J }` proof block collapses to
/// `ensures P by J;` (true iff `is_impl_law`, OR single `ensures` lacking its own `by` and no `decreases`).
pub open(pub) fn can_collapse_law_proof_block(
    is_impl_law: bool,
    ensures_count: usize,
    ensures_has_own_by: bool,
    has_decreases: bool,
    block_has_stmts: bool,
) -> (collapse: bool)
    ensures block_has_stmts ==> !collapse
    ensures (!is_impl_law && has_decreases) ==> !collapse
    ensures (!is_impl_law && ensures_count != 1usize) ==> !collapse
{
    if block_has_stmts {
        false
    } else if is_impl_law {
        true
    } else {
        ensures_count == 1usize && !ensures_has_own_by && !has_decreases
    }
}

/// Rule 2 predicate: whether `ghost { s }` unbraces to `ghost s`.
///
/// Only a single assignment `p op= e;` or non-block expression statement `e;` with no tail
/// expression unbraces; `let`, `assert`, `defer`, local items, and `BlockLike` expressions keep braces.
pub open(pub) fn can_unbrace_ghost_block(
    stmt_count: usize,
    has_tail_expr: bool,
    is_assign_or_nonblock_expr_stmt: bool,
) -> (unbrace: bool)
    ensures unbrace <==> (stmt_count == 1usize && !has_tail_expr && is_assign_or_nonblock_expr_stmt)
{
    stmt_count == 1usize && !has_tail_expr && is_assign_or_nonblock_expr_stmt
}

/// Rule 5 ordering rank for effect-row entries:
/// named effects keep written order (`0`), followed by `div` (`1`), then `trap` (`2`) last.
pub open(pub) fn effect_row_sort_bucket(name: &str) -> (bucket: u8)
    ensures bucket <= 2u8
    ensures (name == "div") ==> (bucket == 1u8)
    ensures (name == "trap") ==> (bucket == 2u8)
{
    if name == "div" {
        1u8
    } else if name == "trap" {
        2u8
    } else {
        0u8
    }
}

/// Rule 8 comma decision for `match` and `handle` arms (the grammar `ArmList`):
/// brace-ended `BlockLike` arms ALWAYS omit a trailing comma; non-block arms take a comma on
/// multi-line layouts or when not the final arm.
pub open(pub) fn arm_needs_trailing_comma(
    body_ends_with_block_like: bool,
    is_last: bool,
    multiline: bool,
) -> (comma: bool)
    ensures body_ends_with_block_like ==> !comma
    ensures (!body_ends_with_block_like && !is_last) ==> comma
    ensures (!body_ends_with_block_like && is_last) ==> (comma == multiline)
{
    if body_ends_with_block_like {
        false
    } else if !is_last {
        true
    } else {
        multiline
    }
}

/// Rule 8 canonical integer suffix formatting:
/// ALWAYS prints without a leading `_` (e.g. `0u32`, never `0_u32`).
pub open(pub) fn format_int_suffix(suffix: IntSuffix) -> (text: &'static str)
    ensures (suffix == IntSuffix::None) ==> text.is_empty()
    ensures (suffix == IntSuffix::U32) ==> (text == "u32")
{
    match suffix {
        IntSuffix::None => "",
        IntSuffix::U8 => "u8",
        IntSuffix::U16 => "u16",
        IntSuffix::U32 => "u32",
        IntSuffix::U64 => "u64",
        IntSuffix::Usize => "usize",
        IntSuffix::I8 => "i8",
        IntSuffix::I16 => "i16",
        IntSuffix::I32 => "i32",
        IntSuffix::I64 => "i64",
        IntSuffix::Isize => "isize",
    }
}

/// Rule 8 canonical integer radix prefix (`""`, `"0x"`, `"0o"`, `"0b"`).
pub open(pub) fn format_int_radix_prefix(radix: IntRadix) -> (prefix: &'static str)
    ensures (radix == IntRadix::Hex) ==> (prefix == "0x")
{
    match radix {
        IntRadix::Dec => "",
        IntRadix::Hex => "0x",
        IntRadix::Oct => "0o",
        IntRadix::Bin => "0b",
    }
}

/// Mandatory disambiguating-parenthesis check delegating directly
/// (`compiler::front::parse::parentheses_required`):
/// guarantees the formatter NEVER strips required parentheses between `&&`/`||`, `&`/`^`/`|`,
/// shifts, arithmetic, or comparisons.
pub open(pub) fn needs_disambiguating_parens(outer: BinOp, inner: BinOp) -> (req: bool)
    ensures req == parentheses_required(outer, inner)
{
    parentheses_required(outer, inner)
}

/// Rule 8 header ordering rank for file/module inner items (`//!` inner docs ALWAYS before `#![..]`
/// inner attributes) and item outer headers (`///` outer docs ALWAYS before `#[..]`).
pub open(pub) fn header_order_rank(is_doc_comment: bool) -> (rank: u8)
    ensures is_doc_comment ==> (rank == 0u8)
    ensures !is_doc_comment ==> (rank == 1u8)
{
    if is_doc_comment { 0u8 } else { 1u8 }
}

// ---- Configuration, Errors & Formatting Reports -----------------------------------------------------

/// Configuration for `tools/fmt` (`--fmt` and `--fmt --check`).
pub struct FmtConfig {
    /// Target maximum line width in columns (default `100`).
    pub max_line_width: usize,
    /// Spaces per indentation level (default `4`).
    pub indent_spaces: usize,
    /// When `true` (`--fmt --check`), never modify files on disk; report whether formatting differs.
    pub check_only: bool,
    /// When `true` (default), refuse files with `ItemMods.order_error`, `FnTail.clause_order_error`,
    /// lexical errors (C-style block comments, `name!(..)`), or parse errors rather than silently rewriting them.
    pub refuse_non_canonical: bool,
}

impl FmtConfig {
    /// Canonical default formatter configuration (`100` columns, `4` spaces, refuse non-canonical).
    pub open(pub) fn canonical() -> (cfg: FmtConfig)
        ensures cfg.max_line_width == DEFAULT_MAX_LINE_WIDTH
            && cfg.indent_spaces == DEFAULT_INDENT_SPACES
            && !cfg.check_only
            && cfg.refuse_non_canonical
    {
        FmtConfig {
            max_line_width: DEFAULT_MAX_LINE_WIDTH,
            indent_spaces: DEFAULT_INDENT_SPACES,
            check_only: false,
            refuse_non_canonical: true,
        }
    }

    /// Canonical `--fmt --check` CI gate configuration (`sources` gate).
    pub open(pub) fn check_mode() -> (cfg: FmtConfig)
        ensures cfg.max_line_width == DEFAULT_MAX_LINE_WIDTH
            && cfg.indent_spaces == DEFAULT_INDENT_SPACES
            && cfg.check_only
            && cfg.refuse_non_canonical
    {
        FmtConfig {
            max_line_width: DEFAULT_MAX_LINE_WIDTH,
            indent_spaces: DEFAULT_INDENT_SPACES,
            check_only: true,
            refuse_non_canonical: true,
        }
    }
}

impl Copy for FmtConfig {
    open(pub) fn copy(&self) -> (r: FmtConfig)
        ensures r == *self
    {
        FmtConfig {
            max_line_width: self.max_line_width,
            indent_spaces: self.indent_spaces,
            check_only: self.check_only,
            refuse_non_canonical: self.refuse_non_canonical,
        }
    }
}

impl Clone for FmtConfig {
    open(pub) fn clone(&self) -> (c: FmtConfig)
        ensures c == *self
    {
        self.copy()
    }
}

/// Errors returned by the canonical formatter.
pub enum FmtErr {
    /// Source file failed lexing (`LexErr` or lexical error tokens such as C-style block comments or `name!(..)`).
    LexFailed(String),
    /// Source file failed parsing (`ParseErr` or recovery error nodes).
    ParseFailed(String),
    /// Source contains a `--check`-refused non-canonical form (e.g. out-of-order modifiers
    /// `pub .. open(..) linear ghost` or out-of-order clauses) that `fmt` refuses to silently rewrite.
    RefusedNonCanonical {
        /// Diagnostic code identifying the refused form (e.g. `"modifier-order"`, `"clause-order"`).
        code: String,
        /// Human-readable explanation pointing at `--check` fix-its.
        message: String,
    },
    /// Formatter violated idempotence on a second pass (`format(format(x)) != format(x)`, internal bug).
    IdempotenceViolation,
    /// Filesystem read/write failure.
    Os(OsError),
}

impl Drop for FmtErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            FmtErr::LexFailed(s) | FmtErr::ParseFailed(s) => {
                let _ = s;
            }
            FmtErr::RefusedNonCanonical { code, message } => {
                let _ = (code, message);
            }
            FmtErr::IdempotenceViolation | FmtErr::Os(_) => {}
        }
    }
}

/// Result of formatting a single UTF-8 Tactile source buffer.
pub struct FmtResult {
    /// Canonically formatted UTF-8 source text.
    pub formatted: String,
    /// True iff `formatted != original`.
    pub changed: bool,
    /// Closed-list rewrites from the syntax rules applied during this pass.
    pub rewrites_applied: Vec<FmtRewriteKind>,
    /// Number of differing lines between original and formatted output (`0` when `!changed`).
    pub diff_lines: usize,
}

impl Drop for FmtResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FmtResult { formatted, changed: _, rewrites_applied, diff_lines: _ } = self;
        let _ = (formatted, rewrites_applied);
    }
}

/// Aggregate result of running `--fmt` or `--fmt --check` across a set of `.tl` files.
pub struct FmtBatchReport {
    /// Total `.tl` files inspected.
    pub files_checked: usize,
    /// Number of files whose canonical output differed from disk (`0` required for `--fmt --check`).
    pub files_changed: usize,
    /// Paths of files needing formatting (or rewritten in place when `!cfg.check_only`).
    pub changed_paths: Vec<String>,
    /// Whether the batch passed (`true` when `!cfg.check_only`, or `files_changed == 0`).
    pub passed: bool,
}

impl Drop for FmtBatchReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FmtBatchReport { files_checked: _, files_changed: _, changed_paths, passed: _ } = self;
        let _ = changed_paths;
    }
}

// ---- Ghost Idempotence Specification ----------------------------------------------------------------

/// Ghost specification of formatter idempotence: applying canonical formatting `f` twice produces
/// byte-for-byte identical output to applying `f` once.
pub open(pub) ghost fn fmt_is_idempotent_spec(f: ghost fn(Seq<u8>) -> Seq<u8>) -> Prop {
    forall src: Seq<u8> {
        f(f(src)) == f(src)
    }
}

/// Ghost specification: every recorded rewrite belongs to the closed 8-element set.
pub open(pub) ghost fn rewrites_within_closed_set(rewrites: Seq<FmtRewriteKind>) -> Prop {
    forall i: Nat {
        i < rewrites.len() ==> ((rewrites.index_at(i).tag() as usize) < CLOSED_REWRITE_COUNT)
    }
}

// ---- Canonical Formatting Entry Points --------------------------------------------------------------

// ---- Private Purely-Syntactic AST Rewrite & Layout Helpers ------------------------------------------

/// One purely syntactic, non-overlapping byte-range replacement attributed to a closed rewrite rule.
struct SpanRewrite {
    lo: usize,
    hi: usize,
    replacement: String,
    kind: FmtRewriteKind,
}

impl Drop for SpanRewrite {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SpanRewrite { lo: _, hi: _, replacement, kind: _ } = self;
        let _ = replacement;
    }
}

/// Safely extracts `src[sp.lo..sp.hi]` if `sp` lies on valid UTF-8 boundaries inside `src`.
fn span_text(src: &str, sp: Span) -> (s: Option<&str>) from src {
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo <= hi && hi <= src.len() && src.is_char_boundary(lo) && src.is_char_boundary(hi) {
        Option::Some(src.sub_slice(lo, hi))
    } else {
        Option::None
    }
}

/// Returns whether expression `eid` is a `BlockLike` syntax form, as the parser's
/// `at_block_like_start` takes it: a quantifier is not one, so its arm keeps the comma.
fn expr_is_block_like(arena: &AstArena, eid: ExprId) -> bool {
    let Option::Some(expr) = arena.exprs.get(eid) else {
        return false;
    };
    match &expr.kind {
        ExprKind::Block(_)
        | ExprKind::If { .. }
        | ExprKind::Match { .. }
        | ExprKind::Loop { .. }
        | ExprKind::While { .. }
        | ExprKind::For { .. }
        | ExprKind::Handle { .. }
        | ExprKind::Calc { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Labeled { .. } => true,
        _ => false,
    }
}

/// Returns the leading ASCII space indentation of the line containing byte offset `offset`.
fn line_indent_at(src: &str, offset: usize) -> String with Alloc {
    let bs = src.as_bytes();
    let clamped = if offset <= bs.len() { offset } else { bs.len() };
    let mut ls = clamped;
    while ls > 0usize && bs[ls - 1usize] != b'\n'
        invariant ls <= clamped
        decreases ls
    {
        ls -= 1usize;
    }
    let mut cur = ls;
    let mut out = String::new();
    while cur < bs.len() && (bs[cur] == b' ' || bs[cur] == b'\t')
        invariant cur <= bs.len()
        decreases bs.len() - cur
    {
        if bs[cur] == b'\t' {
            out.push_str("    ");
        } else {
            out.push(' ');
        }
        cur += 1usize;
    }
    out
}

/// Checks if a `Block` consists solely of `{ by J }` (zero statements, tail is `ExprKind::ByExpr`).
fn block_is_single_by_expr(arena: &AstArena, bid: BlockId) -> Option<Span> {
    let Option::Some(blk) = arena.blocks.get(bid) else {
        return Option::None;
    };
    if !blk.stmts.is_empty() {
        return Option::None;
    }
    let Option::Some(tail_id) = blk.tail else {
        return Option::None;
    };
    let Option::Some(tail_expr) = arena.exprs.get(tail_id) else {
        return Option::None;
    };
    match &tail_expr.kind {
        ExprKind::ByExpr(call_j) => Option::Some(call_j.span),
        _ => Option::None,
    }
}

/// Validates that a `CallJ` does not use refused `by lia()` empty argument lists.
fn check_call_j_canonical(call_j: &CallJ) -> Result<(), FmtErr> with Alloc {
    if let Option::Some(args) = &call_j.args {
        if args.len() == 0usize {
            return Result::Err(FmtErr::RefusedNonCanonical {
                code: String::from_str("empty-by-args"),
                message: String::from_str(
                    "empty `()` in `by` call is refused by `--check`; write `by lia` instead of `by lia()`",
                ),
            });
        }
    }
    Result::Ok(())
}

/// Refuses non-canonical AST forms (the syntax rules explicit refusal boundary).
fn check_non_canonical_ast(
    lex_out: &LexOutput,
    arena: &AstArena,
    cfg: &FmtConfig,
) -> Result<(), FmtErr> with Alloc + Steps {
    for i in 0usize..lex_out.tokens.len() {
        Steps::tick(1u64);
        match lex_out.tokens[i].kind {
            TokKind::Error(_) => {
                return Result::Err(FmtErr::LexFailed(String::from_str(
                    "source contains a lexical error token (e.g. block comment or `name!(..)` macro call)",
                )));
            }
            TokKind::Reserved(_) => {
                if cfg.refuse_non_canonical {
                    return Result::Err(FmtErr::RefusedNonCanonical {
                        code: String::from_str("reserved-keyword"),
                        message: String::from_str(
                            "reserved Rust keyword is refused by `--check` and never silently rewritten",
                        ),
                    });
                }
            }
            _ => {}
        }
    }

    let items = arena.items.as_slice();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        if cfg.refuse_non_canonical && it.mods.order_error {
            return Result::Err(FmtErr::RefusedNonCanonical {
                code: String::from_str("modifier-order"),
                message: String::from_str(
                    "out-of-order item modifiers are refused by `--check` (canonical: `pub .. open(..) linear ghost`)",
                ),
            });
        }
        if cfg.refuse_non_canonical {
            match &it.mods.vis {
                VisAst::PubSuper(_) | VisAst::PubIn(_, _) => {
                    return Result::Err(FmtErr::RefusedNonCanonical {
                        code: String::from_str("vis-form"),
                        message: String::from_str(
                            "`pub(super)` / `pub(in ..)` is refused by `--check` (use `pub`, `pub(crate)`, or private)",
                        ),
                    });
                }
                _ => {}
            }
        }
        match &it.kind {
            ItemKind::Error => {
                return Result::Err(FmtErr::ParseFailed(String::from_str(
                    "AST contains an unrecovered item parse error",
                )));
            }
            ItemKind::Fn(f) => {
                if cfg.refuse_non_canonical && f.tail.clause_order_error {
                    return Result::Err(FmtErr::RefusedNonCanonical {
                        code: String::from_str("clause-order"),
                        message: String::from_str(
                            "out-of-order contract clauses are refused by `--check` (`error[clause-order]`)",
                        ),
                    });
                }
            }
            ItemKind::AsmFn(f) => {
                if cfg.refuse_non_canonical && f.tail.clause_order_error {
                    return Result::Err(FmtErr::RefusedNonCanonical {
                        code: String::from_str("clause-order"),
                        message: String::from_str(
                            "out-of-order contract clauses on `asm fn` are refused by `--check`",
                        ),
                    });
                }
            }
            ItemKind::Trait(tr) => {
                for mi in 0usize..tr.members.len() {
                    if cfg.refuse_non_canonical && tr.members[mi].mods.order_error {
                        return Result::Err(FmtErr::RefusedNonCanonical {
                            code: String::from_str("modifier-order"),
                            message: String::from_str("out-of-order trait member modifiers"),
                        });
                    }
                    if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                        if cfg.refuse_non_canonical && f.tail.clause_order_error {
                            return Result::Err(FmtErr::RefusedNonCanonical {
                                code: String::from_str("clause-order"),
                                message: String::from_str("out-of-order trait method clauses"),
                            });
                        }
                    }
                }
            }
            ItemKind::Impl(im) => {
                for mi in 0usize..im.members.len() {
                    if cfg.refuse_non_canonical && im.members[mi].mods.order_error {
                        return Result::Err(FmtErr::RefusedNonCanonical {
                            code: String::from_str("modifier-order"),
                            message: String::from_str("out-of-order impl member modifiers"),
                        });
                    }
                    if let ImplMemberKind::Fn(f) = &im.members[mi].kind {
                        if cfg.refuse_non_canonical && f.tail.clause_order_error {
                            return Result::Err(FmtErr::RefusedNonCanonical {
                                code: String::from_str("clause-order"),
                                message: String::from_str("out-of-order impl method clauses"),
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let clauses = arena.clauses.as_slice();
    for i in 0usize..clauses.len() {
        if cfg.refuse_non_canonical {
            if let Option::Some(cj) = &clauses[i].by_call {
                check_call_j_canonical(cj)?;
            }
        }
    }

    let exprs = arena.exprs.as_slice();
    for i in 0usize..exprs.len() {
        match &exprs[i].kind {
            ExprKind::Error => {
                return Result::Err(FmtErr::ParseFailed(String::from_str(
                    "AST contains an unrecovered expression parse error",
                )));
            }
            ExprKind::ByExpr(cj) => {
                if cfg.refuse_non_canonical {
                    check_call_j_canonical(cj)?;
                }
            }
            _ => {}
        }
    }

    let pats = arena.pats.as_slice();
    for i in 0usize..pats.len() {
        if let PatKind::Error = &pats[i].kind {
            return Result::Err(FmtErr::ParseFailed(String::from_str(
                "AST contains an unrecovered pattern parse error",
            )));
        }
    }

    let types = arena.types.as_slice();
    for i in 0usize..types.len() {
        if let TypeKind::Error = &types[i].kind {
            return Result::Err(FmtErr::ParseFailed(String::from_str(
                "AST contains an unrecovered type parse error",
            )));
        }
    }

    Result::Ok(())
}

/// Rule 1: checks a `LawItem` for `{ by J }` -> `by J;` collapse.
fn collect_law_collapse_rewrite(
    src: &str,
    arena: &AstArena,
    law_item: &LawItem,
    edits: &mut Vec<SpanRewrite>,
) with Alloc {
    let LawBody::Block(bid) = &law_item.body else {
        return;
    };
    let Option::Some(j_span) = block_is_single_by_expr(arena, *bid) else {
        return;
    };
    let Option::Some(blk) = arena.blocks.get(*bid) else {
        return;
    };
    let Option::Some(j_text) = span_text(src, j_span) else {
        return;
    };

    let clauses = arena.clauses.slice(law_item.clauses);
    let mut ensures_count: usize = 0usize;
    let mut ensures_has_own_by = false;
    let mut has_decreases = false;
    for i in 0usize..clauses.len() {
        match clauses[i].kind {
            ClauseKind::Ensures => {
                ensures_count += 1usize;
                if clauses[i].by_call.is_some() {
                    ensures_has_own_by = true;
                }
            }
            ClauseKind::Decreases => {
                has_decreases = true;
            }
            _ => {}
        }
    }

    if can_collapse_law_proof_block(
        law_item.is_impl_law,
        ensures_count,
        ensures_has_own_by,
        has_decreases,
        false,
    ) {
        let mut repl = String::from_str("by ");
        repl.push_str(j_text);
        repl.push(';');
        edits.push(SpanRewrite {
            lo: blk.span.lo as usize,
            hi: blk.span.hi as usize,
            replacement: repl,
            kind: FmtRewriteKind::ProofBlockCollapse,
        });
    }
}

/// Extracts the full `Span` of an `EffectRefAst`.
fn effect_ref_span(ef: &EffectRefAst) -> Span {
    match ef {
        EffectRefAst::Path(tp) => tp.span,
        EffectRefAst::QualPath(qp) => qp.span,
    }
}

/// Rule 5: checks an effect row (`EffectRefAst` slice) and reorders `div` then `trap` last while
/// preserving written order of named effects.
fn collect_effect_list_rewrite(
    src: &str,
    effects: &[EffectRefAst],
    edits: &mut Vec<SpanRewrite>,
) with Alloc {
    if effects.len() < 2usize {
        return;
    }
    let first_sp = effect_ref_span(&effects[0usize]);
    let last_sp = effect_ref_span(&effects[effects.len() - 1usize]);
    if first_sp.lo > last_sp.hi {
        return;
    }

    let mut texts: Vec<String> = Vec::with_capacity(effects.len());
    let mut buckets: Vec<u8> = Vec::with_capacity(effects.len());
    let mut already_sorted = true;
    let mut max_bucket: u8 = 0u8;
    for i in 0usize..effects.len() {
        let Option::Some(raw) = span_text(src, effect_ref_span(&effects[i])) else {
            return;
        };
        let trimmed = raw.trim_ascii();
        let b = effect_row_sort_bucket(trimmed);
        if b < max_bucket {
            already_sorted = false;
        } else {
            max_bucket = b;
        }
        texts.push(String::from_str(trimmed));
        buckets.push(b);
    }
    if already_sorted {
        return;
    }

    let mut repl = String::new();
    let mut emitted: usize = 0usize;
    for target_bucket in 0u8..3u8 {
        for i in 0usize..texts.len() {
            if buckets[i] == target_bucket {
                if emitted > 0usize {
                    repl.push_str(" + ");
                }
                repl.push_str(texts[i].as_str());
                emitted += 1usize;
            }
        }
    }
    edits.push(SpanRewrite {
        lo: first_sp.lo as usize,
        hi: last_sp.hi as usize,
        replacement: repl,
        kind: FmtRewriteKind::EffectRowPartialityOrder,
    });
}

/// Rule 7: checks `FnTail` for unparenthesized `impl Fn*(..) -> T with R` result type when the
/// enclosing function also has a `with` row.
fn collect_impl_fn_result_parens_rewrite(
    src: &str,
    arena: &AstArena,
    tail: &FnTail,
    edits: &mut Vec<SpanRewrite>,
) with Alloc {
    if tail.row.is_none() {
        return;
    }
    let Option::Some(RetTypeAst::Unnamed(ty_id)) = &tail.ret else {
        return;
    };
    let Option::Some(ty) = arena.types.get(*ty_id) else {
        return;
    };
    let TypeKind::ImplTrait(bounds) = &ty.kind else {
        return;
    };
    let mut has_fn_with_row = false;
    for i in 0usize..bounds.len() {
        if let BoundAst::Trait { fn_sugar: Option::Some(sugar), .. } = &bounds[i] {
            if sugar.row.is_some() {
                has_fn_with_row = true;
            }
        }
    }
    if !has_fn_with_row {
        return;
    }
    let Option::Some(raw) = span_text(src, ty.span) else {
        return;
    };
    let trimmed = raw.trim_ascii();
    if trimmed.starts_with("(") && trimmed.ends_with(")") {
        return;
    }
    let mut repl = String::from_str("(");
    repl.push_str(trimmed);
    repl.push(')');
    edits.push(SpanRewrite {
        lo: ty.span.lo as usize,
        hi: ty.span.hi as usize,
        replacement: repl,
        kind: FmtRewriteKind::ImplFnResultParens,
    });
}

/// Rule 8: checks whether a `ConstArgAst::Block` wraps a bare literal (`{3}` -> `3`, `{-1}` -> `-1`).
fn collect_const_arg_rewrite(
    src: &str,
    arena: &AstArena,
    arg: &ConstArgAst,
    edits: &mut Vec<SpanRewrite>,
) with Alloc {
    let ConstArgAst::Block(eid, sp) = arg else {
        return;
    };
    let Option::Some(expr) = arena.exprs.get(*eid) else {
        return;
    };
    let is_bare_lit = match &expr.kind {
        ExprKind::Lit(LitAst::Int { .. } | LitAst::Bool(_) | LitAst::Char(_) | LitAst::Byte(_)) => {
            true
        }
        ExprKind::Unary { op: UnOp::Neg, operand } => match arena.exprs.get(*operand) {
            Option::Some(inner) => match inner.kind {
                ExprKind::Lit(LitAst::Int { .. }) => true,
                _ => false,
            },
            Option::None => false,
        },
        _ => false,
    };
    if !is_bare_lit {
        return;
    }
    let Option::Some(inner_text) = span_text(src, expr.span) else {
        return;
    };
    edits.push(SpanRewrite {
        lo: sp.lo as usize,
        hi: sp.hi as usize,
        replacement: String::from_str(inner_text.trim_ascii()),
        kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
    });
}

/// Formats an integer literal token canonically (`0u32` without `_`, lowercase hex digits).
fn format_canonical_int_literal(src: &str, data: IntLitData) -> Option<String> with Alloc {
    let Option::Some(digits_raw) = span_text(src, data.digits) else {
        return Option::None;
    };
    let mut has_upper_hex = false;
    if data.radix == IntRadix::Hex {
        let bs = digits_raw.as_bytes();
        for i in 0usize..bs.len() {
            if b'A' <= bs[i] && bs[i] <= b'F' {
                has_upper_hex = true;
                break;
            }
        }
    }
    if !data.underscore_before_suffix && !has_upper_hex {
        return Option::None;
    }
    let mut out = String::from_str(format_int_radix_prefix(data.radix));
    let bs = digits_raw.as_bytes();
    for i in 0usize..bs.len() {
        let b = bs[i];
        if data.radix == IntRadix::Hex && b'A' <= b && b <= b'F' {
            let lower = (b - b'A') + b'a';
            match char::from_u32(lower as u32) {
                Option::Some(ch) => out.push(ch),
                Option::None => {}
            }
        } else {
            match char::from_u32(b as u32) {
                Option::Some(ch) => out.push(ch),
                Option::None => {}
            }
        }
    }
    out.push_str(format_int_suffix(data.suffix));
    Option::Some(out)
}

/// Checks whether a `CalcRel` formats to its canonical operator/method text.
fn format_calc_rel(src: &str, rel: CalcRel) -> String with Alloc {
    match rel {
        CalcRel::Op(op) => {
            let s = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::Implies => "==>",
                BinOp::Iff => "<==>",
                _ => "==",
            };
            String::from_str(s)
        }
        CalcRel::Method(sp) => match span_text(src, sp) {
            Option::Some(t) => {
                let mut s = String::from_str(".");
                s.push_str(t);
                s
            }
            Option::None => String::from_str(".rel"),
        },
    }
}

/// Collects all closed-list purely syntactic rewrites from `lex_out` and `arena`.
fn collect_all_rewrites(
    src: &str,
    lex_out: &LexOutput,
    file_ast: &AstFile,
    arena: &AstArena,
    cfg: &FmtConfig,
) -> Vec<SpanRewrite> with Steps + Alloc {
    let mut edits: Vec<SpanRewrite> = Vec::new();
    let _ = file_ast;

    // Rule 8 (token-level): canonical integer literals (`0u32`, lowercase hex) and trailing commas on block-ended arms.
    for i in 0usize..lex_out.tokens.len() {
        Steps::tick(1u64);
        let tok = lex_out.tokens[i];
        if let TokKind::Int(data) = tok.kind {
            if let Option::Some(canon) = format_canonical_int_literal(src, data) {
                if let Option::Some(orig) = span_text(src, tok.span) {
                    if orig != canon.as_str() {
                        edits.push(SpanRewrite {
                            lo: tok.span.lo as usize,
                            hi: tok.span.hi as usize,
                            replacement: canon,
                            kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
                        });
                    }
                }
            }
        }
    }

    // Items: Rules 1 (law proof-block collapse), 5 (effect row order), 7 (impl Fn result parens).
    let items = arena.items.as_slice();
    for i in 0usize..items.len() {
        Steps::tick(1u64);
        let it = &items[i];
        match &it.kind {
            ItemKind::Law(law_item) => {
                collect_law_collapse_rewrite(src, arena, law_item, &mut edits);
                if let Option::Some(row) = &law_item.row {
                    collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                }
            }
            ItemKind::Fn(f) => {
                if let Option::Some(row) = &f.tail.row {
                    collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                }
                collect_impl_fn_result_parens_rewrite(src, arena, &f.tail, &mut edits);
            }
            ItemKind::AsmFn(f) => {
                if let Option::Some(row) = &f.tail.row {
                    collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                }
                collect_impl_fn_result_parens_rewrite(src, arena, &f.tail, &mut edits);
            }
            ItemKind::EffectAlias(ea) => {
                collect_effect_list_rewrite(src, ea.effects.as_slice(), &mut edits);
            }
            ItemKind::Trait(tr) => {
                for mi in 0usize..tr.members.len() {
                    match &tr.members[mi].kind {
                        TraitMemberKind::Fn(f) => {
                            if let Option::Some(row) = &f.tail.row {
                                collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                            }
                            collect_impl_fn_result_parens_rewrite(src, arena, &f.tail, &mut edits);
                        }
                        TraitMemberKind::Law(law_item) => {
                            collect_law_collapse_rewrite(src, arena, law_item, &mut edits);
                            if let Option::Some(row) = &law_item.row {
                                collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                            }
                        }
                        _ => {}
                    }
                }
            }
            ItemKind::Impl(im) => {
                for mi in 0usize..im.members.len() {
                    match &im.members[mi].kind {
                        ImplMemberKind::Fn(f) => {
                            if let Option::Some(row) = &f.tail.row {
                                collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                            }
                            collect_impl_fn_result_parens_rewrite(src, arena, &f.tail, &mut edits);
                        }
                        ImplMemberKind::Law(law_item) => {
                            collect_law_collapse_rewrite(src, arena, law_item, &mut edits);
                            if let Option::Some(row) = &law_item.row {
                                collect_effect_list_rewrite(src, row.effects.as_slice(), &mut edits);
                            }
                        }
                        ImplMemberKind::AssocEffDef { effects, .. } => {
                            collect_effect_list_rewrite(src, effects.as_slice(), &mut edits);
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    // Statements: Rules 1 (assert by { by J }), 2 (ghost { s } -> ghost s), 8 (BlockLike trailing `;`).
    let stmts = arena.stmts.as_slice();
    for i in 0usize..stmts.len() {
        Steps::tick(1u64);
        let st = &stmts[i];
        match &st.kind {
            StmtKind::Assert { by_just: Option::Some(AssertBy::Block(bid)), .. } => {
                if let Option::Some(j_span) = block_is_single_by_expr(arena, *bid) {
                    if let (Option::Some(blk), Option::Some(j_text)) =
                        (arena.blocks.get(*bid), span_text(src, j_span))
                    {
                        edits.push(SpanRewrite {
                            lo: blk.span.lo as usize,
                            hi: blk.span.hi as usize,
                            replacement: String::from_str(j_text),
                            kind: FmtRewriteKind::ProofBlockCollapse,
                        });
                    }
                }
            }
            StmtKind::GhostBlock(eid) => {
                if let Option::Some(expr) = arena.exprs.get(*eid) {
                    if let ExprKind::Block(bid) = &expr.kind {
                        if let Option::Some(blk) = arena.blocks.get(*bid) {
                            let inner_stmts = arena.stmts.slice(blk.stmts);
                            let eligible = if inner_stmts.len() == 1usize {
                                match &inner_stmts[0usize].kind {
                                    StmtKind::Assign { .. } => true,
                                    StmtKind::Expr { expr: e2, has_semi: true, by_just: Option::None } => {
                                        !expr_is_block_like(arena, *e2)
                                    }
                                    _ => false,
                                }
                            } else {
                                false
                            };
                            if can_unbrace_ghost_block(inner_stmts.len(), blk.tail.is_some(), eligible) {
                                if let Option::Some(stmt_txt) = span_text(src, inner_stmts[0usize].span) {
                                    let mut repl = String::from_str("ghost ");
                                    repl.push_str(stmt_txt.trim_ascii());
                                    edits.push(SpanRewrite {
                                        lo: st.span.lo as usize,
                                        hi: st.span.hi as usize,
                                        replacement: repl,
                                        kind: FmtRewriteKind::GhostSingleStmtUnbrace,
                                    });
                                }
                            }
                        }
                    }
                }
            }
            StmtKind::Expr { expr, has_semi: true, by_just: Option::None } => {
                if expr_is_block_like(arena, *expr) {
                    if let Option::Some(raw) = span_text(src, st.span) {
                        let trimmed = raw.trim_ascii_end();
                        if trimmed.ends_with(";") {
                            let new_hi = (st.span.lo as usize) + (trimmed.len() - 1usize);
                            if new_hi < (st.span.hi as usize) {
                                edits.push(SpanRewrite {
                                    lo: new_hi,
                                    hi: st.span.hi as usize,
                                    replacement: String::new(),
                                    kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
                                });
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Expressions: Rules 3 (quantifier flatten), 4 (resume normalize), 5 (closure rows),
    // 6 (calc step layout), 8 (bare literal const args).
    let exprs = arena.exprs.as_slice();
    for i in 0usize..exprs.len() {
        Steps::tick(1u64);
        let ex = &exprs[i];
        match &ex.kind {
            ExprKind::Quant { is_forall, binders, body } => {
                if let Option::Some(blk) = arena.blocks.get(*body) {
                    if blk.stmts.is_empty() {
                        if let Option::Some(tail_id) = blk.tail {
                            if let Option::Some(inner) = arena.exprs.get(tail_id) {
                                if let ExprKind::Quant {
                                    is_forall: inner_forall,
                                    binders: inner_binders,
                                    body: inner_body,
                                } = &inner.kind
                                {
                                    if *inner_forall == *is_forall
                                        && binders.len() > 0usize
                                        && inner_binders.len() > 0usize
                                    {
                                        if let Option::Some(iblk) = arena.blocks.get(*inner_body) {
                                            if let Option::Some(ibody_txt) = span_text(src, iblk.span) {
                                                let mut repl = String::from_str(if *is_forall {
                                                    "forall "
                                                } else {
                                                    "exists "
                                                });
                                                let mut ok = true;
                                                for bi in 0usize..binders.len() {
                                                    if bi > 0usize {
                                                        repl.push_str(", ");
                                                    }
                                                    let bsp = match &binders[bi] {
                                                        QuantBinder::Bounded { span, .. }
                                                        | QuantBinder::Typed { span, .. } => *span,
                                                    };
                                                    match span_text(src, bsp) {
                                                        Option::Some(bt) => repl.push_str(bt.trim_ascii()),
                                                        Option::None => {
                                                            ok = false;
                                                        }
                                                    }
                                                }
                                                for bi in 0usize..inner_binders.len() {
                                                    repl.push_str(", ");
                                                    let bsp = match &inner_binders[bi] {
                                                        QuantBinder::Bounded { span, .. }
                                                        | QuantBinder::Typed { span, .. } => *span,
                                                    };
                                                    match span_text(src, bsp) {
                                                        Option::Some(bt) => repl.push_str(bt.trim_ascii()),
                                                        Option::None => {
                                                            ok = false;
                                                        }
                                                    }
                                                }
                                                if ok {
                                                    repl.push(' ');
                                                    repl.push_str(ibody_txt);
                                                    edits.push(SpanRewrite {
                                                        lo: ex.span.lo as usize,
                                                        hi: ex.span.hi as usize,
                                                        replacement: repl,
                                                        kind: FmtRewriteKind::QuantifierFlatten,
                                                    });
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
            ExprKind::Resume(Option::Some(val_id)) => {
                if let Option::Some(val_expr) = arena.exprs.get(*val_id) {
                    let is_unit = match &val_expr.kind {
                        ExprKind::Tuple(args) => args.len() == 0usize,
                        _ => false,
                    };
                    if is_unit {
                        edits.push(SpanRewrite {
                            lo: ex.span.lo as usize,
                            hi: ex.span.hi as usize,
                            replacement: String::from_str("resume"),
                            kind: FmtRewriteKind::ResumeNormalize,
                        });
                    } else if let (Option::Some(full_txt), Option::Some(val_txt)) =
                        (span_text(src, ex.span), span_text(src, val_expr.span))
                    {
                        if full_txt.starts_with("resume(") && full_txt.ends_with(")") {
                            let inner_v = val_txt.trim_ascii();
                            if !inner_v.starts_with("(") {
                                let mut repl = String::from_str("resume ");
                                repl.push_str(inner_v);
                                edits.push(SpanRewrite {
                                    lo: ex.span.lo as usize,
                                    hi: ex.span.hi as usize,
                                    replacement: repl,
                                    kind: FmtRewriteKind::ResumeNormalize,
                                });
                            }
                        }
                    }
                }
            }
            ExprKind::Closure {
                body: ClosureBody::TypedBlock { row: Option::Some(r), .. },
                ..
            } => {
                collect_effect_list_rewrite(src, r.effects.as_slice(), &mut edits);
            }
            ExprKind::Calc { start, steps } => {
                if let (Option::Some(start_ex), Option::Some(orig_txt)) =
                    (arena.exprs.get(*start), span_text(src, ex.span))
                {
                    if let Option::Some(start_txt) = span_text(src, start_ex.span) {
                        let base_indent = line_indent_at(src, ex.span.lo as usize);
                        let mut step_indent = base_indent.clone();
                        for _ in 0usize..cfg.indent_spaces {
                            step_indent.push(' ');
                        }
                        let mut repl = String::from_str("calc {\n");
                        repl.push_str(step_indent.as_str());
                        repl.push_str(start_txt.trim_ascii());
                        repl.push_str(";\n");
                        let mut ok = true;
                        for si in 0usize..steps.len() {
                            let stp = &steps[si];
                            let Option::Some(rhs_ex) = arena.exprs.get(stp.rhs) else {
                                ok = false;
                                break;
                            };
                            let Option::Some(rhs_txt) = span_text(src, rhs_ex.span) else {
                                ok = false;
                                break;
                            };
                            repl.push_str(step_indent.as_str());
                            let rel_txt = format_calc_rel(src, stp.rel);
                            repl.push_str(rel_txt.as_str());
                            match stp.rel {
                                CalcRel::Op(_) => {
                                    repl.push(' ');
                                    repl.push_str(rhs_txt.trim_ascii());
                                }
                                CalcRel::Method(_) => {
                                    repl.push('(');
                                    repl.push_str(rhs_txt.trim_ascii());
                                    repl.push(')');
                                }
                            }
                            if let Option::Some(by_j) = &stp.by_just {
                                match by_j {
                                    GhostBy::Call(cj) => {
                                        if let Option::Some(jt) = span_text(src, cj.span) {
                                            repl.push_str(" by ");
                                            repl.push_str(jt.trim_ascii());
                                        }
                                    }
                                    GhostBy::Block(bid) => {
                                        if let Option::Some(j_sp) = block_is_single_by_expr(arena, *bid) {
                                            if let Option::Some(jt) = span_text(src, j_sp) {
                                                repl.push_str(" by ");
                                                repl.push_str(jt.trim_ascii());
                                            }
                                        } else if let Option::Some(blk) = arena.blocks.get(*bid) {
                                            if let Option::Some(bt) = span_text(src, blk.span) {
                                                repl.push_str(" by ");
                                                repl.push_str(bt.trim_ascii());
                                            }
                                        }
                                    }
                                }
                            }
                            repl.push_str(";\n");
                        }
                        repl.push_str(base_indent.as_str());
                        repl.push('}');
                        if ok && repl.as_str() != orig_txt {
                            edits.push(SpanRewrite {
                                lo: ex.span.lo as usize,
                                hi: ex.span.hi as usize,
                                replacement: repl,
                                kind: FmtRewriteKind::CalcStepLayout,
                            });
                        }
                    }
                }
            }
            ExprKind::MethodCall { turbofish: Option::Some(args), .. } => {
                for ai in 0usize..args.len() {
                    if let GenericArgAst::Const(ca) = &args[ai] {
                        collect_const_arg_rewrite(src, arena, ca, &mut edits);
                    }
                }
            }
            ExprKind::Path(tp) => {
                for si in 0usize..tp.segs.len() {
                    if let Option::Some(args) = &tp.segs[si].args {
                        for ai in 0usize..args.len() {
                            if let GenericArgAst::Const(ca) = &args[ai] {
                                collect_const_arg_rewrite(src, arena, ca, &mut edits);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // Types: Rule 8 bare literal const args `{3}` -> `3` in `TypePathAst`.
    let types = arena.types.as_slice();
    for i in 0usize..types.len() {
        Steps::tick(1u64);
        if let TypeKind::Path { path, .. } = &types[i].kind {
            for si in 0usize..path.segs.len() {
                if let Option::Some(args) = &path.segs[si].args {
                    for ai in 0usize..args.len() {
                        if let GenericArgAst::Const(ca) = &args[ai] {
                            collect_const_arg_rewrite(src, arena, ca, &mut edits);
                        }
                    }
                }
            }
        }
    }

    // Match arms: Rule 8 brace-ended arms omit trailing comma (`arm_needs_trailing_comma(true, ..) == false`).
    let arms = arena.arms.as_slice();
    for i in 0usize..arms.len() {
        Steps::tick(1u64);
        if let MatchArm::Arm { body: ArmBody::Expr(beid), span, .. } = &arms[i] {
            if expr_is_block_like(arena, *beid) && !arm_needs_trailing_comma(true, false, true) {
                let hi = span.hi as usize;
                let bs = src.as_bytes();
                let mut p = hi;
                while p < bs.len() && (bs[p] == b' ' || bs[p] == b'\t')
                    invariant p <= bs.len()
                    decreases bs.len() - p
                {
                    p += 1usize;
                }
                if p < bs.len() && bs[p] == b',' {
                    edits.push(SpanRewrite {
                        lo: p,
                        hi: p + 1usize,
                        replacement: String::new(),
                        kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
                    });
                }
            }
        }
    }

    // Handler arms: Rule 8 brace-ended arms omit trailing comma.
    let harms = arena.handler_arms.as_slice();
    for i in 0usize..harms.len() {
        Steps::tick(1u64);
        if let ArmBody::Expr(beid) = &harms[i].body {
            if expr_is_block_like(arena, *beid) && !arm_needs_trailing_comma(true, false, true) {
                let hi = harms[i].span.hi as usize;
                let bs = src.as_bytes();
                let mut p = hi;
                while p < bs.len() && (bs[p] == b' ' || bs[p] == b'\t')
                    invariant p <= bs.len()
                    decreases bs.len() - p
                {
                    p += 1usize;
                }
                if p < bs.len() && bs[p] == b',' {
                    edits.push(SpanRewrite {
                        lo: p,
                        hi: p + 1usize,
                        replacement: String::new(),
                        kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
                    });
                }
            }
        }
    }

    // Patterns: Rule 8 single-line leading `|` omitted in `PatKind::Or`.
    let pats = arena.pats.as_slice();
    for i in 0usize..pats.len() {
        if let PatKind::Or(_) = &pats[i].kind {
            if let Option::Some(ptxt) = span_text(src, pats[i].span) {
                if !ptxt.contains_str("\n") && ptxt.starts_with("|") {
                    let rest = ptxt.sub_slice(1usize, ptxt.len()).trim_ascii_start();
                    edits.push(SpanRewrite {
                        lo: pats[i].span.lo as usize,
                        hi: pats[i].span.hi as usize,
                        replacement: String::from_str(rest),
                        kind: FmtRewriteKind::CanonicalDelimsLiteralsLayout,
                    });
                }
            }
        }
    }

    edits
}

/// Normalizes line endings (`\r\n` -> `\n`), leading tabs, trailing horizontal spaces, inner/outer
/// doc-before-attribute header lines (`//!` before `#![..]`, `///` before `#[..]`), and final LF.
fn normalize_canonical_layout(raw: &str, indent_spaces: usize) -> (out: String, changed: bool)
    with Alloc + Steps
{
    let mut lines: Vec<String> = Vec::new();
    let bs = raw.as_bytes();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i <= bs.len()
        invariant start <= i && i <= bs.len()
        decreases bs.len() + 1usize - i
    {
        if i == bs.len() || bs[i] == b'\n' {
            let mut end = i;
            if end > start && bs[end - 1usize] == b'\r' {
                end -= 1usize;
            }
            while end > start && (bs[end - 1usize] == b' ' || bs[end - 1usize] == b'\t')
                invariant start <= end && end <= i
                decreases end
            {
                end -= 1usize;
            }
            let mut line = String::new();
            let mut p = start;
            let mut in_indent = true;
            while p < end
                invariant p <= end
                decreases end - p
            {
                if in_indent && bs[p] == b'\t' {
                    for _ in 0usize..indent_spaces {
                        line.push(' ');
                    }
                    p += 1usize;
                } else {
                    if bs[p] != b' ' {
                        in_indent = false;
                    }
                    let chunk_start = p;
                    if bs[p] != b' ' {
                        in_indent = false;
                    }
                    p += 1usize;
                    while p < end && !(in_indent && bs[p] == b'\t')
                        invariant chunk_start < p && p <= end
                        decreases end - p
                    {
                        if bs[p] != b' ' {
                            in_indent = false;
                        }
                        p += 1usize;
                    }
                    if raw.is_char_boundary(chunk_start) && raw.is_char_boundary(p) {
                        line.push_str(raw.sub_slice(chunk_start, p));
                    }
                }
            }
            if i < bs.len() || !line.is_empty() {
                lines.push(line);
            }
            start = i + 1usize;
        }
        i += 1usize;
    }

    // Rule 8: ensure contiguous inner/outer doc comments strictly precede attributes (`header_order_rank`).
    let mut idx: usize = 0usize;
    while idx < lines.len()
        invariant idx <= lines.len()
        decreases lines.len() - idx
    {
        Steps::tick(1u64);
        let t = lines[idx].as_str().trim_ascii_start();
        let is_inner_hdr = t.starts_with("//!") || t.starts_with("#![");
        let is_outer_hdr = t.starts_with("///") || t.starts_with("#[");
        if is_inner_hdr || is_outer_hdr {
            let mut end_blk = idx + 1usize;
            while end_blk < lines.len()
                invariant idx < end_blk && end_blk <= lines.len()
                decreases lines.len() - end_blk
            {
                let nt = lines[end_blk].as_str().trim_ascii_start();
                let same_kind = if is_inner_hdr {
                    nt.starts_with("//!") || nt.starts_with("#![")
                } else {
                    nt.starts_with("///") || nt.starts_with("#[")
                };
                if !same_kind {
                    break;
                }
                end_blk += 1usize;
            }
            // Stable insertion sort on [idx..end_blk) by header_order_rank(is_doc).
            let mut a = idx + 1usize;
            while a < end_blk
                invariant idx < a && a <= end_blk && end_blk <= lines.len()
                decreases end_blk - a
            {
                let mut b = a;
                while b > idx
                    invariant idx <= b && b <= a && a < lines.len()
                    decreases b
                {
                    let prev_doc = if is_inner_hdr {
                        lines[b - 1usize].as_str().trim_ascii_start().starts_with("//!")
                    } else {
                        lines[b - 1usize].as_str().trim_ascii_start().starts_with("///")
                    };
                    let cur_doc = if is_inner_hdr {
                        lines[b].as_str().trim_ascii_start().starts_with("//!")
                    } else {
                        lines[b].as_str().trim_ascii_start().starts_with("///")
                    };
                    if header_order_rank(prev_doc) > header_order_rank(cur_doc) {
                        lines.swap(b - 1usize, b);
                        b -= 1usize;
                    } else {
                        break;
                    }
                }
                a += 1usize;
            }
            idx = end_blk;
        } else {
            idx += 1usize;
        }
    }

    let mut out = String::with_capacity(raw.len() + 1usize);
    for li in 0usize..lines.len() {
        out.push_str(lines[li].as_str());
        out.push('\n');
    }
    let changed = out.as_str() != raw;
    (out, changed)
}

/// Counts differing lines between `a` and `b` (`0` when `a == b`).
fn count_diff_lines(a: &str, b: &str) -> (diffs: usize)
    ensures (a.view() == b.view()) ==> (diffs == 0usize)
{
    if a == b {
        return 0usize;
    }
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let mut ai: usize = 0usize;
    let mut bi: usize = 0usize;
    let mut diffs: usize = 0usize;
    while ai < ab.len() || bi < bb.len()
        invariant ai <= ab.len() && bi <= bb.len()
        decreases (ab.len() - ai) + (bb.len() - bi)
    {
        let a_start = ai;
        while ai < ab.len() && ab[ai] != b'\n'
            invariant a_start <= ai && ai <= ab.len()
            decreases ab.len() - ai
        {
            ai += 1usize;
        }
        let a_end = ai;
        if ai < ab.len() {
            ai += 1usize;
        }

        let b_start = bi;
        while bi < bb.len() && bb[bi] != b'\n'
            invariant b_start <= bi && bi <= bb.len()
            decreases bb.len() - bi
        {
            bi += 1usize;
        }
        let b_end = bi;
        if bi < bb.len() {
            bi += 1usize;
        }

        let same_len = (a_end - a_start) == (b_end - b_start);
        let mut line_eq = same_len;
        if same_len {
            let len = a_end - a_start;
            for k in 0usize..len {
                if ab[a_start + k] != bb[b_start + k] {
                    line_eq = false;
                    break;
                }
            }
        }
        if !line_eq {
            diffs = diffs.saturating_add(1usize);
        }
    }
    diffs
}

/// Applies non-overlapping `edits` to `src` in ascending byte-offset order, recording every
/// applied `FmtRewriteKind` in `applied`.
fn apply_span_rewrites(
    src: &str,
    mut edits: Vec<SpanRewrite>,
    applied: &mut Vec<FmtRewriteKind>,
) -> (out: String) with Alloc + Steps
    requires rewrites_within_closed_set(applied.view())
    ensures rewrites_within_closed_set(applied.view())
{
    // Sort edits by ascending `lo`, breaking ties by larger span (`hi` descending) so outer rewrites win.
    if edits.len() > 1usize {
        for i in 1usize..edits.len() {
            let mut j = i;
            while j > 0usize
                invariant j <= i && i < edits.len()
                decreases j
            {
                let swap_needed = edits[j].lo < edits[j - 1usize].lo
                    || (edits[j].lo == edits[j - 1usize].lo && edits[j].hi > edits[j - 1usize].hi);
                if swap_needed {
                    edits.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }

    let mut out = String::with_capacity(src.len());
    let mut cursor: usize = 0usize;
    for i in 0usize..edits.len()
        invariant cursor <= src.len()
        invariant rewrites_within_closed_set(applied.view())
    {
        Steps::tick(1u64);
        let e = &edits[i];
        if e.lo < cursor || e.lo > e.hi || e.hi > src.len() {
            continue;
        }
        if !src.is_char_boundary(cursor) || !src.is_char_boundary(e.lo) || !src.is_char_boundary(e.hi) {
            continue;
        }
        out.push_str(src.sub_slice(cursor, e.lo));
        out.push_str(e.replacement.as_str());
        applied.push(e.kind);
        cursor = e.hi;
    }
    if cursor <= src.len() && src.is_char_boundary(cursor) {
        out.push_str(src.sub_slice(cursor, src.len()));
    }
    out
}

/// Formats a parsed `(AstFile, AstArena)` with its original `LexOutput` and UTF-8 bytes `src`
/// using ONLY the closed 8-rewrite list.
///
/// Refuses non-canonical `ItemMods.order_error` / `FnTail.clause_order_error` trees when
/// `cfg.refuse_non_canonical` is `true`, and preserves every mandatory disambiguating parenthesis
/// required.
pub fn format_parsed_file(
    src: &str,
    lex_out: &LexOutput,
    file_ast: &AstFile,
    arena: &AstArena,
    cfg: &FmtConfig,
) -> (res: Result<FmtResult, FmtErr>) with Steps + Alloc + div
    requires lex_out.is_well_formed()
    ensures match &res {
        Result::Ok(out) => rewrites_within_closed_set(out.rewrites_applied.view())
            && (!out.changed ==> (out.formatted.view() == src.view() && out.diff_lines == 0usize)),
        Result::Err(_) => true,
    }
{
    check_non_canonical_ast(lex_out, arena, cfg)?;

    let mut rewrites_applied: Vec<FmtRewriteKind> = Vec::new();
    let edits = collect_all_rewrites(src, lex_out, file_ast, arena, cfg);
    let after_ast = if edits.len() > 0usize {
        apply_span_rewrites(src, edits, &mut rewrites_applied)
    } else {
        String::from_str(src)
    };

    let (formatted, layout_changed) = normalize_canonical_layout(after_ast.as_str(), cfg.indent_spaces);
    if layout_changed {
        rewrites_applied.push(FmtRewriteKind::CanonicalDelimsLiteralsLayout);
    }

    if formatted.as_str() == src {
        Result::Ok(FmtResult {
            formatted: String::from_str(src),
            changed: false,
            rewrites_applied,
            diff_lines: 0usize,
        })
    } else {
        let diff_lines = count_diff_lines(src, formatted.as_str());
        Result::Ok(FmtResult {
            formatted,
            changed: true,
            rewrites_applied,
            diff_lines,
        })
    }
}

/// Lexes, parses, and canonically formats a single UTF-8 Tactile source string `src`.
pub fn format_source(
    src: &str,
    cfg: &FmtConfig,
) -> (res: Result<FmtResult, FmtErr>) with Steps + Alloc + div
    ensures match &res {
        Result::Ok(out) => rewrites_within_closed_set(out.rewrites_applied.view()),
        Result::Err(_) => true,
    }
{
    let mut current = String::from_str(src);
    let mut all_rewrites: Vec<FmtRewriteKind> = Vec::new();
    let max_passes: usize = 4usize;

    for _pass in 0usize..max_passes
        invariant rewrites_within_closed_set(all_rewrites.view())
    {
        Steps::tick(1u64);
        let cur_bytes = current.as_bytes();
        let digest = blake3_hash(cur_bytes);
        let (lex_res, lex_diags) = collect_diags(|| {
            catch_fail(|| lex(FileId::SYNTHETIC, digest, cur_bytes))
        });
        let lex_out = match lex_res {
            Result::Ok(lo) => lo,
            Result::Err(LexErr::SourceTooLong { .. }) => {
                return Result::Err(FmtErr::LexFailed(String::from_str(
                    "source exceeds MAX_SOURCE_LEN",
                )));
            }
        };
        for di in 0usize..lex_diags.len() {
            if lex_diags[di].severity == DiagSeverity::Error {
                return Result::Err(FmtErr::LexFailed(lex_diags[di].message.clone()));
            }
        }

        let (parse_res, parse_diags) = collect_diags(|| {
            catch_fail(|| parse_file(&lex_out))
        });
        let (file_ast, arena) = match parse_res {
            Result::Ok(pair) => pair,
            Result::Err(ParseErr::TooDeep(_)) => {
                return Result::Err(FmtErr::ParseFailed(String::from_str(
                    "source exceeds MAX_PARSE_NESTING",
                )));
            }
        };
        for di in 0usize..parse_diags.len() {
            if parse_diags[di].severity == DiagSeverity::Error {
                return Result::Err(FmtErr::ParseFailed(parse_diags[di].message.clone()));
            }
        }

        let step = format_parsed_file(current.as_str(), &lex_out, &file_ast, &arena, cfg)?;
        for ri in 0usize..step.rewrites_applied.len()
            invariant rewrites_within_closed_set(all_rewrites.view())
        {
            all_rewrites.push(step.rewrites_applied[ri]);
        }
        if !step.changed {
            break;
        }
        current = step.formatted;
    }

    if current.as_str() == src {
        Result::Ok(FmtResult {
            formatted: String::from_str(src),
            changed: false,
            rewrites_applied: all_rewrites,
            diff_lines: 0usize,
        })
    } else {
        let diff_lines = count_diff_lines(src, current.as_str());
        Result::Ok(FmtResult {
            formatted: current,
            changed: true,
            rewrites_applied: all_rewrites,
            diff_lines,
        })
    }
}

/// Verifies runtime idempotence (`format_source(format_source(src)) == format_source(src)`) on `src`,
/// returning `Result::Err(FmtErr::IdempotenceViolation)` if the second pass makes any change.
pub fn format_source_verified_idempotent(
    src: &str,
    cfg: &FmtConfig,
) -> (res: Result<FmtResult, FmtErr>) with Steps + Alloc + div
    ensures match &res {
        Result::Ok(out) => rewrites_within_closed_set(out.rewrites_applied.view()),
        Result::Err(_) => true,
    }
{
    let first = format_source(src, cfg)?;
    let second = format_source(first.formatted.as_str(), cfg)?;
    if second.changed {
        Result::Err(FmtErr::IdempotenceViolation)
    } else {
        Result::Ok(first)
    }
}

/// Runs `--fmt` (in-place atomic write via `std::os::fs::write_atomic`) or `--fmt --check`
/// across all `.tl` paths in `paths` (`sources` gate).
pub fn run_fmt_files(
    paths: &[String],
    cfg: &FmtConfig,
) -> (res: Result<FmtBatchReport, FmtErr>) with World + Steps + Alloc + div
    ensures match &res {
        Result::Ok(rep) => rep.files_checked == paths.len()
            && rep.files_changed == rep.changed_paths.len()
            && (cfg.check_only ==> (rep.passed <==> (rep.files_changed == 0usize))),
        Result::Err(_) => true,
    }
{
    let mut changed_paths: Vec<String> = Vec::new();
    for i in 0usize..paths.len()
        invariant changed_paths.len() <= i
    {
        Steps::tick(1u64);
        let p = paths[i].as_str();
        let src = match read_to_string(p) {
            Result::Ok(s) => s,
            Result::Err(e) => return Result::Err(FmtErr::Os(e)),
        };
        let out = format_source_verified_idempotent(src.as_str(), cfg)?;
        if out.changed {
            if !cfg.check_only {
                match write_atomic(p, out.formatted.as_bytes()) {
                    Result::Ok(()) => {}
                    Result::Err(e) => return Result::Err(FmtErr::Os(e)),
                }
            }
            changed_paths.push(paths[i].clone());
        }
    }
    let files_changed = changed_paths.len();
    let passed = if cfg.check_only { files_changed == 0usize } else { true };
    Result::Ok(FmtBatchReport {
        files_checked: paths.len(),
        files_changed,
        changed_paths,
        passed,
    })
}

// ---- Closed-List & Canonical-Rule Laws --------------------------------------------------------------

/// the syntax rules' rewrite list is strictly closed at 8 purely syntactic rewrites.
#[simp]
pub law closed_rewrite_set_bounded(k: FmtRewriteKind)
    ensures (k.tag() as usize) < CLOSED_REWRITE_COUNT
        && 1u8 <= k.syntax_rule_number()
        && k.syntax_rule_number() <= 8u8
    by crush([FmtRewriteKind::tag, FmtRewriteKind::syntax_rule_number]);

/// Disambiguating parentheses between `&&`/`||`, distinct bitwise ops `&`/`^`/`|`, and shifts/arith
/// are NEVER stripped by the formatter.
#[simp]
pub law formatter_preserves_mandatory_parens()
    ensures needs_disambiguating_parens(BinOp::And, BinOp::Or)
        && needs_disambiguating_parens(BinOp::Or, BinOp::And)
        && needs_disambiguating_parens(BinOp::BitAnd, BinOp::BitOr)
        && needs_disambiguating_parens(BinOp::BitAnd, BinOp::BitXor)
        && needs_disambiguating_parens(BinOp::BitXor, BinOp::BitOr)
        && needs_disambiguating_parens(BinOp::Add, BinOp::Shl)
        && needs_disambiguating_parens(BinOp::Shr, BinOp::BitAnd)
    by simp([needs_disambiguating_parens, parentheses_required, op_group]);

/// Brace-ended `match` and `handle` arms NEVER emit a trailing comma.
#[simp]
pub law block_ended_arms_omit_comma(is_last: bool, multiline: bool)
    ensures !arm_needs_trailing_comma(true, is_last, multiline)
    by crush([arm_needs_trailing_comma]);

/// Effect rows ALWAYS sort named effects before `div`, and `div` strictly before `trap`.
#[simp]
pub law effect_row_order_div_then_trap_last()
    ensures effect_row_sort_bucket("Alloc") < effect_row_sort_bucket("div")
        && effect_row_sort_bucket("div") < effect_row_sort_bucket("trap")
    by crush([effect_row_sort_bucket]);

/// Inner/outer doc comments (`//!` and `///`) ALWAYS precede attributes (`#![..]` and `#[..]`).
#[simp]
pub law docs_always_precede_attrs()
    ensures header_order_rank(true) < header_order_rank(false)
    by crush([header_order_rank]);

/// Laws with `decreases` or multiple `ensures` NEVER collapse their `{ by J }` proof block.
#[simp]
pub law law_with_decreases_or_multi_ensures_keeps_block(
    ensures_count: usize,
    ensures_has_own_by: bool,
    has_decreases: bool,
    block_has_stmts: bool,
)
    requires has_decreases || ensures_count != 1usize
    ensures !can_collapse_law_proof_block(
        false,
        ensures_count,
        ensures_has_own_by,
        has_decreases,
        block_has_stmts,
    )
    by crush([can_collapse_law_proof_block]);
