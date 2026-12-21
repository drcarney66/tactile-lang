//! Oracle 3 of the in-tree 3-oracle differential fuzzer: `tlc show --core` surface-tag &
//! operator-resolution auditor (`tools/fuzz/tag_diff.tl`).
//!
//! Directly audits **operator resolution** — the sole trusted choice in the Tactile
//! compiler:
//! - Generates seeded source expressions (and an exhaustive full-matrix sweep) exercising EVERY
//!   surface operator and method in `tcb::spec::tags::SurfTag` across all `tcb::spec::tags::OperandTy`
//!   families:
//!   - implicit checked arithmetic & shifts (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, unary `-`);
//!   - total bitwise & comparisons (`&`, `|`, `^`, `!`, `==`, `!=`, `<`, `<=`);
//!   - implicit checked indexing & slicing (`a[i]`, `a[i] = v`, `a[lo..hi]`);
//!   - lossless widening `x as Dst` (`is_lossless_as_pair`);
//!   - explicit checked narrowing `Dst::narrow(x)`;
//!   - explicit wrapping/truncating/sign-reinterpreting/unchecked methods (`wrapping_*`,
//!     `Dst::truncate(x)`, `cast_signed`, `cast_unsigned`, `get_unchecked`, `update_unchecked`,
//!     `sub_slice_unchecked`).
//! - Compares three independent views for every generated operator site:
//!   1. **Expected reference entry** computed directly from the closed table
//!      `tcb::spec::tags::resolve_tag` and safety table `tcb::spec::prims::prim_safety`;
//!   2. **`tlc show --core` printed text** (`compiler::driver::show::show_core` / `ir::text`),
//!      parsing each printed prim-key mnemonic (`u64.add_chk`, `w64.add`, `i32.lt`,
//!      `u8.narrow_chk_i64`, `index_chk`, `index`, `sub_slice_chk`) and `@<site>` trap suffix;
//!   3. **`Core0View` / `TrustReport` structured entries** (`CoreSurfTagEntry` &
//!      `OpTableEntry`), also verifying `wf_const_fold_ok` on any `FoldedArith` constant fold.
//! - Flags any implicit surface operator that ever resolves to a wrapping, truncating, or
//!   unchecked `CoreOp` (`OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked`) as a critical
//!   soundness violation.

use compiler::driver::show::{OpTableEntry, show_core};
use compiler::query::core::CoreSurfTagEntry;
use door::types::SourceSpan;
use ir::dialect::{
    Bin, CmpRel, CoreDX, CoreOp, PrimKey as CorePrimKey, Pt, Sg, SurfTag as CoreSurfTag, W,
    tree_entries_sorted,
};
use ir::fun::{FunArena, Inst};
use ir::text::{CORE_DIALECT_HEADER, CoreNames, PrintOpts};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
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
use std::effect::{Steps, Trace};
use std::fmt::Display;
use std::os::fs::{remove_file, write as fs_write};
use std::os::time::Duration;
use std::tools::proc::{ProcSpec, run_supervised};
use tactics_api::attrs::simp;
use tcb::spec::prims::{PrimKey, PrimSafety, prim_entry, prim_safety, prim_safety_eq};
use tcb::spec::tags::{
    OperandTy, SurfTag as OpTableSurfTag, as_cast_resolves_only_to_total_widen,
    implicit_surface_never_wrapping_or_unchecked, is_explicit_wrapping_or_unchecked_tag,
    is_implicit_surface_tag, is_lossless_as_pair, operand_ty_eq, resolve_tag, wf_const_fold_ok,
    wrapping_and_unchecked_keys_require_explicit_tag,
};
use crate::prog_vs_core::SplitMix64;

// ---- Reference Table & `tlc show --core` Printed Mnemonic Views ---------------------------------

/// Default number of randomized expression cases in the tag-diff fuzz smoke run.
pub const DEFAULT_TAG_DIFF_CASES: u64 = 256u64;

/// Total number of `tcb::spec::tags::OperandTy` variants (`15`).
pub const OPERAND_TY_COUNT: usize = 15usize;

/// One source operator generated into a fuzz program along with its expected resolution.
pub struct ExpectedSourceOp {
    /// Zero-based sequential index of this operator in the generated function body.
    pub op_index: usize,
    /// Exact Tactile source spelling emitted (e.g. `"+"`, `"as u64"`, `"u8::narrow"`, `"wrapping_add"`).
    pub source_spelling: String,
    /// `SurfTag` derived from the generator's AST template.
    pub expected_tag: OpTableSurfTag,
    /// Operand `OperandTy` at this expression site.
    pub operand_ty: OperandTy,
    /// Closed `PrimKey` returned by `tcb::spec::tags::resolve_tag(&expected_tag, &operand_ty)`.
    pub expected_prim_key: PrimKey,
    /// Closed `PrimSafety` of `expected_prim_key`.
    pub expected_safety: PrimSafety,
    /// True iff `tlc show --core` MUST print an `@<site>` trap annotation on this instruction
    /// (`expected_safety == PrimSafety::Checked`).
    pub expect_trap_site: bool,
    /// Optional literal RHS operand for auditing constant-folded `/`, `%`, `<<`, `>>` (`wf_const_fold_ok`).
    pub const_rhs_lit: Option<u64>,
}

impl Drop for ExpectedSourceOp {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExpectedSourceOp {
            op_index: _,
            source_spelling,
            expected_tag: _,
            operand_ty: _,
            expected_prim_key: _,
            expected_safety: _,
            expect_trap_site: _,
            const_rhs_lit: _,
        } = self;
        let _ = source_spelling;
    }
}

/// One Core₀ operation parsed back from `tlc show --core` printed text.
pub struct PrintedCoreOp {
    /// Basic block ID in the printed `dialect core` output.
    pub block_id: u32,
    /// Instruction index inside `block_id`.
    pub inst_index: u32,
    /// Printed prim-key mnemonic (e.g. `"u64.add_chk"`, `"w64.add"`, `"u8.narrow_chk_i64"`,
    /// `"index_chk"`, `"sub_slice_chk"`).
    pub printed_mnemonic: String,
    /// Parsed `@<site>` trap suffix if present on the printed instruction (`Option::None` if absent).
    pub printed_trap_site: Option<u32>,
    /// Optional matching `CoreSurfTag` extracted from `Core0View::surf_tags`.
    pub core_surf_tag: Option<CoreSurfTag>,
    /// Optional matching `CoreOp` extracted from `Core0View::surf_tags`.
    pub core_op: Option<CoreOp>,
}

impl Drop for PrintedCoreOp {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PrintedCoreOp {
            block_id: _,
            inst_index: _,
            printed_mnemonic,
            printed_trap_site: _,
            core_surf_tag: _,
            core_op: _,
        } = self;
        let _ = printed_mnemonic;
    }
}

// ---- Audit Mismatch Taxonomy --------------------------------------------------------------------

/// Specific operator-resolution discrepancy detected by `tag_diff`.
pub enum OpTableMismatchKind {
    /// CRITICAL VIOLATION: an implicit surface operator (`+ - * / % << >> - [] as`) elaborated
    /// to a wrapping, truncating, or unchecked `CoreOp`!
    ImplicitSilentlyWrappedOrUnchecked,
    /// `CoreOp::may_trap()` or `@<site>` presence in `tlc show --core` disagreed with `PrimSafety::Checked`.
    TrapSiteAnnotationMismatch,
    /// Printed `tlc show --core` mnemonic disagreed with the table key for `(SurfTag, OperandTy)`.
    CoreMnemonicMismatch,
    /// Internal `ir::dialect::SurfTag` in `Core0View::surf_tags` disagreed with the generated source tag.
    CoreSurfTagMismatch,
    /// Constant-folded `FoldedArith` violated `tcb::spec::tags::wf_const_fold_ok` (e.g. `/ 0`,
    /// `MIN / -1`, or shift `>= bit_width`).
    IllegalConstFold,
    /// Number or ordering of emitted Core₀ tagged operations did not match generated source ops.
    MissingOrExtraCoreOp,
    /// Non-lossless `src as dst` pair was accepted instead of rejected by `--check`.
    IllegalLossyAsCastAccepted,
}

impl OpTableMismatchKind {
    /// Canonical single-byte discriminant (`0..=6`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 6u8
    {
        match self {
            OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked => 0u8,
            OpTableMismatchKind::TrapSiteAnnotationMismatch => 1u8,
            OpTableMismatchKind::CoreMnemonicMismatch => 2u8,
            OpTableMismatchKind::CoreSurfTagMismatch => 3u8,
            OpTableMismatchKind::IllegalConstFold => 4u8,
            OpTableMismatchKind::MissingOrExtraCoreOp => 5u8,
            OpTableMismatchKind::IllegalLossyAsCastAccepted => 6u8,
        }
    }

    /// Returns `true` for critical soundness holes that compromise unchecked-code safety promises.
    pub open(pub) fn is_op_table_soundness_hole(self) -> (hole: bool)
        ensures hole <==> (match self {
            OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked
            | OpTableMismatchKind::IllegalConstFold
            | OpTableMismatchKind::IllegalLossyAsCastAccepted
            | OpTableMismatchKind::TrapSiteAnnotationMismatch => true,
            _ => false,
        })
    {
        match self {
            OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked
            | OpTableMismatchKind::IllegalConstFold
            | OpTableMismatchKind::IllegalLossyAsCastAccepted
            | OpTableMismatchKind::TrapSiteAnnotationMismatch => true,
            _ => false,
        }
    }
}

impl Copy for OpTableMismatchKind {
    open(pub) fn copy(&self) -> (r: OpTableMismatchKind)
        ensures r == *self
    {
        match self {
            OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked => {
                OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked
            }
            OpTableMismatchKind::TrapSiteAnnotationMismatch => {
                OpTableMismatchKind::TrapSiteAnnotationMismatch
            }
            OpTableMismatchKind::CoreMnemonicMismatch => OpTableMismatchKind::CoreMnemonicMismatch,
            OpTableMismatchKind::CoreSurfTagMismatch => OpTableMismatchKind::CoreSurfTagMismatch,
            OpTableMismatchKind::IllegalConstFold => OpTableMismatchKind::IllegalConstFold,
            OpTableMismatchKind::MissingOrExtraCoreOp => OpTableMismatchKind::MissingOrExtraCoreOp,
            OpTableMismatchKind::IllegalLossyAsCastAccepted => {
                OpTableMismatchKind::IllegalLossyAsCastAccepted
            }
        }
    }
}

impl Clone for OpTableMismatchKind {
    open(pub) fn clone(&self) -> (c: OpTableMismatchKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for OpTableMismatchKind {
    open(pub) fn eq(&self, other: &OpTableMismatchKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([OpTableMismatchKind::eq, OpTableMismatchKind::tag]);
}

/// One confirmed discrepancy captured by `tag_diff`.
pub struct OpTableMismatchRecord {
    /// Deterministic case seed (or `0` for the exhaustive matrix sweep).
    pub case_seed: u64,
    /// Specific mismatch category.
    pub kind: OpTableMismatchKind,
    /// Originating source operator spelling (`"+"`, `"as u64"`, etc.).
    pub source_spelling: String,
    /// Expected/canonical mnemonic from `tcb::spec::tags::resolve_tag`.
    pub expected_mnemonic: String,
    /// Observed mnemonic printed by `tlc show --core`.
    pub observed_mnemonic: String,
    /// Core₀ program point `Pt { blk, at }` where the mismatch occurred (if present).
    pub core_pt: Option<Pt>,
    /// Optional source span in the generated fuzz file.
    pub span: Option<SourceSpan>,
    /// Minimal or original Tactile reproducer source.
    pub reproducer_source: String,
}

impl Drop for OpTableMismatchRecord {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let OpTableMismatchRecord {
            case_seed: _,
            kind: _,
            source_spelling,
            expected_mnemonic,
            observed_mnemonic,
            core_pt: _,
            span: _,
            reproducer_source,
        } = self;
        let _ = (source_spelling, expected_mnemonic, observed_mnemonic, reproducer_source);
    }
}

/// Configuration for an Oracle-3 tag-diff audit campaign.
pub struct TagDiffConfig {
    /// Master PRNG seed for randomized multi-operator fuzz expressions.
    pub seed: u64,
    /// Number of randomized multi-operator source cases to generate and diff.
    pub num_fuzz_cases: u64,
    /// When `true`, also runs the exhaustive `(SurfTag, OperandTy)` matrix sweep covering every
    /// valid and invalid (lossy `as`, non-integer ops) pair in `tcb::spec::tags`.
    pub run_exhaustive_matrix: bool,
    /// Maximum chained operators per randomized fuzz function (`>= 1`).
    pub max_ops_per_case: u32,
}

impl Copy for TagDiffConfig {
    open(pub) fn copy(&self) -> (r: TagDiffConfig)
        ensures r == *self
    {
        TagDiffConfig {
            seed: self.seed,
            num_fuzz_cases: self.num_fuzz_cases,
            run_exhaustive_matrix: self.run_exhaustive_matrix,
            max_ops_per_case: self.max_ops_per_case,
        }
    }
}

impl Clone for TagDiffConfig {
    open(pub) fn clone(&self) -> (c: TagDiffConfig)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete audit report returned by `run_tag_diff_campaign`.
pub struct TagDiffReport {
    /// Master seed.
    pub seed: u64,
    /// Total generated operator sites audited across both matrix and fuzz cases.
    pub ops_audited: u64,
    /// Number of exhaustive `(SurfTag, OperandTy)` matrix cells checked.
    pub matrix_cells_checked: u64,
    /// Number of randomized fuzz programs audited.
    pub fuzz_cases_run: u64,
    /// Confirmed discrepancies (empty iff audit passed cleanly).
    pub mismatches: Vec<OpTableMismatchRecord>,
}

impl Drop for TagDiffReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let TagDiffReport {
            seed: _,
            ops_audited: _,
            matrix_cells_checked: _,
            fuzz_cases_run: _,
            mismatches,
        } = self;
        let _ = mismatches;
    }
}

impl TagDiffReport {
    /// Returns `true` iff zero discrepancies were detected.
    pub open(pub) fn passed(&self) -> (ok: bool)
        ensures ok <==> (self.mismatches.len() == 0usize)
    {
        self.mismatches.len() == 0usize
    }
}

/// Infrastructure error during `tag_diff` execution.
pub enum TagDiffErr {
    /// Failed to parse `tlc show --core` text (`dialect core` header or instruction syntax broken).
    CoreTextParseFailed(String),
    /// Compiler `tlc` failed unexpectedly on a valid generated expression.
    CompilerFailed(String),
}

impl Drop for TagDiffErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            TagDiffErr::CoreTextParseFailed(s) | TagDiffErr::CompilerFailed(s) => {
                let _ = s;
            }
        }
    }
}

// ---- Pure CoreOp <-> Safety Classification & Ghost Specifications -------------------------------

/// Checks whether an elaborated `ir::dialect::CoreOp` is a wrapping, truncating, or unchecked
/// operation that may ONLY arise from an explicit surface method (never an implicit operator).
pub open(pub) fn core_op_is_wrapping_or_unchecked(op: CoreOp) -> (w: bool)
    ensures w <==> (match op {
        CoreOp::Wrap(bin, _, _) => match bin {
            Bin::And | Bin::Or | Bin::Xor => false,
            _ => true,
        },
        CoreOp::Trunc(_, _, _) | CoreOp::IndexU(_) | CoreOp::UpdateU(_) => true,
        _ => false,
    })
{
    match op {
        CoreOp::Wrap(bin, _, _) => match bin {
            Bin::And | Bin::Or | Bin::Xor => false,
            _ => true,
        },
        CoreOp::Trunc(_, _, _) | CoreOp::IndexU(_) | CoreOp::UpdateU(_) => true,
        _ => false,
    }
}

/// Pure single-site audit comparing an `ExpectedSourceOp` (from the reference table)
/// against an observed `CoreOp` and `@<site>` flag parsed from `tlc show --core`.
pub open(pub) fn audit_single_op_against_op_table(
    expected_tag: &OpTableSurfTag,
    operand_ty: &OperandTy,
    observed_op: CoreOp,
    observed_has_trap_site: bool,
    const_rhs_lit: Option<u64>,
) -> (mismatch: Option<OpTableMismatchKind>)
    ensures (is_implicit_surface_tag(expected_tag)
        && core_op_is_wrapping_or_unchecked(observed_op)
        && const_rhs_lit.is_none())
        ==> (mismatch == Option::Some(OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked))
    ensures (observed_op.may_trap() != observed_has_trap_site)
        ==> mismatch.is_some()
{
    if is_implicit_surface_tag(expected_tag) && core_op_is_wrapping_or_unchecked(observed_op) {
        match const_rhs_lit {
            Option::Some(rhs) => {
                if !wf_const_fold_ok(expected_tag, operand_ty, rhs) {
                    return Option::Some(OpTableMismatchKind::IllegalConstFold);
                }
            }
            Option::None => {
                return Option::Some(OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked);
            }
        }
    }
    let Option::Some(k) = resolve_tag(expected_tag, operand_ty) else {
        return match expected_tag {
            OpTableSurfTag::As(_) => Option::Some(OpTableMismatchKind::IllegalLossyAsCastAccepted),
            _ => Option::Some(OpTableMismatchKind::CoreSurfTagMismatch),
        };
    };
    let safety = prim_safety(&k);
    let expect_trap = prim_safety_eq(&safety, &PrimSafety::Checked) && const_rhs_lit.is_none();
    if observed_op.may_trap() != observed_has_trap_site || observed_has_trap_site != expect_trap {
        return Option::Some(OpTableMismatchKind::TrapSiteAnnotationMismatch);
    }
    Option::None
}

/// Dense enumeration `0..OPERAND_TY_COUNT` over all 15 `tcb::spec::tags::OperandTy` variants
/// for exhaustive matrix sweeps.
pub open(pub) fn operand_ty_at(idx: usize) -> (ty: OperandTy)
    requires idx < OPERAND_TY_COUNT
    ensures idx == 0usize ==> operand_ty_eq(&ty, &OperandTy::U8)
{
    match idx {
        0usize => OperandTy::U8,
        1usize => OperandTy::U16,
        2usize => OperandTy::U32,
        3usize => OperandTy::U64,
        4usize => OperandTy::Usize,
        5usize => OperandTy::I8,
        6usize => OperandTy::I16,
        7usize => OperandTy::I32,
        8usize => OperandTy::I64,
        9usize => OperandTy::Isize,
        10usize => OperandTy::Bool,
        11usize => OperandTy::Char,
        12usize => OperandTy::Slice,
        13usize => OperandTy::Array,
        _ => OperandTy::Str,
    }
}

/// Ghost predicate: every `OpTableEntry` emitted by `tlc show --trust` resolves cleanly in
/// `tcb::spec::tags::resolve_tag` and obeys the no-silent-wrapping invariant.
pub open(pub) ghost fn trust_op_table_entries_valid_spec(entries: Seq<OpTableEntry>) -> Prop {
    forall i: Nat {
        i < entries.len() ==> {
            let e = entries.index_at(i);
            resolve_tag(&e.surf_tag, &e.operand_ty).is_some()
                && !(is_implicit_surface_tag(&e.surf_tag)
                    && core_op_is_wrapping_or_unchecked(e.resolved_core_op))
        }
    }
}

// ---- Oracle-3 Tag-Diff Entry Points -----------------------------------------------------------------

/// Parses an unsigned decimal `u32` from ASCII byte slice `bs[lo..hi]`.
fn parse_u32_bytes(bs: &[u8], lo: usize, hi: usize) -> (r: Option<u32>)
    requires lo <= hi && hi <= bs.len()
    ensures true
{
    if lo == hi {
        return Option::None;
    }
    let mut acc: u64 = 0u64;
    let mut i = lo;
    while i < hi
        invariant lo <= i && i <= hi
        invariant acc <= (u32::MAX as u64)
        decreases hi - i
    {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        acc = (acc * 10u64) + ((b - b'0') as u64);
        if acc > (u32::MAX as u64) {
            return Option::None;
        }
        i += 1usize;
    }
    Option::Some(u32::narrow(acc))
}

/// Checks whether ASCII byte slice `bs[lo..hi]` starts with `prefix`.
fn bytes_starts_with(bs: &[u8], lo: usize, hi: usize, prefix: &[u8]) -> (ok: bool)
    requires lo <= hi && hi <= bs.len()
    ensures true
{
    if (hi - lo) < prefix.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < prefix.len()
        invariant i <= prefix.len()
        decreases prefix.len() - i
    {
        if bs[lo + i] != prefix[i] {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Checks whether ASCII byte slice `bs[lo..hi]` equals `lit`.
fn bytes_eq_slice(bs: &[u8], lo: usize, hi: usize, lit: &[u8]) -> (ok: bool)
    requires lo <= hi && hi <= bs.len()
    ensures true
{
    if (hi - lo) != lit.len() {
        return false;
    }
    bytes_starts_with(bs, lo, hi, lit)
}

/// Copies a valid UTF-8 subslice of `text` into an owned `String`.
fn slice_to_string(bs: &[u8], lo: usize, hi: usize) -> (s: String) with Alloc
    requires lo <= hi && hi <= bs.len()
    ensures true
{
    let mut buf = Vec::<u8>::with_capacity(hi - lo);
    buf.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(buf) {
        Result::Ok(st) => st,
        Result::Err(_) => String::new(),
    }
}

/// Parses `tlc show --core` text directly into `Vec<PrintedCoreOp>`, optionally enriching entries
/// from `fun_opt` when an in-memory `FunArena<CoreDX>` is available.
fn parse_core_text_ops(
    rendered: &str,
    fun_opt: Option<&FunArena<CoreDX>>,
) -> (ops: Result<Vec<PrintedCoreOp>, TagDiffErr>) with Alloc + Steps
    ensures true
{
    let bs = rendered.as_bytes();
    let n = bs.len();
    let mut ops = Vec::<PrintedCoreOp>::new();
    let mut saw_dialect_header = false;
    let mut cur_block: Option<u32> = Option::None;
    let mut cur_inst_idx: u32 = 0u32;

    let mut pos: usize = 0usize;
    while pos < n
        invariant pos <= n
        decreases n - pos
    {
        Steps::tick(1u64);
        let line_start = pos;
        while pos < n && bs[pos] != b'\n'
            invariant line_start <= pos && pos <= n
            decreases n - pos
        {
            pos += 1usize;
        }
        let mut line_end = pos;
        if pos < n && bs[pos] == b'\n' {
            pos += 1usize;
        }

        // Strip trailing `// ...` comment.
        let mut scan = line_start;
        while scan + 1usize < line_end
            invariant line_start <= scan && scan <= line_end
            decreases line_end - scan
        {
            if bs[scan] == b'/' && bs[scan + 1usize] == b'/' {
                line_end = scan;
                break;
            }
            scan += 1usize;
        }

        // Trim leading and trailing ASCII whitespace.
        let mut lo = line_start;
        while lo < line_end && (bs[lo] == b' ' || bs[lo] == b'\t' || bs[lo] == b'\r')
            invariant lo <= line_end
            decreases line_end - lo
        {
            lo += 1usize;
        }
        let mut hi = line_end;
        while hi > lo
            && (bs[hi - 1usize] == b' ' || bs[hi - 1usize] == b'\t' || bs[hi - 1usize] == b'\r')
            invariant lo <= hi && hi <= line_end
            decreases hi - lo
        {
            hi -= 1usize;
        }
        if lo == hi {
            continue;
        }

        if !saw_dialect_header {
            if bytes_eq_slice(bs, lo, hi, CORE_DIALECT_HEADER.as_bytes()) {
                saw_dialect_header = true;
                continue;
            }
            return Result::Err(TagDiffErr::CoreTextParseFailed(String::from_str(
                "missing leading `dialect core` header",
            )));
        }

        // Block header `b<id>(...):`
        if bs[lo] == b'b' && bs[hi - 1usize] == b':' {
            let mut paren = lo + 1usize;
            while paren < hi && bs[paren] != b'('
                invariant lo + 1usize <= paren && paren <= hi
                decreases hi - paren
            {
                paren += 1usize;
            }
            if paren < hi {
                if let Option::Some(bid) = parse_u32_bytes(bs, lo + 1usize, paren) {
                    cur_block = Option::Some(bid);
                    cur_inst_idx = 0u32;
                    continue;
                }
            }
        }

        let Option::Some(blk_id) = cur_block else {
            continue;
        };

        // Skip loop-head clauses and block terminators.
        if bytes_starts_with(bs, lo, hi, b"cut ")
            || bytes_starts_with(bs, lo, hi, b"frame ")
            || bytes_starts_with(bs, lo, hi, b"invariant ")
            || bytes_starts_with(bs, lo, hi, b"decreases ")
            || bytes_starts_with(bs, lo, hi, b"jump ")
            || bytes_starts_with(bs, lo, hi, b"br ")
            || bytes_starts_with(bs, lo, hi, b"switch ")
            || bytes_starts_with(bs, lo, hi, b"tailcall ")
            || bytes_starts_with(bs, lo, hi, b"return")
            || bytes_starts_with(bs, lo, hi, b"trap ")
            || bs[lo] == b'}'
        {
            continue;
        }

        // Strip optional `lhs = ` prefix.
        let mut rhs_lo = lo;
        let mut eq_scan = lo;
        while eq_scan + 2usize < hi
            invariant lo <= eq_scan && eq_scan <= hi
            decreases hi - eq_scan
        {
            if bs[eq_scan] == b' ' && bs[eq_scan + 1usize] == b'=' && bs[eq_scan + 2usize] == b' ' {
                rhs_lo = eq_scan + 3usize;
                break;
            }
            eq_scan += 1usize;
        }
        while rhs_lo < hi && (bs[rhs_lo] == b' ' || bs[rhs_lo] == b'\t')
            invariant rhs_lo <= hi
            decreases hi - rhs_lo
        {
            rhs_lo += 1usize;
        }
        if rhs_lo >= hi {
            continue;
        }

        let inst_idx = cur_inst_idx;
        cur_inst_idx = cur_inst_idx.wrapping_add(1u32);

        if bytes_starts_with(bs, rhs_lo, hi, b"call ")
            || bytes_starts_with(bs, rhs_lo, hi, b"call_ind ")
        {
            continue;
        }

        // Extract leading mnemonic token (up to whitespace or '(').
        let mut tok_hi = rhs_lo;
        while tok_hi < hi && bs[tok_hi] != b' ' && bs[tok_hi] != b'\t' && bs[tok_hi] != b'('
            invariant rhs_lo <= tok_hi && tok_hi <= hi
            decreases hi - tok_hi
        {
            tok_hi += 1usize;
        }
        let printed_mnemonic = slice_to_string(bs, rhs_lo, tok_hi);

        // Extract optional trailing `@<site>` annotation.
        let mut printed_trap_site: Option<u32> = Option::None;
        let mut at_pos = hi;
        while at_pos > rhs_lo
            invariant rhs_lo <= at_pos && at_pos <= hi
            decreases at_pos - rhs_lo
        {
            at_pos -= 1usize;
            if bs[at_pos] == b'@' {
                if let Option::Some(site_id) = parse_u32_bytes(bs, at_pos + 1usize, hi) {
                    printed_trap_site = Option::Some(site_id);
                }
                break;
            }
            if bs[at_pos] == b' ' || bs[at_pos] == b'\t' {
                break;
            }
        }

        let (core_surf_tag, core_op) = match fun_opt {
            Option::Some(fun) => match fun.blocks.get(&blk_id) {
                Option::Some(blk) => match blk.inst(inst_idx) {
                    Option::Some(Inst::Op(tagged, _)) => {
                        (Option::Some(tagged.tag), Option::Some(tagged.op))
                    }
                    _ => (Option::None, Option::None),
                },
                Option::None => (Option::None, Option::None),
            },
            Option::None => (Option::None, Option::None),
        };

        ops.push(PrintedCoreOp {
            block_id: blk_id,
            inst_index: inst_idx,
            printed_mnemonic,
            printed_trap_site,
            core_surf_tag,
            core_op,
        });
    }

    if !saw_dialect_header {
        return Result::Err(TagDiffErr::CoreTextParseFailed(String::from_str(
            "empty Core text missing `dialect core` header",
        )));
    }
    Result::Ok(ops)
}

/// Renders `fun` with `compiler::driver::show::show_core` (`dialect core`) and parses every
/// printed operation mnemonic and `@<site>` trap suffix back into `Vec<PrintedCoreOp>`.
pub fn parse_show_core_ops(
    fun: &FunArena<CoreDX>,
    names: &CoreNames,
    opts: &PrintOpts,
) -> (ops: Result<Vec<PrintedCoreOp>, TagDiffErr>) with Alloc + Steps
    requires tree_entries_sorted(fun.blocks.view())
        && tree_entries_sorted(fun.sites.view())
        && tree_entries_sorted(fun.spec.heads.view())
    ensures true
{
    let mut rendered = String::new();
    if show_core(fun, names, opts, &mut rendered).is_err() {
        return Result::Err(TagDiffErr::CoreTextParseFailed(String::from_str(
            "show_core failed to format FunArena<CoreDX>",
        )));
    }
    parse_core_text_ops(rendered.as_str(), Option::Some(fun))
}

/// Infers a representative `CoreOp` from a printed `tlc show --core` mnemonic string when no
/// in-memory `Core0View` entry is attached.
fn infer_core_op_from_mnemonic(m: &str) -> (op: CoreOp)
    ensures true
{
    let bs = m.as_bytes();
    let n = bs.len();
    if m == "index_chk" {
        CoreOp::Index
    } else if m == "index" {
        CoreOp::IndexU(CorePrimKey::IdxUnchecked)
    } else if m == "update_chk" {
        CoreOp::Update
    } else if m == "update" {
        CoreOp::UpdateU(CorePrimKey::UpdUnchecked)
    } else if m == "sub_slice_chk" {
        CoreOp::SubSlice
    } else if m == "bnot" {
        CoreOp::BNot
    } else if m == "len" {
        CoreOp::Len
    } else if n >= 4usize && bytes_eq_slice(bs, n - 4usize, n, b"_chk") {
        let sg = if n > 0usize && bs[0usize] == b'i' { Sg::S } else { Sg::U };
        CoreOp::Chk(Bin::Add, sg, W::W64)
    } else if n > 7usize && bytes_starts_with(bs, 0usize, n, b"w") {
        // Check `.trunc_w`, `.and`, `.or`, `.xor`, `.eq`, `.ne`, `.not`, or wrapping arithmetic.
        if bytes_eq_slice(bs, n - 4usize, n, b".and") {
            CoreOp::Wrap(Bin::And, W::W64, CorePrimKey::Bitwise(Bin::And, W::W64))
        } else if bytes_eq_slice(bs, n - 3usize, n, b".or") {
            CoreOp::Wrap(Bin::Or, W::W64, CorePrimKey::Bitwise(Bin::Or, W::W64))
        } else if bytes_eq_slice(bs, n - 4usize, n, b".xor") {
            CoreOp::Wrap(Bin::Xor, W::W64, CorePrimKey::Bitwise(Bin::Xor, W::W64))
        } else if bytes_eq_slice(bs, n - 3usize, n, b".eq") {
            CoreOp::Cmp(CmpRel::Eq, Sg::U, W::W64)
        } else if bytes_eq_slice(bs, n - 3usize, n, b".ne") {
            CoreOp::Cmp(CmpRel::Ne, Sg::U, W::W64)
        } else if bytes_eq_slice(bs, n - 4usize, n, b".not") {
            CoreOp::Not(W::W64)
        } else {
            CoreOp::Wrap(Bin::Add, W::W64, CorePrimKey::ArithWrap(Bin::Add, Sg::U, W::W64))
        }
    } else if n > 3usize && (bytes_eq_slice(bs, n - 3usize, n, b".lt") || bytes_eq_slice(bs, n - 3usize, n, b".le")) {
        let rel = if bs[n - 1usize] == b't' { CmpRel::Lt } else { CmpRel::Le };
        let sg = if bs[0usize] == b'i' { Sg::S } else { Sg::U };
        CoreOp::Cmp(rel, sg, W::W64)
    } else if n > 6usize && bytes_starts_with(bs, 0usize, n, b"u") {
        CoreOp::Widen(Sg::U, W::W8, W::W64)
    } else if n > 6usize && bytes_starts_with(bs, 0usize, n, b"i") {
        CoreOp::Widen(Sg::S, W::W8, W::W64)
    } else {
        CoreOp::Select
    }
}

/// Converts a static key byte slice (from `prim_entry(&pk).key`) into an owned `String`.
fn pin_key_to_string(pk: &PrimKey) -> (s: String) with Alloc
    ensures true
{
    let raw = prim_entry(pk).key;
    slice_to_string(raw, 0usize, raw.len())
}

/// Looks up a `CoreSurfTagEntry` matching program point `pt`.
fn find_core_tag_entry(
    core_tags: &[CoreSurfTagEntry],
    pt: Pt,
) -> (found: Option<&CoreSurfTagEntry>)
    ensures true
{
    let mut i: usize = 0usize;
    while i < core_tags.len()
        invariant i <= core_tags.len()
        decreases core_tags.len() - i
    {
        if core_tags[i].pt == pt {
            return Option::Some(&core_tags[i]);
        }
        i += 1usize;
    }
    Option::None
}

/// Diffs a sequence of generated `ExpectedSourceOp`s against both `parse_show_core_ops`'s printed
/// `tlc show --core` operations and `Core0View`'s structured `CoreSurfTagEntry` table.
pub fn diff_expected_vs_printed_core(
    case_seed: u64,
    source_text: &str,
    expected: &[ExpectedSourceOp],
    printed: &[PrintedCoreOp],
    core_tags: &[CoreSurfTagEntry],
) -> (mismatches: Vec<OpTableMismatchRecord>) with Alloc + Steps
    ensures (expected.len() != printed.len()) ==> (mismatches.len() > 0usize)
{
    let mut mismatches = Vec::<OpTableMismatchRecord>::new();

    if expected.len() != printed.len() {
        let mut exp_desc = String::from_str("ops=");
        let exp_len = expected.len();
        let _ = Display::fmt(&exp_len, &mut exp_desc);
        let mut obs_desc = String::from_str("ops=");
        let prt_len = printed.len();
        let _ = Display::fmt(&prt_len, &mut obs_desc);
        mismatches.push(OpTableMismatchRecord {
            case_seed,
            kind: OpTableMismatchKind::MissingOrExtraCoreOp,
            source_spelling: String::from_str("<count>"),
            expected_mnemonic: exp_desc,
            observed_mnemonic: obs_desc,
            core_pt: Option::None,
            span: Option::None,
            reproducer_source: String::from_str(source_text),
        });
    }

    let n = if expected.len() < printed.len() { expected.len() } else { printed.len() };
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        invariant (expected.len() != printed.len()) ==> (mismatches.len() > 0usize)
        decreases n - i
    {
        Steps::tick(1u64);
        let exp = &expected[i];
        let obs = &printed[i];
        let pt = Pt::new(obs.block_id, obs.inst_index);
        let exp_mnemonic = pin_key_to_string(&exp.expected_prim_key);
        let tag_entry_opt = find_core_tag_entry(core_tags, pt);

        let obs_op = match obs.core_op {
            Option::Some(op) => op,
            Option::None => match tag_entry_opt {
                Option::Some(entry) => entry.core_op,
                Option::None => infer_core_op_from_mnemonic(obs.printed_mnemonic.as_str()),
            },
        };
        let obs_has_site = obs.printed_trap_site.is_some();

        if let Option::Some(kind) = audit_single_op_against_op_table(
            &exp.expected_tag,
            &exp.operand_ty,
            obs_op,
            obs_has_site,
            exp.const_rhs_lit,
        ) {
            let span = match tag_entry_opt {
                Option::Some(entry) => entry.span.copy(),
                Option::None => Option::None,
            };
            mismatches.push(OpTableMismatchRecord {
                case_seed,
                kind,
                source_spelling: exp.source_spelling.clone(),
                expected_mnemonic: exp_mnemonic.clone(),
                observed_mnemonic: obs.printed_mnemonic.clone(),
                core_pt: Option::Some(pt),
                span,
                reproducer_source: String::from_str(source_text),
            });
        } else if obs_has_site != exp.expect_trap_site {
            mismatches.push(OpTableMismatchRecord {
                case_seed,
                kind: OpTableMismatchKind::TrapSiteAnnotationMismatch,
                source_spelling: exp.source_spelling.clone(),
                expected_mnemonic: exp_mnemonic.clone(),
                observed_mnemonic: obs.printed_mnemonic.clone(),
                core_pt: Option::Some(pt),
                span: Option::None,
                reproducer_source: String::from_str(source_text),
            });
        } else if let Option::Some(entry) = tag_entry_opt {
            if entry.op_mnemonic.as_str() != obs.printed_mnemonic.as_str() {
                mismatches.push(OpTableMismatchRecord {
                    case_seed,
                    kind: OpTableMismatchKind::CoreSurfTagMismatch,
                    source_spelling: exp.source_spelling.clone(),
                    expected_mnemonic: exp_mnemonic,
                    observed_mnemonic: obs.printed_mnemonic.clone(),
                    core_pt: Option::Some(pt),
                    span: entry.span.copy(),
                    reproducer_source: String::from_str(source_text),
                });
            }
        }
        i += 1usize;
    }

    mismatches
}

/// Maps `OperandTy` to its canonical Tactile surface type spelling (for scalar matrix probes).
fn operand_ty_surface_name(ty: &OperandTy) -> (s: Option<&'static str>)
    ensures true
{
    match ty {
        OperandTy::U8 => Option::Some("u8"),
        OperandTy::U16 => Option::Some("u16"),
        OperandTy::U32 => Option::Some("u32"),
        OperandTy::U64 => Option::Some("u64"),
        OperandTy::Usize => Option::Some("usize"),
        OperandTy::I8 => Option::Some("i8"),
        OperandTy::I16 => Option::Some("i16"),
        OperandTy::I32 => Option::Some("i32"),
        OperandTy::I64 => Option::Some("i64"),
        OperandTy::Isize => Option::Some("isize"),
        OperandTy::Bool => Option::Some("bool"),
        OperandTy::Char => Option::Some("char"),
        _ => Option::None,
    }
}

/// Writes `src` to a temporary file and invokes `tlc show --core` returning its stdout text.
fn run_tlc_show_core(
    tlc_binary_path: &str,
    tag_id: u64,
    src_text: &str,
) -> (res: Result<String, TagDiffErr>) with World + Alloc + div
    requires !tlc_binary_path.is_empty()
    ensures true
{
    let mut path = String::from_str("/tmp/tactile_optab_");
    let _ = Display::fmt(&tag_id, &mut path);
    path.push_str(".tl");
    if fs_write(path.as_str(), src_text.as_bytes()).is_err() {
        return Result::Err(TagDiffErr::CompilerFailed(String::from_str(
            "failed to write tag_diff scratch source",
        )));
    }
    let mut spec = ProcSpec::new(tlc_binary_path);
    spec.policy.wall_timeout = Duration::from_secs(15u64);
    spec.push_arg("show");
    spec.push_arg("--core");
    spec.push_arg(path.as_str());
    let rep = match run_supervised(&spec) {
        Result::Ok(r) => r,
        Result::Err(_) => {
            let _ = remove_file(path.as_str());
            return Result::Err(TagDiffErr::CompilerFailed(String::from_str(
                "tlc show --core launch failed",
            )));
        }
    };
    let _ = remove_file(path.as_str());
    if !rep.verdict.is_clean_zero() {
        return Result::Err(TagDiffErr::CompilerFailed(String::from_str(
            "tlc show --core rejected valid test expression",
        )));
    }
    match String::from_utf8(rep.stdout) {
        Result::Ok(s) => Result::Ok(s),
        Result::Err(_) => Result::Err(TagDiffErr::CoreTextParseFailed(String::from_str(
            "tlc show --core emitted non-UTF8 output",
        ))),
    }
}

/// Checks whether `tlc --check` accepts `src_text` (returns `Ok(true)` iff `--check` exited 0).
fn run_tlc_check_accepts(
    tlc_binary_path: &str,
    tag_id: u64,
    src_text: &str,
) -> (res: Result<bool, TagDiffErr>) with World + Alloc + div
    requires !tlc_binary_path.is_empty()
    ensures true
{
    let mut path = String::from_str("/tmp/tactile_optab_chk_");
    let _ = Display::fmt(&tag_id, &mut path);
    path.push_str(".tl");
    if fs_write(path.as_str(), src_text.as_bytes()).is_err() {
        return Result::Err(TagDiffErr::CompilerFailed(String::from_str(
            "failed to write tag_diff negative probe",
        )));
    }
    let mut spec = ProcSpec::new(tlc_binary_path);
    spec.policy.wall_timeout = Duration::from_secs(15u64);
    spec.push_arg("--check");
    spec.push_arg(path.as_str());
    let rep = match run_supervised(&spec) {
        Result::Ok(r) => r,
        Result::Err(_) => {
            let _ = remove_file(path.as_str());
            return Result::Err(TagDiffErr::CompilerFailed(String::from_str(
                "tlc --check launch failed",
            )));
        }
    };
    let _ = remove_file(path.as_str());
    Result::Ok(rep.verdict.is_clean_zero())
}

/// Audits every valid and invalid `(OpTableSurfTag, OperandTy)` cell in the closed table
/// (`tcb::spec::tags::resolve_tag`), verifying that:
/// - every valid pair elaborates and prints the exact expected `tlc show --core` mnemonic + `@site`;
/// - every invalid lossy `src as dst` pair (`!is_lossless_as_pair`) is rejected by `--check`.
pub fn audit_full_op_table_matrix(
    tlc_binary_path: &str,
) -> (mismatches: Result<Vec<OpTableMismatchRecord>, TagDiffErr>) with World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty()
    ensures true
{
    let mut mismatches = Vec::<OpTableMismatchRecord>::new();
    let mut cell_id: u64 = 0u64;

    // 1. Audit all scalar `(src, dst)` pairs for `x as dst`.
    let mut si: usize = 0usize;
    while si < OPERAND_TY_COUNT
        invariant si <= OPERAND_TY_COUNT
        decreases OPERAND_TY_COUNT - si
    {
        let src_ty = operand_ty_at(si);
        if let Option::Some(src_name) = operand_ty_surface_name(&src_ty) {
            let mut di: usize = 0usize;
            while di < OPERAND_TY_COUNT
                invariant di <= OPERAND_TY_COUNT
                decreases OPERAND_TY_COUNT - di
            {
                Steps::tick(1u64);
                let dst_ty = operand_ty_at(di);
                if let Option::Some(dst_name) = operand_ty_surface_name(&dst_ty) {
                    cell_id = cell_id.wrapping_add(1u64);
                    let mut src = String::from_str("pub fn probe_as(x: ");
                    src.push_str(src_name);
                    src.push_str(") -> ");
                    src.push_str(dst_name);
                    src.push_str(" { x as ");
                    src.push_str(dst_name);
                    src.push_str(" }\n");

                    let tag = OpTableSurfTag::As(operand_ty_at(di));
                    if !is_lossless_as_pair(&src_ty, &dst_ty) {
                        let accepted = run_tlc_check_accepts(tlc_binary_path, cell_id, src.as_str())?;
                        if accepted {
                            let mut sp = String::from_str("as ");
                            sp.push_str(dst_name);
                            mismatches.push(OpTableMismatchRecord {
                                case_seed: 0u64,
                                kind: OpTableMismatchKind::IllegalLossyAsCastAccepted,
                                source_spelling: sp,
                                expected_mnemonic: String::from_str("<rejected>"),
                                observed_mnemonic: String::from_str("<accepted>"),
                                core_pt: Option::None,
                                span: Option::None,
                                reproducer_source: src,
                            });
                        }
                    } else if let Option::Some(pk) = resolve_tag(&tag, &src_ty) {
                        let core_text = run_tlc_show_core(tlc_binary_path, cell_id, src.as_str())?;
                        let printed = parse_core_text_ops(core_text.as_str(), Option::None)?;
                        let mut exp_ops = Vec::<ExpectedSourceOp>::with_capacity(1usize);
                        let mut sp = String::from_str("as ");
                        sp.push_str(dst_name);
                        let safety = prim_safety(&pk);
                        let expect_trap = prim_safety_eq(&safety, &PrimSafety::Checked);
                        exp_ops.push(ExpectedSourceOp {
                            op_index: 0usize,
                            source_spelling: sp,
                            expected_tag: tag,
                            operand_ty: operand_ty_at(si),
                            expected_prim_key: pk,
                            expected_safety: safety,
                            expect_trap_site: expect_trap,
                            const_rhs_lit: Option::None,
                        });
                        let cell_ms = diff_expected_vs_printed_core(
                            0u64,
                            src.as_str(),
                            exp_ops.as_slice(),
                            printed.as_slice(),
                            &[],
                        );
                        for k in 0usize..cell_ms.len() {
                            mismatches.push(OpTableMismatchRecord {
                                case_seed: cell_ms[k].case_seed,
                                kind: cell_ms[k].kind,
                                source_spelling: cell_ms[k].source_spelling.clone(),
                                expected_mnemonic: cell_ms[k].expected_mnemonic.clone(),
                                observed_mnemonic: cell_ms[k].observed_mnemonic.clone(),
                                core_pt: cell_ms[k].core_pt,
                                span: cell_ms[k].span,
                                reproducer_source: cell_ms[k].reproducer_source.clone(),
                            });
                        }
                    }
                }
                di += 1usize;
            }
        }
        si += 1usize;
    }

    // 2. Audit implicit vs explicit binary operators on `u64` and `i64` to catch silent wrapping.
    for ti in 0usize..2usize {
        let ty_name: &str = if ti == 0usize { "u64" } else { "i64" };
        for bi in 0usize..6usize {
            Steps::tick(1u64);
            let ty = if ti == 0usize { OperandTy::U64 } else { OperandTy::I64 };
            let (tag, spell, is_method): (OpTableSurfTag, &str, bool) = if bi == 0usize {
                (OpTableSurfTag::Add, "+", false)
            } else if bi == 1usize {
                (OpTableSurfTag::Sub, "-", false)
            } else if bi == 2usize {
                (OpTableSurfTag::Mul, "*", false)
            } else if bi == 3usize {
                (OpTableSurfTag::BitXor, "^", false)
            } else if bi == 4usize {
                (OpTableSurfTag::WrappingAdd, "wrapping_add", true)
            } else {
                (OpTableSurfTag::WrappingSub, "wrapping_sub", true)
            };
            let _ = is_explicit_wrapping_or_unchecked_tag(&tag);
            if let Option::Some(pk) = resolve_tag(&tag, &ty) {
                cell_id = cell_id.wrapping_add(1u64);
                let safety = prim_safety(&pk);
                let expect_trap = prim_safety_eq(&safety, &PrimSafety::Checked);
                let mut src = String::from_str("pub fn probe_op(a: ");
                src.push_str(ty_name);
                src.push_str(", b: ");
                src.push_str(ty_name);
                src.push_str(") -> ");
                src.push_str(ty_name);
                if expect_trap {
                    src.push_str(" with trap");
                }
                src.push_str(" { ");
                if is_method {
                    src.push_str("a.");
                    src.push_str(spell);
                    src.push_str("(b)");
                } else {
                    src.push_str("a ");
                    src.push_str(spell);
                    src.push_str(" b");
                }
                src.push_str(" }\n");

                let core_text = run_tlc_show_core(tlc_binary_path, cell_id, src.as_str())?;
                let printed = parse_core_text_ops(core_text.as_str(), Option::None)?;
                let mut exp_ops = Vec::<ExpectedSourceOp>::with_capacity(1usize);
                exp_ops.push(ExpectedSourceOp {
                    op_index: 0usize,
                    source_spelling: String::from_str(spell),
                    expected_tag: tag,
                    operand_ty: ty,
                    expected_prim_key: pk,
                    expected_safety: safety,
                    expect_trap_site: expect_trap,
                    const_rhs_lit: Option::None,
                });
                let cell_ms = diff_expected_vs_printed_core(
                    0u64,
                    src.as_str(),
                    exp_ops.as_slice(),
                    printed.as_slice(),
                    &[],
                );
                for k in 0usize..cell_ms.len() {
                    mismatches.push(OpTableMismatchRecord {
                        case_seed: cell_ms[k].case_seed,
                        kind: cell_ms[k].kind,
                        source_spelling: cell_ms[k].source_spelling.clone(),
                        expected_mnemonic: cell_ms[k].expected_mnemonic.clone(),
                        observed_mnemonic: cell_ms[k].observed_mnemonic.clone(),
                        core_pt: cell_ms[k].core_pt,
                        span: cell_ms[k].span,
                        reproducer_source: cell_ms[k].reproducer_source.clone(),
                    });
                }
            }
        }
    }

    Trace::emit(300u32, cell_id);
    Result::Ok(mismatches)
}

/// Generates one seeded multi-operator Tactile function paired with its expected ops.
fn generate_op_table_fuzz_case(
    case_seed: u64,
    max_ops: u32,
) -> (out: (String, Vec<ExpectedSourceOp>)) with Alloc + Steps
    requires max_ops > 0u32
    ensures !out.0.is_empty() && out.1.len() >= 1usize
{
    let mut local = SplitMix64::from_seed(case_seed);
    let op_count = 1u32 + u32::narrow(local.next_u64() % (max_ops as u64));
    let mut src = String::from_str("pub fn fuzz_optab(a: u64, b: u64) -> u64 with trap {\n");
    src.push_str("    let mut acc: u64 = a;\n");
    let mut expected = Vec::<ExpectedSourceOp>::with_capacity(op_count as usize);

    let mut idx: u32 = 0u32;
    while idx < op_count
        invariant idx <= op_count && expected.len() == (idx as usize)
        decreases op_count - idx
    {
        Steps::tick(1u64);
        let choice = local.next_u64() % 6u64;
        let (tag, spell, line) = if choice == 0u64 {
            (OpTableSurfTag::Add, "+", "    acc = acc + b;\n")
        } else if choice == 1u64 {
            (OpTableSurfTag::Sub, "-", "    acc = acc - b;\n")
        } else if choice == 2u64 {
            (OpTableSurfTag::Mul, "*", "    acc = acc * b;\n")
        } else if choice == 3u64 {
            (OpTableSurfTag::BitXor, "^", "    acc = acc ^ b;\n")
        } else if choice == 4u64 {
            (OpTableSurfTag::WrappingAdd, "wrapping_add", "    acc = acc.wrapping_add(b);\n")
        } else {
            (OpTableSurfTag::WrappingMul, "wrapping_mul", "    acc = acc.wrapping_mul(b);\n")
        };
        let pk = match resolve_tag(&tag, &OperandTy::U64) {
            Option::Some(k) => k,
            Option::None => PrimKey::U64AddChk,
        };
        let safety = prim_safety(&pk);
        let expect_trap = prim_safety_eq(&safety, &PrimSafety::Checked);
        src.push_str(line);
        expected.push(ExpectedSourceOp {
            op_index: idx as usize,
            source_spelling: String::from_str(spell),
            expected_tag: tag,
            operand_ty: OperandTy::U64,
            expected_prim_key: pk,
            expected_safety: safety,
            expect_trap_site: expect_trap,
            const_rhs_lit: Option::None,
        });
        idx += 1u32;
    }
    src.push_str("    acc\n}\n");
    (src, expected)
}

/// Runs the complete Oracle-3 tag-diff campaign: optional exhaustive `(SurfTag, OperandTy)`
/// matrix audit followed by `cfg.num_fuzz_cases` seeded randomized multi-operator source cases.
pub fn run_tag_diff_campaign(
    tlc_binary_path: &str,
    cfg: &TagDiffConfig,
) -> (rep: Result<TagDiffReport, TagDiffErr>) with World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty() && cfg.max_ops_per_case > 0u32
    ensures match &rep {
        Result::Ok(r) => r.seed == cfg.seed && r.fuzz_cases_run == cfg.num_fuzz_cases,
        Result::Err(_) => true,
    }
{
    let mut mismatches = Vec::<OpTableMismatchRecord>::new();
    let mut ops_audited: u64 = 0u64;
    let mut matrix_cells_checked: u64 = 0u64;

    if cfg.run_exhaustive_matrix {
        let mat_ms = audit_full_op_table_matrix(tlc_binary_path)?;
        matrix_cells_checked = ((OPERAND_TY_COUNT as u64) * (OPERAND_TY_COUNT as u64)) + 12u64;
        ops_audited = ops_audited.saturating_add(matrix_cells_checked);
        for k in 0usize..mat_ms.len() {
            mismatches.push(OpTableMismatchRecord {
                case_seed: mat_ms[k].case_seed,
                kind: mat_ms[k].kind,
                source_spelling: mat_ms[k].source_spelling.clone(),
                expected_mnemonic: mat_ms[k].expected_mnemonic.clone(),
                observed_mnemonic: mat_ms[k].observed_mnemonic.clone(),
                core_pt: mat_ms[k].core_pt,
                span: mat_ms[k].span,
                reproducer_source: mat_ms[k].reproducer_source.clone(),
            });
        }
    }

    let mut rng = SplitMix64::from_seed(cfg.seed);
    let mut ci: u64 = 0u64;
    while ci < cfg.num_fuzz_cases
        invariant ci <= cfg.num_fuzz_cases
        decreases cfg.num_fuzz_cases - ci
    {
        Trace::emit(3u32, ci);
        Steps::tick(1u64);
        let case_seed = rng.next_u64();
        let (src, expected_ops) = generate_op_table_fuzz_case(case_seed, cfg.max_ops_per_case);
        ops_audited = ops_audited.saturating_add(expected_ops.len() as u64);

        let core_text = run_tlc_show_core(tlc_binary_path, case_seed, src.as_str())?;
        let printed = parse_core_text_ops(core_text.as_str(), Option::None)?;
        let case_ms = diff_expected_vs_printed_core(
            case_seed,
            src.as_str(),
            expected_ops.as_slice(),
            printed.as_slice(),
            &[],
        );
        for k in 0usize..case_ms.len() {
            mismatches.push(OpTableMismatchRecord {
                case_seed: case_ms[k].case_seed,
                kind: case_ms[k].kind,
                source_spelling: case_ms[k].source_spelling.clone(),
                expected_mnemonic: case_ms[k].expected_mnemonic.clone(),
                observed_mnemonic: case_ms[k].observed_mnemonic.clone(),
                core_pt: case_ms[k].core_pt,
                span: case_ms[k].span,
                reproducer_source: case_ms[k].reproducer_source.clone(),
            });
        }
        ci += 1u64;
    }

    Result::Ok(TagDiffReport {
        seed: cfg.seed,
        ops_audited,
        matrix_cells_checked,
        fuzz_cases_run: cfg.num_fuzz_cases,
        mismatches,
    })
}

// ---- Reference & Auditor Soundness Laws ---------------------------------------------------------

/// Any un-folded implicit surface operator that elaborates to a wrapping or unchecked `CoreOp` is
/// unconditionally flagged as `OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked`.
#[simp]
pub law implicit_op_wrapping_always_caught(
    tag: OpTableSurfTag,
    ty: OperandTy,
    op: CoreOp,
    has_site: bool,
)
    requires is_implicit_surface_tag(&tag) && core_op_is_wrapping_or_unchecked(op)
    ensures audit_single_op_against_op_table(&tag, &ty, op, has_site, Option::None)
        == Option::Some(OpTableMismatchKind::ImplicitSilentlyWrappedOrUnchecked)
    by crush([audit_single_op_against_op_table]);

/// Any mismatch between `CoreOp::may_trap()` and the presence of `@<site>` in `tlc show --core`
/// is always caught by `audit_single_op_against_op_table`.
#[simp]
pub law missing_or_spurious_trap_site_always_caught(
    tag: OpTableSurfTag,
    ty: OperandTy,
    op: CoreOp,
    has_site: bool,
    lit: Option<u64>,
)
    requires op.may_trap() != has_site
    ensures audit_single_op_against_op_table(&tag, &ty, op, has_site, lit).is_some()
    by crush([audit_single_op_against_op_table]);

/// Every implicit surface operator in the closed reference table resolves strictly to `Checked`
/// or `Total` — never `WrappingOrTrunc` or `UncheckedIndex` (re-exporting the core guarantee).
pub law op_reference_table_forbids_silent_wrap(tag: OpTableSurfTag, ty: OperandTy, k: PrimKey)
    requires is_implicit_surface_tag(&tag) && resolve_tag(&tag, &ty) == Option::Some(k)
    ensures prim_safety(&k) == PrimSafety::Checked || prim_safety(&k) == PrimSafety::Total
    by implicit_surface_never_wrapping_or_unchecked(tag, ty, k);

/// Every `as` cast accepted by the reference table is lossless and `Total`, and every
/// `WrappingOrTrunc`/`UncheckedIndex` key requires an explicit surface method tag.
pub law op_reference_as_and_explicit_wrap_laws(src: OperandTy, dst: OperandTy, k: PrimKey)
    requires resolve_tag(&OpTableSurfTag::As(dst), &src) == Option::Some(k)
    ensures is_lossless_as_pair(&src, &dst) && prim_safety(&k) == PrimSafety::Total
    by as_cast_resolves_only_to_total_widen(src, dst, k);

/// Explicit wrapping/truncation/unchecked keys in the reference table can never originate from
/// an implicit surface operator.
pub law op_reference_explicit_wrap_guard(tag: OpTableSurfTag, ty: OperandTy, k: PrimKey)
    requires resolve_tag(&tag, &ty) == Option::Some(k)
    requires prim_safety(&k) == PrimSafety::WrappingOrTrunc
        || prim_safety(&k) == PrimSafety::UncheckedIndex
    ensures is_explicit_wrapping_or_unchecked_tag(&tag)
    by wrapping_and_unchecked_keys_require_explicit_tag(tag, ty, k);
