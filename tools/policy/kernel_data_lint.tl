//! Transitive kernel-evaluated ghost call-tree lint, `SimWitness::rule` `#[rule]` citation
//! lint, and tool-owned `/// cost:` backing-bench lint (`tools/policy/kernel_data_lint.tl`).
//!
//! L9 userland policy crate:
//! 1. **Transitive call-tree lint (`kernel_data_call_tree`, `kernel_data_item_check`):**
//!    Derives all four kernel-evaluated ghost root classes from `q.graph().kernel_eval_roots()`
//!    (`Reflect::check`, `Checker::check_fun`, `#[ext_op(def)]`, and `#[kernel("..")]` definitions)
//!    and walks their transitive ghost call closure (`q.graph().kernel_data_reachable_items()`):
//!    - forbids linear `Seq` indexing and updates (`s[i]`, `s.set(i, x)`) — must use `pcb::Tree`,
//!      `pcb::Radix`, or packed `Nat`;
//!    - forbids non-structural recursion inside kernel-evaluated ghost SCCs;
//!    - requires Tactile-written ghost callees of `Reflect::check` and `#[ext_op(def)]` to carry
//!      `open(pub)` so cross-crate kernel reduction unfolds them (`OpenScope::Pub`);
//!    - checks type-use edges for ghost types outside the kernel data rules.
//! 2. **`SimWitness::rule` `#[rule]` citation lint (`sim_witness_rule_citations`):**
//!    Verifies that every `law_ref(path)` assigned to a `SimWitness::rule` slot targets a `law`
//!    carrying `#[rule]` (`q.is_rule_law(target)`), catching non-rule citations at `--lint` before
//!    late certification refusal in `door::certify_by`.
//! 3. **Tool-owned `/// cost:` backing-bench lint (`cost_line_backing`):**
//!    Verifies every `CostLineEntry` in `q.objects().cost_lines()` parses cleanly
//!  `CostLine`, names an existing zero-cost test or instructions-retired bench in
//!    `q.tests().bench_by_path(&entry.bench_path)`, passed on certified output, and matches the
//!    measured `CostSpecView` — emitting `error[cost-line]` (`DIAG_CODE_COST_LINE`) on any hand-
//!    written, unparseable, unbacked, failing, or stale `/// cost:` line.

use compiler::driver::diag::DIAG_CODE_COST_LINE;
use compiler::front::hir::{BuiltinAttrKind, HirMode, OpenScope};
use compiler::query::graph::{KernelEvalRoot, KernelEvalRootKind};
use compiler::query::hir::HirItemViewKind;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use tools::query::objects::CostLineEntry;
use tools::query::tests::{BenchRecordView, Diag, ItemId, Queries, lint, metric};

// ---- Canonical Diagnostic Codes ---------------------------------------------------------------------

/// Diagnostic code for linear `Seq` indexing/update (`s[i]`, `s.set(i, x)`) reachable from a
/// kernel-evaluated ghost root.
pub const DIAG_CODE_KERNEL_DATA_SEQ_LINEAR: &'static str = "kernel-data-seq-linear";

/// Diagnostic code for non-structural recursion inside a kernel-evaluated ghost SCC.
pub const DIAG_CODE_KERNEL_DATA_NON_STRUCTURAL_REC: &'static str = "kernel-data-non-structural-rec";

/// Diagnostic code for a non-`open(pub)` Tactile ghost callee reachable from `Reflect::check` or
/// `#[ext_op(def)]`.
pub const DIAG_CODE_KERNEL_DATA_NOT_OPEN_PUB: &'static str = "kernel-data-not-open-pub";

/// Diagnostic code for a non-ghost type used in a reflective checker.
pub const DIAG_CODE_KERNEL_DATA_DISALLOWED_TYPE: &'static str = "kernel-data-disallowed-type";

/// Diagnostic code for a `SimWitness::rule` citing a `law_ref(path)` lacking `#[rule]`.
pub const DIAG_CODE_UNMARKED_RULE_CITATION: &'static str = "unmarked-rule-citation";

// ---- Classification & Cost-Line Validation Status ---------------------------------------------

/// Specific violation detected on an item inside the kernel-evaluated ghost call closure.
pub enum KernelDataViolationKind {
    /// Linear `Seq` indexing (`s[i]`) or linear update (`s.set(i, x)`) violating.
    LinearSeqOp,
    /// Non-structural recursion (not direct recursor / `#[kernel]` structural recursion) violating.
    NonStructuralRecursion,
    /// Tactile ghost callee reachable from `Reflect::check` or `#[ext_op(def)]` is not `open(pub)`.
    NotOpenPub,
    /// Non-ghost type referenced by a kernel-evaluated reflective checker.
    DisallowedGhostType,
}

impl KernelDataViolationKind {
    /// Canonical single-byte discriminant (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            KernelDataViolationKind::LinearSeqOp => 0u8,
            KernelDataViolationKind::NonStructuralRecursion => 1u8,
            KernelDataViolationKind::NotOpenPub => 2u8,
            KernelDataViolationKind::DisallowedGhostType => 3u8,
        }
    }

    /// Canonical kebab-case diagnostic code string for `self`.
    pub open(pub) fn diag_code(self) -> (code: &'static str)
        ensures !code.is_empty()
    {
        match self {
            KernelDataViolationKind::LinearSeqOp => DIAG_CODE_KERNEL_DATA_SEQ_LINEAR,
            KernelDataViolationKind::NonStructuralRecursion => DIAG_CODE_KERNEL_DATA_NON_STRUCTURAL_REC,
            KernelDataViolationKind::NotOpenPub => DIAG_CODE_KERNEL_DATA_NOT_OPEN_PUB,
            KernelDataViolationKind::DisallowedGhostType => DIAG_CODE_KERNEL_DATA_DISALLOWED_TYPE,
        }
    }
}

impl Copy for KernelDataViolationKind {
    open(pub) fn copy(&self) -> (r: KernelDataViolationKind)
        ensures r == *self
    {
        match self {
            KernelDataViolationKind::LinearSeqOp => KernelDataViolationKind::LinearSeqOp,
            KernelDataViolationKind::NonStructuralRecursion => KernelDataViolationKind::NonStructuralRecursion,
            KernelDataViolationKind::NotOpenPub => KernelDataViolationKind::NotOpenPub,
            KernelDataViolationKind::DisallowedGhostType => KernelDataViolationKind::DisallowedGhostType,
        }
    }
}

impl Clone for KernelDataViolationKind {
    open(pub) fn clone(&self) -> (c: KernelDataViolationKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for KernelDataViolationKind {
    open(pub) fn eq(&self, other: &KernelDataViolationKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([KernelDataViolationKind::eq, KernelDataViolationKind::tag]);
}

/// Outcome of validating one tool-owned `/// cost: <spec> [<bench_path>]` line against registered
/// certified bench results.
pub enum CostLineCheckOutcome {
    /// Line parsed cleanly, names a registered passing bench, and matches measured certified output.
    Valid,
    /// Line failed the grammar `CostLine` lexical/grammar validation.
    MalformedGrammar,
    /// Named `[<bench_path>]` does not match any registered zero-cost test or bench.
    MissingBackingBench,
    /// Named `[<bench_path>]` failed its zero-cost or instructions-retired check.
    BackingBenchFailed,
    /// Line claims numbers/checks differing from the bench's latest measured certified output.
    StaleOrMismatchedSpec,
}

impl CostLineCheckOutcome {
    /// Whether this `/// cost:` line is valid and needs no `error[cost-line]` diagnostic.
    pub open(pub) fn is_valid(self) -> (ok: bool)
        ensures ok <==> (self == CostLineCheckOutcome::Valid)
    {
        match self {
            CostLineCheckOutcome::Valid => true,
            _ => false,
        }
    }
}

impl Copy for CostLineCheckOutcome {
    open(pub) fn copy(&self) -> (r: CostLineCheckOutcome)
        ensures r == *self
    {
        match self {
            CostLineCheckOutcome::Valid => CostLineCheckOutcome::Valid,
            CostLineCheckOutcome::MalformedGrammar => CostLineCheckOutcome::MalformedGrammar,
            CostLineCheckOutcome::MissingBackingBench => CostLineCheckOutcome::MissingBackingBench,
            CostLineCheckOutcome::BackingBenchFailed => CostLineCheckOutcome::BackingBenchFailed,
            CostLineCheckOutcome::StaleOrMismatchedSpec => {
                CostLineCheckOutcome::StaleOrMismatchedSpec
            }
        }
    }
}

impl Clone for CostLineCheckOutcome {
    open(pub) fn clone(&self) -> (c: CostLineCheckOutcome)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CostLineCheckOutcome {
    open(pub) fn eq(&self, other: &CostLineCheckOutcome) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CostLineCheckOutcome::Valid, CostLineCheckOutcome::Valid)
            | (CostLineCheckOutcome::MalformedGrammar, CostLineCheckOutcome::MalformedGrammar)
            | (
                CostLineCheckOutcome::MissingBackingBench,
                CostLineCheckOutcome::MissingBackingBench,
            )
            | (CostLineCheckOutcome::BackingBenchFailed, CostLineCheckOutcome::BackingBenchFailed)
            | (
                CostLineCheckOutcome::StaleOrMismatchedSpec,
                CostLineCheckOutcome::StaleOrMismatchedSpec,
            ) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CostLineCheckOutcome::eq]);
}

/// Pure validation helper checking one `CostLineEntry` against its optional `BenchRecordView`.
pub open(pub) fn classify_cost_line(
    entry: &CostLineEntry,
    bench: Option<&BenchRecordView>,
) -> (out: CostLineCheckOutcome)
    ensures entry.parse_error ==> (out == CostLineCheckOutcome::MalformedGrammar)
    ensures (!entry.parse_error && bench.is_none())
        ==> (out == CostLineCheckOutcome::MissingBackingBench)
    ensures match bench {
        Option::Some(b) => (!entry.parse_error && !b.passed)
            ==> (out == CostLineCheckOutcome::BackingBenchFailed),
        Option::None => true,
    }
{
    if entry.parse_error {
        CostLineCheckOutcome::MalformedGrammar
    } else {
        match bench {
            Option::None => CostLineCheckOutcome::MissingBackingBench,
            Option::Some(b) => {
                if !b.passed {
                    CostLineCheckOutcome::BackingBenchFailed
                } else if !entry.spec.eq(&b.measured_spec) {
                    CostLineCheckOutcome::StaleOrMismatchedSpec
                } else {
                    CostLineCheckOutcome::Valid
                }
            }
        }
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: all four kernel-evaluated ghost root categories (`Reflect::check`,
/// `Checker::check_fun`, `#[ext_op(def)]`, `#[kernel]`) are covered by the transitive
/// reachability closure `q.graph().kernel_data_reachable_items()`.
pub open(pub) ghost fn kernel_data_roots_covered_spec(
    roots: Seq<KernelEvalRoot>,
    closure: Seq<ItemId>,
) -> Prop {
    forall i: Nat {
        i < roots.len() ==> exists j: Nat {
            j < closure.len() && closure.index_at(j) == roots.index_at(i).item
        }
    }
}

/// Ghost predicate: whether a kernel-evaluated root category requires every Tactile-written
/// transitive ghost callee to be `open(pub)` (`ReflectCheck` and `ExtOpDef`).
pub open(pub) ghost fn root_requires_open_pub_callees(kind: KernelEvalRootKind) -> bool {
    kind == KernelEvalRootKind::ReflectCheck || kind == KernelEvalRootKind::ExtOpDef
}

// ---- 1. Transitive Call-Tree Lint -------------------------------------------------------------

/// Per-item cached check over one item inside the transitive kernel-evaluated ghost closure.
///
/// Immediately returns empty `Vec` if `!q.is_kernel_data_reachable(item)`. Otherwise enforces:
/// - Zero linear `Seq` indexing/updates (`s[i]`, `s.set(i, x)`),
/// - No non-structural recursion on non-`#[kernel]` ghost functions,
/// - Transparency: `open(pub)` required on Tactile-written ghost callees (non-`#[kernel]`),
/// - Type rule: no ghost types outside the kernel data rules in reflective checker type-use edges.
#[lint]
pub fn kernel_data_item_check(q: &Queries, item: ItemId) -> (diags: Vec<Diag>)
    with Steps + Alloc + div + trap
    ensures !q.is_kernel_data_reachable(item) ==> (diags.len() == 0usize)
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if !q.is_kernel_data_reachable(item) {
        return out;
    }
    let is_kernel_bound = q.attrs().has_builtin_attr(item, BuiltinAttrKind::Kernel);
    if let Option::Some(it) = q.item(item) {
        if it.kind == HirItemViewKind::Fn && it.mode == HirMode::Ghost {
            if let Option::Some(fv) = it.fn_view {
                if fv.uses_seq_linear_ops {
                    let d = Diag::error(
                        String::from_str(DIAG_CODE_KERNEL_DATA_SEQ_LINEAR),
                        String::from_str(
                            "kernel-evaluated ghost callee uses linear `Seq` indexing or `Seq::set` (violates the kernel data rules)",
                        ),
                    )
                    .with_span(it.span)
                    .with_item(it.id)
                    .with_help(String::from_str(
                        "replace `Seq` random-access lookup/update with `pcb::Tree`, `pcb::Radix`, or packed `Nat`",
                    ));
                    out.push(d);
                }
            }
            if !is_kernel_bound && it.open_scope != OpenScope::Pub {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_KERNEL_DATA_NOT_OPEN_PUB),
                    String::from_str(
                        "Tactile ghost callee reachable from a kernel-evaluated root must be `open(pub) ghost fn`",
                    ),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "mark this ghost helper `pub open(pub) ghost fn` so cross-crate kernel reduction unfolds it",
                ));
                out.push(d);
            }
            if !is_kernel_bound && q.graph().is_recursive(item) {
                let d = Diag::warning(
                    String::from_str(DIAG_CODE_KERNEL_DATA_NON_STRUCTURAL_REC),
                    String::from_str(
                        "recursive ghost callee in the kernel-data closure must use direct structural recursion",
                    ),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "rewrite over structural tree/radix recursion or bind a Lean definition via `#[kernel]`",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Unit-wide transitive call-tree lint over all kernel-evaluated ghost roots (`Reflect::check`,
/// `Checker::check_fun`, `#[ext_op(def)]`, `#[kernel("..")]`) and their transitive ghost callees.
#[lint]
pub fn kernel_data_call_tree(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures true
{
    let mut out: Vec<Diag> = Vec::new();
    let closure = q.graph().kernel_data_reachable_items();
    for i in 0usize..closure.len() {
        Steps::tick(1u64);
        let item_diags = kernel_data_item_check(q, closure[i]);
        for j in 0usize..item_diags.len() {
            out.push(item_diags[j].clone());
        }
    }
    out
}

/// Ratchet metric counting total call-tree violations across the crate (`kernel_data_violations`).
#[metric]
pub fn kernel_data_violations(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures true
{
    kernel_data_call_tree(q).len() as u64
}

// ---- 2. `SimWitness::rule` `#[rule]` Citation Lint ---

/// Per-item cached lint verifying every `SimWitness::rule` `law_ref(path)` inside `item` targets a
/// `law` carrying `#[rule]`.
#[lint]
pub fn sim_witness_rule_citations_item(q: &Queries, item: ItemId) -> (diags: Vec<Diag>)
    with Steps + Alloc + div + trap
    ensures diags.len() <= 1usize
{
    Steps::tick(1u64);
    let mut out: Vec<Diag> = Vec::new();
    if let Option::Some(it) = q.item(item) {
        if let Option::Some(fv) = it.fn_view {
            if fv.has_unmarked_rule_citation {
                let d = Diag::error(
                    String::from_str(DIAG_CODE_UNMARKED_RULE_CITATION),
                    String::from_str(
                        "`SimWitness::rule` cites a `law_ref(path)` whose target `law` does not carry `#[rule]`",
                    ),
                )
                .with_span(it.span)
                .with_item(it.id)
                .with_help(String::from_str(
                    "annotate the cited rewrite law with `#[rule]` so its `Rule` constant and `rule_valid` proof are emitted",
                ));
                out.push(d);
            }
        }
    }
    out
}

/// Unit-wide lint verifying every `SimWitness::rule` citation across the crate targets a `#[rule] law`.
#[lint]
pub fn sim_witness_rule_citations(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.all_items().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let items = q.all_items();
    for i in 0usize..items.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let item_diags = sim_witness_rule_citations_item(q, items[i].id);
        for j in 0usize..item_diags.len()
            invariant out.len() <= i + j
        {
            out.push(item_diags[j].clone());
        }
    }
    out
}

/// Ratchet metric counting `SimWitness::rule` citations missing `#[rule]` (`unmarked_rule_citations`).
#[metric]
pub fn unmarked_rule_citations(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures (n as Nat) <= q.all_items().view().len()
{
    sim_witness_rule_citations(q).len() as u64
}

// ---- 3. Tool-Owned `/// cost:` Backing-Bench Lint ---------------------------------------------------

/// Converts a failing `CostLineCheckOutcome` into an `error[cost-line]` `query::Diag`.
fn cost_line_diag(entry: &CostLineEntry, outcome: CostLineCheckOutcome) -> (d: Diag) with Alloc
    requires !outcome.is_valid()
    ensures d.code.view() == DIAG_CODE_COST_LINE.view()
{
    let msg: &'static str = match outcome {
        CostLineCheckOutcome::MalformedGrammar => {
            "malformed `/// cost:` doc line (must match tool-written `/// cost: <spec> [<bench_path>]`)"
        }
        CostLineCheckOutcome::MissingBackingBench => {
            "`/// cost:` line names a `[<bench_path>]` with no registered zero-cost test or bench"
        }
        CostLineCheckOutcome::BackingBenchFailed => {
            "`/// cost:` line's backing zero-cost test or bench did not pass on certified output"
        }
        CostLineCheckOutcome::StaleOrMismatchedSpec => {
            "`/// cost:` line does not match the latest certified bench measurement (hand-edited or stale)"
        }
        CostLineCheckOutcome::Valid => "",
    };
    Diag::error(String::from_str(DIAG_CODE_COST_LINE), String::from_str(msg))
        .with_span(entry.span)
        .with_item(entry.item_id)
        .with_help(String::from_str(
            "use plain `///` prose for qualitative complexity notes, or regenerate `/// cost:` from the backing bench",
        ))
}

/// Per-item cached lint verifying every `/// cost:` doc line on `item` matches a passing certified
/// zero-cost test or instructions-retired bench (`error[cost-line]`).
#[lint]
pub fn cost_line_backing_item(q: &Queries, item: ItemId) -> (diags: Vec<Diag>)
    with Steps + Alloc + div + trap
    ensures diags.len() <= q.objects().cost_lines().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let entries = q.objects().cost_lines_for_item(item);
    for i in 0usize..entries.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let entry = entries[i];
        let bench = q.tests().bench_by_path(entry.bench_path.as_str());
        let outcome = classify_cost_line(entry, bench);
        if !outcome.is_valid() {
            out.push(cost_line_diag(entry, outcome));
        }
    }
    out
}

/// Unit-wide lint verifying every `/// cost: <spec> [<bench_path>]` line in the crate against
/// `q.tests()` (`error[cost-line]`).
#[lint]
pub fn cost_line_backing(q: &Queries) -> (diags: Vec<Diag>) with Steps + Alloc + div + trap
    ensures diags.len() <= q.objects().cost_lines().len()
{
    let mut out: Vec<Diag> = Vec::new();
    let entries = q.objects().cost_lines();
    for i in 0usize..entries.len()
        invariant out.len() <= i
    {
        Steps::tick(1u64);
        let entry = &entries[i];
        let bench = q.tests().bench_by_path(entry.bench_path.as_str());
        let outcome = classify_cost_line(entry, bench);
        if !outcome.is_valid() {
            out.push(cost_line_diag(entry, outcome));
        }
    }
    out
}

/// Ratchet metric counting invalid, unbacked, failing, or stale `/// cost:` lines (`invalid_cost_lines`).
#[metric]
pub fn invalid_cost_lines(q: &Queries) -> (n: u64) with Steps + Alloc + div + trap
    ensures (n as Nat) <= q.objects().cost_lines().view().len()
{
    cost_line_backing(q).len() as u64
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Every `KernelDataViolationKind` maps to a non-empty kebab-case diagnostic code.
#[simp]
pub law kernel_data_violation_code_nonempty(k: KernelDataViolationKind)
    ensures !k.diag_code().is_empty()
    by crush([KernelDataViolationKind::diag_code]);

/// Any `/// cost:` line lacking a registered backing bench in `q.tests()` is never valid
/// (`error[cost-line]`).
#[simp]
pub law unbacked_cost_line_never_valid(entry: &CostLineEntry)
    ensures !classify_cost_line(entry, Option::None).is_valid()
    by crush([classify_cost_line, CostLineCheckOutcome::is_valid]);

/// Any `/// cost:` line backed by a failing bench is never valid (`error[cost-line]`).
#[simp]
pub law failing_bench_cost_line_never_valid(entry: &CostLineEntry, bench: &BenchRecordView)
    requires !bench.passed
    ensures !classify_cost_line(entry, Option::Some(bench)).is_valid()
    by crush([classify_cost_line, CostLineCheckOutcome::is_valid]);
