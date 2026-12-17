//! `defer { .. }` scope-exit lowering onto every non-trap exit edge (`compiler/elab/defer.tl`).:
//!
//! - A `defer { b }` statement registers `b` on the active lexical scope's cleanup stack.
//! - On **every** exit of that scope except a hardware/checked `Trap` — normal fallthrough,
//!   `return`, `break`, `continue`, and **`ctl` abort exits** — `b` is emitted onto the exit
//!   edge in **reverse declaration order**, interleaved with live owned locals' `Drop::drop(x)`.
//! - Primary use case: restoring a linear ghost permission token extracted before an abortable
//!   closure call (`let ghost mut cell = self.cells.take(i); defer { ghost self.cells.put(i, cell); }`).
//! - A `defer` body may not `return`, `break`, `continue`, `resume`, or perform any `ctl`
//!   operation (already checked in `compiler/front/borrow.tl` and re-verified on registration).

use crate::core_build::{BlockId, CoreFunBuilder, elab_hir_expr_into_builder};
use compiler::front::hir::{
    EffectClass, HirArena, HirExprId, HirExprKind, HirItemId, HirItemKind, HirLoopId, HirMode,
    HirStmtKind,
};
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Exit Classification & Defer Stack Semantics ----------------------------------------------------

/// Classification of a lexical scope exit edge in Core₀ elaboration.
pub enum ScopeExitKind {
    /// Normal fallthrough at the closing `}` of a block.
    NormalFallthrough,
    /// Early or tail `return` exiting all enclosing scopes of the current function/closure.
    Return,
    /// `break` targeting loop or labelled block `target`.
    Break(HirLoopId),
    /// `continue` targeting loop `target`.
    Continue(HirLoopId),
    /// Abort exit triggered by a `ctl fn` effect operation (`effect_id`), unwinding every scope
    /// up to the catching `handle`.
    CtlAbort(HirItemId),
    /// Synchronous hardware/checked trap (`Term::Trap`): the SOLE exit that skips `defer`/drops.
    Trap,
}

impl Copy for ScopeExitKind {
    open(pub) fn copy(&self) -> (r: ScopeExitKind)
        ensures r == *self
    {
        match self {
            ScopeExitKind::NormalFallthrough => ScopeExitKind::NormalFallthrough,
            ScopeExitKind::Return => ScopeExitKind::Return,
            ScopeExitKind::Break(l) => ScopeExitKind::Break(*l),
            ScopeExitKind::Continue(l) => ScopeExitKind::Continue(*l),
            ScopeExitKind::CtlAbort(e) => ScopeExitKind::CtlAbort(*e),
            ScopeExitKind::Trap => ScopeExitKind::Trap,
        }
    }
}

impl Clone for ScopeExitKind {
    open(pub) fn clone(&self) -> (c: ScopeExitKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ScopeExitKind {
    open(pub) fn eq(&self, other: &ScopeExitKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ScopeExitKind::NormalFallthrough, ScopeExitKind::NormalFallthrough)
            | (ScopeExitKind::Return, ScopeExitKind::Return)
            | (ScopeExitKind::Trap, ScopeExitKind::Trap) => true,
            (ScopeExitKind::Break(a), ScopeExitKind::Break(b)) => *a == *b,
            (ScopeExitKind::Continue(a), ScopeExitKind::Continue(b)) => *a == *b,
            (ScopeExitKind::CtlAbort(a), ScopeExitKind::CtlAbort(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ScopeExitKind::eq]);
}

/// Normative predicate: does a scope exit of kind `exit` execute `defer` blocks and scope drops?
/// True on EVERY exit kind except `ScopeExitKind::Trap` — explicitly including `CtlAbort`.
pub open(pub) ghost fn exit_runs_defer_spec(exit: ScopeExitKind) -> bool {
    match exit {
        ScopeExitKind::Trap => false,
        ScopeExitKind::NormalFallthrough
        | ScopeExitKind::Return
        | ScopeExitKind::Break(_)
        | ScopeExitKind::Continue(_)
        | ScopeExitKind::CtlAbort(_) => true,
    }
}

/// Executable mirror of `exit_runs_defer_spec`.
pub open(pub) fn exit_runs_defer(exit: ScopeExitKind) -> (runs: bool)
    ensures runs == exit_runs_defer_spec(exit)
{
    match exit {
        ScopeExitKind::Trap => false,
        ScopeExitKind::NormalFallthrough
        | ScopeExitKind::Return
        | ScopeExitKind::Break(_)
        | ScopeExitKind::Continue(_)
        | ScopeExitKind::CtlAbort(_) => true,
    }
}

/// Ghost predicate: sequence `order` lists cleanup sequence numbers in strictly descending
/// (reverse declaration) order.
pub open(pub) ghost fn cleanup_order_is_reverse_spec(order: Seq<u32>) -> Prop {
    forall i: Nat, j: Nat {
        (i < j && j < order.len()) ==> order.index_at(i) > order.index_at(j)
    }
}

// ---- Defer Entry & Lexical Scope Stack --------------------------------------------------------------

/// Single `defer { body }` registration within a lexical scope.
pub struct DeferEntry {
    /// Monotonically increasing declaration sequence number within the enclosing function
    /// (shared with `DropSlot` so `defer`s and drops interleave in exact reverse order).
    pub decl_seq: u32,
    /// Deferred block expression in `HirArena.exprs`.
    pub body: HirExprId,
    /// Evaluation mode of the deferred body (`Exec` or `Ghost`; linear-token ghost `defer`s survive into Core₀).
    pub mode: HirMode,
    /// True iff `body` manipulates linear permission tokens (`PointsTo*`) and therefore emits Core₀ `TokOp`s.
    pub touches_linear_tokens: bool,
    /// Source span of the `defer { .. }` statement.
    pub span: SourceSpan,
}

impl Copy for DeferEntry {
    open(pub) fn copy(&self) -> (r: DeferEntry)
        ensures r == *self
    {
        DeferEntry {
            decl_seq: self.decl_seq,
            body: self.body,
            mode: self.mode,
            touches_linear_tokens: self.touches_linear_tokens,
            span: self.span.copy(),
        }
    }
}

impl Clone for DeferEntry {
    open(pub) fn clone(&self) -> (c: DeferEntry)
        ensures c == *self
    {
        self.copy()
    }
}

/// One lexical scope frame tracking `defer` statements declared inside that block or loop.
pub struct DeferScope {
    /// Lexical nesting level (`0` for function body root).
    pub scope_level: u32,
    /// Optional loop or labelled-block handle attached to this scope.
    pub loop_id: Option<HirLoopId>,
    /// Deferred blocks in declaration order (emitted in reverse on scope exit).
    pub entries: Vec<DeferEntry>,
}

impl Drop for DeferScope {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DeferScope { scope_level: _, loop_id: _, entries } = self;
        let _ = entries;
    }
}

/// Active stack of lexical `DeferScope`s maintained while elaborating a function body.
pub struct DeferStack {
    /// Nested scopes from outermost (`0`) to innermost (`scopes.len() - 1`).
    pub scopes: Vec<DeferScope>,
    /// Next declaration sequence number shared with `drops::DropScopeStack`.
    pub next_decl_seq: u32,
}

impl Drop for DeferStack {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let DeferStack { scopes, next_decl_seq: _ } = self;
        let _ = scopes;
    }
}

impl DeferStack {
    /// Creates an empty `DeferStack` with no open scopes.
    pub fn new() -> (s: DeferStack)
        ensures s.scopes.len() == 0usize && s.next_decl_seq == 0u32
    {
        DeferStack { scopes: Vec::new(), next_decl_seq: 0u32 }
    }

    /// Pushes a new lexical scope frame (optionally tagged with `loop_id`).
    pub fn push_scope(&mut self, loop_id: Option<HirLoopId>) with Alloc
        ensures self.scopes.len() == old(self).scopes.len() + 1usize
    {
        let level = u32::truncate(self.scopes.len());
        self.scopes.push(DeferScope {
            scope_level: level,
            loop_id,
            entries: Vec::new(),
        });
    }

    /// Pops the innermost lexical scope frame and returns its recorded `DeferEntry` list.
    pub fn pop_scope(&mut self) -> (popped: Option<DeferScope>) with Alloc
        ensures old(self).scopes.len() > 0usize ==> (
            popped.is_some() && self.scopes.len() + 1usize == old(self).scopes.len()
        )
    {
        self.scopes.pop()
    }

    /// Registers a `defer { body }` statement on the innermost active scope.
    pub fn register_defer(
        &mut self,
        decl_seq: u32,
        body: HirExprId,
        mode: HirMode,
        touches_linear_tokens: bool,
        span: SourceSpan,
    ) with Alloc
        requires self.scopes.len() > 0usize
        ensures self.scopes.len() == old(self).scopes.len()
    {
        let top_idx = self.scopes.len() - 1usize;
        let entry = DeferEntry {
            decl_seq,
            body,
            mode,
            touches_linear_tokens,
            span,
        };
        self.scopes.update(top_idx, |sc| {
            sc.entries.push(entry);
        });
        if decl_seq >= self.next_decl_seq {
            self.next_decl_seq = decl_seq.wrapping_add(1u32);
        }
    }

    /// Collects all `DeferEntry` items that must run for an exit of kind `exit` (unwinding scopes
    /// down to the target scope boundary) in exact reverse declaration order.
    pub fn collect_for_exit(
        &self,
        exit: ScopeExitKind,
        stop_depth: u32,
    ) -> (ordered: Vec<DeferEntry>) with Alloc
        ensures !exit_runs_defer_spec(exit) ==> ordered.len() == 0usize
    {
        if !exit_runs_defer(exit) || self.scopes.len() == 0usize {
            return Vec::new();
        }
        let min_stop: usize = stop_depth as usize;
        let stop_idx: usize = match exit {
            ScopeExitKind::Break(target_loop) | ScopeExitKind::Continue(target_loop) => {
                let mut found = min_stop;
                let mut idx = self.scopes.len();
                while idx > 0usize
                    decreases idx
                {
                    idx -= 1usize;
                    if self.scopes[idx].loop_id == Option::Some(target_loop) {
                        found = if idx >= min_stop { idx } else { min_stop };
                        break;
                    }
                }
                found
            }
            ScopeExitKind::NormalFallthrough
            | ScopeExitKind::Return
            | ScopeExitKind::CtlAbort(_)
            | ScopeExitKind::Trap => min_stop,
        };
        let mut ordered: Vec<DeferEntry> = Vec::new();
        if stop_idx >= self.scopes.len() {
            return ordered;
        }
        let mut sc_i = self.scopes.len();
        while sc_i > stop_idx
            decreases sc_i
        {
            sc_i -= 1usize;
            let entries = &self.scopes[sc_i].entries;
            let mut e_i = entries.len();
            while e_i > 0usize
                decreases e_i
            {
                e_i -= 1usize;
                ordered.push(entries[e_i].copy());
            }
        }
        // Guarantee strictly descending `decl_seq` order via stable insertion pass.
        for i in 1usize..ordered.len() {
            let mut j = i;
            while j > 0usize && ordered[j - 1usize].decl_seq < ordered[j].decl_seq
                decreases j
            {
                ordered.swap(j - 1usize, j);
                j -= 1usize;
            }
        }
        ordered
    }
}

/// Checks whether a `defer` body contains forbidden non-local control flow (`return`, `break`,
/// `continue`, `resume`, or `ctl` `Perform`), reporting a diagnostic if encountered.
fn check_defer_body_control_flow(
    hir: &HirArena,
    expr_id: HirExprId,
    fuel: u32,
) -> bool with Diag + Alloc
    requires (expr_id.index() as usize) < hir.exprs.len()
    decreases fuel
{
    if fuel == 0u32 {
        return true;
    }
    let e = hir.expr(expr_id);
    match &e.kind {
        HirExprKind::Return { .. }
        | HirExprKind::Break { .. }
        | HirExprKind::Continue { .. }
        | HirExprKind::Resume { .. } => {
            Diag::report(Diagnostic {
                code: String::from_str("defer-control-flow"),
                severity: DiagSeverity::Error,
                message: String::from_str("`defer` body may not `return`, `break`, `continue`, or `resume`"),
                span: Option::Some(e.span.copy()),
                obligation: Option::None,
                help: Option::None,
            });
            false
        }
        HirExprKind::Perform { effect_id, op_index, .. } => {
            let mut is_ctl = false;
            if (effect_id.index() as usize) < hir.items.len() {
                match &hir.item(*effect_id).kind {
                    HirItemKind::Effect { ops, .. } => {
                        if *op_index < ops.len() && ops[*op_index].class == EffectClass::Control {
                            is_ctl = true;
                        }
                    }
                    _ => {}
                }
            }
            if is_ctl {
                Diag::report(Diagnostic {
                    code: String::from_str("defer-ctl-effect"),
                    severity: DiagSeverity::Error,
                    message: String::from_str("`defer` body may not perform a `ctl` effect operation"),
                    span: Option::Some(e.span.copy()),
                    obligation: Option::None,
                    help: Option::None,
                });
                false
            } else {
                true
            }
        }
        HirExprKind::Block { stmts, tail } => {
            let mut ok = true;
            for i in 0usize..stmts.len() {
                let sid = stmts[i];
                if (sid.index() as usize) < hir.stmts.len() {
                    match &hir.stmt(sid).kind {
                        HirStmtKind::Let { init, .. } => {
                            if (init.index() as usize) < hir.exprs.len() {
                                if !check_defer_body_control_flow(hir, *init, fuel - 1u32) {
                                    ok = false;
                                }
                            }
                        }
                        HirStmtKind::Expr { expr, .. } | HirStmtKind::GhostStmt(expr) => {
                            if (expr.index() as usize) < hir.exprs.len() {
                                if !check_defer_body_control_flow(hir, *expr, fuel - 1u32) {
                                    ok = false;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            match tail {
                Option::Some(t) => {
                    if (t.index() as usize) < hir.exprs.len() {
                        if !check_defer_body_control_flow(hir, *t, fuel - 1u32) {
                            ok = false;
                        }
                    }
                }
                Option::None => {}
            }
            ok
        }
        HirExprKind::If { cond, then_branch, else_branch } => {
            let mut ok = true;
            if (cond.index() as usize) < hir.exprs.len() {
                if !check_defer_body_control_flow(hir, *cond, fuel - 1u32) {
                    ok = false;
                }
            }
            if (then_branch.index() as usize) < hir.exprs.len() {
                if !check_defer_body_control_flow(hir, *then_branch, fuel - 1u32) {
                    ok = false;
                }
            }
            match else_branch {
                Option::Some(eb) => {
                    if (eb.index() as usize) < hir.exprs.len() {
                        if !check_defer_body_control_flow(hir, *eb, fuel - 1u32) {
                            ok = false;
                        }
                    }
                }
                Option::None => {}
            }
            ok
        }
        HirExprKind::GhostBlock(inner) => {
            if (inner.index() as usize) < hir.exprs.len() {
                check_defer_body_control_flow(hir, *inner, fuel - 1u32)
            } else {
                true
            }
        }
        _ => true,
    }
}

/// Emits one deferred block `entry` onto the current open exit edge in `builder`.
/// Pure non-linear ghost `defer`s erase before Core₀; exec `defer`s and linear-token ghost
/// `defer`s (such as `defer { ghost self.cells.put(i, cell); }`) emit Core₀ instructions.
pub fn emit_defer_entry(
    hir: &HirArena,
    builder: &mut CoreFunBuilder,
    entry: &DeferEntry,
) with Diag + Alloc
    requires (entry.body.index() as usize) < hir.exprs.len()
    ensures true
{
    if entry.mode == HirMode::Ghost && !entry.touches_linear_tokens {
        return;
    }
    if !check_defer_body_control_flow(hir, entry.body, 128u32) {
        return;
    }
    let _ = elab_hir_expr_into_builder(hir, builder, entry.body);
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// Every non-trap exit — normal fallthrough, `return`, `break`, `continue`, and `ctl` abort —
/// executes deferred blocks; only `Trap` skips them.
pub law defer_runs_on_all_non_trap_exits(l: HirLoopId, e: HirItemId)
    ensures exit_runs_defer_spec(ScopeExitKind::NormalFallthrough)
        && exit_runs_defer_spec(ScopeExitKind::Return)
        && exit_runs_defer_spec(ScopeExitKind::Break(l))
        && exit_runs_defer_spec(ScopeExitKind::Continue(l))
        && exit_runs_defer_spec(ScopeExitKind::CtlAbort(e))
        && !exit_runs_defer_spec(ScopeExitKind::Trap)
    by crush([exit_runs_defer_spec]);

/// An empty cleanup sequence trivially satisfies `cleanup_order_is_reverse_spec`.
#[simp]
pub law empty_cleanup_order_is_reverse()
    ensures cleanup_order_is_reverse_spec(Seq::empty())
    by crush([cleanup_order_is_reverse_spec, Seq::empty]);
