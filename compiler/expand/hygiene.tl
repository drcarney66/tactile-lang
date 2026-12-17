//! Per-call hygiene scopes, syntax contexts, and capture-free identifier resolution
//! (`compiler/expand/hygiene.tl`).
//!
//! Implements the hygiene discipline:
//! - **One expander or `comptime` call is one hygiene scope:** every `quote { .. }`, `quote expr(..)`,
//!   `quote type(..)`, `quote arm(..)`, and `quote pat(..)` evaluated inside one `#[attribute(..)]`,
//!   `#[derive(..)]`, or `comptime f(args);` invocation shares the same fresh `HirHygieneMark`, so
//!   names introduced across separate quotes of the same call resolve together (for example `other`
//!   in `derive_eq`'s `quote expr($e && self.$m == other.$m)` and `quote { impl .. { open fn eq(&self,
//!   other: &Self) .. } }`).
//! - **No capture of caller names:** expander-introduced identifiers carry the call's fresh
//!   `HirHygieneMark` and never bind or collide with hand-written caller identifiers
//!   (`HirHygieneMark::ROOT`) or identifiers from any other expansion call.
//! - **Spliced caller fragments keep their original context:** `$ty`, `$g`, `$w`, `$m`, `$e`
//!   spliced from `DeclInfo` or caller arguments retain their original `SyntaxContext` rather than
//!   receiving the expander's fresh mark.

use compiler::front::hir::{HirHygieneMark, HirItemId, HirModId};
use door::types::SourceSpan;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use tactics_api::attrs::simp;
use term::names::Name;

// ---- Per-Call Hygiene Scope & Syntax Context --------------------------------------------------------

/// Metadata for a single expander (`#[attribute(..)]`, `#[derive(..)]`) or `comptime f(args);` call scope.
pub struct HygieneScope {
    /// Unique non-zero hygiene mark allocated for this single call.
    pub mark: HirHygieneMark,
    /// Enclosing scope mark (`HirHygieneMark::ROOT` for top-level source invocations).
    pub parent: HirHygieneMark,
    /// Expander or `comptime` callee item that created this scope.
    pub expander_item: HirItemId,
    /// Defining module of `expander_item` (for resolving expander-side item paths).
    pub def_mod: HirModId,
    /// Call site span in the target crate (for diagnostics and `tlc show --desugar`).
    pub call_site: SourceSpan,
}

impl Copy for HygieneScope {
    open(pub) fn copy(&self) -> (r: HygieneScope) ensures r == *self {
        HygieneScope {
            mark: self.mark,
            parent: self.parent,
            expander_item: self.expander_item,
            def_mod: self.def_mod,
            call_site: self.call_site.copy(),
        }
    }
}
impl Clone for HygieneScope { open(pub) fn clone(&self) -> (c: HygieneScope) ensures c == *self { self.copy() } }

/// Ordered chain of hygiene marks attached to an identifier (`empty` denotes hand-written source).
pub struct SyntaxContext {
    pub marks: Vec<HirHygieneMark>,
}

impl Drop for SyntaxContext {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SyntaxContext { marks } = self;
        let _ = marks;
    }
}

impl Clone for SyntaxContext {
    effect E = Alloc;
    fn clone(&self) -> (c: SyntaxContext) with Alloc
        ensures c.marks.view() == self.marks.view()
    {
        let mut marks: Vec<HirHygieneMark> = Vec::with_capacity(self.marks.len());
        for i in 0usize..self.marks.len()
            invariant marks.len() == i
            invariant marks.view() == self.marks.view().subrange(0, i as Nat)
        {
            marks.push(self.marks[i]);
        }
        SyntaxContext { marks }
    }
}

impl Eq for SyntaxContext {
    fn eq(&self, other: &SyntaxContext) -> (b: bool)
        ensures b <==> (self.marks.view() == other.marks.view())
    {
        if self.marks.len() != other.marks.len() {
            return false;
        }
        for i in 0usize..self.marks.len()
            invariant forall j in 0usize..i { self.marks[j] == other.marks[j] }
        {
            if self.marks[i] != other.marks[i] {
                return false;
            }
        }
        true
    }
    law eq_spec(a, b) by crush([SyntaxContext::eq::ensures(&a, &b)]);
}

impl View for SyntaxContext {
    ghost type V = Seq<HirHygieneMark>;

    open(pub) ghost fn view(&self) -> Seq<HirHygieneMark> {
        self.marks.view()
    }
}

impl SyntaxContext {
    /// Root syntax context for hand-written source identifiers (zero expansion marks).
    pub fn root() -> (c: SyntaxContext) with Alloc
        ensures c.view().len() == 0
    {
        SyntaxContext { marks: Vec::new() }
    }

    /// Topmost hygiene mark, or `HirHygieneMark::ROOT` when `self` is the root context.
    pub fn top_mark(&self) -> (m: HirHygieneMark)
        ensures (self.view().len() == 0) ==> (m == HirHygieneMark::ROOT)
    {
        if self.marks.len() == 0usize {
            HirHygieneMark::ROOT
        } else {
            self.marks[self.marks.len() - 1usize]
        }
    }

    /// Applies `mark` if it is non-root and not already the topmost mark of `self` (idempotent
    /// across multiple quotes evaluated within the same expander call).
    pub fn apply_call_mark(&self, mark: HirHygieneMark) -> (out: SyntaxContext) with Alloc
        ensures (mark == HirHygieneMark::ROOT) ==> (out.view() == self.view())
    {
        let mut out = self.clone();
        if mark != HirHygieneMark::ROOT && out.top_mark() != mark {
            out.marks.push(mark);
        }
        out
    }

    /// Whether `self` is the root syntax context (zero expansion marks).
    pub open(pub) fn is_root(&self) -> (r: bool)
        ensures r <==> (self.view().len() == 0)
    {
        self.marks.len() == 0usize
    }

    /// Checks whether `mark` appears anywhere in `self.marks`.
    pub fn contains_mark(&self, mark: HirHygieneMark) -> (found: bool)
        ensures true
    {
        for i in 0usize..self.marks.len() {
            if self.marks[i] == mark {
                return true;
            }
        }
        false
    }
}

/// Identifier paired with its `SyntaxContext` and original source span.
pub struct IdentWithHygiene {
    pub name: Name,
    pub ctxt: SyntaxContext,
    pub span: SourceSpan,
}

impl Drop for IdentWithHygiene {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let IdentWithHygiene { name, ctxt, span: _ } = self;
        let _ = (name, ctxt);
    }
}

/// Ghost binding-equivalence predicate: two identifiers resolve to the same local binding iff
/// their structured names and syntax contexts agree.
pub open(pub) ghost fn idents_bind_same_spec(
    name_a: Name,
    ctxt_a: Seq<HirHygieneMark>,
    name_b: Name,
    ctxt_b: Seq<HirHygieneMark>,
) -> Prop {
    name_a == name_b && ctxt_a == ctxt_b
}

/// Pure mark-level check: two single-scope marks `a` and `b` share the same binding scope iff equal.
pub open(pub) fn marks_share_scope(a: HirHygieneMark, b: HirHygieneMark) -> (same: bool)
    ensures same <==> (a == b)
{
    a == b
}

/// Checks whether two `IdentWithHygiene` occurrences refer to the same lexical binding.
pub fn idents_bind_same(a: &IdentWithHygiene, b: &IdentWithHygiene) -> (same: bool)
    ensures same <==> idents_bind_same_spec(a.name, a.ctxt.view(), b.name, b.ctxt.view())
{
    a.name == b.name && a.ctxt == b.ctxt
}

// ---- `HygieneTable` (Crate-Wide Per-Call Scope Registry) --------------------------------------------

/// Monotonic table allocating one unique `HirHygieneMark` per expander or `comptime` call.
pub struct HygieneTable {
    /// Registered expansion scopes; slot `i` has `scopes[i].mark == HirHygieneMark((i + 1) as u32)`.
    pub scopes: Vec<HygieneScope>,
}

impl Drop for HygieneTable {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HygieneTable { scopes } = self;
        let _ = scopes;
    }
}

impl HygieneTable {
    /// Creates an empty `HygieneTable` (hand-written source implicitly uses `HirHygieneMark::ROOT`).
    pub fn new() -> (t: HygieneTable) with Alloc
        ensures t.scopes.len() == 0usize
    {
        HygieneTable { scopes: Vec::new() }
    }

    /// Allocates one fresh non-root `HirHygieneMark` for an expander or `comptime` call.
    pub fn enter_call_scope(
        &mut self,
        parent: HirHygieneMark,
        expander_item: HirItemId,
        def_mod: HirModId,
        call_site: SourceSpan,
    ) -> (mark: HirHygieneMark) with Alloc
        ensures self.scopes.len() == old(self).scopes.len() + 1usize
            && mark != HirHygieneMark::ROOT
            && (mark.index() as usize) == self.scopes.len()
    {
        let next_idx = self.scopes.len() + 1usize;
        let mark = HirHygieneMark(u32::truncate(next_idx));
        self.scopes.push(HygieneScope {
            mark,
            parent,
            expander_item,
            def_mod,
            call_site,
        });
        mark
    }

    /// Looks up the `HygieneScope` metadata for a non-root `mark` (`Option::None` for `ROOT`).
    pub fn scope_of(&self, mark: HirHygieneMark) -> (s: Option<HygieneScope>)
        ensures (mark == HirHygieneMark::ROOT) ==> s.is_none()
    {
        if mark == HirHygieneMark::ROOT {
            Option::None
        } else {
            let idx = (mark.index() as usize) - 1usize;
            if idx < self.scopes.len() {
                Option::Some(self.scopes[idx])
            } else {
                Option::None
            }
        }
    }

    /// Returns the defining module of the expander that created `mark` (`Option::None` for `ROOT`).
    pub fn def_mod_of(&self, mark: HirHygieneMark) -> (m: Option<HirModId>)
        ensures (mark == HirHygieneMark::ROOT) ==> m.is_none()
    {
        match self.scope_of(mark) {
            Option::Some(scope) => Option::Some(scope.def_mod),
            Option::None => Option::None,
        }
    }

    /// Checks whether `ancestor` encloses `descendant` along the `HygieneScope.parent` chain
    /// (`HirHygieneMark::ROOT` encloses every scope; every mark encloses itself).
    pub fn is_ancestor_mark(&self, ancestor: HirHygieneMark, descendant: HirHygieneMark) -> (ok: bool)
        ensures (ancestor == descendant || ancestor == HirHygieneMark::ROOT) ==> ok
    {
        if ancestor == descendant || ancestor == HirHygieneMark::ROOT {
            return true;
        }
        let mut cur = descendant;
        let mut fuel = self.scopes.len();
        while fuel > 0usize
            decreases fuel
        {
            fuel -= 1usize;
            match self.scope_of(cur) {
                Option::Some(scope) => {
                    if scope.parent == ancestor {
                        return true;
                    }
                    if scope.parent == HirHygieneMark::ROOT || scope.parent == cur {
                        return false;
                    }
                    cur = scope.parent;
                }
                Option::None => return false,
            }
        }
        false
    }

    /// Stamps an identifier introduced directly inside a `quote` template with the active call's
    /// `call_mark` so separate quotes in the same call share one binding scope.
    pub fn stamp_quote_ident(
        &self,
        ident: &IdentWithHygiene,
        call_mark: HirHygieneMark,
    ) -> (stamped: IdentWithHygiene) with Alloc
        ensures stamped.span == ident.span
    {
        let _ = self;
        IdentWithHygiene {
            name: ident.name.clone(),
            ctxt: ident.ctxt.apply_call_mark(call_mark),
            span: ident.span.copy(),
        }
    }

    /// Preserves an identifier coming from a spliced caller/reflected fragment (`$ty`, `$m`, `$e`),
    /// leaving its original `SyntaxContext` untouched so caller names resolve in caller scope.
    pub fn preserve_spliced_ident(
        &self,
        ident: &IdentWithHygiene,
    ) -> (preserved: IdentWithHygiene) with Alloc
        ensures preserved.ctxt.view() == ident.ctxt.view() && preserved.span == ident.span
    {
        let _ = self;
        IdentWithHygiene {
            name: ident.name.clone(),
            ctxt: ident.ctxt.clone(),
            span: ident.span.copy(),
        }
    }

    /// Produces a capture-avoiding renamed structured `Name` by appending each non-root mark in
    /// `ident.ctxt` as a disjoint numeric component (`NameComponent::Num`, never colliding with
    /// string identifier components). Hand-written `ROOT` identifiers keep their exact `Name`.
    pub fn mangle_hygienic_name(&self, ident: &IdentWithHygiene) -> (renamed: Name) with Alloc
        ensures (ident.ctxt.view().len() == 0) ==> (renamed.view() == ident.name.view())
    {
        let _ = self;
        let mut renamed = ident.name.clone();
        for i in 0usize..ident.ctxt.marks.len() {
            renamed.push_num(ident.ctxt.marks[i].index() as u64);
        }
        renamed
    }

    /// Capture-avoiding lexical lookup: scans `bindings` from innermost to outermost and returns
    /// the index of the first binding sharing both `query.name` and `query.ctxt`.
    pub fn resolve_lexical(
        &self,
        query: &IdentWithHygiene,
        bindings: &[IdentWithHygiene],
    ) -> (found: Option<usize>)
        ensures match found {
            Option::Some(idx) => {
                idx < bindings.len()
                    && idents_bind_same_spec(
                        query.name,
                        query.ctxt.view(),
                        bindings[idx].name,
                        bindings[idx].ctxt.view(),
                    )
            }
            Option::None => true,
        }
    {
        let _ = self;
        let mut i = bindings.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if idents_bind_same(query, &bindings[i]) {
                return Option::Some(i);
            }
        }
        Option::None
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Two identifiers introduced across separate quotes of the same call (same `mark`) resolve together.
#[simp]
pub law same_call_quotes_share_scope(m: HirHygieneMark)
    ensures marks_share_scope(m, m)
    by crush([marks_share_scope]);

/// Any non-root expander call scope is strictly disjoint from hand-written source (`ROOT`),
/// preventing expander-introduced locals from capturing caller names.
pub law expander_mark_never_captures_root(m: HirHygieneMark)
    requires m != HirHygieneMark::ROOT
    ensures !marks_share_scope(m, HirHygieneMark::ROOT)
    by crush([marks_share_scope]);

/// Distinct expander calls carry distinct marks and never capture each other's locals.
pub law distinct_calls_do_not_capture(m1: HirHygieneMark, m2: HirHygieneMark)
    requires m1 != m2
    ensures !marks_share_scope(m1, m2)
    by crush([marks_share_scope]);
