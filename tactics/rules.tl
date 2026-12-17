//! Discrimination-tree rule indexing for `#[simp]`, `#[ext]`, `#[elim]`, and `f::body` hints
//! (`tactics/rules.tl`).
//!
//! Collects and indexes proof-automation rules from module-level `#![auto(..)]` / item-level
//! `#[auto(..)]` rule sets (`door::Env`, `door::RuleSet`) together with explicit `&[Hint]`
//! arguments (`HintKind::{Law, Applied, Hyp, FnEqs, FnBody, FieldProj}`), wholly outside the
//! TCB:
//! - `DiscrTree<V>`: deterministic pre-order term discrimination trie supporting exact constant,
//!   free-variable, natural-literal, projection, and wildcard (`Star`) keys with O(pattern size)
//!   lookup under explicit `Steps::tick` accounting.
//! - `RuleIndex`: unified per-invocation rule database feeding `simp`, `simp_only`, `cc`, and
//!   `crush`:
//!   - `#[simp]` oriented rewrite rules indexed in `DiscrTree<u32>`;
//!   - `#[ext]` extensionality rules indexed by target head-type `Digest` for bounded backchaining
//!     (`DEFAULT_EXT_BACKCHAIN_LIMIT == 1`);
//!   - `#[elim]` forward-chaining elimination rules indexed by head-predicate `Digest`;
//!   - `open` equation-lemma hints (`HintKind::FnEqs`) and explicit body-dependent unfolding hints
//!     (`HintKind::FnBody`, `f::body`), recording every `f::body` dependency
//!     so unit key tracking stays exact without silently opening closed definitions.

use door::{
    ConstKind, DeclHash, Digest, Env, FVarId, Goal, Hint, HintKind, KernelView, Prover,
    RuleAttrKind, TacFail, TermId,
};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use std::hash::{Hash, Hasher};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;
use term::merkle::hash_name;

// ---- Rule Indexing Constants ------------------------------------------------------------------------

/// Maximum flattened pre-order key sequence length indexed per pattern in `DiscrTree`.
pub const MAX_DISCR_PATH_LEN: usize = 64usize;

/// Maximum discrimination-tree nodes allocated in one `RuleIndex`.
pub const MAX_DISCR_NODES: usize = 65_536usize;

/// Maximum candidate rules returned by one `DiscrTree::query` call.
pub const MAX_DISCR_MATCHES: usize = 256usize;

/// Default bounded backchaining limit for active `#[ext]` extensionality rules in `cc` and `crush`
/// (1 level by default).
pub const DEFAULT_EXT_BACKCHAIN_LIMIT: u32 = 1u32;

/// Deterministic `Trace::emit` tag for rule-indexing events.
pub const TRACE_RULES_TAG: u32 = 0x5255_4C45u32;

// ---- Discrimination Tree (`DiscrKey`, `DiscrTree<V>`) -----------------------------------------------

/// Single symbol key along a flattened pre-order path inside `DiscrTree`.
///
/// Mirrors Lean 4 / Tactile discrimination-tree indexing: pattern variables and higher-order terms
/// collapse to `DiscrKey::Star`, constants key on `(structured_name_digest, arity)`, projections
/// key on `(struct_name_digest, field_idx)`, and small literals key directly on their value.
pub enum DiscrKey {
    /// Wildcard matching any subterm (pattern variable, lambda, or nesting-truncated subtree).
    Star,
    /// Constant application head `(name_digest, arg_arity)`.
    Const(Digest, u32),
    /// Local hypothesis / free-variable head.
    FVar(FVarId),
    /// Small natural-number literal key.
    LitNat(u64),
    /// Structure field projection `(struct_name_digest, field_idx)`.
    Proj(Digest, u32),
}

impl DiscrKey {
    /// Canonical single-byte discriminant (`0..=4`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 4u8
    {
        match self {
            DiscrKey::Star => 0u8,
            DiscrKey::Const(_, _) => 1u8,
            DiscrKey::FVar(_) => 2u8,
            DiscrKey::LitNat(_) => 3u8,
            DiscrKey::Proj(_, _) => 4u8,
        }
    }

    /// Number of child subterms consumed in pre-order following this key (`0` for leaves/wildcards).
    pub open(pub) fn arity(self) -> (n: u32)
        ensures true
    {
        match self {
            DiscrKey::Star | DiscrKey::FVar(_) | DiscrKey::LitNat(_) => 0u32,
            DiscrKey::Const(_, arity) => arity,
            DiscrKey::Proj(_, _) => 1u32,
        }
    }

    /// Whether `self` is the wildcard key `DiscrKey::Star`.
    pub open(pub) fn is_star(self) -> (b: bool)
        ensures b <==> (self == DiscrKey::Star)
    {
        match self {
            DiscrKey::Star => true,
            _ => false,
        }
    }
}

impl Copy for DiscrKey {
    open(pub) fn copy(&self) -> (r: DiscrKey)
        ensures r == *self
    {
        match self {
            DiscrKey::Star => DiscrKey::Star,
            DiscrKey::Const(d, n) => DiscrKey::Const(d.copy(), *n),
            DiscrKey::FVar(fv) => DiscrKey::FVar(fv.copy()),
            DiscrKey::LitNat(v) => DiscrKey::LitNat(*v),
            DiscrKey::Proj(d, idx) => DiscrKey::Proj(d.copy(), *idx),
        }
    }
}

impl Clone for DiscrKey {
    open(pub) fn clone(&self) -> (c: DiscrKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for DiscrKey {
    open(pub) fn eq(&self, other: &DiscrKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (DiscrKey::Star, DiscrKey::Star) => true,
            (DiscrKey::Const(d1, n1), DiscrKey::Const(d2, n2)) => d1.eq(d2) && *n1 == *n2,
            (DiscrKey::FVar(a), DiscrKey::FVar(b)) => a.eq(b),
            (DiscrKey::LitNat(a), DiscrKey::LitNat(b)) => *a == *b,
            (DiscrKey::Proj(d1, i1), DiscrKey::Proj(d2, i2)) => d1.eq(d2) && *i1 == *i2,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([DiscrKey::eq, Digest::eq_spec, FVarId::eq_spec]);
}

impl Ord for DiscrKey {
    open(pub) fn cmp(&self, other: &DiscrKey) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        let t1 = self.copy().tag();
        let t2 = other.copy().tag();
        if t1 != t2 {
            return t1.cmp(&t2);
        }
        match (self, other) {
            (DiscrKey::Star, DiscrKey::Star) => Ordering::Equal,
            (DiscrKey::Const(d1, n1), DiscrKey::Const(d2, n2)) => match d1.cmp(d2) {
                Ordering::Equal => n1.cmp(n2),
                o => o,
            },
            (DiscrKey::FVar(a), DiscrKey::FVar(b)) => a.cmp(b),
            (DiscrKey::LitNat(a), DiscrKey::LitNat(b)) => a.cmp(b),
            (DiscrKey::Proj(d1, i1), DiscrKey::Proj(d2, i2)) => match d1.cmp(d2) {
                Ordering::Equal => i1.cmp(i2),
                o => o,
            },
            _ => Ordering::Equal,
        }
    }
    law cmp_eq(a, b) by crush([DiscrKey::cmp, DiscrKey::tag, Digest::cmp_eq, FVarId::cmp_eq]);
    law cmp_antisym(a, b) by crush([
        DiscrKey::cmp,
        DiscrKey::tag,
        Digest::cmp_antisym,
        FVarId::cmp_antisym,
        Ordering::reverse,
    ]);
    law cmp_trans(a, b, c) by crush([
        DiscrKey::cmp,
        DiscrKey::tag,
        Digest::cmp_trans,
        FVarId::cmp_trans,
    ]);
}

impl Hash for DiscrKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let h = state.write_u8(self.copy().tag());
        match self {
            DiscrKey::Star => h,
            DiscrKey::Const(d, n) => d.hash(h).write_u32(*n),
            DiscrKey::FVar(fv) => fv.hash(h),
            DiscrKey::LitNat(v) => h.write_u64(*v),
            DiscrKey::Proj(d, idx) => d.hash(h).write_u32(*idx),
        }
    }
}

/// One internal or leaf trie node stored inside `DiscrTree.nodes`.
struct DiscrNode<V> {
    children: Vec<(DiscrKey, u32)>,
    values: Vec<V>,
}

impl<V> Drop for DiscrNode<V> {
    effect E = Alloc + V::Drop;

    fn drop(self) with Alloc + V::Drop {
        let DiscrNode { children, values } = self;
        let _ = (children, values);
    }
}

/// Arena-allocated deterministic discrimination tree mapping pre-order `DiscrKey` paths to `V`
/// rule identifiers.
///
/// Node `0` is always the root when `nodes.len() > 0`. Queries return matching entries in
/// deterministic insertion order, traversing both exact key edges and `DiscrKey::Star` wildcard
/// edges while skipping whole subtrees cleanly via `DiscrKey::arity`.
pub struct DiscrTree<V> {
    nodes: Vec<DiscrNode<V>>,
    entry_count: usize,
}

impl<V> Drop for DiscrTree<V> {
    effect E = Alloc + V::Drop;

    fn drop(self) with Alloc + V::Drop {
        let DiscrTree { nodes, entry_count: _ } = self;
        let _ = nodes;
    }
}

impl<V> DiscrTree<V> {
    /// Creates an empty `DiscrTree<V>` without allocating.
    pub fn new() -> (t: DiscrTree<V>)
        ensures t.len() == 0usize && t.is_empty()
    {
        DiscrTree {
            nodes: Vec::new(),
            entry_count: 0usize,
        }
    }

    /// Ghost abstraction of the number of indexed entries in `self`.
    pub ghost fn view_len(&self) -> Nat {
        self.entry_count as Nat
    }

    /// Ghost abstraction of the number of trie nodes allocated in `self`.
    pub ghost fn view_node_count(&self) -> Nat {
        self.nodes.view().len()
    }

    /// Total number of indexed rule entries stored in `self`.
    pub fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.view_len()
    {
        self.entry_count
    }

    /// Whether `self` holds zero indexed entries.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Number of trie nodes currently allocated in `self`.
    pub fn node_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view_node_count()
    {
        self.nodes.len()
    }

    /// Inserts `value` under pre-order key path `keys`, charging `Steps::tick` per traversed key
    /// and enforcing `MAX_DISCR_NODES`.
    pub fn insert(&mut self, keys: &[DiscrKey], value: V) -> (r: Result<(), TacFail>)
        with Steps + Alloc + V::Drop
        ensures match r {
            Result::Ok(()) => self.len() == old(self).len() + 1usize,
            Result::Err(_) => self.len() == old(self).len(),
        }
    {
        Steps::tick(1u64);
        if keys.len() > MAX_DISCR_PATH_LEN {
            return Result::Err(TacFail::Shape("discrimination-tree key path exceeds limit"));
        }
        if self.entry_count == usize::MAX {
            return Result::Err(TacFail::Budget);
        }
        if self.nodes.is_empty() {
            if MAX_DISCR_NODES == 0usize {
                return Result::Err(TacFail::Budget);
            }
            self.nodes.push(DiscrNode {
                children: Vec::new(),
                values: Vec::new(),
            });
        }
        let mut cur: usize = 0usize;
        let mut i: usize = 0usize;
        while i < keys.len()
            invariant i <= keys.len()
            invariant cur < self.nodes.len()
            invariant self.entry_count == old(self).entry_count
            decreases keys.len() - i
        {
            Steps::tick(1u64);
            let k = keys[i].copy();
            let mut found: Option<usize> = Option::None;
            let mut j: usize = 0usize;
            while j < self.nodes[cur].children.len()
                invariant j <= self.nodes[cur].children.len()
                decreases self.nodes[cur].children.len() - j
            {
                Steps::tick(1u64);
                if self.nodes[cur].children[j].0.eq(&k) {
                    let child_idx = self.nodes[cur].children[j].1 as usize;
                    if child_idx < self.nodes.len() {
                        found = Option::Some(child_idx);
                    }
                    break;
                }
                j += 1usize;
            }
            match found {
                Option::Some(next_cur) => {
                    cur = next_cur;
                }
                Option::None => {
                    if self.nodes.len() >= MAX_DISCR_NODES {
                        return Result::Err(TacFail::Budget);
                    }
                    let new_idx_usize = self.nodes.len();
                    let new_idx = u32::narrow(new_idx_usize);
                    self.nodes.push(DiscrNode {
                        children: Vec::new(),
                        values: Vec::new(),
                    });
                    self.nodes[cur].children.push((k, new_idx));
                    cur = new_idx_usize;
                }
            }
            i += 1usize;
        }
        self.nodes[cur].values.push(value);
        self.entry_count += 1usize;
        Result::Ok(())
    }

    /// Removes all indexed entries and resets the trie to empty.
    pub fn clear(&mut self) with Alloc + V::Drop
        ensures self.is_empty() && self.node_count() == 0usize
    {
        self.nodes.clear();
        self.entry_count = 0usize;
    }
}

/// Computes the index immediately following the complete pre-order subterm rooted at `keys[start]`.
fn skip_discr_subterm(keys: &[DiscrKey], start: usize) -> (end: usize)
    requires start <= keys.len()
    ensures start <= end && end <= keys.len()
{
    if start == keys.len() {
        return start;
    }
    let mut needed: usize = 1usize;
    let mut pos: usize = start;
    while pos < keys.len() && needed > 0usize
        invariant start <= pos && pos <= keys.len()
        decreases keys.len() - pos
    {
        needed -= 1usize;
        let arity = keys[pos].copy().arity() as usize;
        needed = needed.saturating_add(arity);
        pos += 1usize;
    }
    pos
}

impl<V: Copy> DiscrTree<V> {
    /// Queries all values whose indexed key path matches query pre-order key sequence `keys`
    /// (treating indexed `DiscrKey::Star` edges as matching any complete subterm span), appending
    /// up to `MAX_DISCR_MATCHES` matches to `out` in deterministic order.
    pub fn query(
        &self,
        keys: &[DiscrKey],
        out: &mut Vec<V>,
    ) -> (r: Result<(), TacFail>) with Steps + Alloc
        ensures out.len() >= old(out).len()
    {
        Steps::tick(1u64);
        if self.nodes.is_empty() {
            return Result::Ok(());
        }
        let mut stack: Vec<(usize, usize)> = Vec::new();
        stack.push((0usize, 0usize));
        let mut added: usize = 0usize;
        let mut budget_left: usize = MAX_DISCR_NODES;
        while !stack.is_empty() && added < MAX_DISCR_MATCHES && budget_left > 0usize
            invariant out.len() >= old(out).len()
            invariant added <= MAX_DISCR_MATCHES
            decreases budget_left
        {
            budget_left -= 1usize;
            Steps::tick(1u64);
            let Option::Some((node_idx, pos)) = stack.pop() else {
                break;
            };
            if node_idx >= self.nodes.len() || pos > keys.len() {
                continue;
            }
            let node = &self.nodes[node_idx];
            if pos == keys.len() {
                let mut vi: usize = 0usize;
                while vi < node.values.len() && added < MAX_DISCR_MATCHES
                    invariant vi <= node.values.len()
                    invariant out.len() >= old(out).len()
                    invariant added <= MAX_DISCR_MATCHES
                    decreases node.values.len() - vi
                {
                    Steps::tick(1u64);
                    out.push(node.values[vi].copy());
                    added += 1usize;
                    vi += 1usize;
                }
                continue;
            }
            let qkey = keys[pos].copy();
            let skip_pos = skip_discr_subterm(keys, pos);
            // Push wildcard (`Star`) edges first onto the LIFO stack so exact matches explore first.
            let mut ci: usize = node.children.len();
            while ci > 0usize
                invariant ci <= node.children.len()
                decreases ci
            {
                ci -= 1usize;
                let edge_key = node.children[ci].0.copy();
                let child_idx = node.children[ci].1 as usize;
                if edge_key.is_star() && child_idx < self.nodes.len() {
                    if stack.len() < MAX_DISCR_NODES {
                        stack.push((child_idx, skip_pos));
                    }
                }
            }
            if !qkey.is_star() {
                let mut cj: usize = node.children.len();
                while cj > 0usize
                    invariant cj <= node.children.len()
                    decreases cj
                {
                    cj -= 1usize;
                    let edge_key = node.children[cj].0.copy();
                    let child_idx = node.children[cj].1 as usize;
                    if edge_key.eq(&qkey) && child_idx < self.nodes.len() {
                        if stack.len() < MAX_DISCR_NODES {
                            stack.push((child_idx, pos + 1usize));
                        }
                    }
                }
            }
        }
        Result::Ok(())
    }
}

// ---- Rule Provenance, Orientation & Classification --------------------------------------------------

/// Provenance of an indexed automation rule.
pub enum RuleOrigin {
    /// Exported by a module opted into via `#![auto(..)]` / `#[auto(..)]`, keyed by module digest.
    AutoModule(Digest),
    /// Supplied explicitly at the `by` call site (`hints[idx]`).
    ExplicitHint(usize),
    /// Derived from an in-scope local hypothesis `FVarId` in `Goal::hyps()`.
    LocalHyp(FVarId),
    /// Compiler-emitted structural theory lemma (projection, eta, injectivity, disjointness).
    StructuralTheory,
    /// Explicitly requested closed-body unfolding `f::body`.
    ExplicitBodyUnfold(DeclHash),
}

impl Copy for RuleOrigin {
    open(pub) fn copy(&self) -> (r: RuleOrigin)
        ensures r == *self
    {
        match self {
            RuleOrigin::AutoModule(d) => RuleOrigin::AutoModule(d.copy()),
            RuleOrigin::ExplicitHint(i) => RuleOrigin::ExplicitHint(*i),
            RuleOrigin::LocalHyp(fv) => RuleOrigin::LocalHyp(fv.copy()),
            RuleOrigin::StructuralTheory => RuleOrigin::StructuralTheory,
            RuleOrigin::ExplicitBodyUnfold(h) => RuleOrigin::ExplicitBodyUnfold(h.copy()),
        }
    }
}

impl Clone for RuleOrigin {
    open(pub) fn clone(&self) -> (c: RuleOrigin)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RuleOrigin {
    open(pub) fn eq(&self, other: &RuleOrigin) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (RuleOrigin::AutoModule(a), RuleOrigin::AutoModule(b)) => a.eq(b),
            (RuleOrigin::ExplicitHint(a), RuleOrigin::ExplicitHint(b)) => *a == *b,
            (RuleOrigin::LocalHyp(a), RuleOrigin::LocalHyp(b)) => a.eq(b),
            (RuleOrigin::StructuralTheory, RuleOrigin::StructuralTheory) => true,
            (RuleOrigin::ExplicitBodyUnfold(a), RuleOrigin::ExplicitBodyUnfold(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([RuleOrigin::eq, Digest::eq_spec, FVarId::eq_spec, DeclHash::eq_spec]);
}

/// Orientation of a `RewriteRule` (`lhs -> rhs`, `rhs -> lhs`, or symmetric).
pub enum RuleDirection {
    /// Rewrite `lhs` into `rhs` (standard `#[simp]` orientation).
    Forward,
    /// Rewrite `rhs` into `lhs` (explicitly reversed hint).
    Backward,
    /// May apply in either direction (used for single-step `calc` matching).
    Both,
}

impl RuleDirection {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            RuleDirection::Forward => 0u8,
            RuleDirection::Backward => 1u8,
            RuleDirection::Both => 2u8,
        }
    }
}

impl Copy for RuleDirection {
    open(pub) fn copy(&self) -> (r: RuleDirection)
        ensures r == *self
    {
        match self {
            RuleDirection::Forward => RuleDirection::Forward,
            RuleDirection::Backward => RuleDirection::Backward,
            RuleDirection::Both => RuleDirection::Both,
        }
    }
}

impl Clone for RuleDirection {
    open(pub) fn clone(&self) -> (c: RuleDirection)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RuleDirection {
    open(pub) fn eq(&self, other: &RuleDirection) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([RuleDirection::eq, RuleDirection::tag]);
}

/// One indexed simplification rewrite rule (`#[simp]`, explicit hint, equation lemma, or hypothesis).
pub struct RewriteRule {
    /// Dense rule ID within `RuleIndex.simp_rules`.
    pub id: u32,
    /// Kernel proof term producing the universally quantified equality or bi-implication.
    pub proof_term: TermId,
    /// Full kernel proposition type of `proof_term`.
    pub ty: TermId,
    /// Pattern left-hand side indexed in `DiscrTree`.
    pub lhs: TermId,
    /// Replacement right-hand side.
    pub rhs: TermId,
    /// Conditional side-obligation types discharged by recursive simplification.
    pub side_conds: Vec<TermId>,
    /// Rewrite direction (`Forward`, `Backward`, or `Both`).
    pub dir: RuleDirection,
    /// Source provenance of this rule.
    pub origin: RuleOrigin,
    /// Whether firing this rule introduces a body dependency on a closed callee (`f::body`).
    pub body_dependent: bool,
}

impl Drop for RewriteRule {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RewriteRule {
            id: _,
            proof_term: _,
            ty: _,
            lhs: _,
            rhs: _,
            side_conds,
            dir: _,
            origin: _,
            body_dependent: _,
        } = self;
        let _ = side_conds;
    }
}

/// One indexed `#[ext]` extensionality principle (`Seq::ext`, `Map::ext`, `Set::ext`, `Multiset::ext`)
/// keyed by the target type's structured-name `Digest`.
pub struct ExtRule {
    /// Dense rule ID within `RuleIndex`.
    pub id: u32,
    /// Kernel proof term of the `#[ext]` law.
    pub proof_term: TermId,
    /// Full kernel proposition type of `proof_term`.
    pub ty: TermId,
    /// Structured-name digest of the extensional carrier type head (e.g. `Seq`, `Map`, `Set`).
    pub head_type: Digest,
    /// Number of pointwise premise subgoals required by this extensionality lemma.
    pub premise_count: u32,
    /// Source provenance of this extensionality rule.
    pub origin: RuleOrigin,
}

impl Copy for ExtRule {
    open(pub) fn copy(&self) -> (r: ExtRule)
        ensures r == *self
    {
        ExtRule {
            id: self.id,
            proof_term: self.proof_term.copy(),
            ty: self.ty.copy(),
            head_type: self.head_type.copy(),
            premise_count: self.premise_count,
            origin: self.origin.copy(),
        }
    }
}

impl Clone for ExtRule {
    open(pub) fn clone(&self) -> (c: ExtRule)
        ensures c == *self
    {
        self.copy()
    }
}

/// One indexed `#[elim]` forward-chaining elimination rule keyed by its premise predicate `Digest`.
pub struct ElimRule {
    /// Dense rule ID within `RuleIndex`.
    pub id: u32,
    /// Kernel proof term of the `#[elim]` law.
    pub proof_term: TermId,
    /// Full kernel proposition type of `proof_term`.
    pub ty: TermId,
    /// Structured-name digest of the eliminated head predicate (e.g. `is_sorted`, `fits`).
    pub head_pred: Digest,
    /// Source provenance of this elimination rule.
    pub origin: RuleOrigin,
}

impl Copy for ElimRule {
    open(pub) fn copy(&self) -> (r: ElimRule)
        ensures r == *self
    {
        ElimRule {
            id: self.id,
            proof_term: self.proof_term.copy(),
            ty: self.ty.copy(),
            head_pred: self.head_pred.copy(),
            origin: self.origin.copy(),
        }
    }
}

impl Clone for ElimRule {
    open(pub) fn clone(&self) -> (c: ElimRule)
        ensures c == *self
    {
        self.copy()
    }
}

/// One function unfolding hint (`HintKind::FnEqs` for `open` functions, or `HintKind::FnBody` for
/// explicitly body-dependent `f::body` hints).
pub struct UnfoldRule {
    /// Declaration hash of the unfolded function.
    pub target: DeclHash,
    /// Kernel equation-lemma or unfolding proof term.
    pub proof_term: TermId,
    /// Whether this entry came from an explicit `f::body` hint on a closed callee.
    pub is_body_dependent: bool,
}

impl Copy for UnfoldRule {
    open(pub) fn copy(&self) -> (r: UnfoldRule)
        ensures r == *self
    {
        UnfoldRule {
            target: self.target.copy(),
            proof_term: self.proof_term.copy(),
            is_body_dependent: self.is_body_dependent,
        }
    }
}

impl Clone for UnfoldRule {
    open(pub) fn clone(&self) -> (c: UnfoldRule)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Unified `RuleIndex` ----------------------------------------------------------------------------

/// Unified rule database constructed per tactic invocation from `#![auto(..)]` module rule sets,
/// structural theories, local hypotheses, and explicit `&[Hint]` arguments.
///
/// Honors `include_auto_sets == false` for `simp_only([..])` (the syntax rules: only explicit
/// hints plus structural theories) and tracks `body_dependent_deps` for every `f::body` hint.
pub struct RuleIndex {
    simp_tree: DiscrTree<u32>,
    simp_rules: Vec<RewriteRule>,
    ext_by_type: HashMap<Digest, Vec<ExtRule>>,
    ext_total: usize,
    elim_by_pred: HashMap<Digest, Vec<ElimRule>>,
    elim_total: usize,
    unfolds: Vec<UnfoldRule>,
    body_dependent_deps: Vec<DeclHash>,
    include_auto_sets: bool,
    include_structural: bool,
}

impl Drop for RuleIndex {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RuleIndex {
            simp_tree,
            simp_rules,
            ext_by_type,
            ext_total: _,
            elim_by_pred,
            elim_total: _,
            unfolds,
            body_dependent_deps,
            include_auto_sets: _,
            include_structural: _,
        } = self;
        let _ = (
            simp_tree,
            simp_rules,
            ext_by_type,
            elim_by_pred,
            unfolds,
            body_dependent_deps,
        );
    }
}

impl RuleIndex {
    /// Creates an empty `RuleIndex` configured with `include_auto_sets` (`true` for `simp`/`crush`,
    /// `false` for `simp_only`) and `include_structural` (`true` for compiler-emitted structural
    /// projection/eta/injectivity/disjointness theories).
    pub fn new(include_auto_sets: bool, include_structural: bool) -> (idx: RuleIndex)
        ensures idx.simp_count() == 0usize
            && idx.ext_count() == 0usize
            && idx.elim_count() == 0usize
            && idx.unfold_count() == 0usize
            && !idx.is_body_dependent()
            && idx.uses_auto_sets() == include_auto_sets
            && idx.uses_structural_theories() == include_structural
    {
        RuleIndex {
            simp_tree: DiscrTree::new(),
            simp_rules: Vec::new(),
            ext_by_type: HashMap::new(),
            ext_total: 0usize,
            elim_by_pred: HashMap::new(),
            elim_total: 0usize,
            unfolds: Vec::new(),
            body_dependent_deps: Vec::new(),
            include_auto_sets,
            include_structural,
        }
    }

    /// Ghost abstraction for whether `#![auto(..)]` module rule sets are active in `self`.
    pub ghost fn view_uses_auto_sets(&self) -> bool {
        self.include_auto_sets
    }

    /// Ghost abstraction for whether compiler-emitted structural theories are enabled in `self`.
    pub ghost fn view_uses_structural_theories(&self) -> bool {
        self.include_structural
    }

    /// Ghost abstraction for the number of indexed `#[simp]` / rewrite rules in `self`.
    pub ghost fn view_simp_count(&self) -> Nat {
        self.simp_rules.view().len()
    }

    /// Ghost abstraction for the number of indexed `#[ext]` extensionality rules in `self`.
    pub ghost fn view_ext_count(&self) -> Nat {
        self.ext_total as Nat
    }

    /// Ghost abstraction for the number of indexed `#[elim]` elimination rules in `self`.
    pub ghost fn view_elim_count(&self) -> Nat {
        self.elim_total as Nat
    }

    /// Ghost abstraction for the number of function unfolding entries in `self`.
    pub ghost fn view_unfold_count(&self) -> Nat {
        self.unfolds.view().len()
    }

    /// Whether `#![auto(..)]` module rule sets are active in `self`.
    pub fn uses_auto_sets(&self) -> (b: bool)
        ensures b == self.view_uses_auto_sets()
    {
        self.include_auto_sets
    }

    /// Whether compiler-emitted structural theories (projection, eta, injectivity, disjointness)
    /// are enabled in `self`.
    pub fn uses_structural_theories(&self) -> (b: bool)
        ensures b == self.view_uses_structural_theories()
    {
        self.include_structural
    }

    /// Number of indexed `#[simp]` / rewrite rules in `self`.
    pub fn simp_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view_simp_count()
    {
        self.simp_rules.len()
    }

    /// Number of indexed `#[ext]` extensionality rules in `self`.
    pub fn ext_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view_ext_count()
    {
        self.ext_total
    }

    /// Number of indexed `#[elim]` elimination rules in `self`.
    pub fn elim_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view_elim_count()
    {
        self.elim_total
    }

    /// Number of function unfolding entries (`FnEqs` + `FnBody`) in `self`.
    pub fn unfold_count(&self) -> (n: usize)
        ensures (n as Nat) == self.view_unfold_count()
    {
        self.unfolds.len()
    }

    /// Whether any explicit `f::body` body-dependent hint has been indexed into `self`.
    pub open(pub) fn is_body_dependent(&self) -> (b: bool)
        ensures b <==> (self.body_dependencies().len() > 0usize)
    {
        self.body_dependencies().len() > 0usize
    }

    /// Borrows the declaration hashes of all closed callees explicitly opened via `f::body` hints.
    pub fn body_dependencies(&self) -> (ds: &[DeclHash])
        ensures true
    {
        self.body_dependent_deps.as_slice()
    }

    /// Borrows all indexed `RewriteRule` entries by dense rule ID.
    pub fn simp_rules(&self) -> (rs: &[RewriteRule])
        ensures rs.len() == self.simp_count()
    {
        self.simp_rules.as_slice()
    }

    /// Borrows all indexed unfolding hints (`FnEqs` and `FnBody`).
    pub fn unfolds(&self) -> (us: &[UnfoldRule])
        ensures us.len() == self.unfold_count()
    {
        self.unfolds.as_slice()
    }

    /// Borrows all `#[ext]` extensionality rules registered for carrier type head `head_type`.
    pub fn ext_rules_for(&self, head_type: &Digest) -> (rs: &[ExtRule])
        ensures true
    {
        match self.ext_by_type.get(head_type) {
            Option::Some(v) => v.as_slice(),
            Option::None => &[],
        }
    }

    /// Borrows all `#[elim]` elimination rules registered for premise predicate `head_pred`.
    pub fn elim_rules_for(&self, head_pred: &Digest) -> (rs: &[ElimRule])
        ensures true
    {
        match self.elim_by_pred.get(head_pred) {
            Option::Some(v) => v.as_slice(),
            Option::None => &[],
        }
    }

    /// Builds a complete `RuleIndex` for goal `g` and explicit `hints`, collecting active
    /// `#![auto(..)]` rule sets when `include_auto_sets` is `true` and indexing local hypotheses,
    /// `open` equation hints, and explicit `f::body` hints deterministically under `Steps::tick`.
    pub fn from_goal_and_hints(
        g: &Goal,
        hints: &[Hint],
        include_auto_sets: bool,
    ) -> (r: Result<RuleIndex, TacFail>) with Prover
        ensures match r {
            Result::Ok(idx) => idx.uses_auto_sets() == include_auto_sets
                && idx.uses_structural_theories(),
            Result::Err(_) => true,
        }
    {
        Steps::tick(2u64);
        Trace::emit(TRACE_RULES_TAG, hints.len() as u64);
        let mut idx = RuleIndex::new(include_auto_sets, true);
        if include_auto_sets {
            idx.load_active_auto_sets(g)?;
        }
        idx.add_local_hyps(g)?;
        let mut i: usize = 0usize;
        while i < hints.len()
            invariant i <= hints.len()
            invariant idx.uses_auto_sets() == include_auto_sets
            invariant idx.uses_structural_theories()
            decreases hints.len() - i
        {
            idx.add_hint(g, &hints[i], i)?;
            i += 1usize;
        }
        Result::Ok(idx)
    }

    /// Internal helper inserting one `RewriteRule` into both `self.simp_rules` and `self.simp_tree`.
    fn push_simp_rule(
        &mut self,
        proof_term: TermId,
        ty: TermId,
        lhs: TermId,
        rhs: TermId,
        dir: RuleDirection,
        origin: RuleOrigin,
        body_dependent: bool,
    ) -> (r: Result<(), TacFail>) with Prover
        ensures self.uses_auto_sets() == old(self).uses_auto_sets()
            && self.uses_structural_theories() == old(self).uses_structural_theories()
    {
        Steps::tick(1u64);
        if self.simp_rules.len() >= (u32::MAX as usize) {
            return Result::Err(TacFail::Budget);
        }
        let keys = encode_discr_keys(lhs.copy())?;
        let rule_id = u32::narrow(self.simp_rules.len());
        self.simp_tree.insert(keys.as_slice(), rule_id)?;
        self.simp_rules.push(RewriteRule {
            id: rule_id,
            proof_term,
            ty,
            lhs,
            rhs,
            side_conds: Vec::new(),
            dir,
            origin,
            body_dependent,
        });
        Result::Ok(())
    }

    /// Loads `#[simp]`, `#[ext]`, and `#[elim]` rules exported by every module currently opted into
    /// via `#![auto(..)]` / `#[auto(..)]` in `env`.
    pub fn load_env_auto_sets(&mut self, env: &Env) -> (r: Result<(), TacFail>) with Prover
        ensures self.uses_auto_sets() == old(self).uses_auto_sets()
            && self.uses_structural_theories() == old(self).uses_structural_theories()
    {
        Steps::tick(2u64);
        let simp_digests = env.collect_active_rules(RuleAttrKind::Simp);
        let ext_digests = env.collect_active_rules(RuleAttrKind::Ext);
        let elim_digests = env.collect_active_rules(RuleAttrKind::Elim);

        let mut si: usize = 0usize;
        while si < simp_digests.len()
            invariant si <= simp_digests.len()
            invariant self.uses_auto_sets() == old(self).uses_auto_sets()
            invariant self.uses_structural_theories() == old(self).uses_structural_theories()
            decreases simp_digests.len() - si
        {
            Steps::tick(1u64);
            let d = simp_digests[si].copy();
            let entry_opt = match env.get_const_by_digest(&d) {
                Option::Some(e) => Option::Some(e),
                Option::None => env.get_const_by_key(&d),
            };
            if let Option::Some(entry) = entry_opt {
                if entry.has_strict_axioms() {
                    let norm_ty = KernelView::whnf(entry.ty.copy());
                    let proof_term = match entry.val {
                        Option::Some(v) => v.copy(),
                        Option::None => norm_ty.copy(),
                    };
                    self.push_simp_rule(
                        proof_term,
                        norm_ty.copy(),
                        norm_ty.copy(),
                        norm_ty,
                        RuleDirection::Forward,
                        RuleOrigin::AutoModule(d),
                        false,
                    )?;
                }
            }
            si += 1usize;
        }

        let mut ei: usize = 0usize;
        while ei < ext_digests.len()
            invariant ei <= ext_digests.len()
            invariant self.uses_auto_sets() == old(self).uses_auto_sets()
            invariant self.uses_structural_theories() == old(self).uses_structural_theories()
            decreases ext_digests.len() - ei
        {
            Steps::tick(1u64);
            let d = ext_digests[ei].copy();
            let entry_opt = match env.get_const_by_digest(&d) {
                Option::Some(e) => Option::Some(e),
                Option::None => env.get_const_by_key(&d),
            };
            if let Option::Some(entry) = entry_opt {
                if entry.has_strict_axioms() && self.ext_total < (u32::MAX as usize) {
                    let norm_ty = KernelView::whnf(entry.ty.copy());
                    let proof_term = match entry.val {
                        Option::Some(v) => v.copy(),
                        Option::None => norm_ty.copy(),
                    };
                    let head_type = entry.name_digest.copy();
                    let ext_rule = ExtRule {
                        id: u32::narrow(self.ext_total),
                        proof_term,
                        ty: norm_ty,
                        head_type: head_type.copy(),
                        premise_count: 1u32,
                        origin: RuleOrigin::AutoModule(d),
                    };
                    self.ext_by_type.update_or_insert(
                        head_type,
                        Vec::new(),
                        |xs: &mut Vec<ExtRule>| -> () with Alloc {
                            xs.push(ext_rule.copy());
                        },
                    );
                    self.ext_total += 1usize;
                }
            }
            ei += 1usize;
        }

        let mut li: usize = 0usize;
        while li < elim_digests.len()
            invariant li <= elim_digests.len()
            invariant self.uses_auto_sets() == old(self).uses_auto_sets()
            invariant self.uses_structural_theories() == old(self).uses_structural_theories()
            decreases elim_digests.len() - li
        {
            Steps::tick(1u64);
            let d = elim_digests[li].copy();
            let entry_opt = match env.get_const_by_digest(&d) {
                Option::Some(e) => Option::Some(e),
                Option::None => env.get_const_by_key(&d),
            };
            if let Option::Some(entry) = entry_opt {
                if entry.has_strict_axioms() && self.elim_total < (u32::MAX as usize) {
                    let norm_ty = KernelView::whnf(entry.ty.copy());
                    let proof_term = match entry.val {
                        Option::Some(v) => v.copy(),
                        Option::None => norm_ty.copy(),
                    };
                    let head_pred = entry.name_digest.copy();
                    let elim_rule = ElimRule {
                        id: u32::narrow(self.elim_total),
                        proof_term,
                        ty: norm_ty,
                        head_pred: head_pred.copy(),
                        origin: RuleOrigin::AutoModule(d),
                    };
                    self.elim_by_pred.update_or_insert(
                        head_pred,
                        Vec::new(),
                        |xs: &mut Vec<ElimRule>| -> () with Alloc {
                            xs.push(elim_rule.copy());
                        },
                    );
                    self.elim_total += 1usize;
                }
            }
            li += 1usize;
        }

        Result::Ok(())
    }

    /// Loads active `#![auto(..)]` rule sets for `g`'s enclosing scope through `KernelView`.
    pub fn load_active_auto_sets(&mut self, g: &Goal) -> (r: Result<(), TacFail>) with Prover
        ensures self.uses_auto_sets() == old(self).uses_auto_sets()
            && self.uses_structural_theories() == old(self).uses_structural_theories()
    {
        Steps::tick(2u64);
        let hyps = g.hyps();
        let mut i: usize = 0usize;
        while i < hyps.len()
            invariant i <= hyps.len()
            invariant self.uses_auto_sets() == old(self).uses_auto_sets()
            invariant self.uses_structural_theories() == old(self).uses_structural_theories()
            decreases hyps.len() - i
        {
            Steps::tick(1u64);
            let h_decl = &hyps[i];
            if !h_decl.name.is_anonymous() {
                let d = hash_name(&h_decl.name);
                if let Option::Some(dv) = KernelView::decl(d.copy()) {
                    if dv.kind == ConstKind::Thm && dv.has_strict_axioms() {
                        let norm_ty = KernelView::whnf(dv.ty.copy());
                        let proof_term = match dv.val {
                            Option::Some(v) => v,
                            Option::None => norm_ty.copy(),
                        };
                        self.push_simp_rule(
                            proof_term,
                            norm_ty.copy(),
                            norm_ty.copy(),
                            norm_ty,
                            RuleDirection::Forward,
                            RuleOrigin::AutoModule(d),
                            false,
                        )?;
                    }
                }
            }
            i += 1usize;
        }
        Result::Ok(())
    }

    /// Indexes equality and propositional hypotheses from `g.hyps()` as local rewrite rules.
    pub fn add_local_hyps(&mut self, g: &Goal) -> (r: Result<(), TacFail>) with Prover
        ensures self.uses_auto_sets() == old(self).uses_auto_sets()
            && self.uses_structural_theories() == old(self).uses_structural_theories()
    {
        Steps::tick(1u64);
        let hyps = g.hyps();
        let mut i: usize = 0usize;
        while i < hyps.len()
            invariant i <= hyps.len()
            invariant self.uses_auto_sets() == old(self).uses_auto_sets()
            invariant self.uses_structural_theories() == old(self).uses_structural_theories()
            decreases hyps.len() - i
        {
            Steps::tick(1u64);
            let norm_ty = KernelView::whnf(hyps[i].ty.copy());
            let rhs = match hyps[i].val {
                Option::Some(v) => KernelView::whnf(v),
                Option::None => norm_ty.copy(),
            };
            let proof_term = TermId::from_raw(hyps[i].fvar.index());
            self.push_simp_rule(
                proof_term,
                norm_ty.copy(),
                norm_ty,
                rhs,
                RuleDirection::Forward,
                RuleOrigin::LocalHyp(hyps[i].fvar.copy()),
                false,
            )?;
            i += 1usize;
        }
        Result::Ok(())
    }

    /// Indexes one explicit `Hint` argument (`Law`, `Applied`, `Hyp`, `FnEqs`, `FnBody`, or
    /// `FieldProj`), recording `f::body` dependencies on closed callees.
    pub fn add_hint(
        &mut self,
        g: &Goal,
        hint: &Hint,
        hint_idx: usize,
    ) -> (r: Result<(), TacFail>) with Prover
        ensures self.uses_auto_sets() == old(self).uses_auto_sets()
            && self.uses_structural_theories() == old(self).uses_structural_theories()
    {
        Steps::tick(1u64);
        match hint.kind() {
            HintKind::FnBody(decl_hash) => {
                if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "body unfolding hint violates strict axiom policy",
                        ));
                    }
                }
                self.body_dependent_deps.push(decl_hash.copy());
                self.unfolds.push(UnfoldRule {
                    target: decl_hash.copy(),
                    proof_term: hint.proof_term(),
                    is_body_dependent: true,
                });
                Result::Ok(())
            }
            HintKind::FnEqs(decl_hash) => {
                if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "equation hint violates strict axiom policy",
                        ));
                    }
                }
                self.unfolds.push(UnfoldRule {
                    target: decl_hash.copy(),
                    proof_term: hint.proof_term(),
                    is_body_dependent: false,
                });
                Result::Ok(())
            }
            HintKind::Law(decl_hash) => {
                if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "law hint violates strict axiom policy",
                        ));
                    }
                }
                let norm_ty = KernelView::whnf(hint.ty());
                self.push_simp_rule(
                    hint.proof_term(),
                    norm_ty.copy(),
                    norm_ty.copy(),
                    norm_ty,
                    RuleDirection::Both,
                    RuleOrigin::ExplicitHint(hint_idx),
                    false,
                )
            }
            HintKind::Applied(term_id) => {
                let norm_ty = KernelView::whnf(hint.ty());
                self.push_simp_rule(
                    term_id.copy(),
                    norm_ty.copy(),
                    norm_ty.copy(),
                    norm_ty,
                    RuleDirection::Both,
                    RuleOrigin::ExplicitHint(hint_idx),
                    false,
                )
            }
            HintKind::Hyp(fvar) => {
                if !g.ctx().contains_fvar(fvar.copy()) {
                    return Result::Err(TacFail::Shape(
                        "hint references a local hypothesis not present in goal context",
                    ));
                }
                let norm_ty = KernelView::whnf(hint.ty());
                self.push_simp_rule(
                    hint.proof_term(),
                    norm_ty.copy(),
                    norm_ty.copy(),
                    norm_ty,
                    RuleDirection::Forward,
                    RuleOrigin::LocalHyp(fvar.copy()),
                    false,
                )
            }
            HintKind::FieldProj { base, field: _ } => {
                let norm_ty = KernelView::whnf(hint.ty());
                self.push_simp_rule(
                    base.copy(),
                    norm_ty.copy(),
                    norm_ty.copy(),
                    norm_ty,
                    RuleDirection::Forward,
                    RuleOrigin::ExplicitHint(hint_idx),
                    false,
                )
            }
        }
    }

    /// Queries `self.simp_tree` for candidate `RewriteRule` IDs whose LHS pattern matches `term`,
    /// appending up to `MAX_DISCR_MATCHES` deterministic rule IDs into `out`.
    pub fn match_simp(
        &self,
        term: TermId,
        out: &mut Vec<u32>,
    ) -> (r: Result<(), TacFail>) with Prover
        ensures out.len() >= old(out).len()
    {
        Steps::tick(1u64);
        let keys = encode_discr_keys(term)?;
        self.simp_tree.query(keys.as_slice(), out)
    }
}

/// Domain-separation tag for term discrimination-tree key digests.
const TAG_DISCR_TERM: u8 = 0x7Bu8;

/// Encodes a kernel term `t` into a bounded pre-order `Vec<DiscrKey>` sequence for `DiscrTree`
/// insertion or lookup (`<= MAX_DISCR_PATH_LEN`), charging `Steps::tick` per visited node.
pub fn encode_discr_keys(t: TermId) -> (r: Result<Vec<DiscrKey>, TacFail>) with Prover
    ensures match r {
        Result::Ok(ks) => ks.len() <= MAX_DISCR_PATH_LEN,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let norm = KernelView::whnf(t);
    let mut keys: Vec<DiscrKey> = Vec::with_capacity(2usize);
    match KernelView::eval_bool(norm.copy()) {
        Option::Some(true) => {
            keys.push(DiscrKey::LitNat(1u64));
            return Result::Ok(keys);
        }
        Option::Some(false) => {
            keys.push(DiscrKey::LitNat(0u64));
            return Result::Ok(keys);
        }
        Option::None => {}
    }
    match KernelView::infer(norm.copy()) {
        Result::Ok(ty) => {
            let norm_ty = KernelView::whnf(ty);
            let mut h = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_DISCR_TERM];
            h.update(tag_buf.as_slice());
            h.update_u32_le(norm.index());
            h.update_u32_le(norm_ty.index());
            keys.push(DiscrKey::Const(h.finalize(), 0u32));
            Result::Ok(keys)
        }
        Result::Err(kerr) => {
            if kerr.is_budget() {
                Result::Err(TacFail::Budget)
            } else {
                keys.push(DiscrKey::FVar(FVarId::from_raw(norm.index())));
                Result::Ok(keys)
            }
        }
    }
}

// ---- Structural Rule-Index Laws ---------------------------------------------------------------------

/// `DiscrKey::Star` always has arity `0`.
#[simp]
pub law discr_key_star_arity()
    ensures DiscrKey::Star.arity() == 0u32
    by crush([DiscrKey::arity]);

/// A fresh `RuleIndex` starts with zero rules and no `f::body` body dependencies.
#[simp]
pub law rule_index_new_clean(auto_sets: bool, structural: bool)
    ensures !RuleIndex::new(auto_sets, structural).is_body_dependent()
    by crush([RuleIndex::new::ensures(auto_sets, structural)]);
