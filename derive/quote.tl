//! Item-comptime `#[quote_of(..)]` attribute, kernel-literal shape checking, and
//! `#[deriver(Quote)]` implementation (`derive/quote.tl`).
//!
//! Links executable mirror types (such as `ir::FunArena`, `ir::SimWitness`, `ir::MachIfaces`) and
//! self-quoting reflective problem/certificate types to `door::api::Quote`.
//!
//! Enforces two invariants at item-comptime:
//! 1. **Exact shape agreement with `#[quote_of(pcb::Path)]`:** inspects the exec mirror's struct
//!    or enum shape against `pcb`'s `#[kernel]`-bound ghost inductive/struct and refuses any kind,
//!    arity, variant-name, field-name, or field-encoding mismatch with a pointed `MetaErr`.
//! 2. **the kernel data rules:** every generated `Quote` literal builder emits balanced
//!    `pcb::tree::Tree` maps (`quote_balanced_tree`), fixed-height 16-way `pcb::radix::Radix` /
//!    `pcb::corelang::val::ValRadix` indexed trees (`quote_radix16`, `quote_val_radix16`), or
//!    unnested mutual `pcb::corelang::val::Vals` sequences (`quote_mutual_vals`), never in-kernel
//!    trie construction, never linear lookup lists, and never `Nat` literals exceeding
//!    `MAX_QUOTE_NAT_LIT_BITS` (`4096` bits).

use crate::copy::deriver;
use door::api::{Build, LevelId, MAX_QUOTE_NAT_LIT_BITS, NameId, Quote, TermId};
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::reflect::{
    AttrErr, Attribute, DeclInfo, FieldInfo, Items, MetaErr, Path, PathKind, QuotedArm, QuotedExpr,
    QuotedMember, QuotedPat, QuotedType, Shape, VariantInfo, WherePredInfo,
};
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::effect::Steps;
use std::fmt::{Display, Write};
use tactics_api::attrs::simp;

// ---- Kernel Data Rule Constants --------------------------------------------------------------

/// Maximum kernel export records permitted per machine instruction under the kernel data rules.
pub const MAX_QUOTE_RECORDS_PER_INSN: usize = 40usize;

/// Branching factor of fixed-height `pcb::radix::Radix` and `pcb::corelang::val::ValRadix` nodes.
pub const RADIX_BRANCH_FACTOR: usize = 16usize;

// ---- `#[attribute(quote_of)]` Inert Linking Attribute -----------------------------------------------

/// Links an executable mirror `struct` or `enum` (such as `ir::SimWitness` or `ir::MachIfaces`)
/// to its distinct `pcb` ghost target type `Target` for `#[derive(Quote)]`.
///
/// When `#[quote_of(pcb::Path)]` is present, `derive_quote` sets `ghost type G = pcb::Path;` and
/// checks the exec mirror's constructors and fields against `pcb::Path`'s ghost definition. When
/// absent, `derive_quote` defaults to self-quoting (`ghost type G = Self;`).
#[attribute(quote_of)]
pub struct QuoteOf(pub Path);

impl Copy for QuoteOf {
    open(pub) fn copy(&self) -> (r: QuoteOf)
        ensures r == *self
    {
        QuoteOf(self.0.copy())
    }
}

impl Eq for QuoteOf {
    open(pub) fn eq(&self, other: &QuoteOf) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([QuoteOf::eq, Path::eq_spec]);
}

impl Attribute for QuoteOf {
    type On = DeclInfo;

    /// Validates that `#[quote_of(Target)]` sits on an executable, non-linear `struct` or `enum`
    /// and that `Target` resolves to a ghost type declaration (`PathKind::Type`).
    fn check(&self, d: &DeclInfo) -> (r: Result<(), AttrErr>) with div + trap
        ensures match r {
            Result::Ok(()) => quote_shape_supported(d) && self.0.kind() == PathKind::Type,
            Result::Err(_) => true,
        }
    {
        let data_ok = match d.shape() {
            Shape::Struct(_) => true,
            Shape::Enum(_) => true,
            _ => false,
        };
        if !data_ok || d.is_ghost() || d.is_linear() {
            return Result::Err(AttrErr::at_path(
                d.path(),
                "`#[quote_of(..)]` may only be attached to an executable, non-linear `struct` or `enum`",
            ));
        }
        if self.0.kind() != PathKind::Type {
            return Result::Err(AttrErr::at_path(
                self.0,
                "`#[quote_of(..)]` target must resolve to a ghost `pcb` type",
            ));
        }
        check_quote_of_target_is_ghost(self.0)
    }
}

// ---- Field Encodings & Shape-Mismatch Diagnostics ---------------------------------------------

/// Kernel literal encoding assigned to a field when lowering an exec mirror into `pcb` ghost data
/// under the kernel data rules.
pub enum QuoteFieldEncoding {
    /// Direct scalar or recursively `Quote`-implementing field (`self.$m.quote(b)`).
    Direct,
    /// Sorted key-value slice / `Vec<(K, V)>` emitted as a balanced `pcb::tree::Tree<K::G, V::G>` literal.
    BalancedTree,
    /// Dense indexed slice / `Vec<V>` emitted as a fixed-height 16-way `pcb::radix::Radix<V::G>` literal.
    Radix16,
    /// Unnested `Val` sequence emitted as mutual `pcb::corelang::val::Vals` (`Vals::Nil`/`Vals::Cons`).
    MutualVals,
    /// Unnested 16-way `Val` radix tree emitted as `pcb::corelang::val::ValRadix`.
    ValRadix16,
    /// Unnested 16-way `OptVal` radix tree emitted as `pcb::corelang::tok::OptValRadix`.
    OptValRadix16,
    /// Unnested mutual `Nil`/`Cons` list (`pcb::spec::CoreExprs`, `pcb::sim::rule::SymPats`).
    MutualList,
    /// Packed multi-limb `u64` bitset emitted as a `Nat` literal verified `max_bits <= MAX_QUOTE_NAT_LIT_BITS` (`4096` bits).
    BoundedNatLit { max_bits: usize },
}

impl Copy for QuoteFieldEncoding {
    open(pub) fn copy(&self) -> (r: QuoteFieldEncoding)
        ensures r == *self
    {
        match self {
            QuoteFieldEncoding::Direct => QuoteFieldEncoding::Direct,
            QuoteFieldEncoding::BalancedTree => QuoteFieldEncoding::BalancedTree,
            QuoteFieldEncoding::Radix16 => QuoteFieldEncoding::Radix16,
            QuoteFieldEncoding::MutualVals => QuoteFieldEncoding::MutualVals,
            QuoteFieldEncoding::ValRadix16 => QuoteFieldEncoding::ValRadix16,
            QuoteFieldEncoding::OptValRadix16 => QuoteFieldEncoding::OptValRadix16,
            QuoteFieldEncoding::MutualList => QuoteFieldEncoding::MutualList,
            QuoteFieldEncoding::BoundedNatLit { max_bits } => {
                QuoteFieldEncoding::BoundedNatLit { max_bits: *max_bits }
            }
        }
    }
}

impl Eq for QuoteFieldEncoding {
    open(pub) fn eq(&self, other: &QuoteFieldEncoding) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        match (self, other) {
            (QuoteFieldEncoding::Direct, QuoteFieldEncoding::Direct) => true,
            (QuoteFieldEncoding::BalancedTree, QuoteFieldEncoding::BalancedTree) => true,
            (QuoteFieldEncoding::Radix16, QuoteFieldEncoding::Radix16) => true,
            (QuoteFieldEncoding::MutualVals, QuoteFieldEncoding::MutualVals) => true,
            (QuoteFieldEncoding::ValRadix16, QuoteFieldEncoding::ValRadix16) => true,
            (QuoteFieldEncoding::OptValRadix16, QuoteFieldEncoding::OptValRadix16) => true,
            (QuoteFieldEncoding::MutualList, QuoteFieldEncoding::MutualList) => true,
            (
                QuoteFieldEncoding::BoundedNatLit { max_bits: a },
                QuoteFieldEncoding::BoundedNatLit { max_bits: b },
            ) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([QuoteFieldEncoding::eq]);
}

/// Specific structural or mismatch discovered when checking an exec mirror against its
/// `#[quote_of(pcb::Path)]` ghost target.
pub enum ShapeMismatch {
    /// Source or target declaration is not a `struct` or `enum` (e.g., `Shape::Effect`).
    NotDataDecl,
    /// `#[quote_of(target)]` resolves to a non-`ghost` declaration.
    TargetNotGhost,
    /// Exec mirror is a `struct` while the ghost target is an `enum`, or vice versa.
    KindMismatch,
    /// Field count (on `struct` / variant) or variant count (on `enum`) disagrees.
    ArityMismatch { exec_count: usize, ghost_count: usize },
    /// Enum variant at `index` has a different name or order than the ghost target.
    VariantNameMismatch { index: usize },
    /// Named struct or variant field at `index` disagrees with the ghost target.
    FieldNameMismatch { index: usize },
    /// Field at `index` cannot quote to the ghost target field under (for example, a linear
    /// lookup `List` rejected by the kernel data rules).
    FieldEncodingIncompatible { index: usize },
    /// A `Nat` literal field exceeds `MAX_QUOTE_NAT_LIT_BITS` (`4096` bits).
    NatLitExceedsCap { bits: usize },
}

impl Copy for ShapeMismatch {
    open(pub) fn copy(&self) -> (r: ShapeMismatch)
        ensures r == *self
    {
        match self {
            ShapeMismatch::NotDataDecl => ShapeMismatch::NotDataDecl,
            ShapeMismatch::TargetNotGhost => ShapeMismatch::TargetNotGhost,
            ShapeMismatch::KindMismatch => ShapeMismatch::KindMismatch,
            ShapeMismatch::ArityMismatch { exec_count, ghost_count } => {
                ShapeMismatch::ArityMismatch {
                    exec_count: *exec_count,
                    ghost_count: *ghost_count,
                }
            }
            ShapeMismatch::VariantNameMismatch { index } => {
                ShapeMismatch::VariantNameMismatch { index: *index }
            }
            ShapeMismatch::FieldNameMismatch { index } => {
                ShapeMismatch::FieldNameMismatch { index: *index }
            }
            ShapeMismatch::FieldEncodingIncompatible { index } => {
                ShapeMismatch::FieldEncodingIncompatible { index: *index }
            }
            ShapeMismatch::NatLitExceedsCap { bits } => {
                ShapeMismatch::NatLitExceedsCap { bits: *bits }
            }
        }
    }
}

impl Eq for ShapeMismatch {
    open(pub) fn eq(&self, other: &ShapeMismatch) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        match (self, other) {
            (ShapeMismatch::NotDataDecl, ShapeMismatch::NotDataDecl) => true,
            (ShapeMismatch::TargetNotGhost, ShapeMismatch::TargetNotGhost) => true,
            (ShapeMismatch::KindMismatch, ShapeMismatch::KindMismatch) => true,
            (
                ShapeMismatch::ArityMismatch { exec_count: a1, ghost_count: b1 },
                ShapeMismatch::ArityMismatch { exec_count: a2, ghost_count: b2 },
            ) => *a1 == *a2 && *b1 == *b2,
            (
                ShapeMismatch::VariantNameMismatch { index: a },
                ShapeMismatch::VariantNameMismatch { index: b },
            ) => *a == *b,
            (
                ShapeMismatch::FieldNameMismatch { index: a },
                ShapeMismatch::FieldNameMismatch { index: b },
            ) => *a == *b,
            (
                ShapeMismatch::FieldEncodingIncompatible { index: a },
                ShapeMismatch::FieldEncodingIncompatible { index: b },
            ) => *a == *b,
            (
                ShapeMismatch::NatLitExceedsCap { bits: a },
                ShapeMismatch::NatLitExceedsCap { bits: b },
            ) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ShapeMismatch::eq]);
}

// ---- Ghost Specifications of Validity & Linear Node Budgets -----------------------------------

/// Ghost predicate characterizing declarations eligible for `#[derive(Quote)]`: executable,
/// non-linear `struct` and `enum` declarations only.
pub open(pub) ghost fn quote_shape_supported(d: &DeclInfo) -> bool {
    !d.is_ghost() && !d.is_linear() && match d.shape() {
        Shape::Struct(_) => true,
        Shape::Enum(_) => true,
        _ => false,
    }
}

/// Ghost predicate asserting that `enc` obeys the kernel data rules (in particular, any single
/// `Nat` literal stays within `MAX_QUOTE_NAT_LIT_BITS == 4096` bits).
pub open(pub) ghost fn encoding_obeys_kernel_data_rules(enc: QuoteFieldEncoding) -> bool {
    match enc {
        QuoteFieldEncoding::Direct => true,
        QuoteFieldEncoding::BalancedTree => true,
        QuoteFieldEncoding::Radix16 => true,
        QuoteFieldEncoding::MutualVals => true,
        QuoteFieldEncoding::ValRadix16 => true,
        QuoteFieldEncoding::OptValRadix16 => true,
        QuoteFieldEncoding::MutualList => true,
        QuoteFieldEncoding::BoundedNatLit { max_bits } => max_bits <= MAX_QUOTE_NAT_LIT_BITS,
    }
}

/// Linear arena-node bound for quoting a balanced `pcb::tree::Tree` literal with `n` entries
/// (`1` `Tree::Leaf` plus at most `5` nodes per `Tree::Node(l, k, v, r)` application).
pub open(pub) ghost fn balanced_tree_nodes(n: Nat) -> Nat {
    1 + 5 * n
}

/// Linear arena-node bound for quoting a fixed-height 16-way `pcb::radix::Radix` (or
/// `pcb::corelang::val::ValRadix`) literal with `n` populated entries.
pub open(pub) ghost fn radix16_nodes(n: Nat) -> Nat {
    1 + 19 * n
}

/// Linear arena-node bound for quoting an unnested mutual `pcb::corelang::val::Vals` list
/// (`1` `Vals::Nil` plus `3` nodes per `Vals::Cons(v, rest)`).
pub open(pub) ghost fn mutual_vals_nodes(n: Nat) -> Nat {
    1 + 3 * n
}

/// Ghost sum of `Quote::quote_nodes` across the first `n` `(K, V)` entries of `entries`, plus the
/// Balanced-tree structural overhead (`balanced_tree_nodes(n)`).
pub open(pub) ghost fn tree_quote_nodes<K: Quote, V: Quote>(
    entries: &[(K, V)],
    n: usize,
) -> Nat
    requires n <= entries.len()
    decreases n
{
    if n == 0usize {
        1
    } else {
        tree_quote_nodes(entries, n - 1usize)
            + 5
            + (entries[n - 1usize].0.quote_nodes() as Nat)
            + (entries[n - 1usize].1.quote_nodes() as Nat)
    }
}

/// Ghost sum of `Quote::quote_nodes` across the first `n` elements of `elems`.
pub open(pub) ghost fn elems_quote_nodes<V: Quote>(elems: &[V], n: usize) -> Nat
    requires n <= elems.len()
    decreases n
{
    if n == 0usize {
        0
    } else {
        elems_quote_nodes(elems, n - 1usize) + (elems[n - 1usize].quote_nodes() as Nat)
    }
}

// ---- Ghost Saturating Arithmetic for Generated `quote_nodes` Bounds ---------------------------------

/// Overflow-free saturating `usize` addition for generated `Quote::quote_nodes` bounds.
pub open(pub) ghost fn sat_add_usize(a: usize, b: usize) -> (r: usize)
    ensures ((a as Nat) + (b as Nat) <= (usize::MAX as Nat)) ==> ((r as Nat) == (a as Nat) + (b as Nat))
{
    if a <= (usize::MAX - b) {
        a + b
    } else {
        usize::MAX
    }
}

/// Overflow-free saturating `usize` multiplication for generated `Quote::quote_nodes` bounds.
pub open(pub) ghost fn sat_mul_usize(a: usize, b: usize) -> (r: usize)
    ensures ((a as Nat) * (b as Nat) <= (usize::MAX as Nat)) ==> ((r as Nat) == (a as Nat) * (b as Nat))
{
    if b == 0usize {
        0usize
    } else if a <= (usize::MAX / b) {
        a * b
    } else {
        usize::MAX
    }
}

// ---- Runtime Literal Builders Invoked by Generated `Quote` Impls ------------------------------

/// Interns a `"::"`- or `"."`-separated qualified name into builder `b`.
fn intern_qualified_name<B: Build>(
    b: &mut B,
    s: &str,
) -> (id: NameId) with B::E
    ensures b.valid_name(id)
{
    let bs = s.as_bytes();
    let len = s.len();
    let mut cur = NameId::ANONYMOUS;
    let mut start: usize = 0usize;
    let mut pos: usize = 0usize;
    while pos < len
        invariant start <= pos && pos <= len
        invariant b.valid_name(cur)
        decreases len - pos
    {
        if (pos + 1usize) < len && bs[pos] == b':' && bs[pos + 1usize] == b':' {
            if pos > start && s.is_char_boundary(start) && s.is_char_boundary(pos) {
                cur = b.name_str(cur, s.sub_slice(start, pos));
            }
            pos += 2usize;
            start = pos;
        } else if bs[pos] == b'.' {
            if pos > start && s.is_char_boundary(start) && s.is_char_boundary(pos) {
                cur = b.name_str(cur, s.sub_slice(start, pos));
            }
            pos += 1usize;
            start = pos;
        } else {
            pos += 1usize;
        }
    }
    if start < len && s.is_char_boundary(start) && s.is_char_boundary(len) {
        cur = b.name_str(cur, s.sub_slice(start, len));
    }
    cur
}

/// Emits a zero-level kernel constant `Const { name, levels: [] }` from a qualified name string.
pub fn quote_const_by_name<B: Build>(
    b: &mut B,
    name: &str,
) -> (t: TermId) with B::E + Alloc
    ensures b.valid_term(t)
{
    let nid = intern_qualified_name(b, name);
    b.const_term(nid, &[])
}

/// Emits a left-associative constructor application `ctor args[0] .. args[n-1]` in builder `b`.
pub fn quote_ctor_app_by_name<B: Build>(
    b: &mut B,
    ctor_name: &str,
    args: &[TermId],
) -> (t: TermId) with B::E + Alloc
    requires forall i in 0usize..args.len() { b.valid_term(args[i]) }
    ensures b.valid_term(t)
{
    let nid = intern_qualified_name(b, ctor_name);
    let head = b.const_term(nid, &[]);
    b.app_many(head, args)
}

/// Recursive midpoint balanced-tree literal builder over `entries[lo..hi]`.
fn quote_balanced_tree_range<K: Quote, V: Quote, B: Build>(
    b: &mut B,
    entries: &[(K, V)],
    lo: usize,
    hi: usize,
    c_leaf: TermId,
    c_node: TermId,
) -> (t: TermId) with B::E + Alloc
    requires lo <= hi && hi <= entries.len()
    requires b.valid_term(c_leaf) && b.valid_term(c_node)
    ensures b.valid_term(t)
    decreases hi - lo
{
    if lo == hi {
        return c_leaf;
    }
    let mid = lo + ((hi - lo) / 2usize);
    let left = quote_balanced_tree_range(b, entries, lo, mid, c_leaf, c_node);
    let k_term = entries[mid].0.quote(b);
    let v_term = entries[mid].1.quote(b);
    let right = quote_balanced_tree_range(b, entries, mid + 1usize, hi, c_leaf, c_node);
    let t1 = b.app(c_node, left);
    let t2 = b.app(t1, k_term);
    let t3 = b.app(t2, v_term);
    b.app(t3, right)
}

/// Recursive low-nibble-first 16-way radix literal builder matching `Pcb.Radix.get` (`idx % 16`
/// selects the child, `idx / 16` recurses into the child, `Radix.lean`).
fn quote_radix16_rec<V: Quote, B: Build>(
    b: &mut B,
    elems: &[V],
    start: usize,
    stride: usize,
    count: usize,
    c_empty: TermId,
    c_leaf: TermId,
    c_node: TermId,
) -> (t: TermId) with B::E + Alloc
    requires count == 0usize
        || (stride >= 1usize
            && start < elems.len()
            && (start as Nat) + (((count - 1usize) as Nat) * (stride as Nat)) < (elems.len() as Nat))
    requires b.valid_term(c_empty) && b.valid_term(c_leaf) && b.valid_term(c_node)
    ensures b.valid_term(t)
    decreases count
{
    if count == 0usize {
        return c_empty;
    }
    if count == 1usize {
        let v_term = elems[start].quote(b);
        return b.app(c_leaf, v_term);
    }
    let mut children: [TermId; 16] = [
        c_empty, c_empty, c_empty, c_empty,
        c_empty, c_empty, c_empty, c_empty,
        c_empty, c_empty, c_empty, c_empty,
        c_empty, c_empty, c_empty, c_empty,
    ];
    for r in 0usize..RADIX_BRANCH_FACTOR {
        if r < count {
            let child_count = ((count - 1usize - r) / RADIX_BRANCH_FACTOR) + 1usize;
            let child_start = start + (r * stride);
            let child_stride = if child_count > 1usize {
                stride * RADIX_BRANCH_FACTOR
            } else {
                stride
            };
            children[r] = quote_radix16_rec(
                b,
                elems,
                child_start,
                child_stride,
                child_count,
                c_empty,
                c_leaf,
                c_node,
            );
        }
    }
    let sz_lit = b.nat_lit(count as u64);
    let mut node = b.app(c_node, sz_lit);
    for r in 0usize..RADIX_BRANCH_FACTOR
        invariant b.valid_term(node)
    {
        node = b.app(node, children[r]);
    }
    node
}

/// Folds `elems` right-to-left into a `Nil`/`Cons` kernel list given pre-built constructor terms.
fn quote_nil_cons_list<V: Quote, B: Build>(
    b: &mut B,
    c_nil: TermId,
    c_cons: TermId,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires b.valid_term(c_nil) && b.valid_term(c_cons)
    ensures b.valid_term(t)
{
    let mut acc = c_nil;
    let mut rem = elems.len();
    while rem > 0usize
        invariant rem <= elems.len()
        invariant b.valid_term(acc)
        decreases rem
    {
        rem -= 1usize;
        let v_term = elems[rem].quote(b);
        let cons_hd = b.app(c_cons, v_term);
        acc = b.app(cons_hd, acc);
    }
    acc
}

/// Emits a balanced literal `pcb::tree::Tree<K::G, V::G>` (`Tree::Leaf` / `Tree::Node`) from
/// sorted `(key, value)` slice `entries` via midpoint recursion.
///
/// Never emits in-kernel insertion or tree construction calls; the resulting term is a closed
/// literal balanced tree read directly by `Pcb.Tree.get`.
pub fn quote_balanced_tree<K: Quote, V: Quote, B: Build>(
    b: &mut B,
    entries: &[(K, V)],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= tree_quote_nodes(entries, entries.len()) && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
    let n_tree = b.name_str(n_pcb, "Tree");
    let n_leaf = b.name_str(n_tree, "leaf");
    let n_node = b.name_str(n_tree, "node");
    let k_ty = K::quote_ty(b);
    let v_ty = V::quote_ty(b);
    let u0 = b.level_zero();
    let u0_pair: [LevelId; 2] = [u0, u0];
    let c_leaf_raw = b.const_term(n_leaf, u0_pair.as_slice());
    let c_leaf_k = b.app(c_leaf_raw, k_ty);
    let c_leaf = b.app(c_leaf_k, v_ty);
    let c_node_raw = b.const_term(n_node, u0_pair.as_slice());
    let c_node_k = b.app(c_node_raw, k_ty);
    let c_node = b.app(c_node_k, v_ty);
    quote_balanced_tree_range(b, entries, 0usize, entries.len(), c_leaf, c_node)
}

/// Emits a fixed-height 16-way literal `pcb::radix::Radix<V::G>` (`Radix::Empty` / `Radix::Leaf`
/// / `Radix::Node` with precomputed O(1) cached leaf counts) from dense slice `elems`.
pub fn quote_radix16<V: Quote, B: Build>(
    b: &mut B,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= radix16_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
    let n_radix = b.name_str(n_pcb, "Radix");
    let n_empty = b.name_str(n_radix, "empty");
    let n_leaf = b.name_str(n_radix, "leaf");
    let n_node = b.name_str(n_radix, "node");
    let v_ty = V::quote_ty(b);
    let u0 = b.level_zero();
    let u0_slice: [LevelId; 1] = [u0];
    let c_empty_raw = b.const_term(n_empty, u0_slice.as_slice());
    let c_empty = b.app(c_empty_raw, v_ty);
    let c_leaf_raw = b.const_term(n_leaf, u0_slice.as_slice());
    let c_leaf = b.app(c_leaf_raw, v_ty);
    let c_node_raw = b.const_term(n_node, u0_slice.as_slice());
    let c_node = b.app(c_node_raw, v_ty);
    quote_radix16_rec(b, elems, 0usize, 1usize, elems.len(), c_empty, c_leaf, c_node)
}

/// Emits an unnested mutual `pcb::corelang::val::Vals` literal (`Vals::Nil` / `Vals::Cons`) from
/// sequential slice `elems` (`numNested == 0`).
pub fn quote_mutual_vals<V: Quote, B: Build>(
    b: &mut B,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= mutual_vals_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
    let n_vals = b.name_str(n_pcb, "Vals");
    let n_nil = b.name_str(n_vals, "nil");
    let n_cons = b.name_str(n_vals, "cons");
    let c_nil = b.const_term(n_nil, &[]);
    let c_cons = b.const_term(n_cons, &[]);
    quote_nil_cons_list(b, c_nil, c_cons, elems)
}

/// Emits an unnested fixed-height 16-way `pcb::corelang::val::ValRadix` literal (`ValRadix::Empty`
/// / `ValRadix::Leaf` / `ValRadix::Node`) from dense slice `elems`.
pub fn quote_val_radix16<V: Quote, B: Build>(
    b: &mut B,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= radix16_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
    let n_vr = b.name_str(n_pcb, "ValRadix");
    let n_empty = b.name_str(n_vr, "empty");
    let n_leaf = b.name_str(n_vr, "leaf");
    let n_node = b.name_str(n_vr, "node");
    let c_empty = b.const_term(n_empty, &[]);
    let c_leaf = b.const_term(n_leaf, &[]);
    let c_node = b.const_term(n_node, &[]);
    quote_radix16_rec(b, elems, 0usize, 1usize, elems.len(), c_empty, c_leaf, c_node)
}

/// Emits an unnested fixed-height 16-way `pcb::corelang::tok::OptValRadix` literal
/// (`OptValRadix::Empty` / `OptValRadix::Leaf` / `OptValRadix::Node`) from dense slice `elems`.
pub fn quote_opt_val_radix16<V: Quote, B: Build>(
    b: &mut B,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= radix16_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_pcb = b.name_str(NameId::ANONYMOUS, "Pcb");
    let n_ovr = b.name_str(n_pcb, "OptValRadix");
    let n_empty = b.name_str(n_ovr, "empty");
    let n_leaf = b.name_str(n_ovr, "leaf");
    let n_node = b.name_str(n_ovr, "node");
    let c_empty = b.const_term(n_empty, &[]);
    let c_leaf = b.const_term(n_leaf, &[]);
    let c_node = b.const_term(n_node, &[]);
    quote_radix16_rec(b, elems, 0usize, 1usize, elems.len(), c_empty, c_leaf, c_node)
}

/// Emits an unnested mutual `Nil`/`Cons` list (`pcb::spec::CoreExprs` or `pcb::sim::rule::SymPats`)
/// from sequential slice `elems` (`numNested == 0`).
pub fn quote_mutual_list<V: Quote, B: Build>(
    b: &mut B,
    nil_ctor: Path,
    cons_ctor: Path,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= mutual_vals_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_nil = intern_qualified_name(b, nil_ctor.as_str());
    let n_cons = intern_qualified_name(b, cons_ctor.as_str());
    let c_nil = b.const_term(n_nil, &[]);
    let c_cons = b.const_term(n_cons, &[]);
    quote_nil_cons_list(b, c_nil, c_cons, elems)
}

/// Emits an unnested mutual `Nil`/`Cons` list from explicit Lean kernel constructor names
/// (`"Pcb.CoreExprs.nil"` / `"Pcb.CoreExprs.cons"` or `"Pcb.SymPats.nil"` / `"Pcb.SymPats.cons"`).
pub fn quote_mutual_list_named<V: Quote, B: Build>(
    b: &mut B,
    nil_name: &str,
    cons_name: &str,
    elems: &[V],
) -> (t: TermId) with B::E + Alloc
    requires exists cap: usize {
        (cap as Nat) >= mutual_vals_nodes(elems.len() as Nat) + elems_quote_nodes(elems, elems.len())
            && b.has_capacity(cap)
    }
    ensures b.valid_term(t)
{
    let n_nil = intern_qualified_name(b, nil_name);
    let n_cons = intern_qualified_name(b, cons_name);
    let c_nil = b.const_term(n_nil, &[]);
    let c_cons = b.const_term(n_cons, &[]);
    quote_nil_cons_list(b, c_nil, c_cons, elems)
}

/// Emits a packed little-endian `u64` limb slice (`ir::BitSet.limbs`) as a kernel `Nat` literal
/// bounded by Rule the `MAX_QUOTE_NAT_LIT_BITS` (`4096` bits = 64 limbs).
pub fn quote_nat_limbs<B: Build>(
    b: &mut B,
    limbs: &[u64],
) -> (t: TermId) with B::E + Alloc
    requires (limbs.len() as Nat) * 64 <= (MAX_QUOTE_NAT_LIT_BITS as Nat)
        && b.has_capacity(2usize)
    ensures b.valid_term(t)
{
    let mut len = limbs.len();
    while len > 0usize && limbs[len - 1usize] == 0u64
        invariant len <= limbs.len()
        decreases len
    {
        len -= 1usize;
    }
    if len == 0usize {
        b.nat_lit(0u64)
    } else if len == 1usize {
        b.nat_lit(limbs[0usize])
    } else {
        b.big_nat_lit(&limbs[0usize..len])
    }
}

// ---- Mirror Shape Checker & `#[deriver(Quote)]` Implementation --------------------------------------

/// Checks exec declaration `exec_decl` against its `#[quote_of(ghost_target)]` `pcb` ghost
/// declaration, returning the verified per-field `QuoteFieldEncoding` sequence or a
/// `ShapeMismatch` refusing any kind, arity, name, or encoding discrepancy.
///
/// Single-field container/newtype mirrors (`ir::Tree`/`ir::MachIfaces` -> `pcb::tree::Tree`,
/// `ir::Radix` -> `pcb::radix::Radix`, `ir::BitSet` -> `Nat`, `ir::TyIx` -> `pcb::corelang::types::TyIx`)
/// validate their single field encoding directly; all other struct/enum mirrors must match the
/// ghost target's kind, arity, variant names/order, field names, and field encodings 1-to-1.
pub fn check_mirror_shape(
    exec_decl: &DeclInfo,
    ghost_target: Path,
) -> (r: Result<Vec<QuoteFieldEncoding>, ShapeMismatch>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(encs) => quote_shape_supported(exec_decl)
            && forall i in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[i]) },
        Result::Err(_) => true,
    }
{
    if exec_decl.is_ghost() || exec_decl.is_linear() {
        return Result::Err(ShapeMismatch::NotDataDecl);
    }
    let exec_is_data = match exec_decl.shape() {
        Shape::Struct(_) => true,
        Shape::Enum(_) => true,
        _ => false,
    };
    if !exec_is_data {
        return Result::Err(ShapeMismatch::NotDataDecl);
    }

    let Option::Some(ghost_decl) = DeclInfo::lookup(ghost_target) else {
        return Result::Err(ShapeMismatch::TargetNotGhost);
    };
    if !ghost_decl.is_ghost() {
        return Result::Err(ShapeMismatch::TargetNotGhost);
    }

    // Single-field container / newtype mirrors (`Tree`, `Radix`, `ValRadix`, `OptValRadix`,
    // `Vals`, `BitSet -> Nat`, `TyIx -> TypeAlias`).
    if let Shape::Struct(efields) = exec_decl.shape() {
        if efields.len() == 1usize {
            if let Option::Some(container_enc) = classify_single_field_container_target(
                &efields[0usize],
                ghost_target,
                &ghost_decl,
            ) {
                let mut encs: Vec<QuoteFieldEncoding> = Vec::new();
                encs.push(container_enc);
                return Result::Ok(encs);
            }
        }
    }

    let exec_self_ty = exec_decl.self_ty();
    match (exec_decl.shape(), ghost_decl.shape()) {
        (Shape::Struct(efields), Shape::Struct(gfields)) => {
            if efields.len() != gfields.len() {
                return Result::Err(ShapeMismatch::ArityMismatch {
                    exec_count: efields.len(),
                    ghost_count: gfields.len(),
                });
            }
            let mut encs: Vec<QuoteFieldEncoding> = Vec::new();
            let mut i: usize = 0usize;
            while i < efields.len()
                invariant i <= efields.len() && encs.len() == i
                invariant forall j in 0usize..i { encoding_obeys_kernel_data_rules(encs[j]) }
                decreases efields.len() - i
            {
                Steps::tick(1u64);
                if !field_names_match(&efields[i], &gfields[i]) {
                    return Result::Err(ShapeMismatch::FieldNameMismatch { index: i });
                }
                let enc = classify_mirror_field_encoding(
                    exec_self_ty,
                    ghost_decl.name(),
                    "",
                    i,
                    &efields[i],
                    &gfields[i],
                )?;
                encs.push(enc);
                i += 1usize;
            }
            Result::Ok(encs)
        }
        (Shape::Enum(evars), Shape::Enum(gvars)) => {
            if evars.len() != gvars.len() {
                return Result::Err(ShapeMismatch::ArityMismatch {
                    exec_count: evars.len(),
                    ghost_count: gvars.len(),
                });
            }
            let mut encs: Vec<QuoteFieldEncoding> = Vec::new();
            let mut v: usize = 0usize;
            while v < evars.len()
                invariant v <= evars.len()
                invariant forall j in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[j]) }
                decreases evars.len() - v
            {
                Steps::tick(1u64);
                if evars[v].name() != gvars[v].name() {
                    return Result::Err(ShapeMismatch::VariantNameMismatch { index: v });
                }
                let efs = evars[v].fields();
                let gfs = gvars[v].fields();
                if efs.len() != gfs.len() {
                    return Result::Err(ShapeMismatch::ArityMismatch {
                        exec_count: efs.len(),
                        ghost_count: gfs.len(),
                    });
                }
                let mut f: usize = 0usize;
                while f < efs.len()
                    invariant f <= efs.len()
                    invariant forall j in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[j]) }
                    decreases efs.len() - f
                {
                    Steps::tick(1u64);
                    if !field_names_match(&efs[f], &gfs[f]) {
                        return Result::Err(ShapeMismatch::FieldNameMismatch { index: f });
                    }
                    let enc = classify_mirror_field_encoding(
                        exec_self_ty,
                        ghost_decl.name(),
                        evars[v].name(),
                        f,
                        &efs[f],
                        &gfs[f],
                    )?;
                    encs.push(enc);
                    f += 1usize;
                }
                v += 1usize;
            }
            Result::Ok(encs)
        }
        (Shape::Struct(_), Shape::Enum(_)) => Result::Err(ShapeMismatch::KindMismatch),
        (Shape::Enum(_), Shape::Struct(_)) => Result::Err(ShapeMismatch::KindMismatch),
        _ => Result::Err(ShapeMismatch::NotDataDecl),
    }
}

/// Converts a `ShapeMismatch` into a pointed `MetaErr` anchored at `target`.
pub fn mismatch_to_meta_err(target: Path, m: ShapeMismatch) -> (err: MetaErr)
    ensures err == err
{
    match m {
        ShapeMismatch::NotDataDecl => {
            MetaErr::at_path(target, "`#[derive(Quote)]` requires a `struct` or `enum` declaration")
        }
        ShapeMismatch::TargetNotGhost => {
            MetaErr::at_path(target, "`#[quote_of(..)]` target must be a `ghost` declaration")
        }
        ShapeMismatch::KindMismatch => {
            MetaErr::at_path(target, "`#[quote_of(..)]` shape mismatch: `struct` vs `enum` kind differs")
        }
        ShapeMismatch::ArityMismatch { exec_count: _, ghost_count: _ } => {
            MetaErr::at_path(target, "`#[quote_of(..)]` shape mismatch: field or variant arity differs")
        }
        ShapeMismatch::VariantNameMismatch { index: _ } => {
            MetaErr::at_path(target, "`#[quote_of(..)]` shape mismatch: variant name or order differs")
        }
        ShapeMismatch::FieldNameMismatch { index: _ } => {
            MetaErr::at_path(target, "`#[quote_of(..)]` shape mismatch: field name differs")
        }
        ShapeMismatch::FieldEncodingIncompatible { index: _ } => {
            MetaErr::at_path(
                target,
                "`#[quote_of(..)]` field violates literal encoding (`Tree` / `Radix` / `Vals` / `Quote`)",
            )
        }
        ShapeMismatch::NatLitExceedsCap { bits: _ } => {
            MetaErr::at_path(
                target,
                "`#[derive(Quote)]` field exceeds 4096-bit `Nat` literal cap; encode as `Radix`",
            )
        }
    }
}

/// Derives `door::api::Quote` for an executable, non-linear `struct` or `enum`.
///
/// - When `#[quote_of(pcb::Path)]` is attached, verifies exact constructor/field shape agreement
///   against `pcb::Path` (refusing any mismatch) and binds `ghost type G = pcb::Path;`.
/// - When `#[quote_of(..)]` is absent, validates field encodings for self-quoting
///   (`ghost type G = Self;`).
/// - Emits kernel literal builders (`quote_balanced_tree`, `quote_radix16`,
///   `quote_mutual_vals`, `quote_val_radix16`, and direct `.quote(b)` calls) via `.member()` and
///   match-arm list splices.
#[deriver(Quote)]
pub fn derive_quote(d: &DeclInfo) -> (r: Result<Items, MetaErr>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(items) => quote_shape_supported(d) && items.len() >= 1,
        Result::Err(_) => true,
    }
{
    if d.is_ghost() || d.is_linear() {
        return Result::Err(MetaErr::at_path(
            d.path(),
            "cannot derive `Quote` on a `ghost` or `linear` declaration",
        ));
    }
    let target_opt = find_quote_of_target(d);
    let (ghost_ty, encodings) = match target_opt {
        Option::Some(target_path) => {
            let encs = match check_mirror_shape(d, target_path) {
                Result::Ok(es) => es,
                Result::Err(mm) => return Result::Err(mismatch_to_meta_err(d.path(), mm)),
            };
            let gty = path_to_quoted_type(target_path, d);
            (gty, encs)
        }
        Option::None => {
            let encs = match check_self_quote_kernel_data_rules(d) {
                Result::Ok(es) => es,
                Result::Err(mm) => return Result::Err(mismatch_to_meta_err(d.path(), mm)),
            };
            (quote type(Self), encs)
        }
    };

    let (ty_nodes_expr, val_nodes_expr, quote_ty_body, quote_body) = match d.shape() {
        Shape::Struct(fields) => {
            if encodings.len() != fields.len() {
                return Result::Err(mismatch_to_meta_err(
                    d.path(),
                    ShapeMismatch::ArityMismatch {
                        exec_count: fields.len(),
                        ghost_count: encodings.len(),
                    },
                ));
            }
            let mut field_terms: Vec<QuotedExpr> = Vec::new();
            for i in 0usize..fields.len()
                invariant field_terms.len() == i
            {
                Steps::tick(1u64);
                let f = &fields[i];
                let m = f.member();
                let term_expr = match encodings[i] {
                    QuoteFieldEncoding::Direct => quote expr(self.$m.quote(b)),
                    QuoteFieldEncoding::BalancedTree => {
                        quote expr(derive::quote::quote_balanced_tree(b, self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::Radix16 => {
                        quote expr(derive::quote::quote_radix16(b, self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::MutualVals => {
                        quote expr(derive::quote::quote_mutual_vals(b, self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::ValRadix16 => {
                        quote expr(derive::quote::quote_val_radix16(b, self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::OptValRadix16 => {
                        quote expr(derive::quote::quote_opt_val_radix16(b, self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::MutualList => {
                        build_mutual_list_quote_expr(d, target_opt, i, quote expr(self.$m.as_slice()))
                    }
                    QuoteFieldEncoding::BoundedNatLit { max_bits: _ } => {
                        quote expr(derive::quote::quote_nat_limbs(b, self.$m.as_slice()))
                    }
                };
                field_terms.push(term_expr);
            }
            let ty_n = build_struct_ty_nodes(d, fields);
            let val_n = build_struct_val_nodes(d, fields, encodings.as_slice());
            let q_ty = build_type_term_expr(d, target_opt);
            let q_val = build_struct_ctor_app_expr(d, target_opt, fields, field_terms.as_slice());
            (ty_n, val_n, q_ty, q_val)
        }
        Shape::Enum(variants) => {
            let mut arms: Vec<QuotedArm> = Vec::new();
            for i in 0usize..variants.len()
                invariant arms.len() == i
            {
                Steps::tick(1u64);
                let v = &variants[i];
                let (pat, expr) = variant_quote_arm(d, target_opt, v, i, encodings.as_slice());
                arms.push(quote arm($pat => $expr));
            }
            let ty_n = build_enum_ty_nodes(d, variants);
            let val_n = build_enum_val_nodes(d, variants, encodings.as_slice());
            let q_ty = build_type_term_expr(d, target_opt);
            let q_val = quote expr(match self { $arms });
            (ty_n, val_n, q_ty, q_val)
        }
        Shape::Effect(_) => return Result::Err(MetaErr::unsupported(d, "Quote")),
        _ => return Result::Err(MetaErr::unsupported(d, "Quote")),
    };

    let g = d.generics();
    let ty = d.self_ty();
    let w = build_quote_where_preds(d, target_opt);
    let items = quote {
        impl<$g> Quote for $ty where $w {
            ghost type G = $ghost_ty;

            open(pub) ghost fn quote_ty_nodes() -> usize {
                $ty_nodes_expr
            }

            open(pub) ghost fn quote_nodes(&self) -> usize {
                $val_nodes_expr
            }

            fn quote_ty<B: Build>(b: &mut B) -> (ty: TermId) with B::E + Alloc {
                $quote_ty_body
            }

            fn quote<B: Build>(&self, b: &mut B) -> (t: TermId) with B::E + Alloc {
                $quote_body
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

/// Returns `true` when `haystack` ends with `suffix`.
fn str_ends_with(haystack: &str, suffix: &str) -> bool {
    let hb = haystack.as_bytes();
    let sb = suffix.as_bytes();
    if sb.len() > hb.len() {
        return false;
    }
    let off = hb.len() - sb.len();
    for i in 0usize..sb.len() {
        if hb[off + i] != sb[i] {
            return false;
        }
    }
    true
}

/// Returns `true` when `needle` occurs anywhere inside `haystack`.
fn str_contains(haystack: &str, needle: &str) -> bool {
    let hb = haystack.as_bytes();
    let nb = needle.as_bytes();
    if nb.len() == 0usize {
        return true;
    }
    if nb.len() > hb.len() {
        return false;
    }
    let limit = hb.len() - nb.len();
    let mut i: usize = 0usize;
    while i <= limit
        invariant i <= limit + 1usize
        decreases (limit + 1usize) - i
    {
        let mut matched: bool = true;
        for j in 0usize..nb.len() {
            if hb[i + j] != nb[j] {
                matched = false;
            }
        }
        if matched {
            return true;
        }
        i += 1usize;
    }
    false
}

/// Strips optional surrounding double quotes `"..."` from an attribute literal token.
fn strip_attr_quotes(raw: &str) -> &str {
    let bs = raw.as_bytes();
    let len = raw.len();
    if len >= 2usize
        && bs[0usize] == b'"'
        && bs[len - 1usize] == b'"'
        && raw.is_char_boundary(1usize)
        && raw.is_char_boundary(len - 1usize)
    {
        raw.sub_slice(1usize, len - 1usize)
    } else {
        raw
    }
}

/// Compares field names of an exec field and its paired ghost field (`None` matches tuple fields).
fn field_names_match(ef: &FieldInfo, gf: &FieldInfo) -> bool {
    match (ef.name(), gf.name()) {
        (Option::Some(en), Option::Some(gn)) => en == gn,
        (Option::None, Option::None) => true,
        _ => false,
    }
}

/// Classifies a single-field container/newtype mirror (`Tree`, `Radix`, `ValRadix`, `OptValRadix`,
/// `Vals`, `BitSet -> Nat`, or `TypeAlias` such as `TyIx`).
fn classify_single_field_container_target(
    field: &FieldInfo,
    ghost_target: Path,
    ghost_decl: &DeclInfo,
) -> (enc: Option<QuoteFieldEncoding>)
    ensures match enc {
        Option::Some(e) => encoding_obeys_kernel_data_rules(e),
        Option::None => true,
    }
{
    let gt_str = ghost_target.as_str();
    if str_ends_with(gt_str, "::Tree") || gt_str == "Tree" {
        return Option::Some(QuoteFieldEncoding::BalancedTree);
    }
    if str_ends_with(gt_str, "::Radix") || gt_str == "Radix" {
        return Option::Some(QuoteFieldEncoding::Radix16);
    }
    if str_ends_with(gt_str, "::ValRadix") || gt_str == "ValRadix" {
        return Option::Some(QuoteFieldEncoding::ValRadix16);
    }
    if str_ends_with(gt_str, "::OptValRadix") || gt_str == "OptValRadix" {
        return Option::Some(QuoteFieldEncoding::OptValRadix16);
    }
    if str_ends_with(gt_str, "::Vals") || gt_str == "Vals" {
        return Option::Some(QuoteFieldEncoding::MutualVals);
    }
    if str_ends_with(gt_str, "::Nat") || gt_str == "Nat" {
        if field.ty() == quote type(Vec<u64>) || field.ty() == quote type(&[u64]) {
            return Option::Some(QuoteFieldEncoding::BoundedNatLit {
                max_bits: MAX_QUOTE_NAT_LIT_BITS,
            });
        }
        return Option::Some(QuoteFieldEncoding::Direct);
    }
    match ghost_decl.shape() {
        Shape::TypeAlias(_) => Option::Some(QuoteFieldEncoding::Direct),
        _ => Option::None,
    }
}

/// Determines the verified `QuoteFieldEncoding` for a paired `(exec_field, ghost_field)`.
fn classify_mirror_field_encoding(
    exec_self_ty: QuotedType,
    ghost_decl_name: &str,
    variant_name: &str,
    field_idx: usize,
    ef: &FieldInfo,
    gf: &FieldInfo,
) -> (r: Result<QuoteFieldEncoding, ShapeMismatch>)
    ensures match r {
        Result::Ok(e) => encoding_obeys_kernel_data_rules(e),
        Result::Err(_) => true,
    }
{
    let vec_self_ty = quote type(Vec<$exec_self_ty>);
    if ef.ty() == quote type(Vec<u64>) && gf.ty() == quote type(Nat) {
        return Result::Ok(QuoteFieldEncoding::BoundedNatLit {
            max_bits: MAX_QUOTE_NAT_LIT_BITS,
        });
    }
    if ef.ty() == vec_self_ty {
        if ghost_decl_name == "Val" {
            return Result::Ok(QuoteFieldEncoding::ValRadix16);
        }
        if ghost_decl_name == "CoreExpr" || ghost_decl_name == "SymPat" {
            return Result::Ok(QuoteFieldEncoding::MutualList);
        }
    }
    if ghost_decl_name == "Tok" && variant_name == "Cells" && field_idx == 2usize {
        return Result::Ok(QuoteFieldEncoding::OptValRadix16);
    }
    if ghost_decl_name == "Tok" && variant_name == "Bytes" && field_idx == 1usize {
        return Result::Ok(QuoteFieldEncoding::Radix16);
    }
    Result::Ok(QuoteFieldEncoding::Direct)
}

/// Extracts the `#[kernel("...")]` Lean kernel constant name from `d.attr_uses()`, if present.
fn find_kernel_attr_name(d: &DeclInfo) -> Option<&str> {
    let uses = d.attr_uses();
    for i in 0usize..uses.len() {
        let u = &uses[i];
        let ap = u.attr_path.as_str();
        if ap == "kernel" || str_ends_with(ap, "::kernel") {
            if u.args.len() >= 1usize {
                if let Option::Some(lit) = u.args[0usize].lit {
                    return Option::Some(strip_attr_quotes(lit));
                }
            }
        }
    }
    Option::None
}

/// Returns the canonical Lean kernel type name for `d` (preferring `#[quote_of(target)]`'s
/// `#[kernel("...")]` binding when available, otherwise converting `"::"` to `"."`).
fn kernel_name_for_decl(d: &DeclInfo, target: Option<Path>) -> (name: String) with Alloc
    ensures !name.as_str().is_empty()
{
    match target {
        Option::Some(tp) => {
            if let Option::Some(gd) = DeclInfo::lookup(tp) {
                if let Option::Some(kn) = find_kernel_attr_name(&gd) {
                    if !kn.is_empty() {
                        return String::from_str(kn);
                    }
                }
            }
            path_to_dotted_name(tp.as_str())
        }
        Option::None => {
            if let Option::Some(kn) = find_kernel_attr_name(d) {
                if !kn.is_empty() {
                    return String::from_str(kn);
                }
            }
            path_to_dotted_name(d.path().as_str())
        }
    }
}

/// Converts a `"::"`-separated path string into a `"."`-separated kernel name string.
fn path_to_dotted_name(s: &str) -> (out: String) with Alloc
    ensures !out.as_str().is_empty()
{
    let bs = s.as_bytes();
    let len = s.len();
    let mut out = String::new();
    let mut start: usize = 0usize;
    let mut pos: usize = 0usize;
    let mut first: bool = true;
    while pos < len
        invariant start <= pos && pos <= len
        decreases len - pos
    {
        if (pos + 1usize) < len && bs[pos] == b':' && bs[pos + 1usize] == b':' {
            if pos > start && s.is_char_boundary(start) && s.is_char_boundary(pos) {
                if !first {
                    let _ = out.write_char('.');
                }
                let _ = out.write_str(s.sub_slice(start, pos));
                first = false;
            }
            pos += 2usize;
            start = pos;
        } else {
            pos += 1usize;
        }
    }
    if start < len && s.is_char_boundary(start) && s.is_char_boundary(len) {
        if !first {
            let _ = out.write_char('.');
        }
        let _ = out.write_str(s.sub_slice(start, len));
    }
    if out.as_str().is_empty() {
        let _ = out.write_char('_');
    }
    out
}

/// Appends `.child` to `base` (lowercasing the leading ASCII letter when `lowercase_head` is set,
/// matching Lean 4 constructors such as `Pcb.OptVal.some` and `Pcb.ByteCell.init`).
fn concat_kernel_child(base: &str, child: &str, lowercase_head: bool) -> (out: String) with Alloc
    ensures !out.as_str().is_empty()
{
    let mut out = String::from_str(base);
    let _ = out.write_char('.');
    let cb = child.as_bytes();
    if lowercase_head && cb.len() > 0usize && b'A' <= cb[0usize] && cb[0usize] <= b'Z' {
        let low_code: u32 = ((cb[0usize] - b'A') + b'a') as u32;
        match char::from_u32(low_code) {
            Option::Some(ch) => {
                let _ = out.write_char(ch);
            }
            Option::None => {}
        }
        if child.len() > 1usize && child.is_char_boundary(1usize) {
            let _ = out.write_str(child.sub_slice(1usize, child.len()));
        }
    } else {
        let _ = out.write_str(child);
    }
    out
}

/// Returns `true` when `target` is a single-field container/newtype target whose single field
/// term quotes directly to `Self::G` with no outer wrapper constructor.
fn is_single_field_container_passthrough(target: Option<Path>) -> bool {
    let Option::Some(tp) = target else {
        return false;
    };
    let s = tp.as_str();
    if str_ends_with(s, "::Tree")
        || s == "Tree"
        || str_ends_with(s, "::Radix")
        || s == "Radix"
        || str_ends_with(s, "::ValRadix")
        || s == "ValRadix"
        || str_ends_with(s, "::OptValRadix")
        || s == "OptValRadix"
        || str_ends_with(s, "::Vals")
        || s == "Vals"
        || str_ends_with(s, "::Nat")
        || s == "Nat"
    {
        return true;
    }
    if let Option::Some(gd) = DeclInfo::lookup(tp) {
        return match gd.shape() {
            Shape::TypeAlias(_) => true,
            _ => false,
        };
    }
    false
}

/// Returns `true` when `target` belongs to a dialect-parameterized `pcb` module whose generic
/// parameter is a dialect tag (`D: Dialect`) rather than a `Quote` value type parameter.
fn is_dialect_param_target(target: Option<Path>) -> bool {
    let Option::Some(tp) = target else {
        return false;
    };
    let s = tp.as_str();
    str_contains(s, "::blk::")
        || str_contains(s, "::sim::")
        || str_contains(s, "::dialect::")
        || str_contains(s, "::inst::")
        || str_contains(s, "::model::")
}

/// Checks that `target` resolves to a `ghost` declaration (`#[kernel]`-bound `pcb` type).
fn check_quote_of_target_is_ghost(target: Path) -> Result<(), AttrErr> with div + trap {
    let Option::Some(target_decl) = DeclInfo::lookup(target) else {
        return Result::Err(AttrErr::at_path(
            target,
            "`#[quote_of(..)]` target declaration is not visible at comptime",
        ));
    };
    if !target_decl.is_ghost() {
        return Result::Err(AttrErr::at_path(
            target,
            "`#[quote_of(..)]` target must be a `ghost` declaration",
        ));
    }
    Result::Ok(())
}

/// Inspects `d.attrs()` for a `#[quote_of(target)]` attribute and returns `Option::Some(target)`.
fn find_quote_of_target(d: &DeclInfo) -> (target: Option<Path>) with Steps + Alloc + div + trap
    ensures true
{
    let uses = d.attr_uses();
    for i in 0usize..uses.len() {
        Steps::tick(1u64);
        let u = &uses[i];
        let ap = u.attr_path.as_str();
        if ap == "quote_of" || str_ends_with(ap, "::quote_of") {
            if u.args.len() >= 1usize {
                if let Option::Some(p) = u.args[0usize].path {
                    return Option::Some(p);
                }
            }
        }
    }
    Option::None
}

/// Validates literal encodings for a self-quoting type (`#[quote_of]` absent).
fn check_self_quote_kernel_data_rules(
    exec_decl: &DeclInfo,
) -> (r: Result<Vec<QuoteFieldEncoding>, ShapeMismatch>) with Steps + Alloc + div + trap
    ensures match r {
        Result::Ok(encs) => quote_shape_supported(exec_decl)
            && forall i in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[i]) },
        Result::Err(_) => true,
    }
{
    if exec_decl.is_ghost() || exec_decl.is_linear() {
        return Result::Err(ShapeMismatch::NotDataDecl);
    }
    match exec_decl.shape() {
        Shape::Struct(fields) => {
            let mut encs: Vec<QuoteFieldEncoding> = Vec::new();
            let mut i: usize = 0usize;
            while i < fields.len()
                invariant i <= fields.len() && encs.len() == i
                invariant forall j in 0usize..i { encoding_obeys_kernel_data_rules(encs[j]) }
                decreases fields.len() - i
            {
                Steps::tick(1u64);
                encs.push(QuoteFieldEncoding::Direct);
                i += 1usize;
            }
            Result::Ok(encs)
        }
        Shape::Enum(variants) => {
            let mut encs: Vec<QuoteFieldEncoding> = Vec::new();
            let mut v: usize = 0usize;
            while v < variants.len()
                invariant v <= variants.len()
                invariant forall j in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[j]) }
                decreases variants.len() - v
            {
                Steps::tick(1u64);
                let fs = variants[v].fields();
                let mut f: usize = 0usize;
                while f < fs.len()
                    invariant f <= fs.len()
                    invariant forall j in 0usize..encs.len() { encoding_obeys_kernel_data_rules(encs[j]) }
                    decreases fs.len() - f
                {
                    Steps::tick(1u64);
                    encs.push(QuoteFieldEncoding::Direct);
                    f += 1usize;
                }
                v += 1usize;
            }
            Result::Ok(encs)
        }
        _ => Result::Err(ShapeMismatch::NotDataDecl),
    }
}

/// Turns resolved `#[quote_of(target)]` path into an applied `QuotedType` matching `d`'s generics.
fn path_to_quoted_type(target: Path, d: &DeclInfo) -> (t: QuotedType) with Steps + Alloc + div + trap
    ensures t == t
{
    Steps::tick(1u64);
    let g = d.generics();
    if g.len() == 0usize {
        return quote type($target);
    }
    if let Option::Some(gd) = DeclInfo::lookup(target) {
        if gd.generics().len() == 0usize {
            return quote type($target);
        }
    }
    quote type($target<$g>)
}

/// Computes `where` predicates for `impl<$g> Quote for $ty`: preserves `d.where_preds()` and adds
/// `T: Quote` for direct value type parameters while leaving dialect-tag parameters (`D: Dialect`,
/// whose associated mirror types already bound `Quote`) untouched.
fn build_quote_where_preds(
    d: &DeclInfo,
    target: Option<Path>,
) -> (ws: Vec<WherePredInfo>) with Steps + Alloc + div + trap
    ensures true
{
    let src = if d.generics().len() == 0usize || is_dialect_param_target(target) {
        d.where_preds()
    } else {
        d.where_bounded(quote type(Quote))
    };
    let mut out: Vec<WherePredInfo> = Vec::new();
    for i in 0usize..src.len()
        invariant out.len() == i
    {
        Steps::tick(1u64);
        out.push(src[i].copy());
    }
    out
}

/// Emits a `derive::quote::quote_mutual_list_named(b, nil_name, cons_name, slice)` call targeting
/// the ghost field's unnested mutual list (`CoreExprs`, `SymPats`).
fn build_mutual_list_quote_expr(
    d: &DeclInfo,
    target: Option<Path>,
    field_idx: usize,
    slice_expr: QuotedExpr,
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    ensures e == e
{
    let _ = (d, field_idx);
    Steps::tick(1u64);
    match target {
        Option::Some(tp) => {
            let s = tp.as_str();
            if str_contains(s, "SymPat") || str_contains(s, "::sim::") {
                quote expr(derive::quote::quote_mutual_list_named(
                    b,
                    "Pcb.SymPats.nil",
                    "Pcb.SymPats.cons",
                    $slice_expr,
                ))
            } else {
                quote expr(derive::quote::quote_mutual_list_named(
                    b,
                    "Pcb.CoreExprs.nil",
                    "Pcb.CoreExprs.cons",
                    $slice_expr,
                ))
            }
        }
        Option::None => quote expr(derive::quote::quote_mutual_vals(b, $slice_expr)),
    }
}

/// Adds one field's `quote_nodes` contribution onto running accumulator `acc`.
fn add_field_node_bound(
    acc: QuotedExpr,
    val_expr: QuotedExpr,
    enc: QuoteFieldEncoding,
) -> (next: QuotedExpr)
    ensures next == next
{
    match enc {
        QuoteFieldEncoding::Direct => {
            quote expr(derive::quote::sat_add_usize($acc, $val_expr.quote_nodes()))
        }
        QuoteFieldEncoding::BalancedTree => {
            quote expr(derive::quote::sat_add_usize(
                $acc,
                derive::quote::sat_add_usize(
                    1usize,
                    derive::quote::sat_mul_usize(5usize, $val_expr.len()),
                ),
            ))
        }
        QuoteFieldEncoding::Radix16
        | QuoteFieldEncoding::ValRadix16
        | QuoteFieldEncoding::OptValRadix16 => {
            quote expr(derive::quote::sat_add_usize(
                $acc,
                derive::quote::sat_add_usize(
                    1usize,
                    derive::quote::sat_mul_usize(19usize, $val_expr.len()),
                ),
            ))
        }
        QuoteFieldEncoding::MutualVals | QuoteFieldEncoding::MutualList => {
            quote expr(derive::quote::sat_add_usize(
                $acc,
                derive::quote::sat_add_usize(
                    1usize,
                    derive::quote::sat_mul_usize(3usize, $val_expr.len()),
                ),
            ))
        }
        QuoteFieldEncoding::BoundedNatLit { max_bits: _ } => {
            quote expr(derive::quote::sat_add_usize($acc, 2usize))
        }
    }
}

/// Computes the `quote_ty_nodes()` ghost expression for a struct declaration.
fn build_struct_ty_nodes(d: &DeclInfo, fields: &[FieldInfo]) -> (e: QuotedExpr)
    with Steps + Alloc + div + trap
    ensures e == e
{
    let _ = fields;
    Steps::tick(1u64);
    let base: usize = 8usize + (d.generics().len() * 4usize);
    quote expr($base)
}

/// Computes the `quote_nodes(&self)` ghost expression for a struct declaration.
fn build_struct_val_nodes(
    d: &DeclInfo,
    fields: &[FieldInfo],
    encs: &[QuoteFieldEncoding],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    requires fields.len() == encs.len()
    ensures e == e
{
    let _ = d;
    let base: usize = 4usize + (fields.len() * 2usize);
    let mut acc = quote expr($base);
    for i in 0usize..fields.len() {
        Steps::tick(1u64);
        let f = &fields[i];
        if !f.is_ghost() {
            let m = f.member();
            acc = add_field_node_bound(acc, quote expr(self.$m), encs[i]);
        }
    }
    acc
}

/// Computes the `quote_ty_nodes()` ghost expression for an enum declaration.
fn build_enum_ty_nodes(d: &DeclInfo, variants: &[VariantInfo]) -> (e: QuotedExpr)
    with Steps + Alloc + div + trap
    ensures e == e
{
    let _ = variants;
    Steps::tick(1u64);
    let base: usize = 8usize + (d.generics().len() * 4usize);
    quote expr($base)
}

/// Computes the `quote_nodes(&self)` ghost expression for an enum declaration.
fn build_enum_val_nodes(
    d: &DeclInfo,
    variants: &[VariantInfo],
    encs: &[QuoteFieldEncoding],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    ensures e == e
{
    let _ = d;
    if variants.len() == 0usize {
        return quote expr(match *self {});
    }
    let mut arms: Vec<QuotedArm> = Vec::new();
    let mut enc_offset: usize = 0usize;
    for i in 0usize..variants.len()
        invariant arms.len() == i
    {
        Steps::tick(1u64);
        let v = &variants[i];
        let vname = v.name();
        let fs = v.fields();
        let base: usize = 4usize + (fs.len() * 2usize);
        let mut acc = quote expr($base);
        let pat = if fs.len() == 0usize {
            quote pat(Self::$vname)
        } else if fs[0usize].name().is_none() {
            let mut pats: Vec<QuotedPat> = Vec::new();
            for k in 0usize..fs.len()
                invariant pats.len() == k
            {
                Steps::tick(1u64);
                if fs[k].is_ghost() {
                    pats.push(quote pat(_));
                } else {
                    let id_s = indexed_ident("v", k);
                    let id = id_s.as_str();
                    pats.push(quote pat($id));
                    let enc = if (enc_offset + k) < encs.len() {
                        encs[enc_offset + k]
                    } else {
                        QuoteFieldEncoding::Direct
                    };
                    acc = add_field_node_bound(acc, quote expr($id), enc);
                }
            }
            quote pat(Self::$vname($pats))
        } else {
            let mut fpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
            for k in 0usize..fs.len()
                invariant fpats.len() == k
            {
                Steps::tick(1u64);
                let m = fs[k].member();
                if fs[k].is_ghost() {
                    fpats.push((m, quote pat(_)));
                } else {
                    let id_s = indexed_ident("v", k);
                    let id = id_s.as_str();
                    fpats.push((m, quote pat($id)));
                    let enc = if (enc_offset + k) < encs.len() {
                        encs[enc_offset + k]
                    } else {
                        QuoteFieldEncoding::Direct
                    };
                    acc = add_field_node_bound(acc, quote expr($id), enc);
                }
            }
            quote pat(Self::$vname { $fpats })
        };
        arms.push(quote arm($pat => $acc));
        enc_offset += fs.len();
    }
    quote expr(match self { $arms })
}

/// Emits the `Build` expression constructing the kernel type term for `Self::G`.
fn build_type_term_expr(d: &DeclInfo, target: Option<Path>) -> (e: QuotedExpr)
    with Steps + Alloc + div + trap
    ensures e == e
{
    Steps::tick(1u64);
    let kname_s = kernel_name_for_decl(d, target);
    let kname = kname_s.as_str();
    quote expr(derive::quote::quote_const_by_name(b, $kname))
}

/// Emits the `Build` constructor application expression applying `Self::G`'s constructor to
/// `field_terms` in order (or returning `field_terms[0]` directly for single-field container or
/// newtype mirrors such as `Tree`, `Radix`, `BitSet`, `MachIfaces`, and `TyIx`).
fn build_struct_ctor_app_expr(
    d: &DeclInfo,
    target: Option<Path>,
    fields: &[FieldInfo],
    field_terms: &[QuotedExpr],
) -> (e: QuotedExpr) with Steps + Alloc + div + trap
    requires fields.len() == field_terms.len()
    ensures e == e
{
    Steps::tick(1u64);
    if fields.len() == 1usize && is_single_field_container_passthrough(target) {
        return field_terms[0usize];
    }
    let base_s = kernel_name_for_decl(d, target);
    let ctor_s = concat_kernel_child(base_s.as_str(), "mk", false);
    let ctor = ctor_s.as_str();
    let mut exec_terms: Vec<QuotedExpr> = Vec::new();
    for i in 0usize..fields.len() {
        Steps::tick(1u64);
        if !fields[i].is_ghost() {
            exec_terms.push(field_terms[i]);
        }
    }
    if exec_terms.len() == 0usize {
        quote expr(derive::quote::quote_const_by_name(b, $ctor))
    } else {
        let arg_slice = exec_terms.as_slice();
        quote expr({
            let _args = [$arg_slice];
            derive::quote::quote_ctor_app_by_name(b, $ctor, _args.as_slice())
        })
    }
}

/// Computes the flattened starting offset of `variant_idx`'s field encodings inside `encs`.
fn enum_variant_encoding_offset(d: &DeclInfo, variant_idx: usize) -> usize with Steps {
    let mut off: usize = 0usize;
    if let Shape::Enum(variants) = d.shape() {
        let limit = if variant_idx < variants.len() {
            variant_idx
        } else {
            variants.len()
        };
        for i in 0usize..limit {
            Steps::tick(1u64);
            off += variants[i].fields().len();
        }
    }
    off
}

/// Builds `(match_pat, ctor_term_expr)` for enum variant `v` at declaration index `variant_idx`,
/// quoting each payload field according to its verified `QuoteFieldEncoding`.
fn variant_quote_arm(
    d: &DeclInfo,
    target: Option<Path>,
    v: &VariantInfo,
    variant_idx: usize,
    encs: &[QuoteFieldEncoding],
) -> (arm: (QuotedPat, QuotedExpr)) with Steps + Alloc + div + trap
    ensures arm.0 == arm.0
{
    Steps::tick(1u64);
    let vname = v.name();
    let fs = v.fields();
    let base_s = kernel_name_for_decl(d, target);
    let base = base_s.as_str();
    let lower_ctor = base == "Pcb.OptVal" || base == "Pcb.ByteCell";
    let ctor_s = concat_kernel_child(base, vname, lower_ctor);
    let ctor = ctor_s.as_str();

    if fs.len() == 0usize {
        return (
            quote pat(Self::$vname),
            quote expr(derive::quote::quote_const_by_name(b, $ctor)),
        );
    }

    let enc_offset = enum_variant_encoding_offset(d, variant_idx);
    let mut arg_terms: Vec<QuotedExpr> = Vec::new();
    let pat = if fs[0usize].name().is_none() {
        let mut pats: Vec<QuotedPat> = Vec::new();
        for k in 0usize..fs.len()
            invariant pats.len() == k
        {
            Steps::tick(1u64);
            if fs[k].is_ghost() {
                pats.push(quote pat(_));
            } else {
                let id_s = indexed_ident("v", k);
                let id = id_s.as_str();
                pats.push(quote pat($id));
                let enc = if (enc_offset + k) < encs.len() {
                    encs[enc_offset + k]
                } else {
                    QuoteFieldEncoding::Direct
                };
                let te = match enc {
                    QuoteFieldEncoding::Direct => quote expr($id.quote(b)),
                    QuoteFieldEncoding::BalancedTree => {
                        quote expr(derive::quote::quote_balanced_tree(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::Radix16 => {
                        quote expr(derive::quote::quote_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::MutualVals => {
                        quote expr(derive::quote::quote_mutual_vals(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::ValRadix16 => {
                        quote expr(derive::quote::quote_val_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::OptValRadix16 => {
                        quote expr(derive::quote::quote_opt_val_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::MutualList => {
                        build_mutual_list_quote_expr(
                            d,
                            target,
                            enc_offset + k,
                            quote expr($id.as_slice()),
                        )
                    }
                    QuoteFieldEncoding::BoundedNatLit { max_bits: _ } => {
                        quote expr(derive::quote::quote_nat_limbs(b, $id.as_slice()))
                    }
                };
                arg_terms.push(te);
            }
        }
        quote pat(Self::$vname($pats))
    } else {
        let mut fpats: Vec<(QuotedMember, QuotedPat)> = Vec::new();
        for k in 0usize..fs.len()
            invariant fpats.len() == k
        {
            Steps::tick(1u64);
            let m = fs[k].member();
            if fs[k].is_ghost() {
                fpats.push((m, quote pat(_)));
            } else {
                let id_s = indexed_ident("v", k);
                let id = id_s.as_str();
                fpats.push((m, quote pat($id)));
                let enc = if (enc_offset + k) < encs.len() {
                    encs[enc_offset + k]
                } else {
                    QuoteFieldEncoding::Direct
                };
                let te = match enc {
                    QuoteFieldEncoding::Direct => quote expr($id.quote(b)),
                    QuoteFieldEncoding::BalancedTree => {
                        quote expr(derive::quote::quote_balanced_tree(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::Radix16 => {
                        quote expr(derive::quote::quote_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::MutualVals => {
                        quote expr(derive::quote::quote_mutual_vals(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::ValRadix16 => {
                        quote expr(derive::quote::quote_val_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::OptValRadix16 => {
                        quote expr(derive::quote::quote_opt_val_radix16(b, $id.as_slice()))
                    }
                    QuoteFieldEncoding::MutualList => {
                        build_mutual_list_quote_expr(
                            d,
                            target,
                            enc_offset + k,
                            quote expr($id.as_slice()),
                        )
                    }
                    QuoteFieldEncoding::BoundedNatLit { max_bits: _ } => {
                        quote expr(derive::quote::quote_nat_limbs(b, $id.as_slice()))
                    }
                };
                arg_terms.push(te);
            }
        }
        quote pat(Self::$vname { $fpats })
    };

    let expr = if arg_terms.len() == 0usize {
        quote expr(derive::quote::quote_const_by_name(b, $ctor))
    } else {
        let arg_slice = arg_terms.as_slice();
        quote expr({
            let _args = [$arg_slice];
            derive::quote::quote_ctor_app_by_name(b, $ctor, _args.as_slice())
        })
    };
    (pat, expr)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// A `Nat` literal of exactly `MAX_QUOTE_NAT_LIT_BITS` (`4096`) bits obeys.
#[simp]
pub law r2_nat_lit_cap_exact()
    ensures encoding_obeys_kernel_data_rules(QuoteFieldEncoding::BoundedNatLit {
        max_bits: MAX_QUOTE_NAT_LIT_BITS,
    })
    by simp([encoding_obeys_kernel_data_rules]);

/// Any `Nat` literal strictly larger than `MAX_QUOTE_NAT_LIT_BITS` (`4096`) bits violates.
pub law r2_nat_lit_over_cap_rejected(bits: usize)
    requires bits > MAX_QUOTE_NAT_LIT_BITS
    ensures !encoding_obeys_kernel_data_rules(QuoteFieldEncoding::BoundedNatLit { max_bits: bits })
    by crush([encoding_obeys_kernel_data_rules]);

/// `balanced_tree_nodes` grows monotonically with the entry count `n`.
pub law balanced_tree_nodes_mono(m: Nat, n: Nat)
    requires m <= n
    ensures balanced_tree_nodes(m) <= balanced_tree_nodes(n)
    by crush([balanced_tree_nodes]);

/// `radix16_nodes` grows monotonically with the element count `n`.
pub law radix16_nodes_mono(m: Nat, n: Nat)
    requires m <= n
    ensures radix16_nodes(m) <= radix16_nodes(n)
    by crush([radix16_nodes]);

/// `mutual_vals_nodes` grows monotonically with the element count `n`.
pub law mutual_vals_nodes_mono(m: Nat, n: Nat)
    requires m <= n
    ensures mutual_vals_nodes(m) <= mutual_vals_nodes(n)
    by crush([mutual_vals_nodes]);

/// `#[derive(Quote)]` never accepts an `effect` declaration (`Shape::Effect`).
pub law quote_rejects_effect(d: &DeclInfo)
    requires match d.shape() { Shape::Effect(_) => true, _ => false }
    ensures !quote_shape_supported(d)
    by crush([quote_shape_supported]);

/// `#[derive(Quote)]` never accepts a `ghost` declaration directly.
pub law quote_rejects_ghost(d: &DeclInfo)
    requires d.is_ghost()
    ensures !quote_shape_supported(d)
    by crush([quote_shape_supported]);

/// `#[derive(Quote)]` never accepts a `linear` declaration.
pub law quote_rejects_linear(d: &DeclInfo)
    requires d.is_linear()
    ensures !quote_shape_supported(d)
    by crush([quote_shape_supported]);
