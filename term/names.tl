//! Structured hierarchical kernel `Name` representation and component-hashed `NameTable` (`term/names.tl`).
//!
//! Represents Lean 4 / `lean4export 3.1.0` hierarchical names (`Anonymous`, `Str(parent, seg)`,
//! `Num(parent, n)`) strictly by component without ever flattening through `.`.
//!
//! Keeping names structured prevents flattened-string collisions such as `["Quot", "sound"]` vs
//! `["Quot.sound"]` (`«Quot.sound»`) and `["evil.ax"]` vs `["evil", "ax"]`, and guarantees
//! `NameComponent::Str("1")` never collides with `NameComponent::Num(1)`.
//!
//! Provides both:
//! - `NameId(u32)`: compact `Copy` interned handle into a `NameTable` (`NameId(0)` is always anonymous),
//!   with strictly monotonic parent indices (`parent < id`) for forward-free NDJSON export and acyclic
//!   structural recursion;
//! - `Name`: standalone owned structured name (`Vec<NameComponent>`) for `LocalCtx`, `Env`, `Goal`,
//!   `Candidate`, `ObLabel`, and `DeclView` outside an arena borrow.

use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::fmt::{Debug, Display, FmtError, Write, dec};
use std::hash::{FxHasher, Hash, Hasher};
use std::str::{from_utf8, from_utf8_proved, is_valid_utf8};
use tactics_api::attrs::simp;
use tcb::spec::prims::{KernelName, NameSeg};

// ---- Constants --------------------------------------------------------------------------------------

/// Maximum valid `NameId` index (`2^32 - 2`, blocking `2^32 - 1` `+ 1` wrap in export tables).
pub const MAX_NAME_ID: u32 = 4_294_967_294u32;

/// Initial power-of-two bucket count for `NameTable`'s open-addressed hash table.
pub const INITIAL_NAME_BUCKETS: usize = 64usize;

// ---- `NameId` ---------------------------------------------------------------------------------------

/// Compact 32-bit interned handle into a `NameTable`.
///
/// `NameId(0)` is reserved for `Name.anonymous` in every `NameTable`. Every non-anonymous `NameId`
/// has `parent.index() < id.index()`, guaranteeing acyclicity and forward-free export ordering.
pub struct NameId(pub u32);

impl NameId {
    /// Reserved handle for Lean's `Name.anonymous` (`NameId(0)`).
    pub const ANONYMOUS: NameId = NameId(0u32);

    /// Constructs a `NameId` from a raw `u32` slot index.
    pub open(pub) fn from_raw(raw: u32) -> (id: NameId)
        ensures id.index() == raw
    {
        NameId(raw)
    }

    /// Returns the underlying `u32` slot index.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.0
    {
        self.0
    }

    /// Returns the underlying slot index widened to `usize`.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.0 as usize)
    {
        self.0 as usize
    }

    /// Whether `self` is the anonymous root name `NameId::ANONYMOUS`.
    pub open(pub) fn is_anonymous(self) -> (anon: bool)
        ensures anon <==> (self.0 == 0u32)
    {
        self.0 == 0u32
    }
}

impl Copy for NameId {
    open(pub) fn copy(&self) -> (r: NameId)
        ensures r == *self
    {
        NameId(self.0)
    }
}

impl Clone for NameId {
    open(pub) fn clone(&self) -> (c: NameId)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for NameId {
    open(pub) fn eq(&self, other: &NameId) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([NameId::eq]);
}

impl Ord for NameId {
    open(pub) fn cmp(&self, other: &NameId) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (*self == *other)
    {
        self.0.cmp(&other.0)
    }
    law cmp_eq(a, b) by crush([NameId::cmp]);
    law cmp_antisym(a, b) by crush([NameId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([NameId::cmp]);
}

impl Hash for NameId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.0)
    }
}

impl Default for NameId {
    open(pub) fn default() -> (id: NameId)
        ensures id == NameId::ANONYMOUS
    {
        NameId::ANONYMOUS
    }
}

impl Display for NameId {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        Seq::singleton(b'n') ++ dec(self.0 as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('n')?;
        Display::fmt(&self.0, f)
    }
}

impl Debug for NameId {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "NameId(".view() ++ dec(self.0 as Nat) ++ Seq::singleton(b')')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("NameId(")?;
        Display::fmt(&self.0, f)?;
        f.write_char(')')
    }
}

// ---- Ghost & Owned Structured Names (`NamePartSpec`, `NameComponent`, `Name`) -----------------------

/// Mathematical ghost model of a single structured name component (`Str` and `Num` disjoint).
pub ghost enum NamePartSpec {
    /// UTF-8 string segment (`Name.str`).
    Str(Seq<u8>),
    /// Unsigned 64-bit numeric segment (`Name.num`).
    Num(u64),
}

impl Copy for NamePartSpec {
    open(pub) fn copy(&self) -> (r: NamePartSpec)
        ensures r == *self
    {
        *self
    }
}

/// Owned single component of a standalone hierarchical `Name`.
pub enum NameComponent {
    /// UTF-8 string segment (`Name.str`).
    Str(String),
    /// Unsigned 64-bit numeric segment (`Name.num`).
    Num(u64),
}

impl View for NameComponent {
    ghost type V = NamePartSpec;

    open(pub) ghost fn view(&self) -> NamePartSpec {
        match self {
            NameComponent::Str(s) => NamePartSpec::Str(s.view()),
            NameComponent::Num(n) => NamePartSpec::Num(*n),
        }
    }
}

impl Clone for NameComponent {
    effect E = Alloc;

    fn clone(&self) -> (c: NameComponent) with Alloc
        ensures c.view() == self.view()
    {
        match self {
            NameComponent::Str(s) => NameComponent::Str(s.clone()),
            NameComponent::Num(n) => NameComponent::Num(*n),
        }
    }
}

impl Eq for NameComponent {
    open fn eq(&self, other: &NameComponent) -> (b: bool)
        ensures b <==> (self.view() == other.view())
    {
        match (self, other) {
            (NameComponent::Str(a), NameComponent::Str(b)) => a.eq(b),
            (NameComponent::Num(a), NameComponent::Num(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([NameComponent::eq, String::eq_spec]);
}

impl Ord for NameComponent {
    open fn cmp(&self, other: &NameComponent) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (self.view() == other.view())
    {
        match (self, other) {
            (NameComponent::Str(a), NameComponent::Str(b)) => a.cmp(b),
            (NameComponent::Str(_), NameComponent::Num(_)) => Ordering::Less,
            (NameComponent::Num(_), NameComponent::Str(_)) => Ordering::Greater,
            (NameComponent::Num(a), NameComponent::Num(b)) => a.cmp(b),
        }
    }
    law cmp_eq(a, b) by crush([NameComponent::cmp, String::cmp_eq]);
    law cmp_antisym(a, b) by crush([NameComponent::cmp, String::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([NameComponent::cmp, String::cmp_trans]);
}

impl Hash for NameComponent {
    fn hash<H: Hasher>(&self, state: H) -> H {
        match self {
            NameComponent::Str(s) => {
                let h = state.write_u8(1u8);
                let h = h.write_usize(s.len());
                h.write(s.as_bytes())
            }
            NameComponent::Num(n) => {
                let h = state.write_u8(2u8);
                h.write_u64(*n)
            }
        }
    }
}

/// Ghost sequence mapping a sequence of owned `NameComponent`s to their `NamePartSpec` views.
pub open(pub) ghost fn components_view(cs: Seq<NameComponent>) -> (out: Seq<NamePartSpec>)
    ensures out.len() == cs.len()
    ensures forall i: Nat { i < cs.len() ==> out.index_at(i) == cs.index_at(i).view() }
    decreases cs.len()
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        let last = cs.len() - 1;
        components_view(cs.subrange(0, last)).push(cs.index_at(last).view())
    }
}

/// Standalone owned structured hierarchical kernel name (`Anonymous` has empty `parts`).
///
/// Components are stored root-to-leaf: `Quot.sound` is `[Str("Quot"), Str("sound")]`, distinct
/// from the single-component escaped name `[Str("Quot.sound")]`.
pub struct Name {
    parts: Vec<NameComponent>,
}

impl View for Name {
    ghost type V = Seq<NamePartSpec>;

    ghost fn view(&self) -> Seq<NamePartSpec> {
        components_view(self.parts.view())
    }
}

impl Clone for Name {
    effect E = Alloc;

    fn clone(&self) -> (c: Name) with Alloc
        ensures c.view() == self.view()
    {
        Name { parts: self.parts.clone() }
    }
}

impl Eq for Name {
    open fn eq(&self, other: &Name) -> (b: bool)
        ensures b <==> (self.view() == other.view())
    {
        if self.parts.len() != other.parts.len() {
            return false;
        }
        for i in 0usize..self.parts.len()
            invariant self.parts.len() == other.parts.len()
            invariant forall j in 0usize..i { self.parts[j].view() == other.parts[j].view() }
        {
            if !self.parts[i].eq(&other.parts[i]) {
                return false;
            }
        }
        true
    }
    law eq_spec(a, b) by crush([Name::eq, NameComponent::eq_spec]);
}

impl Ord for Name {
    open fn cmp(&self, other: &Name) -> (ord: Ordering)
        ensures (ord == Ordering::Equal) <==> (self.view() == other.view())
    {
        let n = if self.parts.len() <= other.parts.len() {
            self.parts.len()
        } else {
            other.parts.len()
        };
        for i in 0usize..n
            invariant n <= self.parts.len() && n <= other.parts.len()
            invariant forall j in 0usize..i { self.parts[j].view() == other.parts[j].view() }
        {
            let ord = self.parts[i].cmp(&other.parts[i]);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        self.parts.len().cmp(&other.parts.len())
    }
    law cmp_eq(a, b) by crush([Name::cmp]);
    law cmp_antisym(a, b) by crush([Name::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Name::cmp]);
}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let mut h = state.write_usize(self.parts.len());
        for i in 0usize..self.parts.len() {
            h = self.parts[i].hash(h);
        }
        h
    }
}

impl Default for Name {
    fn default() -> (n: Name)
        ensures n.is_anonymous()
    {
        Name::anonymous()
    }
}

/// Ghost specification of structured-name axiom policy (`["propext"]` or `["Quot", "sound"]` only).
pub open(pub) ghost fn is_allowed_axiom_spec(parts: Seq<NamePartSpec>) -> bool {
    parts == Seq::singleton(NamePartSpec::Str("propext".view()))
        || parts == Seq::singleton(NamePartSpec::Str("Quot".view()))
            .push(NamePartSpec::Str("sound".view()))
}

impl Name {
    /// Creates the empty anonymous name `Name.anonymous` without allocating.
    pub fn anonymous() -> (n: Name)
        ensures n.is_anonymous() && n.view() == Seq::empty()
    {
        Name { parts: Vec::new() }
    }

    /// Creates a 1-component string name `[seg]`.
    pub fn str1(seg: &str) -> (n: Name) with Alloc
        ensures n.depth() == 1usize
        ensures n.view() == Seq::singleton(NamePartSpec::Str(seg.view()))
    {
        let mut out = Name::anonymous();
        out.push_str(seg);
        out
    }

    /// Creates a 2-component string name `[a, b]` (for example `Name::str2("Quot", "sound")`).
    pub fn str2(a: &str, b: &str) -> (n: Name) with Alloc
        ensures n.depth() == 2usize
        ensures n.view() == Seq::singleton(NamePartSpec::Str(a.view())).push(NamePartSpec::Str(b.view()))
    {
        let mut out = Name::anonymous();
        out.push_str(a);
        out.push_str(b);
        out
    }

    /// Appends a string component `seg` to `self`, producing `Name.str(self, seg)`.
    pub fn push_str(&mut self, seg: &str) with Alloc
        ensures self.view() == old(self).view().push(NamePartSpec::Str(seg.view()))
    {
        self.parts.push(NameComponent::Str(String::from_str(seg)));
    }

    /// Appends a numeric component `num` to `self`, producing `Name.num(self, num)`.
    pub fn push_num(&mut self, num: u64) with Alloc
        ensures self.view() == old(self).view().push(NamePartSpec::Num(num))
    {
        self.parts.push(NameComponent::Num(num));
    }

    /// Returns a cloned name extended with string component `seg`.
    pub fn child_str(&self, seg: &str) -> (n: Name) with Alloc
        ensures n.view() == self.view().push(NamePartSpec::Str(seg.view()))
    {
        let mut out = self.clone();
        out.push_str(seg);
        out
    }

    /// Returns a cloned name extended with numeric component `num`.
    pub fn child_num(&self, num: u64) -> (n: Name) with Alloc
        ensures n.view() == self.view().push(NamePartSpec::Num(num))
    {
        let mut out = self.clone();
        out.push_num(num);
        out
    }

    /// Converts a `tcb::spec::prims::KernelName` into an owned structured `Name`.
    pub fn from_kernel_name(kn: &KernelName) -> (n: Name) with Alloc
        requires 1u8 <= kn.len && kn.len <= 4u8
        ensures n.depth() == (kn.len as usize)
    {
        let count = kn.len as usize;
        let mut out = Name { parts: Vec::with_capacity(count) };
        for i in 0usize..count
            invariant out.depth() == i && count <= 4usize
        {
            match &kn.segs[i] {
                NameSeg::Str(bs) => match from_utf8(*bs) {
                    Result::Ok(s) => out.push_str(s),
                    Result::Err(_) => out.push_str(""),
                },
                NameSeg::Num(v) => out.push_num(*v),
            }
        }
        out
    }

    /// Number of hierarchical components (`0` for `Name.anonymous`).
    pub fn depth(&self) -> (d: usize)
        ensures (d as Nat) == self.view().len()
    {
        self.parts.len()
    }

    /// Whether `self` is `Name.anonymous` (zero components).
    pub open(pub) fn is_anonymous(&self) -> (anon: bool)
        ensures anon <==> (self.depth() == 0usize)
    {
        self.depth() == 0usize
    }

    /// Borrows the root-to-leaf component slice of `self`.
    pub fn components(&self) -> (cs: &[NameComponent])
        ensures cs.len() == self.depth()
    {
        self.parts.as_slice()
    }

    /// Structured strict two-axiom check (`["propext"]` or `["Quot", "sound"]` only).
    pub fn is_allowed_axiom(&self) -> (ok: bool)
        ensures ok <==> is_allowed_axiom_spec(self.view())
    {
        if self.parts.len() == 1usize {
            match &self.parts[0usize] {
                NameComponent::Str(s) => s.as_str().eq("propext"),
                NameComponent::Num(_) => false,
            }
        } else if self.parts.len() == 2usize {
            match (&self.parts[0usize], &self.parts[1usize]) {
                (NameComponent::Str(a), NameComponent::Str(b)) => {
                    a.as_str().eq("Quot") && b.as_str().eq("sound")
                }
                _ => false,
            }
        } else {
            false
        }
    }
}

// ---- Component-hashed `NameTable` -------------------------------------------------------------------

/// Compact `Copy` storage node inside a `NameTable`.
pub enum NameNode {
    /// Root empty name (stored exclusively at `NameId(0)`).
    Anon,
    /// String component `Name.str(parent, bytes[start..start + len])`.
    Str {
        /// Strict ancestor handle (`parent.index() < self_id.index()`).
        parent: NameId,
        /// Byte start offset into `NameTable`'s UTF-8 string pool.
        start: u32,
        /// Byte length of the UTF-8 component in `NameTable`'s string pool.
        len: u32,
    },
    /// Numeric component `Name.num(parent, value)`.
    Num {
        /// Strict ancestor handle (`parent.index() < self_id.index()`).
        parent: NameId,
        /// Unsigned 64-bit numeric segment value.
        value: u64,
    },
}

impl Copy for NameNode {
    open(pub) fn copy(&self) -> (r: NameNode)
        ensures r == *self
    {
        match self {
            NameNode::Anon => NameNode::Anon,
            NameNode::Str { parent, start, len } => NameNode::Str {
                parent: parent.copy(),
                start: *start,
                len: *len,
            },
            NameNode::Num { parent, value } => NameNode::Num {
                parent: parent.copy(),
                value: *value,
            },
        }
    }
}

impl Clone for NameNode {
    open(pub) fn clone(&self) -> (c: NameNode)
        ensures c == *self
    {
        self.copy()
    }
}

/// Deterministic 64-bit bucket hash for a `Name.str(parent, seg)` component.
///
/// Used only for hash-table bucketing; cryptographic keys use BLAKE3 in `term/merkle`.
pub fn hash_name_str_component(parent_hash: u64, seg: &[u8]) -> (h: u64)
    ensures h == FxHasher::new().write_u8(1u8).write_u64(parent_hash).write_usize(seg.len()).write(seg).finish()
{
    FxHasher::new()
        .write_u8(1u8)
        .write_u64(parent_hash)
        .write_usize(seg.len())
        .write(seg)
        .finish()
}

/// Deterministic 64-bit bucket hash for a `Name.num(parent, value)` component.
pub fn hash_name_num_component(parent_hash: u64, value: u64) -> (h: u64)
    ensures h == FxHasher::new().write_u8(2u8).write_u64(parent_hash).write_u64(value).finish()
{
    FxHasher::new()
        .write_u8(2u8)
        .write_u64(parent_hash)
        .write_u64(value)
        .finish()
}

/// Ghost structural acyclicity predicate for `NameNode` storage: slot `0` is `Anon`, and every
/// slot `i > 0` has `parent.index() < i` and valid UTF-8 byte spans.
pub open(pub) ghost fn name_nodes_acyclic(nodes: Seq<NameNode>, bytes: Seq<u8>) -> Prop {
    nodes.len() >= 1
        && nodes.index_at(0) == NameNode::Anon
        && forall i: Nat {
            (1 <= i && i < nodes.len()) ==> match nodes.index_at(i) {
                NameNode::Anon => false,
                NameNode::Str { parent, start, len } => (parent.index() as Nat) < i
                    && ((start as Nat) + (len as Nat)) <= bytes.len()
                    && is_valid_utf8(bytes.subrange(start as Nat, (start as Nat) + (len as Nat))),
                NameNode::Num { parent, value: _ } => (parent.index() as Nat) < i,
            }
        }
}

/// Ghost recursive resolution of a `NameId` index inside an acyclic `NameTable` to its canonical
/// root-to-leaf `Seq<NamePartSpec>`.
pub open(pub) ghost fn resolve_name_nodes(
    nodes: Seq<NameNode>,
    bytes: Seq<u8>,
    id: Nat,
) -> Seq<NamePartSpec>
    requires name_nodes_acyclic(nodes, bytes)
    requires id < nodes.len()
    decreases id
{
    match nodes.index_at(id) {
        NameNode::Anon => Seq::empty(),
        NameNode::Str { parent, start, len } => {
            let seg = bytes.subrange(start as Nat, (start as Nat) + (len as Nat));
            resolve_name_nodes(nodes, bytes, parent.index() as Nat).push(NamePartSpec::Str(seg))
        }
        NameNode::Num { parent, value } => {
            resolve_name_nodes(nodes, bytes, parent.index() as Nat).push(NamePartSpec::Num(value))
        }
    }
}

/// Maximal-sharing invariant for `NameTable`: distinct `NameId`s always resolve to distinct
/// structured component sequences (`id1 == id2 <==> resolve(id1) == resolve(id2)`).
pub open(pub) ghost fn name_nodes_maximal_sharing(nodes: Seq<NameNode>, bytes: Seq<u8>) -> Prop
    requires name_nodes_acyclic(nodes, bytes)
{
    forall i: Nat, j: Nat {
        (i < nodes.len() && j < nodes.len() && i != j)
            ==> resolve_name_nodes(nodes, bytes, i) != resolve_name_nodes(nodes, bytes, j)
    }
}

/// Maximal-sharing component-hashed intern table for hierarchical Lean kernel names.
///
/// Every non-anonymous `NameId` has `parent < id`, and every string slice is UTF-8 validated.
/// Bucket lookup is O(1) amortized; the 64-bit component hash is for table bucketing only.
pub struct NameTable {
    nodes: Vec<NameNode>,
    hashes: Vec<u64>,
    depths: Vec<u32>,
    str_pool: Vec<u8>,
    /// Power-of-two open-addressed table storing `NameId.0` (`0` = empty bucket, since `NameId(0)`
    /// is never placed in the hash table).
    buckets: Vec<u32>,
} invariant {
    self.nodes.len() == self.hashes.len()
        && self.nodes.len() == self.depths.len()
        && self.nodes.len() <= ((MAX_NAME_ID as usize) + 1usize)
        && name_nodes_acyclic(self.nodes.view(), self.str_pool.view())
        && name_nodes_maximal_sharing(self.nodes.view(), self.str_pool.view())
        && (self.buckets.len() == 0usize || self.buckets.len().is_power_of_two())
}

impl NameTable {
    /// Creates a new `NameTable` containing only `NameId::ANONYMOUS` at slot `0`.
    pub fn new() -> (t: NameTable) with Alloc
        ensures t.len() == 1usize
        ensures t.resolve_spec(NameId::ANONYMOUS) == Seq::empty()
    {
        let mut nodes = Vec::with_capacity(16usize);
        nodes.push(NameNode::Anon);
        let mut hashes = Vec::with_capacity(16usize);
        hashes.push(0u64);
        let mut depths = Vec::with_capacity(16usize);
        depths.push(0u32);
        NameTable {
            nodes,
            hashes,
            depths,
            str_pool: Vec::new(),
            buckets: Vec::<u32>::filled(INITIAL_NAME_BUCKETS, 0u32),
        }
    }

    /// Number of interned names in `self` (always `>= 1`, counting `NameId::ANONYMOUS`).
    pub fn len(&self) -> (n: usize)
        ensures n >= 1usize
        ensures (n as Nat) <= ((MAX_NAME_ID as Nat) + 1)
    {
        self.nodes.len()
    }

    /// Whether `id` is a valid interned handle in `self`.
    pub open(pub) fn contains_id(&self, id: NameId) -> (ok: bool)
        ensures ok <==> ((id.index() as usize) < self.len())
    {
        id.as_usize() < self.len()
    }

    /// Ghost canonical component sequence denoted by `id` in `self`.
    pub ghost fn resolve_spec(&self, id: NameId) -> Seq<NamePartSpec>
        requires self.contains_id(id)
    {
        resolve_name_nodes(self.nodes.view(), self.str_pool.view(), id.index() as Nat)
    }

    /// Ghost view of `self`'s internal UTF-8 component string pool.
    pub ghost fn str_pool_view(&self) -> Seq<u8> {
        self.str_pool.view()
    }

    /// Returns the compact `NameNode` stored at `id`.
    pub fn node(&self, id: NameId) -> (n: NameNode)
        requires self.contains_id(id)
    {
        self.nodes[id.as_usize()].copy()
    }

    /// Returns the cached 64-bit component bucket hash of `id`.
    pub fn bucket_hash(&self, id: NameId) -> (h: u64)
        requires self.contains_id(id)
    {
        self.hashes[id.as_usize()]
    }

    /// Returns the component depth of `id` (`0` for `NameId::ANONYMOUS`).
    pub fn depth(&self, id: NameId) -> (d: u32)
        requires self.contains_id(id)
        ensures (d as Nat) == self.resolve_spec(id).len()
    {
        self.depths[id.as_usize()]
    }

    /// Returns the parent `NameId` of `id`, or `Option::None` if `id` is anonymous.
    pub fn parent(&self, id: NameId) -> (p: Option<NameId>)
        requires self.contains_id(id)
        ensures match p {
            Option::Some(pid) => !id.is_anonymous() && pid.index() < id.index() && self.contains_id(pid),
            Option::None => id.is_anonymous(),
        }
    {
        match self.nodes[id.as_usize()] {
            NameNode::Anon => Option::None,
            NameNode::Str { parent, start: _, len: _ } => Option::Some(parent.copy()),
            NameNode::Num { parent, value: _ } => Option::Some(parent.copy()),
        }
    }

    /// Borrows the UTF-8 string bytes of a `NameNode::Str` component at `(start, len)`.
    pub fn str_slice(&self, start: u32, len: u32) -> (s: &str)
        requires ((start as Nat) + (len as Nat)) <= self.str_pool_view().len()
        requires is_valid_utf8(self.str_pool_view().subrange(start as Nat, (start as Nat) + (len as Nat)))
        ensures s.view() == self.str_pool_view().subrange(start as Nat, (start as Nat) + (len as Nat))
    {
        let lo = start as usize;
        let hi = lo + (len as usize);
        from_utf8_proved(self.str_pool.as_slice().sub_slice(lo, hi))
    }

    /// Rebuilds the open-addressed bucket table at power-of-two capacity `new_cap`.
    fn rehash_buckets(&mut self, new_cap: usize) with Alloc
        requires self.invariant()
        requires new_cap >= INITIAL_NAME_BUCKETS && new_cap.is_power_of_two()
        ensures self.invariant()
        ensures self.nodes.len() == old(self).nodes.len()
        ensures self.buckets.len() == new_cap
    {
        let mut new_buckets = Vec::<u32>::filled(new_cap, 0u32);
        let mask = new_cap - 1usize;
        for i in 1usize..self.nodes.len()
            invariant new_buckets.len() == new_cap
        {
            let h = self.hashes[i];
            let start = usize::truncate(h) & mask;
            for step in 0usize..new_cap
                invariant new_buckets.len() == new_cap
            {
                let slot = start.wrapping_add(step) & mask;
                if new_buckets[slot] == 0u32 {
                    new_buckets[slot] = u32::truncate(i);
                    break;
                }
            }
        }
        self.buckets = new_buckets;
    }

    /// Ensures the bucket table is non-empty and stays below 75% load before inserting a new ID.
    fn ensure_bucket_capacity(&mut self) with Alloc
        requires self.invariant()
        ensures self.invariant()
        ensures self.nodes.len() == old(self).nodes.len()
        ensures self.buckets.len() > 0usize && self.buckets.len().is_power_of_two()
    {
        let cap = self.buckets.len();
        if cap == 0usize {
            self.rehash_buckets(INITIAL_NAME_BUCKETS);
        } else if self.nodes.len() >= (cap - (cap / 4usize)) {
            if cap <= (usize::MAX / 2usize) {
                self.rehash_buckets(cap * 2usize);
            }
        }
    }

    /// Inserts a non-zero `NameId` raw index into the open-addressed bucket table.
    fn insert_bucket_entry(&mut self, id_raw: u32, h: u64)
        requires self.buckets.len() > 0usize && self.buckets.len().is_power_of_two()
        requires id_raw != 0u32
    {
        let cap = self.buckets.len();
        let mask = cap - 1usize;
        let start = usize::truncate(h) & mask;
        for step in 0usize..cap
            invariant self.buckets.len() == cap
        {
            let slot = start.wrapping_add(step) & mask;
            if self.buckets[slot] == 0u32 {
                self.buckets[slot] = id_raw;
                return;
            }
        }
    }

    /// Interns `Name.str(parent, seg)` with maximal sharing, returning its canonical `NameId`.
    pub fn intern_str(&mut self, parent: NameId, seg: &str) -> (id: NameId) with Alloc
        requires self.contains_id(parent)
        requires self.len() <= (MAX_NAME_ID as usize)
        ensures self.contains_id(id)
        ensures self.len() >= old(self).len()
        ensures self.len() <= old(self).len() + 1usize
        ensures forall k: NameId {
            old(self).contains_id(k) ==> (self.contains_id(k) && self.resolve_spec(k) == old(self).resolve_spec(k))
        }
        ensures self.resolve_spec(id) == old(self).resolve_spec(parent).push(NamePartSpec::Str(seg.view()))
    {
        let seg_bytes = seg.as_bytes();
        let h = hash_name_str_component(self.hashes[parent.as_usize()], seg_bytes);
        let cap = self.buckets.len();
        if cap > 0usize {
            let mask = cap - 1usize;
            let start = usize::truncate(h) & mask;
            for step in 0usize..cap
                invariant self.buckets.len() == cap
            {
                let slot = start.wrapping_add(step) & mask;
                let entry = self.buckets[slot];
                if entry == 0u32 {
                    break;
                }
                let cand = entry as usize;
                if cand < self.nodes.len() && self.hashes[cand] == h {
                    match self.nodes[cand] {
                        NameNode::Str { parent: cp, start: cs, len: cl } => {
                            if cp == parent && (cl as usize) == seg_bytes.len() {
                                let lo = cs as usize;
                                let hi = lo + (cl as usize);
                                if self.str_pool.as_slice().sub_slice(lo, hi).eq(seg_bytes) {
                                    return NameId::from_raw(entry);
                                }
                            }
                        }
                        NameNode::Anon | NameNode::Num { parent: _, value: _ } => {}
                    }
                }
            }
        }
        self.ensure_bucket_capacity();
        let new_raw = u32::narrow(self.nodes.len());
        let new_id = NameId::from_raw(new_raw);
        let pool_start = u32::truncate(self.str_pool.len());
        let seg_len = u32::truncate(seg_bytes.len());
        self.str_pool.extend_from_slice(seg_bytes);
        let new_depth = self.depths[parent.as_usize()].wrapping_add(1u32);
        self.nodes.push(NameNode::Str {
            parent,
            start: pool_start,
            len: seg_len,
        });
        self.hashes.push(h);
        self.depths.push(new_depth);
        self.insert_bucket_entry(new_raw, h);
        new_id
    }

    /// Interns `Name.num(parent, value)` with maximal sharing, returning its canonical `NameId`.
    pub fn intern_num(&mut self, parent: NameId, value: u64) -> (id: NameId) with Alloc
        requires self.contains_id(parent)
        requires self.len() <= (MAX_NAME_ID as usize)
        ensures self.contains_id(id)
        ensures self.len() >= old(self).len()
        ensures self.len() <= old(self).len() + 1usize
        ensures forall k: NameId {
            old(self).contains_id(k) ==> (self.contains_id(k) && self.resolve_spec(k) == old(self).resolve_spec(k))
        }
        ensures self.resolve_spec(id) == old(self).resolve_spec(parent).push(NamePartSpec::Num(value))
    {
        let h = hash_name_num_component(self.hashes[parent.as_usize()], value);
        let cap = self.buckets.len();
        if cap > 0usize {
            let mask = cap - 1usize;
            let start = usize::truncate(h) & mask;
            for step in 0usize..cap
                invariant self.buckets.len() == cap
            {
                let slot = start.wrapping_add(step) & mask;
                let entry = self.buckets[slot];
                if entry == 0u32 {
                    break;
                }
                let cand = entry as usize;
                if cand < self.nodes.len() && self.hashes[cand] == h {
                    match self.nodes[cand] {
                        NameNode::Num { parent: cp, value: cv } => {
                            if cp == parent && cv == value {
                                return NameId::from_raw(entry);
                            }
                        }
                        NameNode::Anon | NameNode::Str { parent: _, start: _, len: _ } => {}
                    }
                }
            }
        }
        self.ensure_bucket_capacity();
        let new_raw = u32::narrow(self.nodes.len());
        let new_id = NameId::from_raw(new_raw);
        let new_depth = self.depths[parent.as_usize()].wrapping_add(1u32);
        self.nodes.push(NameNode::Num { parent, value });
        self.hashes.push(h);
        self.depths.push(new_depth);
        self.insert_bucket_entry(new_raw, h);
        new_id
    }

    /// Interns a complete owned structured `Name` root-to-leaf, preserving existing IDs.
    pub fn intern_name(&mut self, name: &Name) -> (id: NameId) with Alloc
        requires (self.len() as Nat) + (name.depth() as Nat) <= ((MAX_NAME_ID as Nat) + 1)
        ensures self.contains_id(id)
        ensures self.len() >= old(self).len()
        ensures (self.len() as Nat) <= (old(self).len() as Nat) + (name.depth() as Nat)
        ensures self.resolve_spec(id) == name.view()
        ensures forall k: NameId {
            old(self).contains_id(k) ==> (self.contains_id(k) && self.resolve_spec(k) == old(self).resolve_spec(k))
        }
    {
        let mut cur = NameId::ANONYMOUS;
        let cs = name.components();
        for i in 0usize..cs.len()
            invariant self.contains_id(cur)
            invariant self.len() >= old(self).len()
            invariant (self.len() as Nat) <= (old(self).len() as Nat) + (i as Nat)
            invariant self.resolve_spec(cur) == name.view().subrange(0, i as Nat)
        {
            match &cs[i] {
                NameComponent::Str(s) => {
                    cur = self.intern_str(cur, s.as_str());
                }
                NameComponent::Num(v) => {
                    cur = self.intern_num(cur, *v);
                }
            }
        }
        cur
    }

    /// Interns a `tcb::spec::prims::KernelName` (`1..=4` segments) into `self`.
    pub fn intern_kernel_name(&mut self, kn: &KernelName) -> (id: NameId) with Alloc
        requires 1u8 <= kn.len && kn.len <= 4u8
        requires (self.len() as Nat) + (kn.len as Nat) <= ((MAX_NAME_ID as Nat) + 1)
        ensures self.contains_id(id)
        ensures self.depth(id) == (kn.len as u32)
    {
        let count = kn.len as usize;
        let mut cur = NameId::ANONYMOUS;
        for i in 0usize..count
            invariant self.contains_id(cur)
            invariant self.depth(cur) == u32::narrow(i)
            invariant (self.len() as Nat) <= (old(self).len() as Nat) + (i as Nat)
        {
            match &kn.segs[i] {
                NameSeg::Str(bs) => match from_utf8(*bs) {
                    Result::Ok(s) => {
                        cur = self.intern_str(cur, s);
                    }
                    Result::Err(_) => {
                        cur = self.intern_str(cur, "");
                    }
                },
                NameSeg::Num(v) => {
                    cur = self.intern_num(cur, *v);
                }
            }
        }
        cur
    }

    /// Materializes `id` as a standalone owned structured `Name`.
    pub fn materialize(&self, id: NameId) -> (n: Name) with Alloc
        requires self.contains_id(id)
        ensures n.view() == self.resolve_spec(id)
    {
        let mut chain = Vec::<NameId>::with_capacity(self.depths[id.as_usize()] as usize);
        let mut cur = id;
        while !cur.is_anonymous()
            invariant self.contains_id(cur)
            decreases cur.index()
        {
            chain.push(cur);
            match self.nodes[cur.as_usize()] {
                NameNode::Anon => break,
                NameNode::Str { parent, start: _, len: _ } => {
                    cur = parent;
                }
                NameNode::Num { parent, value: _ } => {
                    cur = parent;
                }
            }
        }
        let mut out = Name { parts: Vec::with_capacity(chain.len()) };
        let mut idx = chain.len();
        while idx > 0usize
            invariant idx <= chain.len()
            decreases idx
        {
            idx -= 1usize;
            let nid = chain[idx];
            match self.nodes[nid.as_usize()] {
                NameNode::Anon => {}
                NameNode::Str { parent: _, start, len } => {
                    out.push_str(self.str_slice(start, len));
                }
                NameNode::Num { parent: _, value } => {
                    out.push_num(value);
                }
            }
        }
        out
    }

    /// Checks whether `id` equals the structured `KernelName` `target` without allocating.
    pub fn matches_kernel_name(&self, id: NameId, target: &KernelName) -> (eq: bool)
        requires self.contains_id(id)
        ensures eq ==> (self.depth(id) == (target.len as u32))
    {
        if target.len == 0u8 || target.len > 4u8 {
            return false;
        }
        if self.depths[id.as_usize()] != (target.len as u32) {
            return false;
        }
        let mut cur = id;
        let mut rem = target.len as usize;
        while rem > 0usize
            invariant rem <= (target.len as usize) && self.contains_id(cur)
            decreases rem
        {
            rem -= 1usize;
            match (self.nodes[cur.as_usize()], &target.segs[rem]) {
                (NameNode::Str { parent, start, len }, NameSeg::Str(want)) => {
                    let lo = start as usize;
                    let hi = lo + (len as usize);
                    if !self.str_pool.as_slice().sub_slice(lo, hi).eq(*want) {
                        return false;
                    }
                    cur = parent;
                }
                (NameNode::Num { parent, value }, NameSeg::Num(want)) => {
                    if value != *want {
                        return false;
                    }
                    cur = parent;
                }
                _ => return false,
            }
        }
        cur.is_anonymous()
    }

    /// Allocation-free structured check that `id` is in `{["propext"], ["Quot", "sound"]}`.
    pub fn is_allowed_axiom_id(&self, id: NameId) -> (ok: bool)
        requires self.contains_id(id)
        ensures ok <==> is_allowed_axiom_spec(self.resolve_spec(id))
    {
        let d = self.depths[id.as_usize()];
        if d == 1u32 {
            match self.nodes[id.as_usize()] {
                NameNode::Str { parent, start, len } => {
                    parent.is_anonymous() && self.str_slice(start, len).eq("propext")
                }
                NameNode::Anon | NameNode::Num { parent: _, value: _ } => false,
            }
        } else if d == 2u32 {
            match self.nodes[id.as_usize()] {
                NameNode::Str { parent, start, len } => {
                    if !self.str_slice(start, len).eq("sound") {
                        return false;
                    }
                    match self.nodes[parent.as_usize()] {
                        NameNode::Str { parent: gp, start: pstart, len: plen } => {
                            gp.is_anonymous() && self.str_slice(pstart, plen).eq("Quot")
                        }
                        NameNode::Anon | NameNode::Num { parent: _, value: _ } => false,
                    }
                }
                NameNode::Anon | NameNode::Num { parent: _, value: _ } => false,
            }
        } else {
            false
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// String and numeric name components are strictly disjoint (`Str("1") != Num(1)`).
#[simp]
pub law name_part_str_ne_num(s: Seq<u8>, n: u64)
    ensures NamePartSpec::Str(s) != NamePartSpec::Num(n)
    by crush;

/// Structured 2-component `["Quot", "sound"]` is strictly distinct from escaped 1-component `["Quot.sound"]`.
pub law structured_quot_sound_distinct_from_escaped()
    ensures Seq::singleton(NamePartSpec::Str("Quot".view())).push(NamePartSpec::Str("sound".view()))
        != Seq::singleton(NamePartSpec::Str("Quot.sound".view()))
    by crush;

/// Escaped single-component names `«Quot.sound»` and `«evil.ax»` are rejected by structured axiom policy.
pub law escaped_axioms_refused()
    ensures !is_allowed_axiom_spec(Seq::singleton(NamePartSpec::Str("Quot.sound".view())))
        && !is_allowed_axiom_spec(Seq::singleton(NamePartSpec::Str("evil.ax".view())))
    by crush([is_allowed_axiom_spec]);

/// Maximal sharing in `NameTable`: equal resolved structured names imply identical `NameId`s.
pub law name_table_maximal_sharing(t: &NameTable, a: NameId, b: NameId)
    requires t.contains_id(a) && t.contains_id(b)
    requires t.resolve_spec(a) == t.resolve_spec(b)
    ensures a == b
    by crush([NameTable::resolve_spec, name_nodes_maximal_sharing]);
