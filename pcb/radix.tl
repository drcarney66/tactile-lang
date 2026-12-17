//! Fixed-height 16-way radix trees over `Nat` indices (`pcb/radix.tl`).
//!
//! Ghost-only indexed container bound 1-to-1 to `pcb/lean/Radix.lean` (`Pcb.Radix`),
//! providing O(1) cached leaf counts, O(log_16 N) structural by-value lookups `get(self, idx) -> Option<V>`
//! (selecting only the single active nibble branch before recursing), and O(log_16 N) path-copying
//! updates.

use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// 16-way radix tree over `Nat` indices with O(1) cached leaf count at internal nodes (`Pcb.Radix`).
/// Unnested inductive (`numNested == 0`) backing Core type tables, block slot environments, and token cell maps.
#[kernel("Pcb.Radix")]
pub ghost enum Radix<V> {
    /// Empty subtree holding zero entries (`Pcb.Radix.empty`).
    Empty,
    /// Single populated leaf at local index `0` (`Pcb.Radix.leaf`).
    Leaf(V),
    /// 16-way branching node caching total populated leaf count `sz` across children `0..16` (`Pcb.Radix.node`).
    Node(
        Nat,
        Radix<V>, Radix<V>, Radix<V>, Radix<V>,
        Radix<V>, Radix<V>, Radix<V>, Radix<V>,
        Radix<V>, Radix<V>, Radix<V>, Radix<V>,
        Radix<V>, Radix<V>, Radix<V>, Radix<V>,
    ),
}

/// 4-step binary nibble selector over `r` in `0..16` using GMP-accelerated `Nat.ble` / `Nat.beq` (`Pcb.dispatch16`).
#[kernel("Pcb.dispatch16")]
pub ghost fn dispatch16<T>(
    r: Nat,
    v0: T, v1: T, v2: T, v3: T,
    v4: T, v5: T, v6: T, v7: T,
    v8: T, v9: T, v10: T, v11: T,
    v12: T, v13: T, v14: T, v15: T,
) -> T;

/// Replaces child `r` (`0..16`) of a 16-way `Radix` node while recomputing the cached leaf count (`Pcb.replaceChild16`).
#[kernel("Pcb.replaceChild16")]
pub ghost fn replace_child16<V>(
    r: Nat,
    new_child: Radix<V>,
    c0: Radix<V>, c1: Radix<V>, c2: Radix<V>, c3: Radix<V>,
    c4: Radix<V>, c5: Radix<V>, c6: Radix<V>, c7: Radix<V>,
    c8: Radix<V>, c9: Radix<V>, c10: Radix<V>, c11: Radix<V>,
    c12: Radix<V>, c13: Radix<V>, c14: Radix<V>, c15: Radix<V>,
) -> Radix<V>;

/// Minimal 16-way tree height `d` covering `cap` dense indices (`cap <= 16^d`, `Pcb.Radix.depthFor`).
#[kernel("Pcb.Radix.depthFor")]
pub ghost fn radix_tier_for(cap: Nat) -> (d: Nat)
    ensures cap <= 16.pow(d);

impl<V> Radix<V> {
    /// Empty `Radix<V>` containing zero populated leaves.
    pub open(pub) fn empty() -> (t: Radix<V>)
        ensures t == Radix::Empty && t.size() == 0
    {
        Radix::Empty
    }

    /// O(1) cached populated leaf count of `self` (`Pcb.Radix.size`).
    #[kernel("Pcb.Radix.size")]
    pub fn size(self) -> Nat;

    /// Constructs a 16-way `Radix::Node` summing the cached leaf counts of `c0..c15` (`Pcb.Radix.mkNode`).
    #[kernel("Pcb.Radix.mkNode")]
    pub fn mk_node(
        c0: Radix<V>, c1: Radix<V>, c2: Radix<V>, c3: Radix<V>,
        c4: Radix<V>, c5: Radix<V>, c6: Radix<V>, c7: Radix<V>,
        c8: Radix<V>, c9: Radix<V>, c10: Radix<V>, c11: Radix<V>,
        c12: Radix<V>, c13: Radix<V>, c14: Radix<V>, c15: Radix<V>,
    ) -> Radix<V>;

    /// O(log_16 N) structural by-value lookup at index `idx` (`Pcb.Radix.get`).
    #[kernel("Pcb.Radix.get")]
    pub fn get(self, idx: Nat) -> Option<V>;

    /// O(log_16 N) path-copying update of an existing entry at `idx`, returning `Option::None` if absent (`Pcb.Radix.upd`).
    #[kernel("Pcb.Radix.upd")]
    pub fn upd(self, idx: Nat, val: V) -> Option<Radix<V>>;

    /// Path-copying insert or overwrite at fixed 16-way height `d` for `idx < 16^d` (`Pcb.Radix.putDepth`).
    #[kernel("Pcb.Radix.putDepth")]
    pub fn put_at_tier(d: Nat, cur: Radix<V>, idx: Nat, val: V) -> Radix<V>;

    /// Method form of `Radix::put_at_tier` inserting or overwriting `(idx, val)` at height `d`.
    pub open(pub) fn put(self, d: Nat, idx: Nat, val: V) -> (next: Radix<V>)
        ensures next == Radix::put_at_tier(d, self, idx, val)
    {
        Radix::put_at_tier(d, self, idx, val)
    }

    /// Builds a fixed-height `Radix<V>` of height `d` from sequential elements `xs[0..xs.len())` (`Pcb.Radix.ofListDepth`).
    #[kernel("Pcb.Radix.ofListDepth")]
    pub fn of_seq_at_tier(d: Nat, xs: Seq<V>) -> Radix<V>;

    /// Builds a `Radix<V>` from `xs` using the minimal height `radix_tier_for(xs.len())` (`Pcb.Radix.ofList`).
    #[kernel("Pcb.Radix.ofList")]
    pub fn of_seq(xs: Seq<V>) -> Radix<V>;

    /// Builds a `Radix<V>` holding `n` copies of `v` at dense indices `0..n` (`Pcb.Radix.splat`).
    #[kernel("Pcb.Radix.splat")]
    pub fn splat(n: Nat, v: V) -> Radix<V>;

    /// Structural invariant asserting that every leaf in `t` sits at height at most `d` (`Pcb.Radix.BoundedDepth`).
    #[kernel("Pcb.Radix.BoundedDepth")]
    pub fn bounded_tier(d: Nat, t: Radix<V>) -> Prop;
}

/// `cap <= 16^radix_tier_for(cap)` holds for every capacity `cap` (`Pcb.Radix.le_pow_depthFor`).
#[kernel("Pcb.Radix.le_pow_depthFor")]
pub law radix_le_pow_tier_for(cap: Nat)
    ensures cap <= 16.pow(radix_tier_for(cap));

/// Looking up any index in `Radix::Empty` yields `Option::None` (`Pcb.Radix.get_empty`).
#[kernel("Pcb.Radix.get_empty")]
pub law radix_get_empty<V>(idx: Nat)
    ensures Radix::<V>::Empty.get(idx) == Option::None;

/// Looking up index `0` in `Radix::Leaf(v)` yields `Option::Some(v)` (`Pcb.Radix.get_leaf_zero`).
#[kernel("Pcb.Radix.get_leaf_zero")]
pub law radix_get_leaf_zero<V>(v: V)
    ensures Radix::Leaf(v).get(0) == Option::Some(v);

/// Looking up index `n + 1` in `Radix::Leaf(v)` yields `Option::None` (`Pcb.Radix.get_leaf_succ`).
#[kernel("Pcb.Radix.get_leaf_succ")]
pub law radix_get_leaf_succ<V>(v: V, n: Nat)
    ensures Radix::Leaf(v).get(n + 1) == Option::None;

/// `Radix::Empty` satisfies `Radix::bounded_tier` at every height `d` (`Pcb.Radix.boundedDepth_empty`).
#[kernel("Pcb.Radix.boundedDepth_empty")]
pub law radix_bounded_tier_empty<V>(d: Nat)
    ensures Radix::bounded_tier(d, Radix::<V>::Empty);

/// Structural nibble-dispatch lookup equation on `Radix::Node` (`Pcb.Radix.get_node_eq`).
#[kernel("Pcb.Radix.get_node_eq")]
pub law radix_get_node_eq<V>(
    sz: Nat,
    c0: Radix<V>, c1: Radix<V>, c2: Radix<V>, c3: Radix<V>,
    c4: Radix<V>, c5: Radix<V>, c6: Radix<V>, c7: Radix<V>,
    c8: Radix<V>, c9: Radix<V>, c10: Radix<V>, c11: Radix<V>,
    c12: Radix<V>, c13: Radix<V>, c14: Radix<V>, c15: Radix<V>,
    idx: Nat,
)
    ensures Radix::Node(
        sz,
        c0, c1, c2, c3, c4, c5, c6, c7,
        c8, c9, c10, c11, c12, c13, c14, c15,
    ).get(idx)
        == dispatch16(
            idx % 16,
            c0, c1, c2, c3, c4, c5, c6, c7,
            c8, c9, c10, c11, c12, c13, c14, c15,
        ).get(idx / 16);

/// Key lookup characterization of `replace_child16` across matching and non-matching nibbles (`Pcb.Radix.get_replaceChild16`).
#[kernel("Pcb.Radix.get_replaceChild16")]
pub law radix_get_replace_child16<V>(
    r: Nat,
    new_child: Radix<V>,
    c0: Radix<V>, c1: Radix<V>, c2: Radix<V>, c3: Radix<V>,
    c4: Radix<V>, c5: Radix<V>, c6: Radix<V>, c7: Radix<V>,
    c8: Radix<V>, c9: Radix<V>, c10: Radix<V>, c11: Radix<V>,
    c12: Radix<V>, c13: Radix<V>, c14: Radix<V>, c15: Radix<V>,
    idx: Nat,
)
    requires r < 16
    ensures replace_child16(
        r, new_child,
        c0, c1, c2, c3, c4, c5, c6, c7,
        c8, c9, c10, c11, c12, c13, c14, c15,
    ).get(idx)
        == (if idx % 16 == r {
            new_child.get(idx / 16)
        } else {
            dispatch16(
                idx % 16,
                c0, c1, c2, c3, c4, c5, c6, c7,
                c8, c9, c10, c11, c12, c13, c14, c15,
            ).get(idx / 16)
        });

/// Reading at `idx` after a successful `Radix::upd(idx, v)` returns `Option::Some(v)` (`Pcb.Radix.get_upd_self`).
#[kernel("Pcb.Radix.get_upd_self")]
pub law radix_get_upd_self<V>(t: Radix<V>, t_next: Radix<V>, idx: Nat, v: V)
    requires t.upd(idx, v) == Option::Some(t_next)
    ensures t_next.get(idx) == Option::Some(v);

/// Reading at `j != idx` after `Radix::upd(idx, v)` preserves `t.get(j)` (`Pcb.Radix.get_upd_ne`).
#[kernel("Pcb.Radix.get_upd_ne")]
pub law radix_get_upd_ne<V>(t: Radix<V>, t_next: Radix<V>, idx: Nat, j: Nat, v: V)
    requires t.upd(idx, v) == Option::Some(t_next) && j != idx
    ensures t_next.get(j) == t.get(j);

/// Reading at `idx < 16^d` after `Radix::put_at_tier(d, t, idx, v)` returns `Option::Some(v)` (`Pcb.Radix.get_putDepth_self`).
#[kernel("Pcb.Radix.get_putDepth_self")]
pub law radix_get_put_self<V>(d: Nat, t: Radix<V>, idx: Nat, v: V)
    requires idx < 16.pow(d)
    ensures Radix::put_at_tier(d, t, idx, v).get(idx) == Option::Some(v);

/// Reading at `j != idx` after `Radix::put_at_tier(d, t, idx, v)` on a height-bounded tree preserves `t.get(j)` (`Pcb.Radix.get_putDepth_ne`).
#[kernel("Pcb.Radix.get_putDepth_ne")]
pub law radix_get_put_ne<V>(d: Nat, t: Radix<V>, idx: Nat, j: Nat, v: V)
    requires Radix::bounded_tier(d, t) && idx < 16.pow(d) && j != idx
    ensures Radix::put_at_tier(d, t, idx, v).get(j) == t.get(j);

/// `Radix::put_at_tier` preserves `Radix::bounded_tier(d, ..)` (`Pcb.Radix.boundedDepth_putDepth`).
#[kernel("Pcb.Radix.boundedDepth_putDepth")]
pub law radix_bounded_tier_put<V>(d: Nat, t: Radix<V>, idx: Nat, v: V)
    requires Radix::bounded_tier(d, t)
    ensures Radix::bounded_tier(d, Radix::put_at_tier(d, t, idx, v));
