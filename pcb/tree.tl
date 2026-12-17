//! Literal balanced binary search trees (`pcb/tree.tl`).
//!
//! Ghost-only map container bound 1-to-1 to `pcb/lean/Radix.lean` (`Pcb.KeyOrd`, `Pcb.Tree`).
//! Producers emit `Tree<K, V>` values as balanced literals (`ir::Tree` via `#[derive(Quote)]`), and
//! kernel checkers read entries in logarithmic structural steps via `Tree::get(self, key) -> Option<V>`
//! returning `Option<V>` by value.

use lang::ghost_num::Nat;
use lang::option::Option;
use lang::seq::Seq;

/// Total key ordering dictionary for structural `Tree<K, V>` lookups (`Pcb.KeyOrd` in `Radix.lean`).
#[kernel("Pcb.KeyOrd")]
pub ghost trait KeyOrd {
    /// Strict less-than test (`a < b`) guiding left-subtree descent.
    fn lt(a: Self, b: Self) -> bool;
    /// Boolean key equality test (`a == b`) matching the current node's key.
    fn eq(a: Self, b: Self) -> bool;
}

/// GMP-accelerated strict natural less-than `a + 1 <= b` (`Pcb.natBlt` in `Radix.lean`).
#[kernel("Pcb.natBlt")]
pub ghost fn nat_blt(a: Nat, b: Nat) -> (lt: bool)
    ensures lt <==> (a < b);

/// `nat_blt(a, b) == true` holds iff `a < b` (`Pcb.natBlt_eq_true`).
#[kernel("Pcb.natBlt_eq_true")]
pub law nat_blt_eq_true(a: Nat, b: Nat)
    ensures (nat_blt(a, b) == true) <==> (a < b);

/// `nat_blt(a, b) == false` holds iff `!(a < b)` (`Pcb.natBlt_eq_false`).
#[kernel("Pcb.natBlt_eq_false")]
pub law nat_blt_eq_false(a: Nat, b: Nat)
    ensures (nat_blt(a, b) == false) <==> !(a < b);

impl KeyOrd for Nat {
    #[kernel("Pcb.natBlt")]
    fn lt(a: Nat, b: Nat) -> bool;

    #[kernel("Nat.beq")]
    fn eq(a: Nat, b: Nat) -> bool;
}

/// Literal balanced binary search tree emitted by producers (`Pcb.Tree`).
/// Unnested inductive (`numNested == 0`) evaluated by direct structural recursion in the kernel.
#[kernel("Pcb.Tree")]
pub ghost enum Tree<K, V> {
    /// Empty tree containing zero key-value entries (`Pcb.Tree.leaf`).
    Leaf,
    /// Internal binary search node `(left, key, val, right)` (`Pcb.Tree.node`).
    Node(Tree<K, V>, K, V, Tree<K, V>),
}

impl<K, V> Tree<K, V> {
    /// Empty literal `Tree<K, V>` (`Tree::Leaf`).
    pub open(pub) fn empty() -> (t: Tree<K, V>)
        ensures t == Tree::Leaf && t.count() == 0
    {
        Tree::Leaf
    }

    /// Whether `self` is `Tree::Leaf`.
    pub open(pub) fn is_empty(self) -> (b: bool)
        ensures b <==> (match self { Tree::Leaf => true, Tree::Node(_, _, _, _) => false })
    {
        match self {
            Tree::Leaf => true,
            Tree::Node(_, _, _, _) => false,
        }
    }

    /// Structural binary-search lookup parameterized by explicit `lt` and `eq` comparators,
    /// returning `Option<V>` by value (`Pcb.Tree.getBy`).
    #[kernel("Pcb.Tree.getBy")]
    pub fn get_by(
        lt: ghost fn(K, K) -> bool,
        eq: ghost fn(K, K) -> bool,
        t: Tree<K, V>,
        key: K,
    ) -> Option<V>;

    /// Total number of `(K, V)` nodes stored in `self` (`Pcb.Tree.count`).
    #[kernel("Pcb.Tree.count")]
    pub fn count(self) -> Nat;

    /// In-order structural fold over every `(k, v)` entry in `self` (`Pcb.Tree.fold`).
    #[kernel("Pcb.Tree.fold")]
    pub fn fold<Acc>(self, init: Acc, f: ghost fn(Acc, K, V) -> Acc) -> Acc;

    /// Short-circuiting universal check testing `p(k, v)` across all nodes of `self` (`Pcb.Tree.all`).
    #[kernel("Pcb.Tree.all")]
    pub fn all(self, p: ghost fn(K, V) -> bool) -> bool;

    /// Short-circuiting existential check testing `p(k, v)` across all nodes of `self` (`Pcb.Tree.any`).
    #[kernel("Pcb.Tree.any")]
    pub fn any(self, p: ghost fn(K, V) -> bool) -> bool;

    /// Converts `self` to its in-order association sequence `Seq<(K, V)>` (`Pcb.Tree.toList`).
    #[kernel("Pcb.Tree.toList")]
    pub fn to_seq(self) -> (entries: Seq<(K, V)>)
        ensures entries.len() == self.count();
}

impl<K: KeyOrd, V> Tree<K, V> {
    /// Logarithmic by-value lookup of `key` in `self` via `K: KeyOrd` (`Pcb.Tree.get`).
    #[kernel("Pcb.Tree.get")]
    pub fn get(self, key: K) -> Option<V>;

    /// Whether `key` resolves to `Some(_)` in `self`.
    pub open(pub) fn contains_key(self, key: K) -> (present: bool)
        ensures present <==> self.get(key).is_some()
    {
        self.get(key).is_some()
    }
}

impl<V> Tree<Nat, V> {
    /// GMP-accelerated `Nat`-keyed structural lookup returning `Option<V>` by value (`Pcb.Tree.getNat`).
    #[kernel("Pcb.Tree.getNat")]
    pub fn get_nat(self, key: Nat) -> Option<V>;
}

/// Looking up any key in `Tree::Leaf` via `Tree::get_by` yields `Option::None` (`Pcb.Tree.getBy_leaf`).
#[kernel("Pcb.Tree.getBy_leaf")]
pub law tree_get_by_leaf<K, V>(
    lt: ghost fn(K, K) -> bool,
    eq: ghost fn(K, K) -> bool,
    key: K,
)
    ensures Tree::<K, V>::get_by(lt, eq, Tree::Leaf, key) == Option::None;

/// Structural unfolding of `Tree::get_by` at an internal `Tree::Node` (`Pcb.Tree.getBy_node`).
#[kernel("Pcb.Tree.getBy_node")]
pub law tree_get_by_node<K, V>(
    lt: ghost fn(K, K) -> bool,
    eq: ghost fn(K, K) -> bool,
    l: Tree<K, V>,
    k: K,
    v: V,
    r: Tree<K, V>,
    key: K,
)
    ensures Tree::get_by(lt, eq, Tree::Node(l, k, v, r), key)
        == (if eq(key, k) {
            Option::Some(v)
        } else if lt(key, k) {
            Tree::get_by(lt, eq, l, key)
        } else {
            Tree::get_by(lt, eq, r, key)
        });

/// Looking up any key in `Tree::Leaf` via `Tree::get` yields `Option::None`.
pub law tree_get_leaf<K: KeyOrd, V>(key: K)
    ensures Tree::<K, V>::Leaf.get(key) == Option::None
    by crush([Tree::get, tree_get_by_leaf]);

/// Structural unfolding of `Tree::get` at `Tree::Node(l, k, v, r)`.
pub law tree_get_node<K: KeyOrd, V>(l: Tree<K, V>, k: K, v: V, r: Tree<K, V>, key: K)
    ensures Tree::Node(l, k, v, r).get(key)
        == (if K::eq(key, k) {
            Option::Some(v)
        } else if K::lt(key, k) {
            l.get(key)
        } else {
            r.get(key)
        })
    by crush([Tree::get, tree_get_by_node]);

/// `Tree::Leaf.all(p)` is vacuously `true` (`Pcb.Tree.all_leaf`).
#[kernel("Pcb.Tree.all_leaf")]
pub law tree_all_leaf<K, V>(p: ghost fn(K, V) -> bool)
    ensures Tree::<K, V>::Leaf.all(p) == true;

/// `Tree::Node(l, k, v, r).all(p)` holds iff `p(k, v)`, `l.all(p)`, and `r.all(p)` all hold (`Pcb.Tree.all_node_iff`).
#[kernel("Pcb.Tree.all_node_iff")]
pub law tree_all_node_iff<K, V>(
    l: Tree<K, V>,
    k: K,
    v: V,
    r: Tree<K, V>,
    p: ghost fn(K, V) -> bool,
)
    ensures (Tree::Node(l, k, v, r).all(p) == true)
        <==> (p(k, v) == true && l.all(p) == true && r.all(p) == true);

/// Every entry returned by `Tree::get_by` from a `t.all(p)`-validated tree satisfies `p` (`Pcb.Tree.all_of_getBy`).
#[kernel("Pcb.Tree.all_of_getBy")]
pub law tree_all_of_get_by<K, V>(
    lt: ghost fn(K, K) -> bool,
    eq: ghost fn(K, K) -> bool,
    t: Tree<K, V>,
    p: ghost fn(K, V) -> bool,
    key: K,
    val: V,
)
    requires (forall a: K, b: K { eq(a, b) == true ==> a == b })
        && t.all(p) == true
        && Tree::get_by(lt, eq, t, key) == Option::Some(val)
    ensures p(key, val) == true;

/// Every entry returned by `Tree::get_nat` from a `t.all(p)`-validated `Nat` tree satisfies `p` (`Pcb.Tree.all_of_getNat`).
#[kernel("Pcb.Tree.all_of_getNat")]
pub law tree_all_of_get_nat<V>(
    t: Tree<Nat, V>,
    p: ghost fn(Nat, V) -> bool,
    key: Nat,
    val: V,
)
    requires t.all(p) == true && t.get_nat(key) == Option::Some(val)
    ensures p(key, val) == true;

/// When `t.any(p)` is `false`, every entry returned by `Tree::get_by` has `p(key, val) == false` (`Pcb.Tree.any_false_of_getBy`).
#[kernel("Pcb.Tree.any_false_of_getBy")]
pub law tree_any_false_of_get_by<K, V>(
    lt: ghost fn(K, K) -> bool,
    eq: ghost fn(K, K) -> bool,
    t: Tree<K, V>,
    p: ghost fn(K, V) -> bool,
    key: K,
    val: V,
)
    requires (forall a: K, b: K { eq(a, b) == true ==> a == b })
        && t.any(p) == false
        && Tree::get_by(lt, eq, t, key) == Option::Some(val)
    ensures p(key, val) == false;

/// When `t.any(p)` is `false` on a `Nat` tree, every entry returned by `Tree::get_nat` falsifies `p` (`Pcb.Tree.any_false_of_getNat`).
#[kernel("Pcb.Tree.any_false_of_getNat")]
pub law tree_any_false_of_get_nat<V>(
    t: Tree<Nat, V>,
    p: ghost fn(Nat, V) -> bool,
    key: Nat,
    val: V,
)
    requires t.any(p) == false && t.get_nat(key) == Option::Some(val)
    ensures p(key, val) == false;
