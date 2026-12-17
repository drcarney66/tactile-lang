//! Ghost finite sequence `Seq<T>` (Lean's `List T`) and `++` `Append` trait (`lang/seq.tl`).
//! Binds prim `"seq"` (`#[lang("seq")]`) and `++` (`#[lang("append")]`), plus pure sequence operations
//! and `#[kernel("List.*")]` structural laws.

use crate::cmp::Eq;
use crate::copy::Copy;
use crate::ghost_num::{Nat, Prop};
use crate::option::Option;

/// Ghost mathematical sequence `Seq<T>`, represented directly as Lean's `List T` (prim `"seq"`, `#[lang("seq")]`).
#[lang("seq")]
#[prim("seq")]
pub ghost type Seq<T>;

/// Ghost sequence concatenation operator `a ++ b` (restricted to ghost sequence types, `#[lang("append")]`).
#[lang("append")]
pub ghost trait Append<Rhs = Self> {
    /// Result sequence type of `self ++ rhs`.
    type Output;
    /// Concatenates `self` followed by `rhs`.
    fn append(self, rhs: Rhs) -> Self::Output;
}

/// Left fold over `Seq<T>` in Lean's `(f, init, xs)` parameter order (`List.foldl` in Lean 4.35.0 `Init`).
#[kernel("List.foldl")]
pub ghost fn seq_foldl<Acc, T>(f: ghost fn(Acc, T) -> Acc, init: Acc, xs: Seq<T>) -> Acc;

impl<T> Seq<T> {
    /// Empty sequence of length `0` (`List.nil`, `WellKnown::ListNil`).
    #[kernel("List.nil")] pub fn empty() -> (s: Seq<T>) ensures s.len() == 0;
    /// Prepends `x` onto `rest` (`List.cons`, `WellKnown::ListCons`).
    #[kernel("List.cons")] pub fn cons(x: T, rest: Seq<T>) -> (s: Seq<T>) ensures s.len() == rest.len() + 1;
    /// Sequence of `n` copies of `x` (`List.replicate`, the syntax rules `Seq::filled(n, x)`).
    #[kernel("List.replicate")] pub fn filled(n: Nat, x: T) -> (s: Seq<T>) ensures s.len() == n;
    /// Number of elements in `self` (`List.length`).
    #[kernel("List.length")] pub fn len(self) -> Nat;
    /// Element at `i < self.len()` (`List.get`, backing `s[i]` in specifications).
    #[kernel("List.get")] pub fn index_at(self, i: Nat) -> T requires i < self.len();
    /// Appends `x` at the back of `self` (`List.concat`, the syntax rules `s.push(x)`).
    #[kernel("List.concat")] pub fn push(self, x: T) -> (s: Seq<T>) ensures s.len() == self.len() + 1;
    /// Returns a copy of `self` with slot `i < self.len()` replaced by `x` (`List.set`).
    #[kernel("List.set")] pub fn set(self, i: Nat, x: T) -> (s: Seq<T>) requires i < self.len() ensures s.len() == self.len();
    /// Sub-sequence `self[lo..hi]` (`List.extract`, backing `s[lo..hi]`, `s[..hi]`, `s[lo..]`).
    #[kernel("List.extract")] pub fn subrange(self, lo: Nat, hi: Nat) -> (s: Seq<T>) requires lo <= hi && hi <= self.len() ensures s.len() == hi - lo;
    /// Left fold of `self` from `init` under ghost step `f` (`List.foldl`).
    pub open(pub) fn fold<Acc>(self, init: Acc, f: ghost fn(Acc, T) -> Acc) -> Acc { seq_foldl(f, init, self) }
    /// Propositional permutation relation between `self` and `other` (`List.Perm`).
    #[kernel("List.Perm")] pub fn is_perm(self, other: Seq<T>) -> (p: Prop) ensures self == other ==> p;

    /// Single-element sequence `[x]`.
    pub open(pub) fn singleton(x: T) -> (s: Seq<T>) ensures s.len() == 1 { Seq::empty().push(x) }
    /// Builds a `Seq<T>` from a fixed array literal `[x0, ..]` (`Seq::from([1, 2, 3])`).
    pub open(pub) fn from<const N: usize>(xs: [T; N]) -> (s: Seq<T>)
        ensures s.len() == (N as Nat) && forall i in 0usize..N { s.index_at(i as Nat) == xs[i] }
    {
        Seq::from_prefix::<N>(&xs, N)
    }
    /// Builds `Seq<T>` from the first `k <= N` elements of `xs` (`open(pub)`).
    pub open(pub) fn from_prefix<const N: usize>(xs: &[T; N], k: usize) -> (s: Seq<T>)
        requires k <= N
        ensures s.len() == (k as Nat) && forall i in 0usize..k { s.index_at(i as Nat) == xs[i] }
        decreases k
    {
        if k == 0usize { Seq::empty() } else { Seq::from_prefix::<N>(xs, k - 1usize).push(xs[k - 1usize]) }
    }
    /// Whether `self` has length `0`.
    pub open(pub) fn is_empty(self) -> (b: bool) ensures b <==> (self.len() == 0) { self.len() == 0 }
    /// Total lookup returning `Some(self[i])` when `i < self.len()`, or `None` otherwise.
    pub open(pub) fn get(self, i: Nat) -> (r: Option<T>)
        ensures (i < self.len() ==> (r == Option::Some(self.index_at(i)))) && (i >= self.len() ==> (r == Option::None))
    { if i < self.len() { Option::Some(self.index_at(i)) } else { Option::None } }
    /// Returns `self` with elements at `i` and `j` exchanged.
    pub open(pub) fn swap(self, i: Nat, j: Nat) -> (s: Seq<T>) requires i < self.len() && j < self.len() ensures s.len() == self.len() {
        self.set(i, self.index_at(j)).set(j, self.index_at(i))
    }

    /// Sequence extensionality: equal lengths and pointwise equal elements imply `a == b` (`List.ext_get`).
    #[kernel("List.ext_get")] pub law ext(a: Seq<T>, b: Seq<T>) requires a.len() == b.len() && forall i: Nat { i < a.len() ==> (a.index_at(i) == b.index_at(i)) } ensures a == b;
    /// Reverse (`empty` / `snoc`) induction principle over `Seq<T>` (`induction s using Seq::snoc_ind`).
    pub law snoc_ind(s: Seq<T>, p: ghost fn(Seq<T>) -> Prop)
        requires p(Seq::empty()) && forall init: Seq<T>, x: T { p(init) ==> p(init.push(x)) }
        ensures p(s)
        by crush([Seq::empty, Seq::push]);
    /// Pushing one element increases sequence length by `1`.
    pub law len_push(s: Seq<T>, x: T) ensures s.push(x).len() == s.len() + 1 by crush([Seq::push]);
    /// `(a ++ b).len() == a.len() + b.len()` (`List.length_append`).
    #[kernel("List.length_append")] pub law len_append(a: Seq<T>, b: Seq<T>) ensures (a ++ b).len() == a.len() + b.len();
    /// `s ++ Seq::empty() == s` (`List.append_nil`).
    #[kernel("List.append_nil")] pub law append_empty(s: Seq<T>) ensures s ++ Seq::empty() == s;
    /// `Seq::empty() ++ s == s` (`List.nil_append`).
    #[kernel("List.nil_append")] pub law empty_append(s: Seq<T>) ensures Seq::empty() ++ s == s;
    /// Associativity of `++` (`List.append_assoc`).
    #[kernel("List.append_assoc")] pub law append_assoc(a: Seq<T>, b: Seq<T>, c: Seq<T>) ensures (a ++ b) ++ c == a ++ (b ++ c);
    /// `s.push(x) == s ++ Seq::cons(x, Seq::empty())` (`List.concat_eq_append`).
    #[kernel("List.concat_eq_append")] pub law push_eq_append(s: Seq<T>, x: T) ensures s.push(x) == s ++ Seq::cons(x, Seq::empty());
    /// `a ++ b.push(x) == (a ++ b).push(x)` (`List.append_concat`).
    #[kernel("List.append_concat")] pub law append_push(a: Seq<T>, b: Seq<T>, x: T) ensures a ++ b.push(x) == (a ++ b).push(x);
    /// Left fold over `s.push(x)` steps the accumulator once.
    pub law fold_push<Acc>(s: Seq<T>, init: Acc, f: ghost fn(Acc, T) -> Acc, x: T)
        ensures s.push(x).fold(init, f) == f(s.fold(init, f), x)
        by crush([Seq::fold, Seq::push_eq_append]);
    /// Expanding a prefix slice by one element pushes `s[i]`.
    pub law take_succ(s: Seq<T>, i: Nat)
        requires i < s.len()
        ensures s.subrange(0, i + 1) == s.subrange(0, i).push(s.index_at(i))
        by crush([Seq::subrange, Seq::push]);
    /// Indexing inside `s[..n]` agrees with indexing `s`.
    pub law index_take(s: Seq<T>, n: Nat, i: Nat)
        requires i < n && n <= s.len()
        ensures s.subrange(0, n).index_at(i) == s.index_at(i)
        by crush([Seq::subrange, Seq::index_at]);
    /// Exchanging two in-range elements yields a permutation of `s`.
    pub law swap_is_perm(s: Seq<T>, i: Nat, j: Nat)
        requires i < s.len() && j < s.len()
        ensures s.swap(i, j).is_perm(s)
        by crush([Seq::swap, Seq::is_perm]);
}

impl<T: Eq> Seq<T> {
    /// Decidable membership test on `Seq<T>` when `T: Eq`.
    pub open(pub) fn contains(self, x: T) -> bool decreases self.len() {
        if self.len() == 0 { false } else if self.index_at(0) == x { true } else { self.subrange(1, self.len()).contains(x) }
    }
    /// Number of occurrences of `x` in `self` when `T: Eq` (`HashMap`, `traits_sort.tl`).
    pub open(pub) fn count(self, x: T) -> Nat decreases self.len() {
        if self.len() == 0 { 0 } else { (if self.index_at(0) == x { 1 } else { 0 }) + self.subrange(1, self.len()).count(x) }
    }
}

impl<T> Append for Seq<T> { type Output = Seq<T>; #[kernel("List.append")] fn append(self, rhs: Seq<T>) -> Seq<T>; }
impl<T> Copy for Seq<T> { open(pub) fn copy(&self) -> (r: Seq<T>) ensures r == *self { *self } }
