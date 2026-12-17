//! Ordered and algebraic traits with laws, a pure `Iterator` impl, folds proved against `Monoid`'s laws, and a proved
//! insertion sort. A design exercise for the syntax rules, written as `lang`/std would write it: `Eq`
//! and `Ord` carry the `#[lang]` keys that bind `==` and `< <= > >=`, and tactics in `by` resolve through `[proof]
//! tactics` in `tl.toml` even for crates below `tactics`. std splits `cmp`, `alg`, `iter` and
//! `slice` into separate module files; they sit together here in one module. The `std::spec::seq` law
//! names (`snoc_ind`, `fold_push`, `append_push`, `take_succ`, `index_take`, `perm_refl`, `perm_trans`, ..) are
//! illustrative.
#![auto(std::spec::seq)]

// ---- cmp: equality and order ---------------------------------------------------------------------------------------

/// The result of a three-way comparison.
#[derive(Copy, Eq)]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Ordering {
    /// The comparison read from the other side; `open(pub)`, as `Ord`'s laws mention it and impls elsewhere unfold it.
    pub open(pub) fn reverse(self) -> Ordering {
        match self {
            Less => Ordering::Greater,
            Equal => Ordering::Equal,
            Greater => Ordering::Less,
        }
    }
}

/// Equality that a program decides.
#[lang("eq")]
pub trait Eq {
    fn eq(&self, other: &Self) -> bool;
    /// `eq` decides kernel equality: in ghost positions `a == b` denotes `a = b: Prop` (decided as `bool` outside
    /// `eq_spec` via `Eq::eq` + `eq_spec`, and staying `Prop` here).
    law eq_spec(a: Self, b: Self) ensures a.eq(&b) <==> a == b;
}

/// Reflexivity and symmetry of `eq` are theorems of `eq_spec`, not trait laws.
pub law eq_refl<T: Eq>(a: T) ensures a.eq(&a) by crush([T::eq_spec(a, a)]);

pub law eq_symm<T: Eq>(a: T, b: T)
    requires a.eq(&b)
    ensures b.eq(&a)
    by crush([T::eq_spec(a, b), T::eq_spec(b, a)]);

/// A total order by three-way comparison. All four relational operators have fixed lowerings in `Ord::cmp(&a, &b)`:
/// `<` is `== Ordering::Less`, `<=` is `!= Ordering::Greater`, `>` is `== Ordering::Greater`, and `>=` is
/// `!= Ordering::Less`.
#[lang("ord")]
pub trait Ord: Eq {
    fn cmp(&self, other: &Self) -> Ordering;
    law cmp_eq(a: Self, b: Self) ensures a.cmp(&b) == Ordering::Equal <==> a == b;
    law cmp_antisym(a: Self, b: Self) ensures a.cmp(&b) == b.cmp(&a).reverse();
    law cmp_trans(a: Self, b: Self, c: Self)
        requires a.cmp(&b) != Ordering::Greater && b.cmp(&c) != Ordering::Greater
        ensures a.cmp(&c) != Ordering::Greater;
}

/// `<=` is a total order: reflexive, antisymmetric, transitive and total, each one step from `Ord`'s laws.
pub law le_refl<T: Ord>(a: T) ensures a <= a by crush([T::cmp_eq(a, a), eq_refl(a)]);

pub law le_antisym<T: Ord>(a: T, b: T)
    requires a <= b && b <= a
    ensures a == b
    by then(cases(a.cmp(&b)), crush([T::cmp_antisym(b, a), T::cmp_eq(a, b), Ordering::reverse]));

pub law le_trans<T: Ord>(a: T, b: T, c: T)
    requires a <= b && b <= c
    ensures a <= c
    by T::cmp_trans(a, b, c);

pub law le_total<T: Ord>(a: T, b: T)
    ensures a <= b || b <= a
    by then(cases(a.cmp(&b)), crush([T::cmp_antisym(b, a), Ordering::reverse]));

/// A descent read the other way: what the sort's swap needs.
pub law gt_le<T: Ord>(a: T, b: T)
    requires a > b
    ensures b <= a
    by crush([T::cmp_antisym(b, a), Ordering::reverse]);

/// The reverse order: sorting `Rev`s sorts descending. Its laws are `T`'s, read backwards.
#[derive(Eq)]
pub struct Rev<T>(pub T);

impl<T: Ord> Ord for Rev<T> {
    open fn cmp(&self, other: &Rev<T>) -> Ordering { other.0.cmp(&self.0) }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq(b.0, a.0)]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym(b.0, a.0)]);
    law cmp_trans(a, b, c) {
        T::cmp_trans(c.0, b.0, a.0) by crush([Self::cmp]); // `L(args) by J;` discharges `L`'s `requires`
        by crush([Self::cmp])
    }
}

// ---- alg: monoids and groups ---------------------------------------------------------------------------------------

/// An associative operation with a two-sided unit; `Eq`, so that `fold`'s `ensures` is a `bool` about program data.
pub trait Monoid: Copy + Eq {
    fn unit() -> Self;
    fn op(a: Self, b: Self) -> Self;
    law assoc(a: Self, b: Self, c: Self) ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));
    law unit_l(a: Self) ensures Self::op(Self::unit(), a) == a;
    law unit_r(a: Self) ensures Self::op(a, Self::unit()) == a;
}

/// A monoid with left inverses; right inverses follow.
pub trait Group: Monoid {
    fn inv(a: Self) -> Self;
    law inv_l(a: Self) ensures Self::op(Self::inv(a), a) == Self::unit();
    /// A default proof from `inv_l`, `unit_l` and `assoc`, so an impl may leave this law out.
    law inv_r(a: Self)
        ensures Self::op(a, Self::inv(a)) == Self::unit()
    {
        let i = Self::inv(a);                       // `let`s unfold under annotation equivalence
        let ii = Self::inv(i);
        calc {
            Self::op(a, i);
            == Self::op(Self::unit(), Self::op(a, i)) by Self::unit_l;
            == Self::op(Self::op(ii, i), Self::op(a, i)) by Self::inv_l(i);
            == Self::op(ii, Self::op(i, Self::op(a, i))) by Self::assoc;
            == Self::op(ii, Self::op(Self::op(i, a), i)) by Self::assoc;    // unique closing rewrite
            == Self::op(ii, Self::op(Self::unit(), i)) by Self::inv_l(a);
            == Self::op(ii, i) by Self::unit_l;
            == Self::unit() by Self::inv_l(i);
        }
    }
}

/// Left cancellation: apply `inv(a)` on the left of both sides.
pub law cancel_left<G: Group>(a: G, b: G, c: G)
    requires same: G::op(a, b) == G::op(a, c)
    ensures b == c
{
    calc {
        b;
        == G::op(G::unit(), b) by G::unit_l(b);
        == G::op(G::op(G::inv(a), a), b) by G::inv_l(a);
        == G::op(G::inv(a), G::op(a, b)) by G::assoc;
        == G::op(G::inv(a), G::op(a, c)) by same;
        == G::op(G::op(G::inv(a), a), c) by G::assoc;
        == G::op(G::unit(), c) by G::inv_l(a);
        == c by G::unit_l(c);
    }
}

/// Wrapping `u64` addition: a group, so a fold over it has no overflow to prove.
#[derive(Copy, Eq)]
pub struct WrapSum(pub u64);

impl Monoid for WrapSum {
    open fn unit() -> WrapSum { WrapSum(0) }
    open fn op(a: WrapSum, b: WrapSum) -> WrapSum { WrapSum(a.0.wrapping_add(b.0)) }
    law assoc(a, b, c) by bv([WrapSum::op]);
    law unit_l(a) by simp([WrapSum::op, WrapSum::unit]);
    law unit_r(a) by simp([WrapSum::op, WrapSum::unit]);
}

impl Group for WrapSum {
    open fn inv(a: WrapSum) -> WrapSum { WrapSum(a.0.wrapping_neg()) }
    law inv_l(a) by bv([WrapSum::op, WrapSum::inv, WrapSum::unit]);
}

// ---- iter & folds --------------------------------------------------------------------------------------------------

/// Values copied out of a slice: a pure `Iterator` whose `impl` omits `effect E;`, giving `E = ()`.
pub struct CopyIter<T: Copy> {
    xs: &[T],
    pos: usize,
} invariant {
    self.pos <= self.xs.len()
}

impl<T: Copy> CopyIter<T> {
    pub fn new(xs: &[T]) -> (it: CopyIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == xs.view()
    {
        CopyIter { xs, pos: 0 }
    }
}

impl<T: Copy> Iterator for CopyIter<T> {
    type Item = T;
    // `effect E;` omitted: defaults to the empty row `()`.
    fn next(&mut self) -> (r: Option<T>)
        ensures match r {
            Some(x) => old(self).remaining().len() > 0 && x == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(x) && self.remaining() == old(self).remaining()[1..],
            None => old(self).remaining().len() == 0 && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.pos == self.xs.len() { return None; }
        let x = self.xs[self.pos];
        self.pos += 1;
        Some(x)
    }
    ghost fn seen(&self) -> Seq<T> { self.xs.view()[..self.pos] }
    ghost fn remaining(&self) -> Seq<T> { self.xs.view()[self.pos..] }
}

/// The fold a monoid gives a sequence, from the left.
pub open(pub) ghost fn sum<M: Monoid>(s: Seq<M>) -> M { s.fold(M::unit(), M::op) }

/// `sum` splits anywhere. Induction on the right part, by its last element.
pub law sum_concat<M: Monoid>(a: Seq<M>, b: Seq<M>)
    ensures sum(a ++ b) == M::op(sum(a), sum(b))
{
    induction b using Seq::snoc_ind {
        empty => by simp([sum, M::unit_r, Seq::append_empty]),
        snoc(b0, x) => calc {
            sum(a ++ b0.push(x));
            == M::op(sum(a ++ b0), x) by simp([sum, Seq::append_push, Seq::fold_push]);
            == M::op(M::op(sum(a), sum(b0)), x) by sum_concat(a, b0);           // the induction hypothesis
            == M::op(sum(a), M::op(sum(b0), x)) by M::assoc;
            == M::op(sum(a), sum(b0.push(x))) by simp([sum, Seq::fold_push]);
        }
    }
}

/// The left fold of a slice. Per element, one load and one `op`.
pub fn fold<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc = M::unit();
    assert acc == sum(xs.view()[..0]) by simp([sum]);
    for i in 0..xs.len()
        invariant acc == sum(xs.view()[..i])
    {
        assert M::op(acc, xs[i]) == sum(xs.view()[..i + 1]) by crush([sum, Seq::take_succ, Seq::fold_push]);
        acc = M::op(acc, xs[i]);
    }
    acc
}

/// Folds any pure iterator (`E = ()`) from the start using a named `for` iterator.
/// Per element, one `next` and one `op`.
pub fn fold_iter<M: Monoid, I: Iterator<Item = M, E = ()>>(src: I) -> (acc: M) with I::Drop
    requires src.seen() == Seq::empty()
    ensures acc == sum(src.remaining())
{
    let ghost rem = src.remaining();
    let mut acc = M::unit();
    assert acc == sum(src.seen()) by simp([sum]);
    for x in it: src
        invariant it.seen() ++ it.remaining() == rem
        invariant acc == sum(it.seen())
    {
        assert M::op(acc, x) == sum(it.seen()) by simp([sum, Seq::fold_push]);
        acc = M::op(acc, x);
    }
    assert acc == sum(rem) by crush([Seq::append_empty]);
    acc
}

/// Folds a slice through `CopyIter`, whose omitted `effect E;` unifies with `E = ()` (and `CopyIter<M>::Drop` is `()`).
pub fn fold_elems<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    fold_iter(CopyIter::new(xs))
}

/// Folds by halves, the shape a parallel fold takes; it agrees with `fold` only because `op` is associative.
/// `2n - 1` calls of `op` for `n > 0` (`n` of them with `unit`); recursion `ceil(log2(n))` deep.
pub fn fold_tree<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
    decreases xs.len()
{
    if xs.len() <= 1 {
        return fold(xs);
    }
    let (l, r) = xs.split_at(xs.len() / 2);
    ghost sum_concat(l.view(), r.view());
    M::op(fold_tree(l), fold_tree(r))
}

/// Folds from the right. `for i in (0..n).rev()` gets no range position rule, so the loop is a `while`.
/// Per element, one load and one `op`.
pub fn fold_right<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc = M::unit();
    let mut i = xs.len();
    assert acc == sum(xs.view()[i..]) by simp([sum]);
    while i > 0
        invariant i <= xs.len() && acc == sum(xs.view()[i..])
        decreases i
    {
        i -= 1;
        assert M::op(xs[i], acc) == sum(xs.view()[i..]) by {
            sum_concat(xs.view()[i..i + 1], xs.view()[i + 1..]);
            by crush([sum, Seq::fold_push, M::unit_l])
        };
        acc = M::op(xs[i], acc);
    }
    acc
}

// ---- slice: insertion sort -----------------------------------------------------------------------------------------

/// Every pair in order. Pairwise, not adjacent, so that no proof below chains transitivity along the sequence.
pub open(pub) ghost fn sorted<T: Ord>(s: Seq<T>) -> bool {
    forall k in 0..s.len(), l in k + 1..s.len() { s[k] <= s[l] }
}

/// `sorted` at one pair: ∀-elimination directly through the `open(pub)` predicate `sorted`.
pub law sorted_at<T: Ord>(s: Seq<T>, k: Nat, l: Nat)
    requires ord: sorted(s)
    requires k < l && l < s.len()
    ensures s[k] <= s[l]
    by ord(k, l);

/// `s` with the elements at `a` and `b` exchanged: what `xs.swap(a, b)` does to `xs.view()`.
pub open(pub) ghost fn swapped<T>(s: Seq<T>, a: Nat, b: Nat) -> Seq<T>
    requires a < s.len() && b < s.len()
{
    s.set(a, s[b]).set(b, s[a])
}

/// Replacing one element moves one count. Induction on the length: the hypothesis is the call on the tail.
pub law count_set<T: Eq>(s: Seq<T>, i: Nat, y: T, x: T)
    requires i < s.len()
    ensures s.set(i, y).count(x) + (if s[i] == x { 1 } else { 0 }) == s.count(x) + (if y == x { 1 } else { 0 })
    decreases s.len()
{
    if i == 0 {
        by crush([Seq::count::eq(s, x), Seq::count::eq(s.set(i, y), x)])
    } else {
        count_set(s[1..], i - 1, y, x);
        by crush([Seq::count::eq(s, x), Seq::count::eq(s.set(i, y), x)])
    }
}

/// Exchanging two elements keeps every count, so the result is a permutation.
pub law swap_perm<T: Eq>(s: Seq<T>, a: Nat, b: Nat)
    requires a < s.len() && b < s.len()
    ensures swapped(s, a, b).is_perm(s)
{
    let t = swapped(s, a, b);
    assert all: forall x in t { t.count(x) == s.count(x) } by {
        count_set(s, a, s[b], x);
        count_set(s.set(a, s[b]), b, s[a], x);
        by crush([swapped])
    };
    by crush([swapped, Seq::is_perm])
}

/// The inner loop's invariant: in `s[..=i]`, every pair whose right element is not the hole `j` is in order.
ghost fn gapped<T: Ord>(s: Seq<T>, i: Nat, j: Nat) -> bool
    requires i < s.len()
{
    forall k in 0..=i, l in k + 1..=i { l != j ==> s[k] <= s[l] }
}

law gapped_at<T: Ord>(s: Seq<T>, i: Nat, j: Nat, k: Nat, l: Nat)
    requires i < s.len() && k < l && l <= i && l != j
    requires gap: gapped(s, i, j)
    ensures s[k] <= s[l]
{
    gap(k, l);
    by crush
}

/// Entering the inner loop: the hole is at `i`, and `s[..i]` is sorted.
law gap_init<T: Ord>(s: Seq<T>, i: Nat)
    requires i < s.len() && sorted(s[..i])
    ensures gapped(s, i, i)
{
    assert all: forall k in 0..=i, l in k + 1..=i { l != i ==> s[k] <= s[l] } by {
        sorted_at(s[..i], k, l);                        // `k`, `l`, their ranges, and `l != i` are in scope
        by crush([Seq::index_take])
    };
    by crush([gapped])
}

/// One inner step: moving the hole down one place keeps every pair that does not end at the new hole in order.
law gap_step<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires 0 < j && j <= i && i < s.len()
    requires gapped(s, i, j) && s[j - 1] > s[j]
    ensures gapped(swapped(s, j - 1, j), i, j - 1)
{
    let t = swapped(s, j - 1, j);                       // t[j - 1] == s[j], t[j] == s[j - 1], elsewhere s
    gt_le(s[j - 1], s[j]);
    assert all: forall k in 0..=i, l in k + 1..=i { l != j - 1 ==> t[k] <= t[l] } by {
        if l == j && k == j - 1 {
            by crush([swapped])
        } else if l == j {
            gapped_at(s, i, j, k, j - 1);
            by crush([swapped])
        } else if k == j - 1 {
            gapped_at(s, i, j, j, l);
            by crush([swapped])
        } else if k == j {
            gapped_at(s, i, j, j - 1, l);
            by crush([swapped])
        } else {
            gapped_at(s, i, j, k, l);
            by crush([swapped])
        }
    };
    by crush([gapped])
}

/// Leaving the inner loop: the hole has found its place, so `s[..i + 1]` is sorted.
law gap_done<T: Ord>(s: Seq<T>, i: Nat, j: Nat)
    requires j <= i && i < s.len() && gapped(s, i, j)
    requires j == 0 || s[j - 1] <= s[j]
    ensures sorted(s[..i + 1])
{
    assert all: forall k in 0..i + 1, l in k + 1..i + 1 { s[..i + 1][k] <= s[..i + 1][l] } by {
        if l != j {
            gapped_at(s, i, j, k, l);
            by crush([Seq::index_take])
        } else if k == j - 1 {
            by crush([Seq::index_take])                 // the second `requires`, since j > k >= 0
        } else {
            gapped_at(s, i, j, k, j - 1);
            le_trans(s[k], s[j - 1], s[j]);
            by crush([Seq::index_take])
        }
    };
    by crush([sorted])
}

/// Sorts in place by insertion, with no allocation.
/// `n - 1` comparisons on sorted input; `n * (n - 1) / 2` comparisons and as many swaps on reversed input.
pub fn insertion_sort<T: Ord>(xs: &mut [T])
    ensures sorted(xs.view())
    ensures xs.view().is_perm(old(xs).view())
{
    let n = xs.len();
    assert sorted(xs.view()[..0]) by crush([sorted]);
    ghost Seq::perm_refl(xs.view());
    for i in 0..n
        invariant len: xs.len() == n                    // a slice's length is fixed; the frame is per variable
        invariant done: sorted(xs.view()[..i])
        invariant perm: xs.view().is_perm(old(xs).view())
    {
        ghost gap_init(xs.view(), i);
        let mut j = i;
        while j > 0 && xs[j - 1] > xs[j]
            invariant hole: xs.len() == n && j <= i
            invariant gap: gapped(xs.view(), i, j)
            invariant perm_in: xs.view().is_perm(old(xs).view())
            decreases j
        {
            let ghost before = xs.view();
            xs.swap(j - 1, j);
            assert xs.view() == swapped(before, j - 1, j) by simp([swapped]);
            ghost gap_step(before, i, j);
            ghost swap_perm(before, j - 1, j);          // `j - 1` (`Int`) passed to `Nat` under `0 <= j - 1`
            ghost Seq::perm_trans(xs.view(), before, old(xs).view());
            j -= 1;
        }
        ghost gap_done(xs.view(), i, j);                // the loop left `j == 0 || xs[j - 1] <= xs[j]`
    }
    assert xs.view()[..n] == xs.view();                 // `len`: n == xs.len()
}
