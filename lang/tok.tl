//! Linear ghost memory permission tokens `PointsTo<T>`, `PointsToArray<T>`, `PointsToBytes`,
//! frozen-slice projection `slice_of`, and `TokenIndex` (`lang/tok.tl`).
//! Carried in Core (`wf` checks exact single-use linearity) and erased at Core->MIR.

use crate::ghost_num::Nat;
use crate::marker::Discard;
use crate::seq::Seq;
use crate::trap::todo;

/// Linear ghost permission token for one typed memory cell of `T` (`Pcb.Tok.Cells`, prim `"tok.cell"`).
#[prim("tok.cell")]
pub linear ghost type PointsTo<T: ?Discard>;

/// Linear ghost permission token for `count()` contiguous cells of `T` with per-slot init state (`Pcb.Tok.Cells`, prim `"tok.cells"`).
#[prim("tok.cells")]
pub linear ghost type PointsToArray<T: ?Discard>;

/// Linear ghost permission token for raw uninitialized or byte-addressed memory (`Pcb.Tok.Bytes`, prim `"tok.bytes"`).
#[prim("tok.bytes")]
pub linear ghost type PointsToBytes;

/// Ghost indexed cell extraction/restoration protocol backing `f(.., ghost &mut t[i], ..)` (`#[lang("token_index")]`).
#[lang("token_index")]
pub ghost trait TokenIndex<Idx>: ?Discard {
    /// Extracted single-element token type.
    type Cell: ?Discard;
    /// Whether index `i` is in bounds and available to extract from `self`.
    fn index_ok(&self, i: Idx) -> bool;
    /// Whether `cell` matches the hole at `i` in `self` and may be restored by `put`.
    fn can_put(&self, i: Idx, cell: &Self::Cell) -> bool;
    /// Extracts the element token at `i` from `self`, leaving an uninitialized hole at `i`.
    fn take(&mut self, i: Idx) -> (cell: Self::Cell) requires self.index_ok(i) ensures self.can_put(i, &cell);
    /// Restores `cell` into the hole at `i` in `self`.
    fn put(&mut self, i: Idx, cell: Self::Cell) requires self.can_put(i, &cell);
}

impl<T: ?Discard> PointsTo<T> {
    /// Virtual address of the single cell covered by `self`.
    pub fn addr(&self) -> (a: usize) ensures a <= usize::MAX { todo() }
    /// Whether the cell currently holds an initialized value of type `T`.
    pub fn is_init(&self) -> (init: bool) ensures init || !init { todo() }
    /// Ghost value currently stored in the initialized cell.
    pub fn value(&self) -> T requires self.is_init() ensures self.is_init() { todo() }
}

impl<T: ?Discard> PointsToArray<T> {
    /// Base virtual address of slot `0`.
    pub fn base(&self) -> (a: usize) ensures a <= usize::MAX { todo() }
    /// Number of `T` slots covered by `self`.
    pub fn count(&self) -> (n: usize) ensures n <= usize::MAX { todo() }
    /// Whether `self` is currently frozen for shared `&[T]` slice access.
    pub fn is_frozen(&self) -> (f: bool) ensures f || !f { todo() }
    /// Virtual address of slot `i` (`0 <= i <= self.count()`).
    pub fn elem_addr(&self, i: usize) -> (a: usize) requires i <= self.count() ensures i == 0usize ==> (a == self.base()) { todo() }
    /// Whether slot `i` currently holds an initialized `T`.
    pub fn is_init(&self, i: usize) -> bool requires i < self.count() ensures i < self.count() { todo() }
    /// Ghost value stored in initialized slot `i`.
    pub fn value(&self, i: usize) -> T requires i < self.count() && self.is_init(i) ensures self.is_init(i) { todo() }
    /// Zero-length array token at `base` (allocates and owns zero bytes; `Vec::new`, `HashMap::new`).
    pub fn empty(base: usize) -> (t: PointsToArray<T>) ensures t.base() == base && t.count() == 0usize && !t.is_frozen() { todo() }

    /// Whether slots `0..n` are initialized and slots `n..self.count()` are uninitialized.
    pub open(pub) fn init_prefix(&self, n: usize) -> (ok: bool)
        requires n <= self.count()
        ensures ok <==> forall j in 0usize..self.count() { self.is_init(j) == (j < n) }
    { forall j in 0usize..self.count() { self.is_init(j) == (j < n) } }

    /// Splits `self` at `mid` into disjoint `[0..mid)` and `[mid..count())` array tokens (`Pcb.TokPrim.Split`, prim `"tok.cells_split"`).
    #[prim("tok.cells_split")]
    pub fn split(self, mid: usize) -> (lo: PointsToArray<T>, hi: PointsToArray<T>)
        requires mid <= self.count() && !self.is_frozen()
        ensures lo.base() == self.base() && lo.count() == mid && !lo.is_frozen()
        ensures hi.base() == self.elem_addr(mid) && hi.count() == (self.count() - mid) && !hi.is_frozen()
        ensures forall j in 0usize..mid { lo.is_init(j) == self.is_init(j) } && forall j in 0usize..(self.count() - mid) { hi.is_init(j) == self.is_init(mid + j) };

    /// Joins two adjacent mutable array tokens `self` and `hi` (`Pcb.TokPrim.Join`, prim `"tok.cells_join"`).
    #[prim("tok.cells_join")]
    pub fn join(self, hi: PointsToArray<T>) -> (whole: PointsToArray<T>)
        requires !self.is_frozen() && !hi.is_frozen() && hi.base() == self.elem_addr(self.count())
        ensures whole.base() == self.base() && whole.count() == (self.count() + hi.count()) && !whole.is_frozen()
        ensures forall j in 0usize..self.count() { whole.is_init(j) == self.is_init(j) } && forall j in 0usize..hi.count() { whole.is_init(self.count() + j) == hi.is_init(j) };

    /// Extracts slot `i`'s single-cell token in place, leaving slot `i` uninitialized in `self` (`Pcb.TokPrim.Take`, prim `"tok.take"`).
    #[prim("tok.take")]
    pub fn take(&mut self, i: usize) -> (cell: PointsTo<T>)
        requires i < self.count() && !self.is_frozen()
        ensures self.base() == old(self).base() && self.count() == old(self).count() && !self.is_frozen() && !self.is_init(i) && cell.addr() == self.elem_addr(i)
        ensures cell.is_init() == old(self).is_init(i) && (old(self).is_init(i) ==> (cell.value() == old(self).value(i)))
        ensures forall j in 0usize..self.count() { j != i ==> (self.is_init(j) == old(self).is_init(j) && (old(self).is_init(j) ==> (self.value(j) == old(self).value(j)))) };

    /// Restores `cell` into uninitialized hole `i` of `self` (`Pcb.TokPrim.PutElem`, prim `"tok.put"`).
    #[prim("tok.put")]
    pub fn put(&mut self, i: usize, cell: PointsTo<T>)
        requires i < self.count() && !self.is_frozen() && !self.is_init(i) && cell.addr() == self.elem_addr(i)
        ensures self.base() == old(self).base() && self.count() == old(self).count() && !self.is_frozen() && self.is_init(i) == cell.is_init()
        ensures cell.is_init() ==> (self.value(i) == cell.value())
        ensures forall j in 0usize..self.count() { j != i ==> (self.is_init(j) == old(self).is_init(j) && (old(self).is_init(j) ==> (self.value(j) == old(self).value(j)))) };

    /// Freezes a fully initialized array token so `slice_of` may read shared `&[T]` views (`Pcb.TokPrim.Freeze`, prim `"tok.freeze"`).
    #[prim("tok.freeze")]
    pub fn freeze(self) -> (frozen: PointsToArray<T>)
        requires !self.is_frozen() && forall j in 0usize..self.count() { self.is_init(j) }
        ensures frozen.base() == self.base() && frozen.count() == self.count() && frozen.is_frozen()
        ensures forall j in 0usize..frozen.count() { frozen.is_init(j) && (frozen.value(j) == self.value(j)) };

    /// Thaws a frozen array token back into mutable permission once derived slices are dead (`Pcb.TokPrim.Thaw`, prim `"tok.thaw"`).
    #[prim("tok.thaw")]
    pub fn thaw(self) -> (thawed: PointsToArray<T>)
        requires self.is_frozen()
        ensures thawed.base() == self.base() && thawed.count() == self.count() && !thawed.is_frozen()
        ensures forall j in 0usize..thawed.count() { thawed.is_init(j) && (thawed.value(j) == self.value(j)) };
}

impl<T> PointsToArray<T> {
    /// Ghost sequence of the first `n` initialized values of `self` (`Vec::view`, `HashMap::slots`).
    pub open(pub) fn prefix(&self, n: usize) -> (s: Seq<T>)
        requires n <= self.count() && forall j in 0usize..n { self.is_init(j) }
        ensures s.len() == (n as Nat) && forall j in 0usize..n { s.index_at(j as Nat) == self.value(j) }
        decreases n
    {
        if n == 0usize { Seq::empty() } else { self.prefix(n - 1usize).push(self.value(n - 1usize)) }
    }
}

impl<T: ?Discard> TokenIndex<usize> for PointsToArray<T> {
    type Cell = PointsTo<T>;
    open(pub) fn index_ok(&self, i: usize) -> bool { i < self.count() && !self.is_frozen() }
    open(pub) fn can_put(&self, i: usize, cell: &PointsTo<T>) -> bool { i < self.count() && !self.is_frozen() && !self.is_init(i) && cell.addr() == self.elem_addr(i) }
    fn take(&mut self, i: usize) -> (cell: PointsTo<T>) { PointsToArray::take(self, i) }
    fn put(&mut self, i: usize, cell: PointsTo<T>) { PointsToArray::put(self, i, cell) }
}

/// Projects the first `len` elements of a frozen `PointsToArray<T>` at `ptr` as a zero-copy `&[T]` (`Pcb.CoreOp.SliceOf`, prim `"tok.slice_of"`).
#[prim("tok.slice_of")]
pub fn slice_of<T>(ptr: *const T, ghost cells: &PointsToArray<T>, len: usize) -> (s: &[T])
    requires cells.is_frozen() && cells.base() == ptr.addr() && len <= cells.count()
    ensures s.len() == len && forall i in 0usize..len { s[i] == cells.value(i) };

impl PointsToBytes {
    /// Base virtual address of the raw byte region.
    pub fn base(&self) -> (a: usize) ensures a <= usize::MAX { todo() }
    /// Length in bytes of the raw byte region.
    pub fn size(&self) -> (n: usize) ensures n <= usize::MAX { todo() }
    /// Whether byte offset `i < self.size()` is initialized.
    pub fn is_init(&self, i: usize) -> bool requires i < self.size() ensures i < self.size() { todo() }
    /// Value of initialized byte `i < self.size()`.
    pub fn byte(&self, i: usize) -> u8 requires i < self.size() && self.is_init(i) ensures self.is_init(i) { todo() }
    /// Zero-byte raw region token at `base`.
    pub fn empty(base: usize) -> (b: PointsToBytes) ensures b.base() == base && b.size() == 0usize { todo() }
    /// Splits a raw byte region at byte offset `mid <= self.size()` (`Pcb.TokPrim.Split`, prim `"tok.bytes_split"`).
    #[prim("tok.bytes_split")]
    pub fn split(self, mid: usize) -> (lo: PointsToBytes, hi: PointsToBytes)
        requires mid <= self.size()
        ensures lo.base() == self.base() && lo.size() == mid && hi.base() == (self.base() + mid) && hi.size() == (self.size() - mid);
    /// Joins two adjacent raw byte regions `self` and `hi` (`Pcb.TokPrim.Join`, prim `"tok.bytes_join"`).
    #[prim("tok.bytes_join")]
    pub fn join(self, hi: PointsToBytes) -> (whole: PointsToBytes)
        requires hi.base() == (self.base() + self.size())
        ensures whole.base() == self.base() && whole.size() == (self.size() + hi.size());
}
