//! Scoped typed `Arena<T>`, compact handles `Id<T>` / `IdRange<T>`, linear `Bump`, and scoped
//! byte-region `BumpArena` (`std/alloc/arena.tl`).
//!
//! Arenas own their backing regions and release all memory via `Drop` (`with Alloc` /
//! `with Alloc + T::Drop`) when their scope ends.
//! Handles `Id<T>` and contiguous spans `IdRange<T>` are compact `u32`-indexed
//! `Copy + Eq + Ord + Hash` values usable for pooled records without raw pointers.
//!
//! All trait implementations are written by hand (no `#[derive]` inside `std`).

use crate::alloc::alloc::{
    Alloc, TryAllocBytes, alloc_overflow, array_into_bytes, bytes_into_array, valid_alloc_layout,
};
use crate::alloc::vec::Vec;
use crate::clone::Clone;
use crate::cmp::View;
use crate::default::Default;
use crate::fmt::{Debug, Display, FmtError, Write, dec};
use crate::hash::{Hash, Hasher};
use crate::iter::{DoubleEndedIterator, ExactSizeIterator};
use crate::mem::{drop, is_valid_align, replace};
use crate::ptr::drop_prefix;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fnops::FnOnce;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, u32, u8, usize};
use lang::iter::{IntoIter, Iterator};
use lang::ops::{Index, IndexMut};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::tok::{PointsToArray, PointsToBytes, slice_of};
use tactics_api::attrs::simp;

// ---- Typed handle `Id<T>` ---------------------------------------------------------------------------

/// Compact 32-bit typed handle indexing an element stored in an `Arena<T>`.
pub struct Id<T> {
    /// Underlying 32-bit slot index.
    pub raw: u32,
}

impl<T> Id<T> {
    /// Constructs a typed handle from raw 32-bit index `raw`.
    pub open(pub) fn from_raw(raw: u32) -> (id: Id<T>)
        ensures id.index() == raw
    {
        Id { raw }
    }

    /// Underlying 32-bit index of `self`.
    pub open(pub) fn index(self) -> (n: u32)
        ensures n == self.raw
    {
        self.raw
    }

    /// Underlying index widened to `usize` for slice/array indexing.
    pub open(pub) fn as_usize(self) -> (n: usize)
        ensures n == (self.raw as usize)
    {
        self.raw as usize
    }
}

impl<T> Copy for Id<T> {
    open(pub) fn copy(&self) -> (r: Id<T>)
        ensures r == *self
    {
        Id { raw: self.raw }
    }
}

impl<T> Clone for Id<T> {
    open(pub) fn clone(&self) -> (c: Id<T>)
        ensures c == *self
    {
        self.copy()
    }
}

impl<T> Eq for Id<T> {
    open(pub) fn eq(&self, other: &Id<T>) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.raw == other.raw
    }
    law eq_spec(a, b) by crush([Id::eq]);
}

impl<T> Ord for Id<T> {
    open(pub) fn cmp(&self, other: &Id<T>) -> Ordering {
        self.raw.cmp(&other.raw)
    }
    law cmp_eq(a, b) by crush([Id::cmp]);
    law cmp_antisym(a, b) by crush([Id::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Id::cmp]);
}

impl<T> Hash for Id<T> {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.raw)
    }
}

impl<T> Display for Id<T> {
    open(pub) ghost fn display_text(&self) -> Seq<u8> {
        Seq::singleton(b'#') ++ dec(self.raw as Nat)
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_char('#')?;
        Display::fmt(&self.raw, f)
    }
}

impl<T> Debug for Id<T> {
    open(pub) ghost fn debug_text(&self) -> Seq<u8> {
        "Id(".view() ++ dec(self.raw as Nat) ++ Seq::singleton(b')')
    }

    fn fmt<W: Write>(&self, f: &mut W) -> (r: Result<(), FmtError>) with W::E {
        f.write_str("Id(")?;
        Display::fmt(&self.raw, f)?;
        f.write_char(')')
    }
}

// ---- Contiguous handle range `IdRange<T>` -----------------------------------------------------------

/// Compact contiguous span `[start, start + len)` of `Id<T>` handles for pooled `Copy` records.
pub struct IdRange<T> {
    start: u32,
    len: u32,
} invariant {
    (self.start as Nat) + (self.len as Nat) <= (u32::MAX as Nat)
}

/// Ghost sequence of consecutive `Id<T>` handles starting at `start` of length `len`.
pub open(pub) ghost fn id_range_seq<T>(start: u32, len: u32) -> (s: Seq<Id<T>>)
    requires (start as Nat) + (len as Nat) <= (u32::MAX as Nat)
    ensures s.len() == (len as Nat)
    ensures forall i in 0u32..len { s.index_at(i as Nat) == Id::from_raw(start.wrapping_add(i)) }
    decreases len
{
    if len == 0u32 {
        Seq::empty()
    } else {
        Seq::cons(Id::from_raw(start), id_range_seq::<T>(start.wrapping_add(1u32), len.wrapping_sub(1u32)))
    }
}

impl<T> View for IdRange<T> {
    ghost type V = Seq<Id<T>>;

    ghost fn view(&self) -> Seq<Id<T>> {
        id_range_seq::<T>(self.start, self.len)
    }
}

impl<T> IdRange<T> {
    /// Empty handle range starting at `0` with length `0`.
    pub fn empty() -> (r: IdRange<T>)
        ensures r.start() == 0u32 && r.len() == 0u32 && r.view() == Seq::empty()
    {
        IdRange { start: 0u32, len: 0u32 }
    }

    /// Constructs a handle range covering `[start, start + len)`.
    pub fn new(start: u32, len: u32) -> (r: IdRange<T>)
        requires (start as Nat) + (len as Nat) <= (u32::MAX as Nat)
        ensures r.start() == start && r.len() == len && r.view() == id_range_seq::<T>(start, len)
    {
        IdRange { start, len }
    }

    /// Starting 32-bit index of the range.
    pub open fn start(self) -> (s: u32)
        ensures (s as Nat) + (self.len() as Nat) <= (u32::MAX as Nat)
    {
        self.start
    }

    /// Number of handles in the range.
    pub open fn len(self) -> (n: u32)
        ensures (n as Nat) == self.view().len()
    {
        self.len
    }

    /// Exclusive ending index `start + len`.
    pub fn end(self) -> (e: u32)
        ensures (e as Nat) == (self.start() as Nat) + (self.len() as Nat)
    {
        self.start + self.len
    }

    /// Whether the range contains zero handles.
    pub open(pub) fn is_empty(self) -> (empty: bool)
        ensures empty <==> (self.len() == 0u32)
    {
        self.len() == 0u32
    }

    /// Returns the `i`-th handle in `self`, or `Option::None` if `i >= self.len()`.
    pub fn get(self, i: u32) -> (r: Option<Id<T>>)
        ensures match r {
            Option::Some(id) => i < self.len() && id == Id::from_raw(self.start().wrapping_add(i)),
            Option::None => i >= self.len(),
        }
    {
        if i < self.len {
            Option::Some(Id::from_raw(self.start + i))
        } else {
            Option::None
        }
    }

    /// Returns the `i`-th handle under proof obligation `i < self.len()`.
    pub fn at(self, i: u32) -> (id: Id<T>)
        requires i < self.len()
        ensures id == Id::from_raw(self.start().wrapping_add(i))
    {
        Id::from_raw(self.start + i)
    }

    /// Returns a double-ended exact-size iterator over the `Id<T>` handles in `self`.
    pub fn iter(self) -> (it: IdRangeIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.view()
    {
        IdRangeIter {
            start: self.start,
            pos: self.start,
            end: self.start + self.len,
        }
    }
}

impl<T> Copy for IdRange<T> {
    fn copy(&self) -> (r: IdRange<T>)
        ensures r == *self
    {
        IdRange { start: self.start, len: self.len }
    }
}

impl<T> Clone for IdRange<T> {
    fn clone(&self) -> (c: IdRange<T>)
        ensures c == *self
    {
        self.copy()
    }
}

impl<T> Eq for IdRange<T> {
    open fn eq(&self, other: &IdRange<T>) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.start == other.start && self.len == other.len
    }
    law eq_spec(a, b) by crush([IdRange::eq]);
}

impl<T> Default for IdRange<T> {
    fn default() -> (r: IdRange<T>)
        ensures r.len() == 0u32 && r.view() == Seq::empty()
    {
        IdRange::empty()
    }
}

impl<T> Hash for IdRange<T> {
    fn hash<H: Hasher>(&self, state: H) -> H {
        state.write_u32(self.start).write_u32(self.len)
    }
}

/// Pure double-ended exact-size iterator over an `IdRange<T>`.
pub struct IdRangeIter<T> {
    start: u32,
    pos: u32,
    end: u32,
} invariant {
    self.start <= self.pos && self.pos <= self.end
}

impl<T> Iterator for IdRangeIter<T> {
    type Item = Id<T>;

    ghost fn seen(&self) -> Seq<Id<T>> {
        id_range_seq::<T>(self.start, self.pos.wrapping_sub(self.start))
    }

    ghost fn remaining(&self) -> Seq<Id<T>> {
        id_range_seq::<T>(self.pos, self.end.wrapping_sub(self.pos))
    }

    fn next(&mut self) -> (r: Option<Id<T>>) {
        if self.pos == self.end {
            Option::None
        } else {
            let id = Id::from_raw(self.pos);
            self.pos += 1u32;
            Option::Some(id)
        }
    }
}

impl<T> DoubleEndedIterator for IdRangeIter<T> {
    fn next_back(&mut self) -> (r: Option<Id<T>>) {
        if self.pos == self.end {
            Option::None
        } else {
            self.end -= 1u32;
            Option::Some(Id::from_raw(self.end))
        }
    }
}

impl<T> ExactSizeIterator for IdRangeIter<T> {
    fn len(&self) -> (n: usize) {
        (self.end - self.pos) as usize
    }
}

impl<T> IntoIter for IdRange<T> {
    type Item = Id<T>;
    type IntoIter = IdRangeIter<T>;

    ghost fn items(&self) -> Seq<Id<T>> {
        self.view()
    }

    fn into_iter(self) -> (it: IdRangeIter<T>)
        ensures it.seen() == Seq::empty() && it.remaining() == self.view()
    {
        self.iter()
    }
}

// ---- Scoped typed `Arena<T>` ------------------------------------------------------------------------

/// Scoped typed arena assigning stable `Id<T>` handles and freeing all backing memory on `Drop`.
pub struct Arena<T> {
    items: Vec<T>,
} invariant {
    self.items.len() <= (u32::MAX as usize)
}

impl<T> View for Arena<T> {
    ghost type V = Seq<T>;

    ghost fn view(&self) -> Seq<T> {
        self.items.view()
    }
}

impl<T> Arena<T> {
    /// Creates an empty scoped `Arena<T>` without allocating (empty effect row).
    pub fn new() -> (a: Arena<T>)
        ensures a.len() == 0usize && a.view() == Seq::empty()
    {
        Arena { items: Vec::new() }
    }

    /// Creates an empty `Arena<T>` with pre-allocated room for `cap` elements.
    pub fn with_capacity(cap: usize) -> (a: Arena<T>) with Alloc
        requires cap <= (u32::MAX as usize)
        ensures a.len() == 0usize && a.capacity() >= cap && a.view() == Seq::empty()
    {
        Arena { items: Vec::with_capacity(cap) }
    }

    /// Number of elements allocated in `self`.
    pub fn len(&self) -> (n: usize)
        ensures n <= (u32::MAX as usize) && (n as Nat) == self.view().len()
    {
        self.items.len()
    }

    /// Whether `self` holds zero elements.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.len() == 0usize)
    {
        self.len() == 0usize
    }

    /// Backing capacity in elements.
    pub fn capacity(&self) -> (c: usize)
        ensures self.len() <= c
    {
        self.items.capacity()
    }

    /// Whether handle `id` refers to an allocated slot in `self`.
    pub open(pub) fn contains_id(&self, id: Id<T>) -> (ok: bool)
        ensures ok <==> (id.as_usize() < self.len())
    {
        id.as_usize() < self.len()
    }

    /// Whether every handle in `range` lies within `self`.
    pub open(pub) fn contains_range(&self, range: IdRange<T>) -> (ok: bool)
        ensures ok <==> ((range.end() as usize) <= self.len())
    {
        (range.end() as usize) <= self.len()
    }

    /// Allocates `x` in `self`, returning its stable typed handle `Id<T>`.
    pub fn alloc(&mut self, x: T) -> (id: Id<T>) with Alloc
        requires self.len() < (u32::MAX as usize)
        ensures id.as_usize() == old(self).len()
        ensures self.view() == old(self).view().push(x)
        ensures self.contains_id(id)
    {
        let idx = u32::narrow(self.items.len());
        self.items.push(x);
        Id::from_raw(idx)
    }

    /// Fallible `alloc`: returns `Option::Some(id)` on success or `Option::None` (dropping `x`) on OOM.
    pub fn try_alloc(&mut self, x: T) -> (r: Option<Id<T>>) with Alloc + T::Drop
        requires self.len() < (u32::MAX as usize)
        ensures match r {
            Option::Some(id) => id.as_usize() == old(self).len()
                && self.view() == old(self).view().push(x),
            Option::None => self.view() == old(self).view(),
        }
    {
        let idx = u32::narrow(self.items.len());
        match self.items.try_push(x) {
            Option::None => Option::Some(Id::from_raw(idx)),
            Option::Some(_dropped) => Option::None,
        }
    }

    /// Checked lookup of handle `id`, returning `Option::Some(&T)` when in range.
    pub fn get(&self, id: Id<T>) -> (r: Option<&T>)
        ensures match r {
            Option::Some(v) => self.contains_id(id) && *v == self.view()[id.index() as Nat],
            Option::None => !self.contains_id(id),
        }
    {
        self.items.get(id.as_usize())
    }

    /// Borrows all allocated elements as a contiguous `&[T]` slice.
    pub fn as_slice(&self) -> (s: &[T])
        ensures s.len() == self.len() && s.view() == self.view()
    {
        self.items.as_slice()
    }

    /// Borrows the contiguous elements spanned by `range` as `&[T]`.
    pub fn slice(&self, range: IdRange<T>) -> (s: &[T])
        requires self.contains_range(range)
        ensures s.len() == (range.len() as usize)
        ensures s.view() == self.view().subrange(range.start() as Nat, range.end() as Nat)
    {
        self.items.as_slice().sub_slice(range.start() as usize, range.end() as usize)
    }

    /// Runs non-escaping `f` in place on the element at `id`, preserving all other slots on both
    /// normal returns and `ctl` abort exits.
    pub fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        id: Id<T>,
        f: F,
    ) -> (r: R) with E
        requires self.contains_id(id) && f.requires(self.view()[id.index() as Nat])
        ensures self.len() == old(self).len()
        ensures f.ensures(old(self).view()[id.index() as Nat], self.view()[id.index() as Nat], r)
        ensures self.view() == old(self).view().set(id.index() as Nat, self.view()[id.index() as Nat])
        exits self.len() == old(self).len()
        exits f.exits(old(self).view()[id.index() as Nat], self.view()[id.index() as Nat])
        exits self.view() == old(self).view().set(id.index() as Nat, self.view()[id.index() as Nat])
    {
        self.items.update(id.as_usize(), f)
    }

    /// Drops all elements in `self` while retaining backing memory for reuse.
    pub fn clear(&mut self) with T::Drop
        ensures self.len() == 0usize && self.view() == Seq::empty()
    {
        self.items.clear();
    }
}

impl<T: Copy> Arena<T> {
    /// Allocates a contiguous slice of `Copy` records in `self`, returning its `IdRange<T>` handle.
    pub fn alloc_slice(&mut self, xs: &[T]) -> (range: IdRange<T>) with Alloc
        requires (self.len() as Nat) + (xs.len() as Nat) <= (u32::MAX as Nat)
        ensures (range.start() as usize) == old(self).len() && (range.len() as usize) == xs.len()
        ensures self.view() == old(self).view() ++ xs.view()
        ensures self.contains_range(range)
    {
        let start = u32::narrow(self.items.len());
        let len = u32::narrow(xs.len());
        self.items.extend_from_slice(xs);
        IdRange::new(start, len)
    }
}

impl<T> Drop for Arena<T> {
    effect E = Alloc + T::Drop;

    fn drop(self) with Alloc + T::Drop {
        let Arena { items } = self;
        drop(items);
    }
}

impl<T> Default for Arena<T> {
    fn default() -> (a: Arena<T>)
        ensures a.len() == 0usize && a.view() == Seq::empty()
    {
        Arena::new()
    }
}

impl<T> Index<Id<T>> for Arena<T> {
    type Output = T;

    open(pub) fn index_ok(&self, id: Id<T>) -> (ok: bool)
        ensures ok <==> self.contains_id(id)
    {
        self.contains_id(id)
    }

    fn index(&self, id: Id<T>) -> (r: &T)
        ensures *r == self.view()[id.index() as Nat]
    {
        &self.items[id.as_usize()]
    }
}

impl<T> IndexMut<Id<T>> for Arena<T> {
    fn update<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        id: Id<T>,
        f: F,
    ) -> (r: R) with E
        ensures self.len() == old(self).len()
        ensures self.view() == old(self).view().set(id.index() as Nat, self.view()[id.index() as Nat])
        exits self.len() == old(self).len()
        exits self.view() == old(self).view().set(id.index() as Nat, self.view()[id.index() as Nat])
    {
        Arena::update(self, id, f)
    }
}

impl<T> Index<IdRange<T>> for Arena<T> {
    type Output = [T];

    open(pub) fn index_ok(&self, range: IdRange<T>) -> (ok: bool)
        ensures ok <==> self.contains_range(range)
    {
        self.contains_range(range)
    }

    fn index(&self, range: IdRange<T>) -> (s: &[T])
        ensures s.len() == (range.len() as usize)
        ensures s.view() == self.view().subrange(range.start() as Nat, range.end() as Nat)
    {
        self.slice(range)
    }
}

impl<T> IndexMut<IdRange<T>> for Arena<T> {
    fn update<R, effect E, F: FnOnce(&mut [T]) -> R with E>(
        &mut self,
        range: IdRange<T>,
        f: F,
    ) -> (out: R) with E
        ensures self.len() == old(self).len()
        ensures self.view().subrange(0, range.start() as Nat)
            == old(self).view().subrange(0, range.start() as Nat)
        ensures self.view().subrange(range.end() as Nat, self.len() as Nat)
            == old(self).view().subrange(range.end() as Nat, old(self).len() as Nat)
        exits self.len() == old(self).len()
        exits self.view().subrange(0, range.start() as Nat)
            == old(self).view().subrange(0, range.start() as Nat)
        exits self.view().subrange(range.end() as Nat, self.len() as Nat)
            == old(self).view().subrange(range.end() as Nat, old(self).len() as Nat)
    {
        let lo = range.start() as usize;
        let hi = range.end() as usize;
        IndexMut::update(&mut self.items, lo..hi, f)
    }
}

// ---- Linear single-region `Bump` & scoped `BumpArena` -----------------------------------------------

/// Linear single-region bump cursor owning its remaining free `PointsToBytes` token.
pub linear struct Bump {
    next: *mut u8,
    end: *mut u8,
    ghost free: PointsToBytes,
} invariant {
    self.free.base() == self.next.addr()
        && (self.next.addr() as Nat) + (self.free.size() as Nat) == (self.end.addr() as Nat)
}

impl Bump {
    /// Creates a linear `Bump` cursor over a raw region `(base, ghost free)` of `size` bytes.
    pub fn new(base: *mut u8, ghost free: PointsToBytes, size: usize) -> (b: Bump)
        requires free.base() == base.addr() && free.size() == size
        requires (base.addr() as Nat) + (size as Nat) <= (usize::MAX as Nat)
        ensures b.remaining() == size
    {
        Bump {
            next: base,
            end: base.add(size),
            ghost free,
        }
    }

    /// Remaining unallocated bytes available in `self`.
    pub open fn remaining(&self) -> (n: usize) {
        self.end.addr() - self.next.addr()
    }

    /// Consumes `self`, splitting `n <= self.remaining()` bytes off the front and returning
    /// `(ptr, ghost tok, rest)` with exact single-use linearity.
    pub fn split_front(self, n: usize) -> (ptr: *mut u8, ghost tok: PointsToBytes, rest: Bump)
        requires n <= self.remaining()
        ensures tok.base() == ptr.addr() && tok.size() == n
        ensures rest.remaining() == self.remaining() - n
    {
        let Bump { next, end, ghost free } = self;
        let ghost (lo, hi) = free.split(n);
        (next, ghost lo, Bump { next: next.add(n), end, ghost free: hi })
    }

    /// Splits `n <= self.remaining()` bytes off the front of `self` in place, returning `(ptr, ghost tok)`.
    pub fn alloc_split(&mut self, n: usize) -> (ptr: *mut u8, ghost tok: PointsToBytes)
        requires n <= self.remaining()
        ensures tok.base() == ptr.addr() && tok.size() == n
        ensures self.remaining() == old(self).remaining() - n
    {
        let ptr = self.next;
        let next_ptr = self.next.add(n);
        let ghost cur_free = replace(&mut self.free, PointsToBytes::empty(next_ptr.addr()));
        let ghost (lo, hi) = cur_free.split(n);
        let ghost zero_tok = replace(&mut self.free, hi);
        let ghost tok = lo.join(zero_tok);
        self.next = next_ptr;
        (ptr, ghost tok)
    }

    /// Consumes `self`, returning the remaining unused `(ptr, ghost free)` region to the caller.
    pub fn into_remaining(self) -> (ptr: *mut u8, ghost free: PointsToBytes)
        ensures free.base() == ptr.addr() && free.size() == self.remaining()
    {
        let Bump { next, end: _, ghost free } = self;
        (next, ghost free)
    }
}

/// Default backing chunk size for `BumpArena` (`64 KiB`).
pub const DEFAULT_REGION_BYTES: usize = 65536usize;

/// Shared frozen view over the initialized `0..len` byte prefix of a `ByteRegion` token.
#[kernel("Pcb.Tok.Cells")]
ghost fn borrow_frozen_bytes(
    cells: &PointsToArray<u8>,
    len: usize,
) -> (frozen: &PointsToArray<u8>) from cells
    requires !cells.is_frozen() && len <= cells.count() && cells.init_prefix(len)
    ensures frozen.is_frozen() && frozen.base() == cells.base() && frozen.count() == len
    ensures forall i in 0usize..len { frozen.is_init(i) && frozen.value(i) == cells.value(i) };

/// One owned byte-region chunk held by a `BumpArena` and freed via `Alloc::dealloc_bytes` on drop.
struct ByteRegion {
    base: *mut u8,
    cap: usize,
    used: usize,
    align: usize,
    ghost cells: PointsToArray<u8>,
} invariant {
    valid_alloc_layout(self.cap, self.align)
        && self.cells.base() == self.base.addr()
        && self.cells.count() == self.cap
        && !self.cells.is_frozen()
        && self.used <= self.cap
        && self.cells.init_prefix(self.used)
        && (self.base.addr() as Int) % (self.align as Int) == 0
}

impl Drop for ByteRegion {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ByteRegion { base, cap, used, align, ghost mut cells } = self;
        drop_prefix(base, ghost &mut cells, used);
        let ghost bytes = array_into_bytes::<u8>(cells, cap);
        Alloc::dealloc_bytes(base, ghost bytes, cap, align);
    }
}

/// Compact handle to a byte slice copied into a `BumpArena`, resolvable via `BumpArena::get_slice`.
pub struct BumpSlice {
    /// Region index inside the owning `BumpArena`.
    pub region: usize,
    /// Byte offset inside `region`.
    pub offset: usize,
    /// Byte length of the slice.
    pub len: usize,
}

impl Copy for BumpSlice {
    open(pub) fn copy(&self) -> (r: BumpSlice)
        ensures r == *self
    {
        BumpSlice { region: self.region, offset: self.offset, len: self.len }
    }
}

impl Clone for BumpSlice {
    open(pub) fn clone(&self) -> (c: BumpSlice)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BumpSlice {
    open(pub) fn eq(&self, other: &BumpSlice) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.region == other.region && self.offset == other.offset && self.len == other.len
    }
    law eq_spec(a, b) by crush([BumpSlice::eq]);
}

impl BumpSlice {
    /// Byte length of the arena-stored slice.
    pub open(pub) fn len(self) -> (n: usize)
        ensures n == self.len
    {
        self.len
    }

    /// Whether the arena-stored slice is empty.
    pub open(pub) fn is_empty(self) -> (empty: bool)
        ensures empty <==> (self.len == 0usize)
    {
        self.len == 0usize
    }
}

/// Scoped byte-region arena that allocates raw chunks on demand and frees every backing region
/// automatically at scope end (`Drop` with `Alloc`).
pub struct BumpArena {
    regions: Vec<ByteRegion>,
    total_used: usize,
} invariant {
    (self.total_used as Int) <= (isize::MAX as Int)
}

impl BumpArena {
    /// Creates an empty scoped `BumpArena` without allocating (empty effect row).
    pub fn new() -> (a: BumpArena)
        ensures a.used_bytes() == 0usize && a.region_count() == 0usize
    {
        BumpArena { regions: Vec::new(), total_used: 0usize }
    }

    /// Creates a scoped `BumpArena` pre-seeded with one backing region of `initial_bytes` bytes.
    pub fn with_capacity(initial_bytes: usize) -> (a: BumpArena) with Alloc
        ensures a.used_bytes() == 0usize
        ensures initial_bytes == 0usize ==> a.region_count() == 0usize
        ensures initial_bytes > 0usize ==> a.region_count() == 1usize
    {
        if initial_bytes == 0usize {
            return BumpArena::new();
        }
        let mut regions = Vec::with_capacity(1usize);
        let (base, ghost bytes) = Alloc::alloc_bytes(initial_bytes, 16usize);
        let ghost cells = bytes_into_array::<u8>(bytes, initial_bytes);
        regions.push(ByteRegion {
            base,
            cap: initial_bytes,
            used: 0usize,
            align: 16usize,
            ghost cells,
        });
        BumpArena { regions, total_used: 0usize }
    }

    /// Total bytes reserved across all bump allocations since creation or last `clear()`.
    pub open fn used_bytes(&self) -> (n: usize)
        ensures (n as Int) <= (isize::MAX as Int)
    {
        self.total_used
    }

    /// Number of backing OS/allocator regions currently owned by `self`.
    pub open fn region_count(&self) -> (n: usize) {
        self.regions.len()
    }

    /// Whether handle `h` addresses a valid initialized slice inside `self`.
    pub open fn contains_slice(&self, h: BumpSlice) -> (ok: bool)
        ensures h.len() == 0usize ==> ok
    {
        h.len == 0usize
            || (h.region < self.regions.len()
                && h.offset <= self.regions[h.region].used
                && h.len <= (self.regions[h.region].used - h.offset))
    }

    /// Reserves a fresh aligned backing chunk of at least `size` bytes (alignment `align`) owned by
    /// `self` until `self` drops or clears.
    pub fn reserve_region(&mut self, size: usize, align: usize) with Alloc
        requires is_valid_align(align) && size > 0usize
        ensures self.region_count() == old(self).region_count() + 1usize
        ensures self.used_bytes() == old(self).used_bytes()
    {
        let chunk_size = if size < DEFAULT_REGION_BYTES {
            DEFAULT_REGION_BYTES
        } else {
            size
        };
        let (base, ghost bytes) = Alloc::alloc_bytes(chunk_size, align);
        let ghost cells = bytes_into_array::<u8>(bytes, chunk_size);
        self.regions.push(ByteRegion {
            base,
            cap: chunk_size,
            used: 0usize,
            align,
            ghost cells,
        });
    }

    /// Fallible `reserve_region`, returning `Option::None` if the allocator refuses.
    pub fn try_reserve_region(&mut self, size: usize, align: usize) -> (r: Option<()>) with Alloc
        requires is_valid_align(align) && size > 0usize
        ensures match r {
            Option::Some(()) => self.region_count() == old(self).region_count() + 1usize,
            Option::None => self.region_count() == old(self).region_count(),
        }
    {
        if self.regions.try_reserve(1usize).is_none() {
            return Option::None;
        }
        match Alloc::try_alloc_bytes(size, align) {
            TryAllocBytes::Ok { ptr: base, ghost tok: bytes } => {
                let ghost cells = bytes_into_array::<u8>(bytes, size);
                self.regions.push(ByteRegion {
                    base,
                    cap: size,
                    used: 0usize,
                    align,
                    ghost cells,
                });
                Option::Some(())
            }
            TryAllocBytes::Oom => Option::None,
        }
    }

    /// Copies byte slice `src` into arena-owned backing storage and returns its `BumpSlice` handle
    /// (borrowable via `self.get_slice(h)`; freed when `self` drops).
    pub fn alloc_bytes_copy(&mut self, src: &[u8]) -> (h: BumpSlice) with Alloc
        ensures h.len() == src.len()
        ensures self.contains_slice(h)
        ensures self.get_slice(h).view() == src.view()
    {
        let n = src.len();
        if n == 0usize {
            return BumpSlice { region: 0usize, offset: 0usize, len: 0usize };
        }
        if n > (isize::MAX.cast_unsigned() - self.total_used) {
            alloc_overflow();
        }
        let needs_new = if self.regions.is_empty() {
            true
        } else {
            let last = &self.regions[self.regions.len() - 1usize];
            n > (last.cap - last.used)
        };
        if needs_new {
            let chunk_size = if n < DEFAULT_REGION_BYTES {
                DEFAULT_REGION_BYTES
            } else {
                n
            };
            let (base, ghost raw_bytes) = Alloc::alloc_bytes(chunk_size, 16usize);
            let ghost cells = bytes_into_array::<u8>(raw_bytes, chunk_size);
            self.regions.push(ByteRegion {
                base,
                cap: chunk_size,
                used: 0usize,
                align: 16usize,
                ghost cells,
            });
        }
        let reg_idx = self.regions.len() - 1usize;
        let offset = self.regions.update(reg_idx, |reg: &mut ByteRegion| -> (off: usize)
            requires n <= (reg.cap - reg.used)
            ensures off == old(reg).used && reg.used == old(reg).used + n
            ensures reg.cap == old(reg).cap && reg.base == old(reg).base
            ensures forall j in 0usize..n { reg.cells.value(off + j) == src[j] }
            ensures forall j in 0usize..off { reg.cells.value(j) == old(reg).cells.value(j) }
        {
            let off = reg.used;
            for i in 0usize..n
                invariant reg.cells.base() == reg.base.addr() && reg.cells.count() == reg.cap
                invariant !reg.cells.is_frozen() && off + n <= reg.cap && reg.used == off
                invariant reg.cells.init_prefix(off + i)
                invariant forall j in 0usize..off { reg.cells.value(j) == old(reg).cells.value(j) }
                invariant forall j in 0usize..i { reg.cells.value(off + j) == src[j] }
            {
                reg.base.write_at(ghost &mut reg.cells, off + i, src[i]);
            }
            reg.used = off + n;
            off
        });
        self.total_used += n;
        BumpSlice { region: reg_idx, offset, len: n }
    }

    /// Borrows the arena-stored byte slice addressed by `h` as `&[u8]` (tied to `self`).
    pub open fn get_slice(&self, h: BumpSlice) -> (s: &[u8])
        requires self.contains_slice(h)
        ensures s.len() == h.len()
    {
        if h.len == 0usize {
            &[]
        } else {
            let reg = &self.regions[h.region];
            let ghost frozen = borrow_frozen_bytes(&reg.cells, reg.used);
            let full = slice_of(reg.base.cast_const(), ghost frozen, reg.used);
            full.sub_slice(h.offset, h.offset + h.len)
        }
    }

    /// Resets `self` and frees every backing region immediately via `Alloc::dealloc_bytes`.
    pub fn clear(&mut self) with Alloc
        ensures self.used_bytes() == 0usize && self.region_count() == 0usize
    {
        self.regions.clear();
        self.total_used = 0usize;
    }
}

impl Drop for BumpArena {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BumpArena { regions, total_used: _ } = self;
        drop(regions);
    }
}

impl Default for BumpArena {
    fn default() -> (a: BumpArena)
        ensures a.used_bytes() == 0usize && a.region_count() == 0usize
    {
        BumpArena::new()
    }
}

// ---- Arena and handle specification laws ------------------------------------------------------------

/// `Id::from_raw(n).index() == n`.
#[simp]
pub law id_from_raw_index<T>(n: u32)
    ensures Id::<T>::from_raw(n).index() == n
    by simp([Id::from_raw, Id::index]);

/// `IdRange::empty()` has length `0` and empty view.
#[simp]
pub law id_range_empty_view<T>()
    ensures IdRange::<T>::empty().len() == 0u32 && IdRange::<T>::empty().view() == Seq::empty()
    by crush([IdRange::empty::body, IdRange::view, id_range_seq]);

/// `Arena::new()` has empty view and length `0`.
#[simp]
pub law arena_new_empty<T>()
    ensures Arena::<T>::new().len() == 0usize && Arena::<T>::new().view() == Seq::empty()
    by crush([Arena::new::body]);

/// `a.get(id)` agrees with `a.contains_id(id)` and `a.view()[id.index()]`.
pub law arena_get_spec<T>(a: &Arena<T>, id: Id<T>)
    ensures match a.get(id) {
        Option::Some(v) => a.contains_id(id) && *v == a.view()[id.index() as Nat],
        Option::None => !a.contains_id(id),
    }
    by crush([Arena::get::body]);

/// `BumpArena::new()` owns zero backing regions and zero used bytes.
#[simp]
pub law bump_arena_new_empty()
    ensures BumpArena::new().used_bytes() == 0usize && BumpArena::new().region_count() == 0usize
    by crush([BumpArena::new::body]);
