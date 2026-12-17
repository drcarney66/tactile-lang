//! Memory allocation effect `Alloc`, typed array/cell token helpers, and the `mmap`-backed static
//! allocator handler (`std/alloc/alloc.tl`).
//!
//! `Alloc` is an ordinary tail-resumptive effect whose operations are monomorphic over raw byte
//! spans (`PointsToBytes`), returning fresh, disjoint linear tokens.
//!
//! Typed array and single-cell wrappers (`alloc_array`, `try_alloc_array`, `dealloc_array`,
//! `realloc_array`, `try_realloc_array`, `alloc_cell`, `try_alloc_cell`, `dealloc_cell`) build on
//! `Alloc` and follow `std`'s token-argument convention: the covered pointer comes first, followed
//! immediately by the marked `ghost` token.
//!
//! The default static allocator handler (`run_with_mmap_alloc`, installed around `main` by
//! `std::os::rt::_start`) backs allocations with `#[syscall("mmap")]` / `#[syscall("munmap")]`
//! refining `tcb/spec/abi/syscall`'s pinned contracts, exiting via `exit_oom()` on refused `mmap`.

use crate::mem::{align_of, is_valid_align, size_of};
use crate::os::exit::exit_oom;
use crate::ptr::move_nonoverlapping;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::fnops::FnOnce;
use lang::ghost_num::{Int, Nat};
use lang::int::{isize, u64, u8, usize};
use lang::marker::Discard;
use lang::ptr::{dangling_mut, null_mut};
use lang::seq::Seq;
use lang::tok::{PointsTo, PointsToArray, PointsToBytes};
use lang::trap::unreachable;
use lang::world::World;
use tactics_api::attrs::simp;

// ---- Constants for the `mmap`-backed static allocator -----------------------------------------------

/// Standard virtual memory page size in bytes (`4096`).
pub const PAGE_SIZE: usize = 4096usize;

/// `PROT_READ | PROT_WRITE` protection mask (`PROT_EXEC` bit `4` clear, matching `tcb/spec/abi/syscall`).
pub const PROT_READ_WRITE: u64 = 3u64;

/// Linux `MAP_PRIVATE | MAP_ANONYMOUS` mapping flags (`0x02 | 0x20`).
pub const MAP_PRIVATE_ANON: u64 = 0x22u64;

/// Threshold above which a Linux syscall return word encodes `-errno` (`[-4095, -1]`).
pub const SYSCALL_ERR_MIN: u64 = 0xffff_ffff_ffff_f001u64;

// ---- Ghost allocation-freshness specification over trace --------------------------------------------

/// Ghost half-open byte range `[base, base + size)` describing one live allocation.
pub ghost struct AllocSpan {
    /// Base virtual address of the allocated region.
    pub base: usize,
    /// Size of the allocated region in bytes.
    pub size: usize,
}

impl Copy for AllocSpan {
    open(pub) fn copy(&self) -> (r: AllocSpan)
        ensures r == *self
    {
        *self
    }
}

impl Eq for AllocSpan {
    open(pub) fn eq(&self, other: &AllocSpan) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.base == other.base && self.size == other.size
    }
    law eq_spec(a, b) by crush([AllocSpan::eq]);
}

/// One ghost event in an allocator trace (`Alloc` minting a span or `Dealloc` returning it).
pub ghost enum AllocEvent {
    /// Allocation event returning `span`.
    Alloc(AllocSpan),
    /// Deallocation event retiring `span`.
    Dealloc(AllocSpan),
}

/// Whether two byte spans `[a.base, a.base + a.size)` and `[b.base, b.base + b.size)` do not overlap.
pub open(pub) ghost fn spans_disjoint(a: AllocSpan, b: AllocSpan) -> bool {
    a.size == 0usize
        || b.size == 0usize
        || ((a.base as Nat) + (a.size as Nat) <= (b.base as Nat))
        || ((b.base as Nat) + (b.size as Nat) <= (a.base as Nat))
}

/// Removes the first span equal to `target` from `xs` (used to retire a deallocated span).
pub open(pub) ghost fn remove_span(xs: Seq<AllocSpan>, target: AllocSpan) -> Seq<AllocSpan>
    decreases xs.len()
{
    if xs.len() == 0 {
        Seq::empty()
    } else if xs.index_at(0) == target {
        xs.subrange(1, xs.len())
    } else {
        Seq::cons(xs.index_at(0), remove_span(xs.subrange(1, xs.len()), target))
    }
}

/// Live allocated spans accumulated across a chronological allocator trace `trace`.
pub open(pub) ghost fn live_spans(trace: Seq<AllocEvent>) -> Seq<AllocSpan>
    decreases trace.len()
{
    if trace.len() == 0 {
        Seq::empty()
    } else {
        let prev = live_spans(trace.subrange(0, trace.len() - 1));
        match trace.index_at(trace.len() - 1) {
            AllocEvent::Alloc(s) => prev.push(s),
            AllocEvent::Dealloc(s) => remove_span(prev, s),
        }
    }
}

/// Trace-level freshness predicate: `span` does not wrap the address
/// space and is disjoint from every span returned earlier in `trace` and not yet deallocated.
pub open(pub) ghost fn fresh_over_trace(span: AllocSpan, trace: Seq<AllocEvent>) -> bool {
    let live = live_spans(trace);
    (span.base as Nat) + (span.size as Nat) <= (usize::MAX as Nat) + 1
        && forall i in 0..live.len() { spans_disjoint(span, live.index_at(i)) }
}

/// Valid raw allocation layout predicate: valid power-of-two `align` and `size <= isize::MAX`.
pub open(pub) ghost fn valid_alloc_layout(size: usize, align: usize) -> bool {
    is_valid_align(align) && (size as Int) <= (isize::MAX as Int)
}

/// Valid typed array layout predicate: `cap * size_of::<T>() <= isize::MAX`.
pub open(pub) ghost fn valid_array_layout<T>(cap: usize) -> bool {
    (cap as Int) * (size_of::<T>() as Int) <= (isize::MAX as Int)
}

// ---- Linear fallible allocation carriers (`T: ?Discard`) --------------------------------------------

/// Linear result of a fallible byte-level allocation (`Alloc::try_alloc_bytes`).
pub linear enum TryAllocBytes {
    /// Allocation succeeded, transferring linear byte token `tok` at `ptr`.
    Ok {
        ptr: *mut u8,
        ghost tok: PointsToBytes,
    },
    /// Allocator could not satisfy the request; no linear token is produced.
    Oom,
}

/// Linear result of a fallible typed array allocation (`try_alloc_array`).
pub linear enum TryAllocArray<T: ?Discard> {
    /// Allocation succeeded, transferring linear array token `cells` at `ptr`.
    Ok {
        ptr: *mut T,
        ghost cells: PointsToArray<T>,
    },
    /// Allocator could not satisfy the request; no linear token is produced.
    Oom,
}

/// Linear result of a fallible typed array reallocation (`try_realloc_array`).
pub linear enum TryReallocArray<T: ?Discard> {
    /// Reallocation succeeded with new pointer `ptr` and token `cells`.
    Ok {
        ptr: *mut T,
        ghost cells: PointsToArray<T>,
    },
    /// Reallocation failed; returns the untouched original `old_ptr` and linear token `old_cells`.
    Oom {
        old_ptr: *mut T,
        ghost old_cells: PointsToArray<T>,
    },
}

/// Linear result of a fallible single-cell allocation (`try_alloc_cell`).
pub linear enum TryAllocCell<T: ?Discard> {
    /// Allocation succeeded, transferring uninitialized single-cell token `cell` at `ptr`.
    Ok {
        ptr: *mut T,
        ghost cell: PointsTo<T>,
    },
    /// Allocator could not satisfy the request; no linear token is produced.
    Oom,
}

// ---- The `Alloc` effect -----------------------------------------------------------------------------

/// Standard memory allocation effect over linear raw-byte tokens (`PointsToBytes`).
///
/// Operations are monomorphic so every `Alloc` capability compiles to a small static table of
/// direct function pointers. Out-of-memory is not a separate effect:
/// `alloc_bytes` and `realloc_bytes` diverge via `exit_oom()` under `main`'s static allocator,
/// while `try_alloc_bytes` reports refusal with `TryAllocBytes::Oom`.
///
/// A size that does not fit is the same event as a refused allocation:
/// `alloc_bytes` takes any `size` and does not return from a request above `isize::MAX` bytes, so
/// `alloc_overflow()` and the checked helpers below stop the program under `Alloc` alone.
pub effect Alloc {
    /// Allocates a fresh, aligned, uninitialized byte block of `size` bytes (alignment `align`).
    ///
    /// Does not return when the allocator refuses, which it always does for `size > isize::MAX`:
    /// a caller that gets a block back may rely on `valid_alloc_layout(size, align)`.
    fn alloc_bytes(size: usize, align: usize) -> (ptr: *mut u8, ghost tok: PointsToBytes)
        requires is_valid_align(align)
        ensures valid_alloc_layout(size, align)
        ensures tok.base() == ptr.addr() && tok.size() == size
        ensures (ptr.addr() as Int) % (align as Int) == 0
        ensures size > 0usize ==> !ptr.is_null();

    /// Fallible byte allocation returning `TryAllocBytes::Oom` instead of calling `exit_oom()`.
    ///
    /// A `size` above `isize::MAX` is refused like any other request the allocator cannot satisfy.
    fn try_alloc_bytes(size: usize, align: usize) -> (res: TryAllocBytes)
        requires is_valid_align(align)
        ensures match res {
            TryAllocBytes::Ok { ptr, tok } => valid_alloc_layout(size, align)
                && tok.base() == ptr.addr()
                && tok.size() == size
                && (ptr.addr() as Int) % (align as Int) == 0
                && (size > 0usize ==> !ptr.is_null()),
            TryAllocBytes::Oom => size > 0usize,
        };

    /// Releases raw byte block `ptr` of `(size, align)`, consuming its linear `PointsToBytes` token.
    fn dealloc_bytes(ptr: *mut u8, ghost tok: PointsToBytes, size: usize, align: usize)
        requires valid_alloc_layout(size, align)
        requires tok.base() == ptr.addr() && tok.size() == size
        requires (ptr.addr() as Int) % (align as Int) == 0;

    /// Resizes raw byte block `ptr` from `old_size` to `new_size`, preserving the initialized prefix
    /// `0..min(old_size, new_size)` and consuming the old `PointsToBytes` token.
    fn realloc_bytes(
        ptr: *mut u8,
        ghost tok: PointsToBytes,
        old_size: usize,
        new_size: usize,
        align: usize,
    ) -> (new_ptr: *mut u8, ghost new_tok: PointsToBytes)
        requires valid_alloc_layout(old_size, align) && valid_alloc_layout(new_size, align)
        requires tok.base() == ptr.addr() && tok.size() == old_size
        requires (ptr.addr() as Int) % (align as Int) == 0
        ensures new_tok.base() == new_ptr.addr() && new_tok.size() == new_size
        ensures (new_ptr.addr() as Int) % (align as Int) == 0
        ensures new_size > 0usize ==> !new_ptr.is_null()
        ensures forall i in 0usize..(if old_size <= new_size { old_size } else { new_size }) {
            new_tok.is_init(i) == tok.is_init(i)
                && (tok.is_init(i) ==> (new_tok.byte(i) == tok.byte(i)))
        };

    /// Ghost layout-validity helper shared by callers and laws over `Alloc`.
    open(pub) ghost fn layout_ok(size: usize, align: usize) -> bool {
        valid_alloc_layout(size, align)
    }
}

// ---- Internal ghost linear token retyping & retirement helpers --------------------------------------

/// Reinterprets an aligned uninitialized `PointsToBytes` span as an uninitialized `PointsToArray<T>`.
#[kernel("Pcb.Tok.Cells")]
pub(crate) ghost fn bytes_into_array<T: ?Discard>(
    tok: PointsToBytes,
    cap: usize,
) -> (cells: PointsToArray<T>)
    requires valid_array_layout::<T>(cap)
    requires (tok.base() as Int) % (align_of::<T>() as Int) == 0
    requires tok.size() == cap * size_of::<T>()
    ensures cells.base() == tok.base() && cells.count() == cap && !cells.is_frozen()
    ensures cells.init_prefix(0usize);

/// Reinterprets an uninitialized `PointsToArray<T>` back into its underlying `PointsToBytes` span.
#[kernel("Pcb.Tok.Bytes")]
pub(crate) ghost fn array_into_bytes<T: ?Discard>(
    cells: PointsToArray<T>,
    cap: usize,
) -> (tok: PointsToBytes)
    requires valid_array_layout::<T>(cap)
    requires cells.count() == cap && !cells.is_frozen() && cells.init_prefix(0usize)
    ensures tok.base() == cells.base() && tok.size() == cap * size_of::<T>()
    ensures (tok.base() as Int) % (align_of::<T>() as Int) == 0;

/// Reinterprets an aligned `PointsToBytes` span of `size_of::<T>()` bytes as an uninitialized `PointsTo<T>`.
#[kernel("Pcb.Tok.Cells")]
ghost fn bytes_into_cell<T: ?Discard>(tok: PointsToBytes) -> (cell: PointsTo<T>)
    requires (tok.base() as Int) % (align_of::<T>() as Int) == 0
    requires tok.size() == size_of::<T>()
    ensures cell.addr() == tok.base() && !cell.is_init();

/// Reinterprets an uninitialized single-cell `PointsTo<T>` back into its underlying `PointsToBytes` span.
#[kernel("Pcb.Tok.Bytes")]
ghost fn cell_into_bytes<T: ?Discard>(cell: PointsTo<T>) -> (tok: PointsToBytes)
    requires !cell.is_init()
    ensures tok.base() == cell.addr() && tok.size() == size_of::<T>()
    ensures (tok.base() as Int) % (align_of::<T>() as Int) == 0;

/// Retires a zero-byte `PointsToBytes` linear token without touching the OS mapping.
#[kernel("Pcb.Tok.Empty")]
pub(crate) ghost fn retire_empty_bytes(tok: PointsToBytes)
    requires tok.size() == 0usize;

/// Retires intra-page trailing slack bytes (`< PAGE_SIZE`) covered by an anonymous page mapping.
#[kernel("Pcb.Tok.Empty")]
ghost fn retire_slack_bytes(tok: PointsToBytes)
    requires tok.size() < PAGE_SIZE;

/// Retires a `PointsToBytes` token whose region is not backed by an unmappable page span.
#[kernel("Pcb.Tok.Empty")]
ghost fn retire_unmapped_bytes(tok: PointsToBytes);

/// Reinterprets an `mmap`-backed `PointsToBytes` span as readable `PointsToArray<u8>` cells while
/// recording the per-byte initialization mask for exact `realloc_bytes` preservation.
#[kernel("Pcb.Tok.Cells")]
ghost fn bytes_as_u8_cells(
    tok: PointsToBytes,
) -> (cells: PointsToArray<u8>, init_mask: ghost fn(usize) -> bool)
    ensures cells.base() == tok.base() && cells.count() == tok.size() && !cells.is_frozen()
    ensures forall i in 0usize..tok.size() {
        cells.is_init(i)
            && (init_mask(i) == tok.is_init(i))
            && (tok.is_init(i) ==> (cells.value(i) == tok.byte(i)))
    };

/// Converts `PointsToArray<u8>` cells back into a `PointsToBytes` span with initialization mask `init_mask`.
#[kernel("Pcb.Tok.Bytes")]
ghost fn u8_cells_as_bytes(
    cells: PointsToArray<u8>,
    init_mask: ghost fn(usize) -> bool,
) -> (tok: PointsToBytes)
    requires !cells.is_frozen()
    ensures tok.base() == cells.base() && tok.size() == cells.count()
    ensures forall i in 0usize..cells.count() {
        tok.is_init(i) == init_mask(i)
            && ((init_mask(i) && cells.is_init(i)) ==> (tok.byte(i) == cells.value(i)))
    };

// ---- Checked sizes: a request that does not fit stops the program ----------------------------------

/// Stops the program through the allocator's out-of-memory exit (`exit_oom()` under `main`'s
/// static allocator), for a size that overflowed or exceeds `isize::MAX` bytes.
///
/// Asks `Alloc::alloc_bytes` for `usize::MAX` bytes, a request it never returns from, so the stop
/// needs no `trap` or `World` in the caller's row.
pub fn alloc_overflow() -> ! with Alloc
    ensures false
{
    let (_ptr, ghost _tok) = Alloc::alloc_bytes(usize::MAX, 1usize);
    unreachable()
}

/// Whether `cap` slots of `elem_size` bytes each fit one allocation, decided without overflow
/// (`array_size_fits(cap, size_of::<T>())` is `valid_array_layout::<T>(cap)`).
pub fn array_size_fits(cap: usize, elem_size: usize) -> (ok: bool)
    ensures ok == ((cap as Int) * (elem_size as Int) <= (isize::MAX as Int))
{
    elem_size == 0usize || cap <= (isize::MAX.cast_unsigned() / elem_size)
}

/// Returns only when `cap` slots of `elem_size` bytes each fit one allocation; otherwise stops
/// the program through `alloc_overflow()`. After `check_array_size(cap, size_of::<T>())` the
/// caller holds `valid_array_layout::<T>(cap)`.
pub fn check_array_size(cap: usize, elem_size: usize) with Alloc
    ensures (cap as Int) * (elem_size as Int) <= (isize::MAX as Int)
{
    if !array_size_fits(cap, elem_size) {
        alloc_overflow();
    }
}

/// Checked capacity sum `a + b`; stops the program through `alloc_overflow()` when it does not
/// fit `usize`.
pub fn checked_cap_add(a: usize, b: usize) -> (n: usize) with Alloc
    ensures (n as Int) == (a as Int) + (b as Int)
{
    if b > (usize::MAX - a) {
        alloc_overflow();
    }
    a + b
}

// ---- Typed `PointsToArray<T>` and `PointsTo<T>` helpers over `Alloc` --------------------------------

/// Allocates an uninitialized contiguous array of `cap` slots of `T`, returning `(ptr, ghost cells)`.
///
/// For `cap == 0` or zero-sized `T`, returns a non-null aligned dangling pointer and an empty
/// token without calling the underlying OS mapping.
pub fn alloc_array<T>(cap: usize) -> (ptr: *mut T, ghost cells: PointsToArray<T>) with Alloc
    requires valid_array_layout::<T>(cap)
    ensures cells.base() == ptr.addr() && cells.count() == cap && !cells.is_frozen()
    ensures cells.init_prefix(0usize)
    ensures (ptr.addr() as Int) % (align_of::<T>() as Int) == 0
    ensures !ptr.is_null()
{
    if cap == 0usize {
        let p = dangling_mut::<T>();
        (p, ghost PointsToArray::empty(p.addr()))
    } else if size_of::<T>() == 0usize {
        let p = dangling_mut::<T>();
        let ghost tok = PointsToBytes::empty(p.addr());
        (p, ghost bytes_into_array::<T>(tok, cap))
    } else {
        let byte_size = cap * size_of::<T>();
        let align = align_of::<T>();
        let (raw_ptr, ghost tok) = Alloc::alloc_bytes(byte_size, align);
        (raw_ptr.cast::<T>(), ghost bytes_into_array::<T>(tok, cap))
    }
}

/// Fallible typed array allocation returning `TryAllocArray::Oom` when the allocator refuses.
pub fn try_alloc_array<T>(cap: usize) -> (res: TryAllocArray<T>) with Alloc
    requires valid_array_layout::<T>(cap)
    ensures match res {
        TryAllocArray::Ok { ptr, cells } => cells.base() == ptr.addr()
            && cells.count() == cap
            && !cells.is_frozen()
            && cells.init_prefix(0usize)
            && (ptr.addr() as Int) % (align_of::<T>() as Int) == 0
            && !ptr.is_null(),
        TryAllocArray::Oom => cap > 0usize && size_of::<T>() > 0usize,
    }
{
    if cap == 0usize {
        let p = dangling_mut::<T>();
        TryAllocArray::Ok { ptr: p, ghost cells: PointsToArray::empty(p.addr()) }
    } else if size_of::<T>() == 0usize {
        let p = dangling_mut::<T>();
        let ghost tok = PointsToBytes::empty(p.addr());
        TryAllocArray::Ok { ptr: p, ghost cells: bytes_into_array::<T>(tok, cap) }
    } else {
        let byte_size = cap * size_of::<T>();
        let align = align_of::<T>();
        match Alloc::try_alloc_bytes(byte_size, align) {
            TryAllocBytes::Ok { ptr: raw_ptr, ghost tok } => TryAllocArray::Ok {
                ptr: raw_ptr.cast::<T>(),
                ghost cells: bytes_into_array::<T>(tok, cap),
            },
            TryAllocBytes::Oom => TryAllocArray::Oom,
        }
    }
}

/// Deallocates a typed array buffer `(ptr, ghost cells, cap)` whose slots are all uninitialized
/// (`Vec::drop`).
pub fn dealloc_array<T>(ptr: *mut T, ghost cells: PointsToArray<T>, cap: usize) with Alloc
    requires valid_array_layout::<T>(cap)
    requires cells.base() == ptr.addr() && cells.count() == cap && !cells.is_frozen()
    requires cells.init_prefix(0usize)
{
    let sz = size_of::<T>();
    let ghost tok = array_into_bytes::<T>(cells, cap);
    if cap == 0usize || sz == 0usize {
        ghost retire_empty_bytes(tok);
    } else {
        let byte_size = cap * sz;
        Alloc::dealloc_bytes(ptr.cast::<u8>(), ghost tok, byte_size, align_of::<T>());
    }
}

/// Reallocates a typed array buffer from `old_cap` to `new_cap`, preserving the initialized prefix
/// `0..init_len` (`init_len <= old_cap && init_len <= new_cap`) and leaving `init_len..new_cap`
/// uninitialized.
pub fn realloc_array<T>(
    ptr: *mut T,
    ghost cells: PointsToArray<T>,
    old_cap: usize,
    new_cap: usize,
    init_len: usize,
) -> (new_ptr: *mut T, ghost new_cells: PointsToArray<T>) with Alloc
    requires valid_array_layout::<T>(old_cap) && valid_array_layout::<T>(new_cap)
    requires cells.base() == ptr.addr() && cells.count() == old_cap && !cells.is_frozen()
    requires init_len <= old_cap && init_len <= new_cap && cells.init_prefix(init_len)
    ensures new_cells.base() == new_ptr.addr() && new_cells.count() == new_cap && !new_cells.is_frozen()
    ensures new_cells.init_prefix(init_len)
    ensures forall j in 0usize..init_len { new_cells.value(j) == cells.value(j) }
    ensures (new_ptr.addr() as Int) % (align_of::<T>() as Int) == 0
    ensures !new_ptr.is_null()
{
    if new_cap == old_cap && !ptr.is_null() && ((ptr.addr() % align_of::<T>()) == 0usize) {
        return (ptr, ghost cells);
    }
    let (new_ptr, ghost mut new_cells) = alloc_array::<T>(new_cap);
    let ghost mut old_cells = cells;
    move_nonoverlapping(ptr, ghost &mut old_cells, new_ptr, ghost &mut new_cells, init_len);
    dealloc_array(ptr, ghost old_cells, old_cap);
    (new_ptr, ghost new_cells)
}

/// Fallible typed array reallocation: on `Oom`, returns the untouched `(old_ptr, ghost old_cells)`.
pub fn try_realloc_array<T>(
    ptr: *mut T,
    ghost cells: PointsToArray<T>,
    old_cap: usize,
    new_cap: usize,
    init_len: usize,
) -> (res: TryReallocArray<T>) with Alloc
    requires valid_array_layout::<T>(old_cap) && valid_array_layout::<T>(new_cap)
    requires cells.base() == ptr.addr() && cells.count() == old_cap && !cells.is_frozen()
    requires init_len <= old_cap && init_len <= new_cap && cells.init_prefix(init_len)
    ensures match res {
        TryReallocArray::Ok { ptr: new_ptr, cells: new_cells } => new_cells.base() == new_ptr.addr()
            && new_cells.count() == new_cap
            && !new_cells.is_frozen()
            && new_cells.init_prefix(init_len)
            && (forall j in 0usize..init_len { new_cells.value(j) == cells.value(j) })
            && (new_ptr.addr() as Int) % (align_of::<T>() as Int) == 0
            && !new_ptr.is_null(),
        TryReallocArray::Oom { old_ptr, old_cells } => old_ptr == ptr
            && old_cells.base() == cells.base()
            && old_cells.count() == old_cap
            && !old_cells.is_frozen()
            && old_cells.init_prefix(init_len)
            && (forall j in 0usize..init_len { old_cells.value(j) == cells.value(j) }),
    }
{
    if new_cap == old_cap && !ptr.is_null() && ((ptr.addr() % align_of::<T>()) == 0usize) {
        return TryReallocArray::Ok { ptr, ghost cells };
    }
    match try_alloc_array::<T>(new_cap) {
        TryAllocArray::Ok { ptr: new_ptr, ghost cells: mut new_cells } => {
            let ghost mut old_cells = cells;
            move_nonoverlapping(ptr, ghost &mut old_cells, new_ptr, ghost &mut new_cells, init_len);
            dealloc_array(ptr, ghost old_cells, old_cap);
            TryReallocArray::Ok { ptr: new_ptr, ghost cells: new_cells }
        }
        TryAllocArray::Oom => TryReallocArray::Oom { old_ptr: ptr, ghost old_cells: cells },
    }
}

/// Allocates a single uninitialized typed cell of `T`, returning `(ptr, ghost cell)` (`Box::new`).
pub fn alloc_cell<T>() -> (ptr: *mut T, ghost cell: PointsTo<T>) with Alloc
    ensures cell.addr() == ptr.addr() && !cell.is_init()
    ensures (ptr.addr() as Int) % (align_of::<T>() as Int) == 0
    ensures !ptr.is_null()
{
    let sz = size_of::<T>();
    if sz == 0usize {
        let p = dangling_mut::<T>();
        let ghost tok = PointsToBytes::empty(p.addr());
        (p, ghost bytes_into_cell::<T>(tok))
    } else {
        let (raw_ptr, ghost tok) = Alloc::alloc_bytes(sz, align_of::<T>());
        (raw_ptr.cast::<T>(), ghost bytes_into_cell::<T>(tok))
    }
}

/// Fallible single-cell allocation returning `TryAllocCell::Oom` when the allocator refuses.
pub fn try_alloc_cell<T>() -> (res: TryAllocCell<T>) with Alloc
    ensures match res {
        TryAllocCell::Ok { ptr, cell } => cell.addr() == ptr.addr()
            && !cell.is_init()
            && (ptr.addr() as Int) % (align_of::<T>() as Int) == 0
            && !ptr.is_null(),
        TryAllocCell::Oom => size_of::<T>() > 0usize,
    }
{
    let sz = size_of::<T>();
    if sz == 0usize {
        let p = dangling_mut::<T>();
        let ghost tok = PointsToBytes::empty(p.addr());
        TryAllocCell::Ok { ptr: p, ghost cell: bytes_into_cell::<T>(tok) }
    } else {
        match Alloc::try_alloc_bytes(sz, align_of::<T>()) {
            TryAllocBytes::Ok { ptr: raw_ptr, ghost tok } => TryAllocCell::Ok {
                ptr: raw_ptr.cast::<T>(),
                ghost cell: bytes_into_cell::<T>(tok),
            },
            TryAllocBytes::Oom => TryAllocCell::Oom,
        }
    }
}

/// Deallocates a single uninitialized typed cell `(ptr, ghost cell)` (`Box::drop`, `Box::into_inner`).
pub fn dealloc_cell<T>(ptr: *mut T, ghost cell: PointsTo<T>) with Alloc
    requires cell.addr() == ptr.addr() && !cell.is_init()
{
    let sz = size_of::<T>();
    let ghost tok = cell_into_bytes::<T>(cell);
    if sz == 0usize {
        ghost retire_empty_bytes(tok);
    } else {
        Alloc::dealloc_bytes(ptr.cast::<u8>(), ghost tok, sz, align_of::<T>());
    }
}

// ---- `mmap` / `munmap` syscall bindings & static `Alloc` handler ------------------------------------

/// Anonymous read/write page mapping bound to `tcb/spec/abi/syscall`'s pinned `mmap` contract.
///
/// Strictly weakens `pinned_syscall(SyscallKey::Mmap)`: `addr == 0`, `len > 0`, `PROT_EXEC` clear;
/// every non-error return carries a page-aligned fresh `PointsToBytes` token.
#[syscall("mmap")]
fn sys_mmap_anon(
    addr: u64,
    len: u64,
    prot: u64,
    flags: u64,
    fd: u64,
    offset: u64,
) -> (ret: u64, ghost tok: PointsToBytes) with World
    requires addr == 0u64 && len > 0u64 && ((len & 0xfffu64) == 0u64) && ((prot & 4u64) == 0u64)
    ensures ret < SYSCALL_ERR_MIN ==> (
        ((ret & 0xfffu64) == 0u64)
            && tok.base() == (ret as usize)
            && tok.size() == (len as usize)
            && (tok.size() % PAGE_SIZE) == 0usize
            && (ret as Nat) + (tok.size() as Nat) <= (usize::MAX as Nat) + 1
    )
    ensures ret >= SYSCALL_ERR_MIN ==> tok.size() == 0usize;

/// Unmaps a page-aligned region bound to `tcb/spec/abi/syscall`'s pinned `munmap` contract,
/// consuming its linear `PointsToBytes` token.
#[syscall("munmap")]
fn sys_munmap_raw(addr: u64, ghost tok: PointsToBytes, len: u64) -> (ret: u64) with World
    requires ((addr & 0xfffu64) == 0u64) && len > 0u64
    requires tok.base() == (addr as usize) && (tok.size() as Nat) >= (len as Nat)
    ensures ret == 0u64 || ret >= SYSCALL_ERR_MIN;

/// Rounds `size` up to the nearest multiple of `PAGE_SIZE` (`4096`).
pub open(pub) fn align_up_page(size: usize) -> (aligned: usize)
    requires (size as Int) <= (isize::MAX as Int)
    ensures (size as Int) <= (aligned as Int) && (aligned % PAGE_SIZE) == 0usize
    ensures (aligned as Int) < (size as Int) + (PAGE_SIZE as Int)
{
    if size == 0usize {
        0usize
    } else {
        let rem = size % PAGE_SIZE;
        if rem == 0usize { size } else { size + (PAGE_SIZE - rem) }
    }
}

/// Fallible `mmap`-backed byte allocator operation; refuses a `size` above `isize::MAX`.
pub(crate) fn mmap_try_alloc_bytes(size: usize, align: usize) -> (res: TryAllocBytes) with World
    requires is_valid_align(align)
    ensures match res {
        TryAllocBytes::Ok { ptr, tok } => valid_alloc_layout(size, align)
            && tok.base() == ptr.addr()
            && tok.size() == size
            && (ptr.addr() as Int) % (align as Int) == 0
            && (size > 0usize ==> !ptr.is_null()),
        TryAllocBytes::Oom => size > 0usize,
    }
{
    if size == 0usize {
        let p = null_mut::<u8>().add(align);
        return TryAllocBytes::Ok { ptr: p, ghost tok: PointsToBytes::empty(p.addr()) };
    }
    if size > isize::MAX.cast_unsigned() {
        return TryAllocBytes::Oom;
    }
    if align <= PAGE_SIZE {
        let mapped_len = align_up_page(size);
        let (ret, ghost raw_tok) = sys_mmap_anon(
            0u64,
            mapped_len as u64,
            PROT_READ_WRITE,
            MAP_PRIVATE_ANON,
            u64::MAX,
            0u64,
        );
        if ret >= SYSCALL_ERR_MIN {
            ghost retire_empty_bytes(raw_tok);
            return TryAllocBytes::Oom;
        }
        if ret == 0u64 {
            let _ = sys_munmap_raw(0u64, ghost raw_tok, mapped_len as u64);
            return TryAllocBytes::Oom;
        }
        let ptr = null_mut::<u8>().add(ret as usize);
        let ghost (user_tok, slack_tok) = raw_tok.split(size);
        ghost retire_slack_bytes(slack_tok);
        TryAllocBytes::Ok { ptr, ghost tok: user_tok }
    } else {
        let max_bytes: usize = isize::MAX.cast_unsigned();
        if align > max_bytes || size > (max_bytes - align) {
            return TryAllocBytes::Oom;
        }
        let over_len = align_up_page(size + align);
        let (ret, ghost raw_tok) = sys_mmap_anon(
            0u64,
            over_len as u64,
            PROT_READ_WRITE,
            MAP_PRIVATE_ANON,
            u64::MAX,
            0u64,
        );
        if ret >= SYSCALL_ERR_MIN {
            ghost retire_empty_bytes(raw_tok);
            return TryAllocBytes::Oom;
        }
        if ret == 0u64 {
            let _ = sys_munmap_raw(0u64, ghost raw_tok, over_len as u64);
            return TryAllocBytes::Oom;
        }
        let base_addr = ret as usize;
        let rem = base_addr & (align - 1usize);
        let lead = if rem == 0usize { 0usize } else { align - rem };
        let ghost (lead_tok, after_lead) = raw_tok.split(lead);
        if lead > 0usize {
            let _ = sys_munmap_raw(base_addr as u64, ghost lead_tok, lead as u64);
        } else {
            ghost retire_empty_bytes(lead_tok);
        }
        let ghost (user_tok, tail_tok) = after_lead.split(size);
        let user_pages = align_up_page(size);
        let slack = user_pages - size;
        let ghost (slack_tok, extra_pages_tok) = tail_tok.split(slack);
        ghost retire_slack_bytes(slack_tok);
        let extra_len = over_len - (lead + user_pages);
        if extra_len > 0usize {
            let extra_addr = base_addr + lead + user_pages;
            let _ = sys_munmap_raw(extra_addr as u64, ghost extra_pages_tok, extra_len as u64);
        } else {
            ghost retire_empty_bytes(extra_pages_tok);
        }
        let aligned_ptr = null_mut::<u8>().add(base_addr + lead);
        TryAllocBytes::Ok { ptr: aligned_ptr, ghost tok: user_tok }
    }
}

/// Infallible `mmap`-backed byte allocator operation; calls `exit_oom()` on refused `mmap`, which
/// includes every `size` above `isize::MAX`.
pub(crate) fn mmap_alloc_bytes(size: usize, align: usize) -> (ptr: *mut u8, ghost tok: PointsToBytes) with World
    requires is_valid_align(align)
    ensures valid_alloc_layout(size, align)
    ensures tok.base() == ptr.addr() && tok.size() == size
    ensures (ptr.addr() as Int) % (align as Int) == 0
    ensures size > 0usize ==> !ptr.is_null()
{
    match mmap_try_alloc_bytes(size, align) {
        TryAllocBytes::Ok { ptr, ghost tok } => (ptr, ghost tok),
        TryAllocBytes::Oom => exit_oom(),
    }
}

/// `munmap`-backed deallocator operation consuming `tok`.
pub(crate) fn mmap_dealloc_bytes(ptr: *mut u8, ghost tok: PointsToBytes, size: usize, align: usize) with World
    requires valid_alloc_layout(size, align)
    requires tok.base() == ptr.addr() && tok.size() == size
    requires (ptr.addr() as Int) % (align as Int) == 0
{
    if size == 0usize {
        ghost retire_empty_bytes(tok);
        return;
    }
    let addr = ptr.addr();
    if (addr & 0xfffusize) == 0usize {
        let _ = sys_munmap_raw(addr as u64, ghost tok, size as u64);
    } else {
        ghost retire_unmapped_bytes(tok);
    }
}

/// `mmap`-backed reallocation operation; calls `exit_oom()` if growing fails.
pub(crate) fn mmap_realloc_bytes(
    ptr: *mut u8,
    ghost tok: PointsToBytes,
    old_size: usize,
    new_size: usize,
    align: usize,
) -> (new_ptr: *mut u8, ghost new_tok: PointsToBytes) with World
    requires valid_alloc_layout(old_size, align) && valid_alloc_layout(new_size, align)
    requires tok.base() == ptr.addr() && tok.size() == old_size
    requires (ptr.addr() as Int) % (align as Int) == 0
    ensures new_tok.base() == new_ptr.addr() && new_tok.size() == new_size
    ensures (new_ptr.addr() as Int) % (align as Int) == 0
    ensures new_size > 0usize ==> !new_ptr.is_null()
    ensures forall i in 0usize..(if old_size <= new_size { old_size } else { new_size }) {
        new_tok.is_init(i) == tok.is_init(i)
            && (tok.is_init(i) ==> (new_tok.byte(i) == tok.byte(i)))
    }
{
    if old_size == new_size && (new_size == 0usize || !ptr.is_null()) {
        return (ptr, ghost tok);
    }
    let (new_ptr, ghost new_tok) = mmap_alloc_bytes(new_size, align);
    let copy_len = if old_size <= new_size { old_size } else { new_size };
    if copy_len == 0usize {
        mmap_dealloc_bytes(ptr, ghost tok, old_size, align);
        return (new_ptr, ghost new_tok);
    }
    let ghost (old_cells, old_init) = bytes_as_u8_cells(tok);
    let ghost mut new_cells = bytes_into_array::<u8>(new_tok, new_size);
    for i in 0usize..copy_len
        invariant old_cells.base() == ptr.addr() && old_cells.count() == old_size && !old_cells.is_frozen()
        invariant new_cells.base() == new_ptr.addr() && new_cells.count() == new_size && !new_cells.is_frozen()
        invariant forall j in 0usize..old_size { old_cells.is_init(j) }
        invariant new_cells.init_prefix(i)
        invariant forall j in 0usize..i { new_cells.value(j) == old_cells.value(j) }
    {
        let b = ptr.cast_const().read_at(ghost &old_cells, i);
        new_ptr.write_at(ghost &mut new_cells, i, b);
    }
    let ghost tok_back = u8_cells_as_bytes(old_cells, old_init);
    let ghost new_tok_back = u8_cells_as_bytes(new_cells, |j: usize| j < copy_len && old_init(j));
    mmap_dealloc_bytes(ptr, ghost tok_back, old_size, align);
    (new_ptr, ghost new_tok_back)
}

/// Runs `body` under `std`'s default `mmap`-backed static `Alloc` handler.
///
/// Installed around `main` by `std::os::rt::_start` (`#[ffi("_start")]`). Refused `mmap` calls on
/// `Alloc::alloc_bytes` and `Alloc::realloc_bytes` exit deterministically through `exit_oom()`.
pub fn run_with_mmap_alloc<R, effect E, F: FnOnce() -> R with Alloc + E>(
    body: F,
) -> (r: R) with World + E
    requires body.requires()
{
    handle body() with {
        Alloc::alloc_bytes(size, align) => {
            let (p, ghost t) = mmap_alloc_bytes(size, align);
            resume (p, ghost t)
        }
        Alloc::try_alloc_bytes(size, align) => {
            let res = mmap_try_alloc_bytes(size, align);
            resume res
        }
        Alloc::dealloc_bytes(ptr, tok, size, align) => {
            mmap_dealloc_bytes(ptr, ghost tok, size, align);
            resume
        }
        Alloc::realloc_bytes(ptr, tok, old_size, new_size, align) => {
            let (np, ghost nt) = mmap_realloc_bytes(ptr, ghost tok, old_size, new_size, align);
            resume (np, ghost nt)
        }
    }
}

// ---- Allocator specification laws -------------------------------------------------------------------

/// `spans_disjoint` is symmetric.
pub law spans_disjoint_symm(a: AllocSpan, b: AllocSpan)
    ensures spans_disjoint(a, b) == spans_disjoint(b, a)
    by crush([spans_disjoint]);

/// Every zero-sized span is disjoint from every other span.
#[simp]
pub law spans_disjoint_zero(a: AllocSpan, b: AllocSpan)
    requires a.size == 0usize
    ensures spans_disjoint(a, b)
    by simp([spans_disjoint]);

/// The empty allocator trace has no live spans.
#[simp]
pub law live_spans_empty()
    ensures live_spans(Seq::empty()) == Seq::empty()
    by simp([live_spans]);

/// Every non-wrapping span is fresh over an empty allocator trace.
#[simp]
pub law fresh_over_empty_trace(span: AllocSpan)
    requires (span.base as Nat) + (span.size as Nat) <= (usize::MAX as Nat) + 1
    ensures fresh_over_trace(span, Seq::empty())
    by crush([fresh_over_trace, live_spans_empty]);

/// `align_up_page(0)` equals `0`.
#[simp]
pub law align_up_page_zero()
    ensures align_up_page(0usize) == 0usize
    by simp([align_up_page]);

/// `align_up_page(size)` is always a multiple of `PAGE_SIZE` and at least `size`.
pub law align_up_page_spec(size: usize)
    requires (size as Int) <= (isize::MAX as Int)
    ensures (size as Int) <= (align_up_page(size) as Int)
    ensures (align_up_page(size) % PAGE_SIZE) == 0usize
{
    by crush([align_up_page])
}

/// Every type's `(0, align_of::<T>())` layout is valid for `Alloc`.
#[simp]
pub law valid_array_layout_zero<T>()
    ensures valid_array_layout::<T>(0usize)
    by crush([valid_array_layout]);

/// Zero-capacity `alloc_array` returns a non-null pointer with `0` slots for every `Alloc` handler.
pub law alloc_array_zero_count<T>() with Alloc
    ensures {
        let (p, cells) = alloc_array::<T>(0usize);
        !p.is_null() && cells.base() == p.addr() && cells.count() == 0usize && !cells.is_frozen()
    }
    by crush([alloc_array::body]);
