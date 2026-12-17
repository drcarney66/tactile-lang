//! bring-up growable vector `Vec<T>` and dense index arena (`seeds/bringup/std/vec.tl`).
//!
//! Written strictly in the bring-up subset:
//! - zero `#[derive]`, zero `comptime`, zero effect rows;
//! - provides the runtime `Vec<T>` container plus endian-encoding helpers and `ArenaSlab<T>`
//!   used by `compiler/front`, `compiler/elab`, and the `--no-certify` backend producer path.

use crate::core::{
    Copy, Eq, Option, View, align_up_usize, trunc_u16_to_u8, trunc_u32_to_u8,
    trunc_u64_to_u8,
};

// ---- Primitive Growable Array (`Vec<T>`) ------------------------------------------------------------

/// Heap-backed growable contiguous array for bring-up crates.
#[prim("Vec")]
pub struct Vec<T>;

impl<T> Vec<T> {
    /// Creates an empty `Vec<T>`.
    #[prim("Vec.new")]
    pub fn new() -> Vec<T>;

    /// Creates an empty `Vec<T>` with preallocated capacity for at least `cap` elements.
    #[prim("Vec.withCapacity")]
    pub fn with_capacity(cap: usize) -> Vec<T>;

    /// Current element count.
    #[prim("Vec.len")]
    pub fn len(&self) -> usize;

    /// Current allocated capacity in elements.
    #[prim("Vec.capacity")]
    pub fn capacity(&self) -> usize;

    /// Returns `true` iff `self.len() == 0usize`.
    pub fn is_empty(&self) -> bool {
        self.len() == 0usize
    }

    /// Appends `val` to the end of `self`.
    #[prim("Vec.push")]
    pub fn push(&mut self, val: T)
        where T: Copy;

    /// Removes and returns the last element, or `Option::None` if empty.
    #[prim("Vec.pop")]
    pub fn pop(&mut self) -> Option<T>
        where T: Copy;

    /// Reads element `idx`, returning `fallback` when `idx >= self.len()`.
    #[prim("Vec.getOr")]
    pub fn get_or(&self, idx: usize, fallback: T) -> T
        where T: Copy;

    /// Overwrites element `idx` in place (`idx < self.len()`).
    #[prim("Vec.set")]
    pub fn set(&mut self, idx: usize, val: T)
        where T: Copy
        requires idx < self.len();

    /// Resets length to `0` while keeping allocated storage.
    #[prim("Vec.clear")]
    pub fn clear(&mut self);

    /// Shortens `self` to at most `new_len` elements.
    #[prim("Vec.truncate")]
    pub fn truncate(&mut self, new_len: usize);

    /// Reserves capacity for at least `additional` further elements.
    #[prim("Vec.reserve")]
    pub fn reserve(&mut self, additional: usize);

    /// Borrows the live prefix as a read-only `View<T>`.
    #[prim("Vec.asView")]
    pub fn as_view(&self) -> View<T>;

    /// Checked element lookup returning `Option::Some(elem)` iff `idx < self.len()`.
    pub fn get(&self, idx: usize, fallback: T) -> Option<T>
        where T: Copy
    {
        if idx < self.len() {
            Option::Some(self.get_or(idx, fallback))
        } else {
            Option::None
        }
    }

    /// Returns the first element if non-empty.
    pub fn first(&self, fallback: T) -> Option<T>
        where T: Copy
    {
        self.get(0usize, fallback)
    }

    /// Returns the last element if non-empty.
    pub fn last(&self, fallback: T) -> Option<T>
        where T: Copy
    {
        let n: usize = self.len();
        if n == 0usize {
            Option::None
        } else {
            Option::Some(self.get_or(n - 1usize, fallback))
        }
    }

    /// Swaps elements at indices `i` and `j`.
    pub fn swap(&mut self, i: usize, j: usize, fallback: T)
        where T: Copy
        requires i < self.len() && j < self.len()
    {
        if i != j {
            let a: T = self.get_or(i, fallback);
            let b: T = self.get_or(j, fallback);
            self.set(i, b);
            self.set(j, a);
        }
    }

    /// Appends every element of `src` to `self`.
    pub fn extend_view(&mut self, src: View<T>, fallback: T)
        where T: Copy
    {
        let n: usize = src.len();
        self.reserve(n);
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            self.push(src.get_or(i, fallback));
            i = i + 1usize;
        }
    }

    /// Appends `count` copies of `val` to `self`.
    pub fn push_repeat(&mut self, val: T, count: usize)
        where T: Copy
    {
        self.reserve(count);
        let mut i: usize = 0usize;
        while i < count
            invariant i <= count
            decreases count - i
        {
            self.push(val);
            i = i + 1usize;
        }
    }
}

/// Deep-copies a `Vec<T>` of `Copy` elements.
pub fn vec_clone<T: Copy>(src: &Vec<T>, fallback: T) -> Vec<T> {
    let n: usize = src.len();
    let mut out: Vec<T> = Vec::with_capacity(n);
    out.extend_view(src.as_view(), fallback);
    out
}

/// Element-wise equality over two `Vec<T>` buffers.
pub fn vec_eq<T: Copy + Eq>(a: &Vec<T>, b: &Vec<T>, fallback: T) -> bool {
    let n: usize = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        decreases n - i
    {
        let va: T = a.get_or(i, fallback);
        let vb: T = b.get_or(i, fallback);
        if !va.eq(&vb) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

// ---- Byte-Vector Encoding Helpers (ELF / Mach-O / IR Serialization) ---------------------------------

/// Copies a `View<u8>` into a freshly allocated `Vec<u8>`.
pub fn vec_u8_from_view(src: View<u8>) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::with_capacity(src.len());
    out.extend_view(src, 0u8);
    out
}

/// Appends `v: u16` in little-endian byte order to `out`.
pub fn vec_u8_push_u16_le(out: &mut Vec<u8>, v: u16) {
    out.push(trunc_u16_to_u8(v & 0xffu16));
    out.push(trunc_u16_to_u8((v >> 8u32) & 0xffu16));
}

/// Appends `v: u32` in little-endian byte order to `out`.
pub fn vec_u8_push_u32_le(out: &mut Vec<u8>, v: u32) {
    out.push(trunc_u32_to_u8(v & 0xffu32));
    out.push(trunc_u32_to_u8((v >> 8u32) & 0xffu32));
    out.push(trunc_u32_to_u8((v >> 16u32) & 0xffu32));
    out.push(trunc_u32_to_u8((v >> 24u32) & 0xffu32));
}

/// Appends `v: u64` in little-endian byte order to `out`.
pub fn vec_u8_push_u64_le(out: &mut Vec<u8>, v: u64) {
    out.push(trunc_u64_to_u8(v & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 8u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 16u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 24u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 32u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 40u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 48u32) & 0xffu64));
    out.push(trunc_u64_to_u8((v >> 56u32) & 0xffu64));
}

/// Appends `count` zero bytes to `out`.
pub fn vec_u8_push_zeros(out: &mut Vec<u8>, count: usize) {
    out.push_repeat(0u8, count);
}

/// Pads `out` with zero bytes until `out.len()` is a multiple of `align` (`align > 0`).
pub fn vec_u8_pad_align(out: &mut Vec<u8>, align: usize)
    requires align > 0usize
{
    let cur: usize = out.len();
    let target: usize = align_up_usize(cur, align);
    if target > cur {
        vec_u8_push_zeros(out, target - cur);
    }
}

// ---- Dense Index-Addressed Arena (`ArenaSlab<T>`) ---------------------------------------------------

/// Simple append-only dense index slab for AST, HIR, and IR nodes in bring-up crates.
pub struct ArenaSlab<T> {
    /// Backing contiguous node storage.
    pub items: Vec<T>,
}

impl<T: Copy> ArenaSlab<T> {
    /// Creates an empty arena slab.
    pub fn new() -> ArenaSlab<T> {
        ArenaSlab { items: Vec::new() }
    }

    /// Creates an arena slab with preallocated capacity `cap`.
    pub fn with_capacity(cap: usize) -> ArenaSlab<T> {
        ArenaSlab { items: Vec::with_capacity(cap) }
    }

    /// Number of allocated entries.
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` iff no entries have been allocated.
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Allocates `val`, returning its dense zero-based index.
    pub fn alloc(&mut self, val: T) -> usize {
        let idx: usize = self.items.len();
        self.items.push(val);
        idx
    }

    /// Reads entry `idx`, returning `fallback` when out of bounds.
    pub fn get_or(&self, idx: usize, fallback: T) -> T {
        self.items.get_or(idx, fallback)
    }

    /// Overwrites entry `idx` in place.
    pub fn set(&mut self, idx: usize, val: T)
        requires idx < self.items.len()
    {
        self.items.set(idx, val);
    }
}
