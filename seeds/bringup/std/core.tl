//! bring-up core primitives, algebraic traits, slices, hashing, and byte utilities
//! (`seeds/bringup/std/core.tl`).
//!
//! Written strictly in the bring-up subset:
//! - zero `#[derive]`, zero `comptime`, zero effect rows, zero `extern fn`;
//! - loadable as an ordinary crate;
//! - sufficient to compile `compiler/front`, `compiler/elab`, and the `--no-certify` producer
//!   path to the stage-2 == stage-3 native fixed point before `std`, `term`, or `store` exist.

// ---- Fundamental Traits (manual impls only; no `#[derive]` in the bring-up subset) -------------------------------

/// Value-duplication marker capability; types without `Copy` follow move semantics.
pub trait Copy {}

/// Explicit value duplication for owned containers (`Vec`, `HashMap`, `ByteBuf`).
pub trait Clone {
    /// Returns a duplicate of `self`.
    fn clone(&self) -> Self;
}

/// Structural equality test.
pub trait Eq {
    /// Returns `true` iff `self` equals `other`.
    fn eq(&self, other: &Self) -> bool;
}

/// Three-way total ordering result.
pub enum Ordering {
    /// Left operand is strictly less than right operand.
    Less,
    /// Operands are equal.
    Equal,
    /// Left operand is strictly greater than right operand.
    Greater,
}

impl Copy for Ordering {}

impl Clone for Ordering {
    fn clone(&self) -> Ordering {
        match *self {
            Ordering::Less => Ordering::Less,
            Ordering::Equal => Ordering::Equal,
            Ordering::Greater => Ordering::Greater,
        }
    }
}

impl Eq for Ordering {
    fn eq(&self, other: &Ordering) -> bool {
        match (*self, *other) {
            (Ordering::Less, Ordering::Less) => true,
            (Ordering::Equal, Ordering::Equal) => true,
            (Ordering::Greater, Ordering::Greater) => true,
            _ => false,
        }
    }
}

impl Ordering {
    /// Returns `true` iff `self` is `Ordering::Less`.
    pub fn is_lt(self) -> bool {
        match self {
            Ordering::Less => true,
            _ => false,
        }
    }

    /// Returns `true` iff `self` is `Ordering::Equal`.
    pub fn is_eq(self) -> bool {
        match self {
            Ordering::Equal => true,
            _ => false,
        }
    }

    /// Returns `true` iff `self` is `Ordering::Greater`.
    pub fn is_gt(self) -> bool {
        match self {
            Ordering::Greater => true,
            _ => false,
        }
    }

    /// Reverses `Less` and `Greater`, leaving `Equal` unchanged.
    pub fn reverse(self) -> Ordering {
        match self {
            Ordering::Less => Ordering::Greater,
            Ordering::Equal => Ordering::Equal,
            Ordering::Greater => Ordering::Less,
        }
    }

    /// Lexicographic chaining: returns `self` unless `Equal`, in which case returns `other`.
    pub fn then(self, other: Ordering) -> Ordering {
        match self {
            Ordering::Equal => other,
            _ => self,
        }
    }
}

/// Total ordering trait.
pub trait Ord: Eq {
    /// Compares `self` against `other`.
    fn cmp(&self, other: &Self) -> Ordering;
}

/// Default zero/empty value construction.
pub trait Default {
    /// Returns the default value of `Self`.
    fn default() -> Self;
}

/// Incremental 64-bit deterministic hash state (`Fnv1a64` in the bring-up subset).
pub trait Hasher {
    /// Absorbs one byte into the hash state.
    fn write_u8(&mut self, b: u8);
    /// Absorbs a 32-bit unsigned integer into the hash state.
    fn write_u32(&mut self, v: u32);
    /// Absorbs a 64-bit unsigned integer into the hash state.
    fn write_u64(&mut self, v: u64);
    /// Absorbs a `usize` value into the hash state.
    fn write_usize(&mut self, v: usize);
    /// Returns the finalized 64-bit hash digest.
    fn finish(&self) -> u64;
}

/// Deterministic key hashing for open-addressing tables (`map.tl`).
pub trait Hash {
    /// Feeds `self` into `state`.
    fn hash<H: Hasher>(&self, state: &mut H);
}

// ---- Optional and Fallible Value Containers ---------------------------------------------------------

/// Optional value (`None` or `Some(T)`).
pub enum Option<T> {
    /// Absent value.
    None,
    /// Present value `T`.
    Some(T),
}

impl<T: Copy> Copy for Option<T> {}

impl<T: Clone> Clone for Option<T> {
    fn clone(&self) -> Option<T> {
        match self {
            Option::None => Option::None,
            Option::Some(v) => Option::Some(v.clone()),
        }
    }
}

impl<T: Eq> Eq for Option<T> {
    fn eq(&self, other: &Option<T>) -> bool {
        match (self, other) {
            (Option::None, Option::None) => true,
            (Option::Some(a), Option::Some(b)) => a.eq(b),
            _ => false,
        }
    }
}

impl<T> Option<T> {
    /// Returns `true` iff `self` is `Option::Some(_)`.
    pub fn is_some(&self) -> bool {
        match self {
            Option::Some(_) => true,
            Option::None => false,
        }
    }

    /// Returns `true` iff `self` is `Option::None`.
    pub fn is_none(&self) -> bool {
        match self {
            Option::None => true,
            Option::Some(_) => false,
        }
    }

    /// Returns the contained value or `fallback` when `None`.
    pub fn unwrap_or(self, fallback: T) -> T {
        match self {
            Option::Some(v) => v,
            Option::None => fallback,
        }
    }
}

/// Fallible result (`Ok(T)` or `Err(E)`).
pub enum Result<T, E> {
    /// Success payload.
    Ok(T),
    /// Error payload.
    Err(E),
}

impl<T: Copy, E: Copy> Copy for Result<T, E> {}

impl<T: Clone, E: Clone> Clone for Result<T, E> {
    fn clone(&self) -> Result<T, E> {
        match self {
            Result::Ok(v) => Result::Ok(v.clone()),
            Result::Err(e) => Result::Err(e.clone()),
        }
    }
}

impl<T: Eq, E: Eq> Eq for Result<T, E> {
    fn eq(&self, other: &Result<T, E>) -> bool {
        match (self, other) {
            (Result::Ok(a), Result::Ok(b)) => a.eq(b),
            (Result::Err(a), Result::Err(b)) => a.eq(b),
            _ => false,
        }
    }
}

impl<T, E> Result<T, E> {
    /// Returns `true` iff `self` is `Result::Ok(_)`.
    pub fn is_ok(&self) -> bool {
        match self {
            Result::Ok(_) => true,
            Result::Err(_) => false,
        }
    }

    /// Returns `true` iff `self` is `Result::Err(_)`.
    pub fn is_err(&self) -> bool {
        match self {
            Result::Err(_) => true,
            Result::Ok(_) => false,
        }
    }

    /// Returns the `Ok` value or `fallback` on `Err`.
    pub fn unwrap_or(self, fallback: T) -> T {
        match self {
            Result::Ok(v) => v,
            Result::Err(_) => fallback,
        }
    }
}

// ---- Primitive Impls for Machine Scalars ------------------------------------------------------------

impl Copy for bool {}
impl Copy for u8 {}
impl Copy for u16 {}
impl Copy for u32 {}
impl Copy for u64 {}
impl Copy for usize {}
impl Copy for i32 {}
impl Copy for i64 {}

impl Clone for bool {
    fn clone(&self) -> bool { *self }
}
impl Clone for u8 {
    fn clone(&self) -> u8 { *self }
}
impl Clone for u16 {
    fn clone(&self) -> u16 { *self }
}
impl Clone for u32 {
    fn clone(&self) -> u32 { *self }
}
impl Clone for u64 {
    fn clone(&self) -> u64 { *self }
}
impl Clone for usize {
    fn clone(&self) -> usize { *self }
}
impl Clone for i32 {
    fn clone(&self) -> i32 { *self }
}
impl Clone for i64 {
    fn clone(&self) -> i64 { *self }
}

impl Eq for bool {
    fn eq(&self, other: &bool) -> bool { *self == *other }
}
impl Eq for u8 {
    fn eq(&self, other: &u8) -> bool { *self == *other }
}
impl Eq for u16 {
    fn eq(&self, other: &u16) -> bool { *self == *other }
}
impl Eq for u32 {
    fn eq(&self, other: &u32) -> bool { *self == *other }
}
impl Eq for u64 {
    fn eq(&self, other: &u64) -> bool { *self == *other }
}
impl Eq for usize {
    fn eq(&self, other: &usize) -> bool { *self == *other }
}
impl Eq for i32 {
    fn eq(&self, other: &i32) -> bool { *self == *other }
}
impl Eq for i64 {
    fn eq(&self, other: &i64) -> bool { *self == *other }
}

impl Ord for u8 {
    fn cmp(&self, other: &u8) -> Ordering {
        if *self < *other { Ordering::Less } else if *self > *other { Ordering::Greater } else { Ordering::Equal }
    }
}
impl Ord for u32 {
    fn cmp(&self, other: &u32) -> Ordering {
        if *self < *other { Ordering::Less } else if *self > *other { Ordering::Greater } else { Ordering::Equal }
    }
}
impl Ord for u64 {
    fn cmp(&self, other: &u64) -> Ordering {
        if *self < *other { Ordering::Less } else if *self > *other { Ordering::Greater } else { Ordering::Equal }
    }
}
impl Ord for usize {
    fn cmp(&self, other: &usize) -> Ordering {
        if *self < *other { Ordering::Less } else if *self > *other { Ordering::Greater } else { Ordering::Equal }
    }
}

impl Hash for u8 {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_u8(*self); }
}
impl Hash for u32 {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_u32(*self); }
}
impl Hash for u64 {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_u64(*self); }
}
impl Hash for usize {
    fn hash<H: Hasher>(&self, state: &mut H) { state.write_usize(*self); }
}

// ---- Safe Explicit Truncation Primitives (no narrowing `as` in the bring-up subset) ------------------------------

/// Truncates `x: u64` modulo 2^8 to `u8`.
#[prim("u64.wrap_to_u8")]
pub fn trunc_u64_to_u8(x: u64) -> u8;

/// Truncates `x: u32` modulo 2^8 to `u8`.
#[prim("u32.wrap_to_u8")]
pub fn trunc_u32_to_u8(x: u32) -> u8;

/// Truncates `x: u16` modulo 2^8 to `u8`.
#[prim("u16.wrap_to_u8")]
pub fn trunc_u16_to_u8(x: u16) -> u8;

/// Truncates `x: u64` modulo 2^32 to `u32`.
#[prim("u64.wrap_to_u32")]
pub fn trunc_u64_to_u32(x: u64) -> u32;

/// Truncates `x: usize` modulo 2^8 to `u8`.
#[prim("u64.wrap_to_u8")]
pub fn trunc_usize_to_u8(x: usize) -> u8;

/// Truncates `x: usize` modulo 2^32 to `u32`.
#[prim("u64.wrap_to_u32")]
pub fn trunc_usize_to_u32(x: usize) -> u32;

/// Converts `x: u64` to `usize` (64-bit hosts: `aarch64-macos`, `x86_64-linux`, `aarch64-linux`).
#[prim("u64.wrap_to_u64")]
pub fn u64_to_usize(x: u64) -> usize;

/// Converts `x: usize` to `u64`.
#[prim("u64.wrap_to_u64")]
pub fn usize_to_u64(x: usize) -> u64;

/// Wrapping 64-bit multiplication used by FNV-1a hashing.
#[prim("u64.wrapping_mul")]
pub fn wrapping_mul_u64(a: u64, b: u64) -> u64;

/// Wrapping 64-bit addition used by table indexing and hash mixing.
#[prim("u64.wrapping_add")]
pub fn wrapping_add_u64(a: u64, b: u64) -> u64;

// ---- Primitive Immutable Contiguous View (`View<T>`) ------------------------------------------------

/// Contiguous read-only slice handle (`(ptr, len)`).
#[prim("View")]
pub struct View<T>;

impl<T> Copy for View<T> {}

impl<T> View<T> {
    /// Empty view of length `0`.
    #[prim("View.empty")]
    pub fn empty() -> View<T>;

    /// Constructs a view over a fixed-size array literal (or byte string literal).
    #[prim("View.fromArray")]
    pub fn of<const N: usize>(arr: [T; N]) -> View<T>;

    /// Number of elements in `self`.
    #[prim("View.len")]
    pub fn len(self) -> usize;

    /// Returns `true` iff `self.len() == 0usize`.
    pub fn is_empty(self) -> bool {
        self.len() == 0usize
    }

    /// Reads element at `idx`, returning `fallback` when `idx >= self.len()`.
    #[prim("View.getOr")]
    pub fn get_or(self, idx: usize, fallback: T) -> T
        where T: Copy;

    /// Returns sub-view `[lo, hi)` when `lo <= hi && hi <= self.len()`.
    #[prim("View.subview")]
    pub fn subview(self, lo: usize, hi: usize) -> View<T>
        requires lo <= hi && hi <= self.len();
}

// ---- Source Spans and Half-Open Ranges --------------------------------------------------------------

/// Byte offset span `[lo, hi)` within a source buffer.
pub struct Span {
    /// Start byte offset (inclusive).
    pub lo: usize,
    /// End byte offset (exclusive).
    pub hi: usize,
}

impl Copy for Span {}

impl Clone for Span {
    fn clone(&self) -> Span {
        Span { lo: self.lo, hi: self.hi }
    }
}

impl Eq for Span {
    fn eq(&self, other: &Span) -> bool {
        (self.lo == other.lo) && (self.hi == other.hi)
    }
}

impl Span {
    /// Constructs a span `[lo, hi)` with `lo <= hi`.
    pub fn new(lo: usize, hi: usize) -> (s: Span)
        requires lo <= hi
        ensures s.lo == lo && s.hi == hi
    {
        Span { lo: lo, hi: hi }
    }

    /// Constructs an empty zero-width span at byte offset `pos`.
    pub fn empty_at(pos: usize) -> (s: Span)
        ensures s.lo == pos && s.hi == pos
    {
        Span { lo: pos, hi: pos }
    }

    /// Byte length of `self`.
    pub fn len(self) -> usize {
        if self.hi >= self.lo { self.hi - self.lo } else { 0usize }
    }

    /// Returns `true` iff `self` covers zero bytes.
    pub fn is_empty(self) -> bool {
        self.lo >= self.hi
    }

    /// Smallest span enclosing both `self` and `other`.
    pub fn merge(self, other: Span) -> Span {
        let lo: usize = min_usize(self.lo, other.lo);
        let hi: usize = max_usize(self.hi, other.hi);
        Span { lo: lo, hi: hi }
    }
}

// ---- Deterministic 64-Bit FNV-1a Hasher -------------------------------------------------------------

/// Standard 64-bit FNV-1a offset basis (`0xcbf29ce484222325`).
pub const FNV_OFFSET_BASIS_64: u64 = 14695981039346656037u64;

/// Standard 64-bit FNV-1a prime (`0x100000001b3`).
pub const FNV_PRIME_64: u64 = 1099511628211u64;

/// Deterministic 64-bit FNV-1a hasher used by hash maps and symbol interners.
pub struct Fnv1a64 {
    /// Running 64-bit FNV-1a state.
    pub state: u64,
}

impl Copy for Fnv1a64 {}

impl Clone for Fnv1a64 {
    fn clone(&self) -> Fnv1a64 {
        Fnv1a64 { state: self.state }
    }
}

impl Fnv1a64 {
    /// Creates a new hasher initialized to `FNV_OFFSET_BASIS_64`.
    pub fn new() -> (h: Fnv1a64)
        ensures h.state == FNV_OFFSET_BASIS_64
    {
        Fnv1a64 { state: FNV_OFFSET_BASIS_64 }
    }

    /// Feeds a byte view into `self`.
    pub fn write_view(&mut self, bytes: View<u8>) {
        let n: usize = bytes.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            self.write_u8(bytes.get_or(i, 0u8));
            i = i + 1usize;
        }
    }
}

impl Hasher for Fnv1a64 {
    fn write_u8(&mut self, b: u8) {
        let mixed: u64 = self.state ^ (b as u64);
        self.state = wrapping_mul_u64(mixed, FNV_PRIME_64);
    }

    fn write_u32(&mut self, v: u32) {
        self.write_u8(trunc_u32_to_u8(v & 0xffu32));
        self.write_u8(trunc_u32_to_u8((v >> 8u32) & 0xffu32));
        self.write_u8(trunc_u32_to_u8((v >> 16u32) & 0xffu32));
        self.write_u8(trunc_u32_to_u8((v >> 24u32) & 0xffu32));
    }

    fn write_u64(&mut self, v: u64) {
        self.write_u8(trunc_u64_to_u8(v & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 8u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 16u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 24u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 32u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 40u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 48u32) & 0xffu64));
        self.write_u8(trunc_u64_to_u8((v >> 56u32) & 0xffu64));
    }

    fn write_usize(&mut self, v: usize) {
        self.write_u64(usize_to_u64(v));
    }

    fn finish(&self) -> u64 {
        self.state
    }
}

/// Computes the 64-bit FNV-1a hash of a byte view `bytes`.
pub fn hash_bytes_fnv1a64(bytes: View<u8>) -> u64 {
    let mut h: Fnv1a64 = Fnv1a64::new();
    h.write_view(bytes);
    h.finish()
}

/// Computes the 64-bit FNV-1a hash of a single `u64` key.
pub fn hash_u64_fnv1a64(key: u64) -> u64 {
    let mut h: Fnv1a64 = Fnv1a64::new();
    h.write_u64(key);
    h.finish()
}

// ---- Integer, Alignment, Endianness, and ASCII Helpers ----------------------------------------------

/// Minimum of two `usize` values.
pub fn min_usize(a: usize, b: usize) -> (m: usize)
    ensures m <= a && m <= b && ((m == a) || (m == b))
{
    if a <= b { a } else { b }
}

/// Maximum of two `usize` values.
pub fn max_usize(a: usize, b: usize) -> (m: usize)
    ensures m >= a && m >= b && ((m == a) || (m == b))
{
    if a >= b { a } else { b }
}

/// Minimum of two `u64` values.
pub fn min_u64(a: u64, b: u64) -> (m: u64)
    ensures m <= a && m <= b && ((m == a) || (m == b))
{
    if a <= b { a } else { b }
}

/// Maximum of two `u64` values.
pub fn max_u64(a: u64, b: u64) -> (m: u64)
    ensures m >= a && m >= b && ((m == a) || (m == b))
{
    if a >= b { a } else { b }
}

/// Clamps `x` into `[lo, hi]`.
pub fn clamp_usize(x: usize, lo: usize, hi: usize) -> (c: usize)
    requires lo <= hi
    ensures lo <= c && c <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

/// Returns `true` iff `n` is a non-zero power of two.
pub fn is_power_of_two_usize(n: usize) -> bool {
    (n != 0usize) && ((n & (n - 1usize)) == 0usize)
}

/// Smallest power of two `>= n` (capped at `1usize << 62u32`), returning at least `1usize`.
pub fn next_power_of_two_usize(n: usize) -> usize {
    if n <= 1usize {
        return 1usize;
    }
    let mut cap: usize = 1usize;
    let limit: usize = 1usize << 62u32;
    while (cap < n) && (cap < limit)
        invariant cap >= 1usize
        decreases limit - min_usize(cap, limit)
    {
        cap = cap << 1u32;
    }
    cap
}

/// Aligns `x` up to a multiple of `align` (`align > 0`).
pub fn align_up_usize(x: usize, align: usize) -> (r: usize)
    requires align > 0usize
    ensures r >= x
{
    let rem: usize = x % align;
    if rem == 0usize { x } else { x + (align - rem) }
}

/// Aligns `x: u32` up to a multiple of `align` (`align > 0`).
pub fn align_up_u32(x: u32, align: u32) -> (r: u32)
    requires align > 0u32
    ensures r >= x
{
    let rem: u32 = x % align;
    if rem == 0u32 { x } else { x + (align - rem) }
}

/// Aligns `x: u64` up to a multiple of `align` (`align > 0`).
pub fn align_up_u64(x: u64, align: u64) -> (r: u64)
    requires align > 0u64
    ensures r >= x
{
    let rem: u64 = x % align;
    if rem == 0u64 { x } else { x + (align - rem) }
}

/// Reads a little-endian `u16` from `buf` starting at `off`.
pub fn read_u16_le(buf: View<u8>, off: usize) -> u16 {
    let b0: u16 = buf.get_or(off, 0u8) as u16;
    let b1: u16 = buf.get_or(off + 1usize, 0u8) as u16;
    b0 | (b1 << 8u32)
}

/// Reads a little-endian `u32` from `buf` starting at `off`.
pub fn read_u32_le(buf: View<u8>, off: usize) -> u32 {
    let b0: u32 = buf.get_or(off, 0u8) as u32;
    let b1: u32 = buf.get_or(off + 1usize, 0u8) as u32;
    let b2: u32 = buf.get_or(off + 2usize, 0u8) as u32;
    let b3: u32 = buf.get_or(off + 3usize, 0u8) as u32;
    ((b0 | (b1 << 8u32)) | (b2 << 16u32)) | (b3 << 24u32)
}

/// Reads a little-endian `u64` from `buf` starting at `off`.
pub fn read_u64_le(buf: View<u8>, off: usize) -> u64 {
    let lo: u64 = read_u32_le(buf, off) as u64;
    let hi: u64 = read_u32_le(buf, off + 4usize) as u64;
    lo | (hi << 32u32)
}

/// Returns `true` iff `b` is an ASCII decimal digit `'0'..='9'`.
pub fn is_ascii_digit(b: u8) -> bool {
    (b >= 48u8) && (b <= 57u8)
}

/// Returns `true` iff `b` is an ASCII hexadecimal digit.
pub fn is_ascii_hex(b: u8) -> bool {
    is_ascii_digit(b) || ((b >= 65u8) && (b <= 70u8)) || ((b >= 97u8) && (b <= 102u8))
}

/// Returns `true` iff `b` is an ASCII letter `'A'..='Z'` or `'a'..='z'`.
pub fn is_ascii_alpha(b: u8) -> bool {
    ((b >= 65u8) && (b <= 90u8)) || ((b >= 97u8) && (b <= 122u8))
}

/// Returns `true` iff `b` is ASCII alphanumeric.
pub fn is_ascii_alnum(b: u8) -> bool {
    is_ascii_alpha(b) || is_ascii_digit(b)
}

/// Returns `true` iff `b` may start a Tactile identifier (`[A-Za-z_]`).
pub fn is_ascii_ident_start(b: u8) -> bool {
    is_ascii_alpha(b) || (b == 95u8)
}

/// Returns `true` iff `b` may continue a Tactile identifier (`[A-Za-z0-9_]`).
pub fn is_ascii_ident_cont(b: u8) -> bool {
    is_ascii_alnum(b) || (b == 95u8)
}

/// Returns `true` iff `b` is ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
pub fn is_ascii_ws(b: u8) -> bool {
    (b == 32u8) || (b == 9u8) || (b == 13u8) || (b == 10u8)
}

// ---- Byte-View Comparison & Search ------------------------------------------------------------------

/// Returns `true` iff byte views `a` and `b` have identical lengths and bytes.
pub fn bytes_eq(a: View<u8>, b: View<u8>) -> bool {
    let n: usize = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        decreases n - i
    {
        if a.get_or(i, 0u8) != b.get_or(i, 0u8) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Lexicographically compares byte views `a` and `b`.
pub fn bytes_cmp(a: View<u8>, b: View<u8>) -> Ordering {
    let n: usize = min_usize(a.len(), b.len());
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        decreases n - i
    {
        let ca: u8 = a.get_or(i, 0u8);
        let cb: u8 = b.get_or(i, 0u8);
        if ca < cb {
            return Ordering::Less;
        }
        if ca > cb {
            return Ordering::Greater;
        }
        i = i + 1usize;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

/// Returns `true` iff `buf` begins with `prefix`.
pub fn bytes_starts_with(buf: View<u8>, prefix: View<u8>) -> bool {
    let pn: usize = prefix.len();
    if pn > buf.len() {
        return false;
    }
    let mut i: usize = 0usize;
    while i < pn
        invariant i <= pn
        decreases pn - i
    {
        if buf.get_or(i, 0u8) != prefix.get_or(i, 0u8) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// Finds the first index `>= start` of `needle` in `buf`, or `Option::None`.
pub fn bytes_find_byte(buf: View<u8>, needle: u8, start: usize) -> Option<usize> {
    let n: usize = buf.len();
    if start >= n {
        return Option::None;
    }
    let mut i: usize = start;
    while i < n
        invariant i <= n
        decreases n - i
    {
        if buf.get_or(i, 0u8) == needle {
            return Option::Some(i);
        }
        i = i + 1usize;
    }
    Option::None
}
