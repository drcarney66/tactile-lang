//! Trusted 64-bit machine words (`BitVec<64>`) and width-indexed arithmetic (`tcb/spec/machine/word.tl`).
//! Binds `BitVec` and bit-level `Nat` primitives from Lean 4 `Init`.

/// Fixed-width `N`-bit vector from Lean 4 `Init` (`BitVec N`).
#[kernel("BitVec")] pub ghost type BitVec<const N: Nat>;
/// Architectural 64-bit machine word (`BitVec 64`).
pub ghost type Word = BitVec<64>;
/// Architectural 8-bit byte (`BitVec 8`).
pub ghost type Byte = BitVec<8>;
/// Wraps `x` modulo `2^N` into `BitVec<N>` (`BitVec.ofNat`).
#[kernel("BitVec.ofNat")] pub ghost fn bv_of_nat<const N: Nat>(x: Nat) -> BitVec<N>;
/// Extracts the unsigned `Nat` value of `v` (`BitVec.toNat`).
#[kernel("BitVec.toNat")] pub ghost fn bv_to_nat<const N: Nat>(v: BitVec<N>) -> Nat;
/// `bv_to_nat(v) < 2^N` (`BitVec.isLt`).
#[kernel("BitVec.isLt")] pub law bv_to_nat_lt<const N: Nat>(v: BitVec<N>) ensures bv_to_nat(v) < 2.pow(N);
/// `bv_to_nat(bv_of_nat(x)) == x % 2^N` (`BitVec.toNat_ofNat`).
#[kernel("BitVec.toNat_ofNat")] pub law bv_to_nat_of_nat<const N: Nat>(x: Nat) ensures bv_to_nat(bv_of_nat::<N>(x)) == x % 2.pow(N);
/// Extensional equality on `BitVec<N>` via `bv_to_nat` (`BitVec.eq_of_toNat_eq`).
#[kernel("BitVec.eq_of_toNat_eq")] pub law bv_eq_of_to_nat_eq<const N: Nat>(a: BitVec<N>, b: BitVec<N>) requires bv_to_nat(a) == bv_to_nat(b) ensures a == b;
impl<const N: Nat> Eq for BitVec<N> { open(pub) fn eq(&self, other: &BitVec<N>) -> (r: bool) ensures r <==> (*self == *other) { bv_to_nat(*self) == bv_to_nat(*other) } law eq_spec(a, b) by crush([Self::eq, bv_eq_of_to_nat_eq]); }
/// Bitwise AND on natural numbers (`Nat.land` in `WellKnown`).
#[kernel("Nat.land")] pub ghost fn nat_land(a: Nat, b: Nat) -> Nat;
/// Bitwise inclusive OR on natural numbers (`Nat.lor` in `WellKnown`).
#[kernel("Nat.lor")] pub ghost fn nat_lor(a: Nat, b: Nat) -> Nat;
/// Bitwise exclusive OR on natural numbers (`Nat.xor` in `WellKnown`).
#[kernel("Nat.xor")] pub ghost fn nat_xor(a: Nat, b: Nat) -> Nat;
/// Natural-number left shift `a * 2^k` (`Nat.shiftLeft` in `WellKnown`).
#[kernel("Nat.shiftLeft")] pub ghost fn nat_shl(a: Nat, k: Nat) -> Nat;
/// Natural-number right shift `a / 2^k` (`Nat.shiftRight` in `WellKnown`).
#[kernel("Nat.shiftRight")] pub ghost fn nat_shr(a: Nat, k: Nat) -> Nat;
/// Operand and memory access widths (`8`, `16`, `32`, or `64` bits).
pub ghost enum Size { B8, B16, B32, B64 }
impl Eq for Size { open(pub) fn eq(&self, o: &Size) -> bool { match (self, o) { (Size::B8, Size::B8) | (Size::B16, Size::B16) | (Size::B32, Size::B32) | (Size::B64, Size::B64) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Bit width of `sz` (`8`, `16`, `32`, or `64`).
pub open(pub) ghost fn w_bits(sz: Size) -> (b: Nat) ensures b == 8 || b == 16 || b == 32 || b == 64 { match sz { Size::B8 => 8, Size::B16 => 16, Size::B32 => 32, Size::B64 => 64 } }
/// Byte width of `sz` (`1`, `2`, `4`, or `8`).
pub open(pub) ghost fn w_bytes(sz: Size) -> (n: Nat) ensures n == 1 || n == 2 || n == 4 || n == 8 { match sz { Size::B8 => 1, Size::B16 => 2, Size::B32 => 4, Size::B64 => 8 } }
/// Unsigned modulus `2^w_bits(sz)` of width `sz`.
pub open(pub) ghost fn w_modulus(sz: Size) -> (m: Nat) ensures m > 0 && m == 2.pow(w_bits(sz)) { match sz { Size::B8 => 256, Size::B16 => 65536, Size::B32 => 4294967296, Size::B64 => 18446744073709551616 } }
/// Unsigned bitmask `2^w_bits(sz) - 1` of width `sz`.
pub open(pub) ghost fn w_mask_nat(sz: Size) -> (m: Nat) ensures m + 1 == w_modulus(sz) { match sz { Size::B8 => 255, Size::B16 => 65535, Size::B32 => 4294967295, Size::B64 => 18446744073709551615 } }
/// Wraps `x` modulo `2^64` into a 64-bit `Word`.
pub open(pub) ghost fn word(x: Nat) -> (w: Word) ensures word_nat(w) == x % 2.pow(64) { bv_of_nat::<64>(x) }
/// Unsigned natural-number value `0 <= n < 2^64` of `w`.
pub open(pub) ghost fn word_nat(w: Word) -> (n: Nat) ensures n < 2.pow(64) { bv_to_nat::<64>(w) }
/// Lifts a `u64` losslessly into `Word`.
pub open(pub) ghost fn word_u64(x: u64) -> (w: Word) ensures word_nat(w) == (x as Nat) { bv_of_nat::<64>(x as Nat) }
/// Wraps `x` modulo `256` into an 8-bit `Byte`.
pub open(pub) ghost fn byte_of_nat(x: Nat) -> (b: Byte) ensures byte_nat(b) == x % 256 { bv_of_nat::<8>(x) }
/// Unsigned natural-number value `0 <= n < 256` of `b`.
pub open(pub) ghost fn byte_nat(b: Byte) -> (n: Nat) ensures n < 256 { bv_to_nat::<8>(b) }
/// The 64-bit zero word.
pub open(pub) ghost fn w_zero() -> (w: Word) ensures word_nat(w) == 0 { word(0) }
/// Encodes `true` as `1` and `false` as `0` in a 64-bit `Word`.
pub open(pub) ghost fn w_bool(b: bool) -> (w: Word) ensures word_nat(w) == (if b { 1 } else { 0 }) { if b { word(1) } else { word(0) } }
/// Low `w_bits(sz)` bits of `a` as a `Nat`.
pub open(pub) ghost fn w_trunc_nat(sz: Size, a: Word) -> (n: Nat) ensures n < w_modulus(sz) { word_nat(a) % w_modulus(sz) }
/// Zero-extends the low `w_bits(sz)` bits of `a` into a 64-bit `Word`.
pub open(pub) ghost fn w_trunc(sz: Size, a: Word) -> (r: Word) ensures word_nat(r) == w_trunc_nat(sz, a) { word(w_trunc_nat(sz, a)) }
/// Sign bit (`0` or `1`) of the `sz`-wide value in `a`.
pub open(pub) ghost fn w_sign(sz: Size, a: Word) -> (bit: Nat) ensures bit == 0 || bit == 1 { nat_shr(w_trunc_nat(sz, a), w_bits(sz).saturating_sub(1)) % 2 }
/// Signed two's-complement `Int` reading of the low `w_bits(sz)` bits of `a`.
pub open(pub) ghost fn w_signed_int(sz: Size, a: Word) -> (v: Int) ensures -w_modulus(sz) <= 2 * v && 2 * v < w_modulus(sz) { if w_sign(sz, a) == 1 { (w_trunc_nat(sz, a) as Int) - (w_modulus(sz) as Int) } else { w_trunc_nat(sz, a) as Int } }
/// Converts any `Int` to its two's-complement `sz`-wide `Word` (`v mod 2^bits`, zero-extended).
pub open(pub) ghost fn w_of_int(sz: Size, v: Int) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(v.rem_euclid(w_modulus(sz) as Int) as Nat) }
/// Sign-extends the low `w_bits(from)` bits of `a` to 64 bits.
pub open(pub) ghost fn w_sext(from: Size, a: Word) -> (r: Word) ensures w_sign(Size::B64, r) == w_sign(from, a) { if w_sign(from, a) == 1 { word(nat_lor(w_trunc_nat(from, a), w_mask_nat(Size::B64).saturating_sub(w_mask_nat(from)))) } else { w_trunc(from, a) } }
/// Sign-extends `bits`-wide unsigned bitfield `imm` (`1 <= bits <= 64`) to a 64-bit `Word`.
pub open(pub) ghost fn w_signed_imm(bits: Nat, imm: Nat) -> (r: Word) requires 1 <= bits && bits <= 64 ensures word_nat(r) < 2.pow(64) { let (m, v) = (2.pow(bits), imm % 2.pow(bits)); if (nat_shr(v, (bits - 1) as Nat) % 2) == 1 { word(((2.pow(64) - m) + v) as Nat) } else { word(v) } }
/// Merges `src` into `dst` at `sz`: preserves upper bits on `B8`/`B16` and zero-extends `B32`.
pub open(pub) ghost fn w_merge_low(sz: Size, dst: Word, src: Word) -> (r: Word) ensures w_trunc_nat(sz, r) == w_trunc_nat(sz, src) { match sz { Size::B8 | Size::B16 => word(nat_lor(nat_land(word_nat(dst), w_mask_nat(Size::B64).saturating_sub(w_mask_nat(sz))), w_trunc_nat(sz, src))), Size::B32 | Size::B64 => w_trunc(sz, src) } }
/// Wrapping `sz`-bit addition, zero-extended to 64 bits.
pub open(pub) ghost fn w_add(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) == ((w_trunc_nat(sz, a) + w_trunc_nat(sz, b)) as Nat) % w_modulus(sz) { word(((w_trunc_nat(sz, a) + w_trunc_nat(sz, b)) as Nat) % w_modulus(sz)) }
/// Wrapping `sz`-bit subtraction, zero-extended to 64 bits.
pub open(pub) ghost fn w_sub(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) == (((w_trunc_nat(sz, a) + w_modulus(sz)) - w_trunc_nat(sz, b)) as Nat) % w_modulus(sz) { word((((w_trunc_nat(sz, a) + w_modulus(sz)) - w_trunc_nat(sz, b)) as Nat) % w_modulus(sz)) }
/// Wrapping `sz`-bit multiplication, zero-extended to 64 bits.
pub open(pub) ghost fn w_mul(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) == ((w_trunc_nat(sz, a) * w_trunc_nat(sz, b)) as Nat) % w_modulus(sz) { word(((w_trunc_nat(sz, a) * w_trunc_nat(sz, b)) as Nat) % w_modulus(sz)) }
/// Bitwise complement at width `sz`, zero-extended to 64 bits.
pub open(pub) ghost fn w_not(sz: Size, a: Word) -> (r: Word) ensures word_nat(r) == (w_mask_nat(sz) - w_trunc_nat(sz, a)) as Nat { word((w_mask_nat(sz) - w_trunc_nat(sz, a)) as Nat) }
/// Two's-complement negation at width `sz`, zero-extended to 64 bits.
pub open(pub) ghost fn w_neg(sz: Size, a: Word) -> (r: Word) ensures r == w_sub(sz, w_zero(), a) { w_sub(sz, w_zero(), a) }
/// High `sz`-bit half of the unsigned `2*sz`-bit product `a * b`.
pub open(pub) ghost fn w_umulhi(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word((((w_trunc_nat(sz, a) * w_trunc_nat(sz, b)) as Nat) / w_modulus(sz)) % w_modulus(sz)) }
/// High `sz`-bit half of the signed `2*sz`-bit product `a * b`.
pub open(pub) ghost fn w_smulhi(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { w_sub(sz, w_sub(sz, w_umulhi(sz, a, b), if w_sign(sz, a) == 1 { w_trunc(sz, b) } else { w_zero() }), if w_sign(sz, b) == 1 { w_trunc(sz, a) } else { w_zero() }) }
/// Unsigned quotient `a / b` at width `sz` (`0` when `b == 0`, matching A64 `udiv`).
pub open(pub) ghost fn w_udiv(sz: Size, a: Word, b: Word) -> (r: Word) ensures w_trunc_nat(sz, b) == 0 ==> word_nat(r) == 0 { if w_trunc_nat(sz, b) == 0 { w_zero() } else { word(w_trunc_nat(sz, a) / w_trunc_nat(sz, b)) } }
/// Unsigned remainder `a % b` at width `sz` (`a` truncated when `b == 0`).
pub open(pub) ghost fn w_umod(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { if w_trunc_nat(sz, b) == 0 { w_trunc(sz, a) } else { word(w_trunc_nat(sz, a) % w_trunc_nat(sz, b)) } }
/// Signed quotient `a / b` truncated toward zero at width `sz` (`0` when `b == 0`, wraps `MIN / -1`).
pub open(pub) ghost fn w_sdiv(sz: Size, a: Word, b: Word) -> (r: Word) ensures w_trunc_nat(sz, b) == 0 ==> word_nat(r) == 0 { if w_signed_int(sz, b) == 0 { w_zero() } else { w_of_int(sz, w_signed_int(sz, a) / w_signed_int(sz, b)) } }
/// Signed remainder `a % b` truncated toward zero at width `sz`.
pub open(pub) ghost fn w_srem(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { w_sub(sz, a, w_mul(sz, w_sdiv(sz, a, b), b)) }
/// Double-width `(hi:lo) / d` unsigned or signed `(quotient, remainder, fault)` for x86-64 `DIV`/`IDIV`.
pub open(pub) ghost fn w_wide_div(signed: bool, sz: Size, hi: Word, lo: Word, d: Word) -> (out: (Word, Word, bool)) ensures word_nat(out.0) < w_modulus(sz) && word_nat(out.1) < w_modulus(sz) {
    let m = w_modulus(sz);
    if !signed { let (db, num) = (w_trunc_nat(sz, d), ((w_trunc_nat(sz, hi) * m) + w_trunc_nat(sz, lo)) as Nat); if db == 0 || (num / db) >= m { (w_zero(), w_zero(), true) } else { (word(num / db), word(num % db), false) } }
    else { let (ds, num, half) = (w_signed_int(sz, d), (w_signed_int(sz, hi) * (m as Int)) + (w_trunc_nat(sz, lo) as Int), (m / 2) as Int); if ds == 0 || (num / ds) < -half || (num / ds) >= half { (w_zero(), w_zero(), true) } else { (w_of_int(sz, num / ds), w_of_int(sz, num % ds), false) } }
}
/// Bitwise AND at width `sz`, zero-extended to 64 bits.
pub open(pub) ghost fn w_and(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(nat_land(w_trunc_nat(sz, a), w_trunc_nat(sz, b))) }
/// Bitwise inclusive OR at width `sz`, zero-extended to 64 bits.
pub open(pub) ghost fn w_or(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(nat_lor(w_trunc_nat(sz, a), w_trunc_nat(sz, b))) }
/// Bitwise exclusive OR at width `sz`, zero-extended to 64 bits.
pub open(pub) ghost fn w_xor(sz: Size, a: Word, b: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(nat_xor(w_trunc_nat(sz, a), w_trunc_nat(sz, b))) }
/// Logical shift left at width `sz`, shift count modulo `w_bits(sz)`.
pub open(pub) ghost fn w_shl(sz: Size, a: Word, n: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(nat_shl(w_trunc_nat(sz, a), word_nat(n) % w_bits(sz)) % w_modulus(sz)) }
/// Logical shift right at width `sz`, shift count modulo `w_bits(sz)`.
pub open(pub) ghost fn w_lshr(sz: Size, a: Word, n: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(nat_shr(w_trunc_nat(sz, a), word_nat(n) % w_bits(sz))) }
/// Arithmetic shift right at width `sz`, shift count modulo `w_bits(sz)`.
pub open(pub) ghost fn w_ashr(sz: Size, a: Word, n: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { let (k, lo) = (word_nat(n) % w_bits(sz), nat_shr(w_trunc_nat(sz, a), word_nat(n) % w_bits(sz))); if w_sign(sz, a) == 1 { word(nat_lor(lo, w_mask_nat(sz).saturating_sub(nat_shr(w_mask_nat(sz), k)))) } else { word(lo) } }
/// Rotate right at width `sz`, rotation count modulo `w_bits(sz)`.
pub open(pub) ghost fn w_ror(sz: Size, a: Word, n: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { let k = word_nat(n) % w_bits(sz); if k == 0 { w_trunc(sz, a) } else { word(nat_lor(nat_shr(w_trunc_nat(sz, a), k), nat_shl(w_trunc_nat(sz, a), (w_bits(sz) - k) as Nat) % w_modulus(sz))) } }
/// Signed less-than on `sz`-wide two's-complement values.
pub open(pub) ghost fn w_slt(sz: Size, a: Word, b: Word) -> (lt: bool) ensures lt <==> (w_signed_int(sz, a) < w_signed_int(sz, b)) { w_signed_int(sz, a) < w_signed_int(sz, b) }
/// Unsigned carry-out (`1` if `a + b >= 2^bits`, else `0`) at width `sz`.
pub open(pub) ghost fn w_add_carry(sz: Size, a: Word, b: Word) -> (c: Word) ensures word_nat(c) <= 1 { w_bool(w_trunc_nat(sz, a) + w_trunc_nat(sz, b) >= w_modulus(sz)) }
/// Unsigned borrow (`1` if `a < b`, else `0`) at width `sz`.
pub open(pub) ghost fn w_sub_borrow(sz: Size, a: Word, b: Word) -> (c: Word) ensures word_nat(c) <= 1 { w_bool(w_trunc_nat(sz, a) < w_trunc_nat(sz, b)) }
/// Signed overflow (`1` or `0`) of `a + b` at width `sz`.
pub open(pub) ghost fn w_add_overflow(sz: Size, a: Word, b: Word) -> (v: Word) ensures word_nat(v) <= 1 { w_bool(w_sign(sz, a) == w_sign(sz, b) && w_sign(sz, w_add(sz, a, b)) != w_sign(sz, a)) }
/// Signed overflow (`1` or `0`) of `a - b` at width `sz`.
pub open(pub) ghost fn w_sub_overflow(sz: Size, a: Word, b: Word) -> (v: Word) ensures word_nat(v) <= 1 { w_bool(w_sign(sz, a) != w_sign(sz, b) && w_sign(sz, w_sub(sz, a, b)) != w_sign(sz, a)) }
/// Recursive leading-zero counter from `bit - 1` down to `0`.
pub open(pub) ghost fn clz_rec(v: Nat, bit: Nat) -> (n: Nat) ensures n <= bit decreases bit { if bit == 0 || (nat_shr(v, (bit - 1) as Nat) % 2) == 1 { 0 } else { 1 + clz_rec(v, (bit - 1) as Nat) } }
/// Recursive trailing-zero counter across `rem` low bits.
pub open(pub) ghost fn ctz_rec(v: Nat, rem: Nat) -> (n: Nat) ensures n <= rem decreases rem { if rem == 0 || (v % 2) == 1 { 0 } else { 1 + ctz_rec(v / 2, (rem - 1) as Nat) } }
/// Recursive population counter across `rem` low bits.
pub open(pub) ghost fn popcnt_rec(v: Nat, rem: Nat) -> (n: Nat) ensures n <= rem decreases rem { if rem == 0 { 0 } else { (v % 2) + popcnt_rec(v / 2, (rem - 1) as Nat) } }
/// Recursive bit-reversal accumulator across `rem` bits.
pub open(pub) ghost fn rbit_rec(v: Nat, rem: Nat, acc: Nat) -> (r: Nat) ensures rem == 0 ==> r == acc decreases rem { if rem == 0 { acc } else { rbit_rec(v / 2, (rem - 1) as Nat, (acc * 2) + (v % 2)) } }
/// Recursive byte-swap accumulator across `rem` bytes.
pub open(pub) ghost fn bswap_rec(v: Nat, rem: Nat, acc: Nat) -> (r: Nat) ensures rem == 0 ==> r == acc decreases rem { if rem == 0 { acc } else { bswap_rec(v / 256, (rem - 1) as Nat, (acc * 256) + (v % 256)) } }
/// Recursive reflected CRC-32 bit stepper across `rem` bits.
pub open(pub) ghost fn crc32_bits_rec(poly: Nat, crc: Nat, rem: Nat) -> (r: Nat) ensures rem == 0 ==> r == crc decreases rem { if rem == 0 { crc } else { crc32_bits_rec(poly, if (crc % 2) == 1 { nat_xor(crc / 2, poly) } else { crc / 2 }, (rem - 1) as Nat) } }
/// Recursive reflected CRC-32 byte folder across `rem` little-endian bytes.
pub open(pub) ghost fn crc32_bytes_rec(poly: Nat, crc: Nat, data: Nat, rem: Nat) -> (r: Nat) ensures rem == 0 ==> r == crc decreases rem { if rem == 0 { crc } else { crc32_bytes_rec(poly, crc32_bits_rec(poly, nat_xor(crc, data % 256), 8), data / 256, (rem - 1) as Nat) } }
/// Counts leading zero bits in the `sz`-wide value of `a`.
pub open(pub) ghost fn w_clz(sz: Size, a: Word) -> (r: Word) ensures w_trunc_nat(sz, a) == 0 ==> word_nat(r) == w_bits(sz) { word(clz_rec(w_trunc_nat(sz, a), w_bits(sz))) }
/// Counts trailing zero bits in the `sz`-wide value of `a`.
pub open(pub) ghost fn w_ctz(sz: Size, a: Word) -> (r: Word) ensures w_trunc_nat(sz, a) == 0 ==> word_nat(r) == w_bits(sz) { word(ctz_rec(w_trunc_nat(sz, a), w_bits(sz))) }
/// Counts set (`1`) bits in the `sz`-wide value of `a`.
pub open(pub) ghost fn w_popcnt(sz: Size, a: Word) -> (r: Word) ensures word_nat(r) <= w_bits(sz) { word(popcnt_rec(w_trunc_nat(sz, a), w_bits(sz))) }
/// Even-parity flag (`1` when low 8 bits of `a` have an even number of `1` bits).
pub open(pub) ghost fn w_parity8(a: Word) -> (r: Word) ensures word_nat(r) <= 1 { w_bool((popcnt_rec(w_trunc_nat(Size::B8, a), 8) % 2) == 0) }
/// Reverses bit order within `w_bits(sz)` bits of `a` (A64 `rbit`).
pub open(pub) ghost fn w_rbit(sz: Size, a: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(rbit_rec(w_trunc_nat(sz, a), w_bits(sz), 0) % w_modulus(sz)) }
/// Reverses byte order within `w_bytes(sz)` bytes of `a` (A64 `rev`, x86-64 `bswap`).
pub open(pub) ghost fn w_bswap(sz: Size, a: Word) -> (r: Word) ensures word_nat(r) < w_modulus(sz) { word(bswap_rec(w_trunc_nat(sz, a), w_bytes(sz), 0) % w_modulus(sz)) }
/// Folds `w_bytes(sz)` little-endian bytes of `data` into 32-bit `crc` under reflected `poly`.
pub open(pub) ghost fn w_crc32(poly: u32, sz: Size, crc: Word, data: Word) -> (r: Word) ensures word_nat(r) < w_modulus(Size::B32) { word(crc32_bytes_rec(poly as Nat, w_trunc_nat(Size::B32, crc), w_trunc_nat(sz, data), w_bytes(sz)) % w_modulus(Size::B32)) }
/// Truncating an already-truncated `sz`-wide word is idempotent.
pub law w_trunc_idempotent(sz: Size, a: Word) ensures w_trunc(sz, w_trunc(sz, a)) == w_trunc(sz, a) by crush([w_trunc, w_trunc_nat, word, word_nat, w_modulus, bv_to_nat_of_nat, bv_eq_of_to_nat_eq]);
