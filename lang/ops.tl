//! Closed `#[lang]` operator and place-indexing traits (`lang/ops.tl`).
//! Checked operators expose an exec `bool` `*_ok` precondition hook defaulted to `true`; bitwise
//! `&`, `|`, `^`, and `!` are total.

use crate::fnops::FnOnce;
use crate::marker::Sized;

/// Checked addition operator `a + b` (and `a += b`).
#[lang("add")]
pub trait Add<Rhs = Self> {
    type Output;
    fn add_ok(self, rhs: Rhs) -> bool { true }
    fn add(self, rhs: Rhs) -> Self::Output requires self.add_ok(rhs);
}

/// Checked subtraction operator `a - b` (and `a -= b`).
#[lang("sub")]
pub trait Sub<Rhs = Self> {
    type Output;
    fn sub_ok(self, rhs: Rhs) -> bool { true }
    fn sub(self, rhs: Rhs) -> Self::Output requires self.sub_ok(rhs);
}

/// Checked multiplication operator `a * b` (and `a *= b`).
#[lang("mul")]
pub trait Mul<Rhs = Self> {
    type Output;
    fn mul_ok(self, rhs: Rhs) -> bool { true }
    fn mul(self, rhs: Rhs) -> Self::Output requires self.mul_ok(rhs);
}

/// Checked truncating division operator `a / b` (and `a /= b`, rounding toward zero).
#[lang("div")]
pub trait Div<Rhs = Self> {
    type Output;
    fn div_ok(self, rhs: Rhs) -> bool { true }
    fn div(self, rhs: Rhs) -> Self::Output requires self.div_ok(rhs);
}

/// Checked truncating remainder operator `a % b` (and `a %= b`, rounding toward zero).
#[lang("rem")]
pub trait Rem<Rhs = Self> {
    type Output;
    fn rem_ok(self, rhs: Rhs) -> bool { true }
    fn rem(self, rhs: Rhs) -> Self::Output requires self.rem_ok(rhs);
}

/// Total bitwise or logical AND operator `a & b` (and `a &= b`).
#[lang("bitand")]
pub trait BitAnd<Rhs = Self> {
    type Output;
    fn bitand(self, rhs: Rhs) -> Self::Output;
}

/// Total bitwise or logical OR operator `a | b` (and `a |= b`).
#[lang("bitor")]
pub trait BitOr<Rhs = Self> {
    type Output;
    fn bitor(self, rhs: Rhs) -> Self::Output;
}

/// Total bitwise or logical XOR operator `a ^ b` (and `a ^= b`; never exponentiation).
#[lang("bitxor")]
pub trait BitXor<Rhs = Self> {
    type Output;
    fn bitxor(self, rhs: Rhs) -> Self::Output;
}

/// Checked left shift operator `a << b` (and `a <<= b`; shift amount literal defaults to `u32` in exec).
#[lang("shl")]
pub trait Shl<Rhs = u32> {
    type Output;
    fn shl_ok(self, rhs: Rhs) -> bool { true }
    fn shl(self, rhs: Rhs) -> Self::Output requires self.shl_ok(rhs);
}

/// Checked right shift operator `a >> b` (and `a >>= b`; logical on unsigned, arithmetic on signed).
#[lang("shr")]
pub trait Shr<Rhs = u32> {
    type Output;
    fn shr_ok(self, rhs: Rhs) -> bool { true }
    fn shr(self, rhs: Rhs) -> Self::Output requires self.shr_ok(rhs);
}

/// Checked unary negation operator `-a`.
#[lang("neg")]
pub trait Neg {
    type Output;
    fn neg_ok(self) -> bool { true }
    fn neg(self) -> Self::Output requires self.neg_ok();
}

/// Total bitwise complement or logical negation operator `!a`.
#[lang("not")]
pub trait Not {
    type Output;
    fn not(self) -> Self::Output;
}

/// Shared place indexing `container[idx]` and range slicing `&container[a..b]`.
#[lang("index")]
pub trait Index<Idx> {
    type Output: ?Sized;
    fn index_ok(&self, idx: Idx) -> bool { true }
    fn index(&self, idx: Idx) -> &Self::Output requires self.index_ok(idx);
}

/// In-place indexed mutation `v[i] = e`, `v[i].m(..)`, and `&mut v[a..b]`.
#[lang("index_mut")]
pub trait IndexMut<Idx>: Index<Idx> {
    fn update<R, effect E, F: FnOnce(&mut Self::Output) -> R with E>(&mut self, idx: Idx, f: F) -> (r: R) with E
        requires self.index_ok(idx) && f.requires(self[idx])
        ensures self.index_ok(idx) && f.ensures(old(self)[idx], self[idx], r)
        exits self.index_ok(idx) && f.exits(old(self)[idx], self[idx]);
}
