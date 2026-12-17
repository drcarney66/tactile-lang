//! Mathematical ghost primitives `Prop`, `Nat`, and `Int` (`lang/ghost_num.tl`).
//! In ghost positions `+ - *` and unary `-` on machine words and `Nat` read exact over `Int`,
//! `/` and `%` on `Int` truncate toward zero (`Int.tdiv` / `Int.tmod`, matching signed exec `/` and `%`),
//! Euclidean division and remainder are `div_euclid` / `rem_euclid` (`Int.ediv` / `Int.emod`), and
//! exponentiation is `Nat::pow` / `Int::pow` taking `exp: Nat`.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::ops::{Add, Div, Mul, Neg, Rem, Sub};
use crate::ordering::Ordering;

/// Impredicative universe of propositions (`Sort 0` / `Prop` in the kernel, distinct from `bool`; prim `"prop"`).
#[prim("prop")]
pub ghost type Prop;

/// Unbounded natural numbers `0, 1, 2, ...` (`Nat` in the kernel, GMP-accelerated; prim `"nat"`).
#[prim("nat")]
pub ghost type Nat;

/// Unbounded signed integers (`Int` in the kernel; prim `"int"`).
#[prim("int")]
pub ghost type Int;

impl Nat {
    /// Exact natural exponentiation `self^exp` (`0.pow(0) == 1`; `Nat.pow`, `WellKnown::NatPow`).
    #[kernel("Nat.pow")] pub fn pow(self, exp: Nat) -> (r: Nat) ensures exp == 0 ==> r == 1;
    /// Truncating natural subtraction `max(self - rhs, 0)` (`Nat.sub`, `WellKnown::NatSub`).
    #[kernel("Nat.sub")] pub fn saturating_sub(self, rhs: Nat) -> (r: Nat) ensures (self >= rhs ==> (r as Int) == self - rhs) && (self < rhs ==> r == 0);
    /// Exact natural quotient `floor(self / rhs)` (`Nat.div`, `WellKnown::NatDiv`).
    #[kernel("Nat.div")] pub fn div_euclid(self, rhs: Nat) -> (q: Nat) requires rhs != 0 ensures q <= self;
    /// Exact natural remainder `self mod rhs` (`Nat.mod`, `WellKnown::NatMod`).
    #[kernel("Nat.mod")] pub fn rem_euclid(self, rhs: Nat) -> (r: Nat) requires rhs != 0 ensures r < rhs;
    /// Greatest common divisor of `self` and `rhs` (`Nat.gcd`, `WellKnown::NatGcd`).
    #[kernel("Nat.gcd")] pub fn gcd(self, rhs: Nat) -> (g: Nat) ensures (self == 0 && rhs == 0) <==> (g == 0);
    /// Decidable equality test on `Nat` (`Nat.beq`, `WellKnown::NatBeq`).
    #[kernel("Nat.beq")] pub fn beq(a: Nat, b: Nat) -> (eq: bool) ensures eq <==> (a == b);
    /// Decidable `<=` test on `Nat` (`Nat.ble`, `WellKnown::NatBle`).
    #[kernel("Nat.ble")] pub fn ble(a: Nat, b: Nat) -> (le: bool) ensures (a == b) ==> le;
    /// Smaller of `self` and `other` (inherent so mixed integer arguments widen to `Nat`).
    pub open(pub) fn min(self, other: Nat) -> (m: Nat) ensures (m == self || m == other) && m <= self && m <= other { if Nat::ble(self, other) { self } else { other } }
    /// Larger of `self` and `other` (inherent so mixed integer arguments widen to `Nat`).
    pub open(pub) fn max(self, other: Nat) -> (m: Nat) ensures (m == self || m == other) && self <= m && other <= m { if Nat::ble(other, self) { self } else { other } }
    /// `a.pow(0) == 1` (`Nat.pow_zero`).
    #[kernel("Nat.pow_zero")] pub law pow_zero(a: Nat) ensures a.pow(0) == 1;
    /// `a.pow(n + 1) == a.pow(n) * a` (`Nat.pow_succ`).
    #[kernel("Nat.pow_succ")] pub law pow_succ(a: Nat, n: Nat) ensures a.pow(n + 1) == a.pow(n) * a;
}

impl Copy for Nat { open(pub) fn copy(&self) -> (r: Nat) ensures r == *self { *self } }
impl Eq for Nat { open(pub) fn eq(&self, other: &Nat) -> (r: bool) ensures r <==> (*self == *other) { Nat::beq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for Nat {
    open(pub) fn cmp(&self, other: &Nat) -> Ordering { if Nat::beq(*self, *other) { Ordering::Equal } else if Nat::ble(*self, *other) { Ordering::Less } else { Ordering::Greater } }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
impl Div for Nat { type Output = Nat; open(pub) fn div_ok(self, rhs: Nat) -> (ok: bool) ensures ok <==> (rhs != 0) { !Nat::beq(rhs, 0) } #[kernel("Nat.div")] fn div(self, rhs: Nat) -> Nat; }
impl Rem for Nat { type Output = Nat; open(pub) fn rem_ok(self, rhs: Nat) -> (ok: bool) ensures ok <==> (rhs != 0) { !Nat::beq(rhs, 0) } #[kernel("Nat.mod")] fn rem(self, rhs: Nat) -> Nat; }

impl Int {
    /// Truncating-toward-zero quotient `self / rhs` (`Int.tdiv`, `WellKnown::IntTdiv`).
    #[kernel("Int.tdiv")] pub fn tdiv(self, rhs: Int) -> Int requires rhs != 0;
    /// Truncating-toward-zero remainder `self % rhs` (`Int.tmod`, `WellKnown::IntTmod`).
    #[kernel("Int.tmod")] pub fn tmod(self, rhs: Int) -> Int requires rhs != 0;
    /// Euclidean quotient with non-negative remainder (`Int.ediv`, `WellKnown::IntEdiv`).
    #[kernel("Int.ediv")] pub fn div_euclid(self, rhs: Int) -> Int requires rhs != 0;
    /// Non-negative Euclidean remainder in `0..rhs.abs()` (`Int.emod`, `WellKnown::IntEmod`).
    #[kernel("Int.emod")] pub fn rem_euclid(self, rhs: Int) -> (r: Int) requires rhs != 0 ensures 0 <= r && r < rhs.abs();
    /// Exact integer exponentiation `self^exp` with `exp: Nat` (`Int.pow`).
    #[kernel("Int.pow")] pub fn pow(self, exp: Nat) -> (r: Int) ensures exp == 0 ==> r == 1;
    /// Decidable equality test on `Int` (`Int.beq'` in Lean 4.35.0 `Init`).
    #[kernel("Int.beq'")] pub fn beq(a: Int, b: Int) -> (eq: bool) ensures eq <==> (a == b);
    /// Decidable `<=` test on `Int` (`Int.ble'` in Lean 4.35.0 `Init`).
    #[kernel("Int.ble'")] pub fn ble(a: Int, b: Int) -> (le: bool) ensures (a == b) ==> le;
    /// Absolute value `|self| >= 0`.
    pub open(pub) fn abs(self) -> (a: Int) ensures a >= 0 && (a == self || a == -self) { if Int::ble(0, self) { self } else { -self } }
    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: Int) ensures s == -1 || s == 0 || s == 1 { if Int::beq(self, 0) { 0 } else if Int::ble(0, self) { 1 } else { -1 } }
    /// Smaller of `self` and `other` (inherent so mixed integer arguments widen to `Int`).
    pub open(pub) fn min(self, other: Int) -> (m: Int) ensures (m == self || m == other) && m <= self && m <= other { if Int::ble(self, other) { self } else { other } }
    /// Larger of `self` and `other` (inherent so mixed integer arguments widen to `Int`).
    pub open(pub) fn max(self, other: Int) -> (m: Int) ensures (m == self || m == other) && self <= m && other <= m { if Int::ble(other, self) { self } else { other } }
    /// Commutativity of `Int` addition (`Int.add_comm`).
    #[kernel("Int.add_comm")] pub law add_comm(a: Int, b: Int) ensures a + b == b + a;
    /// Associativity of `Int` addition (`Int.add_assoc`).
    #[kernel("Int.add_assoc")] pub law add_assoc(a: Int, b: Int, c: Int) ensures (a + b) + c == a + (b + c);
    /// Commutativity of `Int` multiplication (`Int.mul_comm`).
    #[kernel("Int.mul_comm")] pub law mul_comm(a: Int, b: Int) ensures a * b == b * a;
    /// Associativity of `Int` multiplication (`Int.mul_assoc`).
    #[kernel("Int.mul_assoc")] pub law mul_assoc(a: Int, b: Int, c: Int) ensures (a * b) * c == a * (b * c);
    /// Left-commutativity of `Int` multiplication (`Int.mul_left_comm`).
    #[kernel("Int.mul_left_comm")] pub law mul_left_comm(a: Int, b: Int, c: Int) ensures a * (b * c) == b * (a * c);
    /// Left distributivity of `Int` multiplication over addition (`Int.mul_add`).
    #[kernel("Int.mul_add")] pub law mul_add(a: Int, b: Int, c: Int) ensures a * (b + c) == a * b + a * c;
    /// Truncating division-remainder identity `(a / b) * b + (a % b) == a` (`Int.tdiv_mul_add_tmod`).
    pub law tdiv_add_tmod(a: Int, b: Int) requires b != 0 ensures (a / b) * b + (a % b) == a by crush;
    /// Euclidean division-remainder identity `a.div_euclid(b) * b + a.rem_euclid(b) == a` (`Int.ediv_mul_add_emod`).
    pub law ediv_add_emod(a: Int, b: Int) requires b != 0 ensures a.div_euclid(b) * b + a.rem_euclid(b) == a by crush;
}

impl Copy for Int { open(pub) fn copy(&self) -> (r: Int) ensures r == *self { *self } }
impl Eq for Int { open(pub) fn eq(&self, other: &Int) -> (r: bool) ensures r <==> (*self == *other) { Int::beq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for Int {
    open(pub) fn cmp(&self, other: &Int) -> Ordering { if Int::beq(*self, *other) { Ordering::Equal } else if Int::ble(*self, *other) { Ordering::Less } else { Ordering::Greater } }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
impl Add for Int { type Output = Int; #[kernel("Int.add")] fn add(self, rhs: Int) -> Int; }
impl Sub for Int { type Output = Int; #[kernel("Int.sub")] fn sub(self, rhs: Int) -> Int; }
impl Mul for Int { type Output = Int; #[kernel("Int.mul")] fn mul(self, rhs: Int) -> Int; }
impl Div for Int { type Output = Int; open(pub) fn div_ok(self, rhs: Int) -> (ok: bool) ensures ok <==> (rhs != 0) { !Int::beq(rhs, 0) } #[kernel("Int.tdiv")] fn div(self, rhs: Int) -> Int; }
impl Rem for Int { type Output = Int; open(pub) fn rem_ok(self, rhs: Int) -> (ok: bool) ensures ok <==> (rhs != 0) { !Int::beq(rhs, 0) } #[kernel("Int.tmod")] fn rem(self, rhs: Int) -> Int; }
impl Neg for Int { type Output = Int; #[kernel("Int.neg")] fn neg(self) -> Int; }
