//! First-order resource algebras (`GhostRa`) and standard instances (`std/spec/ra.tl`).
//!
//! Provides discrete first-order resource algebras (`valid`, `op`, `core`, `included`,
//! frame-preserving updates `fpu`, non-deterministic `fpu_set`, and `local_update`) for sequential
//! token and ghost-state proofs. Standard instances:
//! - `Excl<T>`: exclusive ownership;
//! - `Option<M>`: unital lifting of any `GhostRa` (enabling `Auth<Option<Excl<T>>>`);
//! - `Agree<T>`: duplicable agreement over `T: Eq`;
//! - `FracPerm`: canonical reduced positive rationals in `(0, 1]` via `Nat::gcd`;
//! - `Auth<M>`: authoritative/fragmental algebra over any `M: UnitalRa`.

use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use tactics_api::attrs::{elim, simp};

// ---- Core resource algebra traits and generic update relations --------------------------------------

/// Discrete first-order resource algebra (partial commutative monoid with validity and optional core).
pub ghost trait GhostRa {
    /// Validity predicate `✓ self`.
    open(pub) fn valid(self) -> Prop;
    /// Resource composition `self · other` (invalid compositions yield an invalid element).
    open(pub) fn op(self, other: Self) -> Self;
    /// Optional duplicable core `|self|` (`Option::None` for non-duplicable resources).
    open(pub) fn core(self) -> Option<Self>;

    /// Associativity of composition.
    law op_assoc(a: Self, b: Self, c: Self)
        ensures a.op(b).op(c) == a.op(b.op(c));

    /// Commutativity of composition.
    law op_comm(a: Self, b: Self)
        ensures a.op(b) == b.op(a);

    /// Validity is downward-closed under composition.
    law valid_op_l(a: Self, b: Self)
        requires a.op(b).valid()
        ensures a.valid();

    /// The core is a left identity on its element.
    law core_id(a: Self, c: Self)
        requires a.core() == Option::Some(c)
        ensures c.op(a) == a;

    /// Taking the core is idempotent.
    law core_idem(a: Self, c: Self)
        requires a.core() == Option::Some(c)
        ensures c.core() == Option::Some(c);

    /// Taking the core is monotone with respect to extension `a ≼ b`.
    law core_mono(a: Self, b: Self, ca: Self)
        requires a.core() == Option::Some(ca) && exists f: Self { a.op(f) == b }
        ensures exists cb: Self, cf: Self { b.core() == Option::Some(cb) && ca.op(cf) == cb };
}

/// Resource algebra equipped with a valid neutral element `unit()`.
pub ghost trait UnitalRa: GhostRa {
    /// Neutral element `ε`.
    open(pub) fn unit() -> Self;

    /// The unit element is valid.
    law unit_valid()
        ensures Self::unit().valid();

    /// Left identity law `ε · a == a`.
    law unit_l(a: Self)
        ensures Self::unit().op(a) == a;

    /// The core of `ε` is `Option::Some(ε)`.
    law core_unit()
        ensures Self::unit().core() == Option::Some(Self::unit());
}

/// Resource extension (inclusion) order `a ≼ b`: there exists a frame `f` with `b == a · f`.
pub open(pub) ghost fn included<M: GhostRa>(a: M, b: M) -> Prop {
    exists f: M { b == a.op(f) }
}

/// Deterministic frame-preserving update `a ~~> b`: replacing `a` by `b` preserves validity under
/// every optional frame `frame: Option<M>`.
pub open(pub) ghost fn fpu<M: GhostRa>(a: M, b: M) -> Prop {
    forall frame: Option<M> {
        match frame {
            Option::Some(f) => a.op(f).valid() ==> b.op(f).valid(),
            Option::None => a.valid() ==> b.valid(),
        }
    }
}

/// Non-deterministic frame-preserving update `a ~~>: target`: every valid frame admits some `b`
/// satisfying `target(b)` that remains valid with the same frame.
pub open(pub) ghost fn fpu_set<M: GhostRa>(a: M, target: ghost fn(M) -> Prop) -> Prop {
    forall frame: Option<M> {
        match frame {
            Option::Some(f) => a.op(f).valid() ==> exists b: M { target(b) && b.op(f).valid() },
            Option::None => a.valid() ==> exists b: M { target(b) && b.valid() },
        }
    }
}

/// Local update `(a1, b1) ~l~> (a2, b2)` on a `UnitalRa`, driving authoritative `Auth<M>` updates.
pub open(pub) ghost fn local_update<M: UnitalRa>(a1: M, b1: M, a2: M, b2: M) -> Prop {
    forall frame: Option<M> {
        match frame {
            Option::Some(z) => (a1.valid() && a1 == b1.op(z)) ==> (a2.valid() && a2 == b2.op(z)),
            Option::None => (a1.valid() && a1 == b1) ==> (a2.valid() && a2 == b2),
        }
    }
}

// ---- Generic GhostRa / UnitalRa laws ----------------------------------------------------------------

/// Right downward-closure of validity under composition.
#[elim]
pub law valid_op_r<M: GhostRa>(a: M, b: M)
    requires a.op(b).valid()
    ensures b.valid()
    by crush([M::op_comm(a, b), M::valid_op_l(b, a)]);

/// Every core element of a valid resource is valid.
pub law core_valid<M: GhostRa>(a: M, c: M)
    requires a.valid() && a.core() == Option::Some(c)
    ensures c.valid()
    by crush([M::core_id(a, c), M::valid_op_l(c, a)]);

/// Every core element is idempotent (`c · c == c`, i.e. duplicable).
pub law core_dup<M: GhostRa>(a: M, c: M)
    requires a.core() == Option::Some(c)
    ensures c.op(c) == c
    by crush([M::core_idem(a, c), M::core_id(c, c)]);

/// Right identity law `a · ε == a` on a `UnitalRa`.
#[simp]
pub law unit_r<M: UnitalRa>(a: M)
    ensures a.op(M::unit()) == a
    by crush([M::op_comm(a, M::unit()), M::unit_l(a)]);

/// Transitivity of `included`.
pub law included_trans<M: GhostRa>(a: M, b: M, c: M)
    requires included(a, b) && included(b, c)
    ensures included(a, c)
    by crush([included, M::op_assoc]);

/// Validity is downward-closed along `included`.
#[elim]
pub law included_valid<M: GhostRa>(a: M, b: M)
    requires included(a, b) && b.valid()
    ensures a.valid()
    by crush([included, M::valid_op_l]);

/// `a` is included in `a · b`.
pub law included_op_l<M: GhostRa>(a: M, b: M)
    ensures included(a, a.op(b))
    by crush([included]);

/// `b` is included in `a · b`.
pub law included_op_r<M: GhostRa>(a: M, b: M)
    ensures included(b, a.op(b))
    by crush([included, M::op_comm(a, b)]);

/// On a `UnitalRa`, `included` is reflexive (`a ≼ a`).
#[simp]
pub law included_refl_unital<M: UnitalRa>(a: M)
    ensures included(a, a)
    by crush([included, unit_r(a)]);

/// Reflexivity of frame-preserving updates (`a ~~> a`).
#[simp]
pub law fpu_refl<M: GhostRa>(a: M)
    ensures fpu(a, a)
    by crush([fpu]);

/// Transitivity of frame-preserving updates.
pub law fpu_trans<M: GhostRa>(a: M, b: M, c: M)
    requires fpu(a, b) && fpu(b, c)
    ensures fpu(a, c)
    by crush([fpu]);

/// Framing a frame-preserving update on the right: `a ~~> b ==> (a · c) ~~> (b · c)`.
pub law fpu_frame_r<M: GhostRa>(a: M, b: M, c: M)
    requires fpu(a, b)
    ensures fpu(a.op(c), b.op(c))
    by crush([fpu, M::op_assoc]);

/// Framing a frame-preserving update on the left: `a ~~> b ==> (c · a) ~~> (c · b)`.
pub law fpu_frame_l<M: GhostRa>(a: M, b: M, c: M)
    requires fpu(a, b)
    ensures fpu(c.op(a), c.op(b))
    by crush([fpu_frame_r(a, b, c), M::op_comm(c, a), M::op_comm(c, b)]);

/// Frame-preserving updates preserve standalone validity.
#[elim]
pub law fpu_valid<M: GhostRa>(a: M, b: M)
    requires fpu(a, b) && a.valid()
    ensures b.valid()
    by crush([fpu]);

/// Any deterministic `fpu(a, b)` lifts to `fpu_set(a, |x| x == b)`.
pub law fpu_to_fpu_set<M: GhostRa>(a: M, b: M)
    requires fpu(a, b)
    ensures fpu_set(a, |x| x == b)
    by crush([fpu, fpu_set]);

/// Dropping any fragment to `unit()` is always frame-preserving on a `UnitalRa`.
pub law fpu_weaken_unit<M: UnitalRa>(a: M)
    ensures fpu(a, M::unit())
    by crush([fpu, M::unit_valid, M::unit_l, valid_op_r]);

// ---- Instance 1: Excl<T> (exclusive ownership) ------------------------------------------------------

/// Exclusive ownership resource algebra: at most one `Excl::Own(v)` may exist; composing any two
/// elements yields `Excl::Invalid`.
pub ghost enum Excl<T> {
    /// Sole exclusive ownership carrying payload `T`.
    Own(T),
    /// Invalid composition of two exclusive resources.
    Invalid,
}

impl<T> Copy for Excl<T> {
    open(pub) fn copy(&self) -> (r: Excl<T>)
        ensures r == *self
    {
        *self
    }
}

impl<T> GhostRa for Excl<T> {
    open(pub) fn valid(self) -> Prop {
        match self {
            Excl::Own(_) => true,
            Excl::Invalid => false,
        }
    }

    open(pub) fn op(self, _other: Excl<T>) -> Excl<T> {
        Excl::Invalid
    }

    open(pub) fn core(self) -> Option<Excl<T>> {
        Option::None
    }

    law op_assoc(a, b, c) by simp([Excl::op]);
    law op_comm(a, b) by simp([Excl::op]);
    law valid_op_l(a, b) by crush([Excl::op, Excl::valid]);
    law core_id(a, c) by crush([Excl::core]);
    law core_idem(a, c) by crush([Excl::core]);
    law core_mono(a, b, ca) by crush([Excl::core]);
}

/// Two exclusive tokens cannot validly compose.
#[simp]
pub law excl_exclusive<T>(a: T, b: T)
    ensures !Excl::Own(a).op(Excl::Own(b)).valid()
    by simp([Excl::op, Excl::valid]);

/// Exclusive ownership admits arbitrary value replacement as a frame-preserving update.
pub law excl_fpu<T>(a: T, b: T)
    ensures fpu(Excl::Own(a), Excl::Own(b))
    by crush([fpu, Excl::op, Excl::valid]);

// ---- Instance 2: Option<M> (unital lifting of any GhostRa) ------------------------------------------

impl<M: GhostRa> GhostRa for Option<M> {
    open(pub) fn valid(self) -> Prop {
        match self {
            Option::None => true,
            Option::Some(x) => x.valid(),
        }
    }

    open(pub) fn op(self, other: Option<M>) -> Option<M> {
        match (self, other) {
            (Option::None, y) => y,
            (x, Option::None) => x,
            (Option::Some(x), Option::Some(y)) => Option::Some(x.op(y)),
        }
    }

    open(pub) fn core(self) -> Option<Option<M>> {
        match self {
            Option::None => Option::Some(Option::None),
            Option::Some(x) => match x.core() {
                Option::Some(c) => Option::Some(Option::Some(c)),
                Option::None => Option::Some(Option::None),
            },
        }
    }

    law op_assoc(a, b, c) by crush([Option::op, M::op_assoc]);
    law op_comm(a, b) by crush([Option::op, M::op_comm]);
    law valid_op_l(a, b) by crush([Option::op, Option::valid, M::valid_op_l]);
    law core_id(a, c) by crush([Option::core, Option::op, M::core_id]);
    law core_idem(a, c) by crush([Option::core, M::core_idem]);
    law core_mono(a, b, ca) by crush([Option::core, Option::op, M::core_mono]);
}

impl<M: GhostRa> UnitalRa for Option<M> {
    open(pub) fn unit() -> Option<M> {
        Option::None
    }

    law unit_valid() by simp([Option::unit, Option::valid]);
    law unit_l(a) by simp([Option::unit, Option::op]);
    law core_unit() by simp([Option::unit, Option::core]);
}

/// Exclusive local update on `Option<Excl<T>>`: matching authoritative and fragmental exclusive
/// values may update together to any new `b`.
pub law option_excl_local_update<T>(a: T, b: T)
    ensures local_update(
        Option::Some(Excl::Own(a)),
        Option::Some(Excl::Own(a)),
        Option::Some(Excl::Own(b)),
        Option::Some(Excl::Own(b)),
    )
    by crush([local_update, Option::op, Option::valid, Excl::op, Excl::valid]);

// ---- Instance 3: Agree<T> (duplicable agreement) ----------------------------------------------------

/// Agreement resource algebra: valid compositions require equal payloads, and every element is
/// freely duplicable (`core(x) == Option::Some(x)`).
pub ghost enum Agree<T> {
    /// Agreed payload value `T`.
    Val(T),
    /// Invalid disagreement between distinct values.
    Conflict,
}

impl<T> Copy for Agree<T> {
    open(pub) fn copy(&self) -> (r: Agree<T>)
        ensures r == *self
    {
        *self
    }
}

impl<T: Eq> GhostRa for Agree<T> {
    open(pub) fn valid(self) -> Prop {
        match self {
            Agree::Val(_) => true,
            Agree::Conflict => false,
        }
    }

    open(pub) fn op(self, other: Agree<T>) -> Agree<T> {
        match (self, other) {
            (Agree::Val(a), Agree::Val(b)) => if a == b { Agree::Val(a) } else { Agree::Conflict },
            _ => Agree::Conflict,
        }
    }

    open(pub) fn core(self) -> Option<Agree<T>> {
        Option::Some(self)
    }

    law op_assoc(a, b, c) by crush([Agree::op]);
    law op_comm(a, b) by crush([Agree::op]);
    law valid_op_l(a, b) by crush([Agree::op, Agree::valid]);
    law core_id(a, c) by crush([Agree::core, Agree::op]);
    law core_idem(a, c) by crush([Agree::core]);
    law core_mono(a, b, ca) by crush([Agree::core, Agree::op]);
}

/// Valid composition of two `Agree::Val` tokens proves their payloads are equal.
#[elim]
pub law agree_valid_eq<T: Eq>(a: T, b: T)
    requires Agree::Val(a).op(Agree::Val(b)).valid()
    ensures a == b
    by crush([Agree::op, Agree::valid]);

/// `Agree::Val(a)` is idempotent under composition (freely duplicable).
#[simp]
pub law agree_dup<T: Eq>(a: T)
    ensures Agree::Val(a).op(Agree::Val(a)) == Agree::Val(a)
    by simp([Agree::op]);

// ---- Instance 4: FracPerm (canonical reduced positive rational permissions in (0, 1]) ---------------

/// Dividing both numerator and denominator by their `gcd` produces coprime positive naturals.
law gcd_div_coprime(n: Nat, d: Nat)
    requires n > 0 && d > 0
    ensures (n / n.gcd(d)) > 0 && (d / n.gcd(d)) > 0 && (n / n.gcd(d)).gcd(d / n.gcd(d)) == 1
    by crush([Nat::gcd]);

/// Fractional permission in `(0, ∞)`, valid when `<= 1` (i.e. `num <= den`).
///
/// Stored in canonical lowest terms (`gcd(num, den) == 1`) so rational addition is strictly
/// associative and commutative under kernel equality without needing a quotient type.
pub ghost struct FracPerm {
    num: Nat,
    den: Nat,
} invariant {
    self.num > 0 && self.den > 0 && self.num.gcd(self.den) == 1
}

impl Copy for FracPerm {
    open(pub) fn copy(&self) -> (r: FracPerm)
        ensures r == *self
    {
        *self
    }
}

impl FracPerm {
    /// Numerator of this canonical reduced fraction (`>= 1`).
    pub open(pub) fn numer(self) -> Nat {
        self.num
    }

    /// Denominator of this canonical reduced fraction (`>= 1`).
    pub open(pub) fn denom(self) -> Nat {
        self.den
    }

    /// Constructs the canonical reduced fraction `n / d` for positive `n, d`.
    pub open(pub) fn new(n: Nat, d: Nat) -> (q: FracPerm)
        requires n > 0 && d > 0
        ensures q.numer() * d == n * q.denom()
    {
        let g = n.gcd(d);
        FracPerm { num: n / g, den: d / g }
    }

    /// Full write permission `1 / 1`.
    pub open(pub) fn full() -> (q: FracPerm)
        ensures q.numer() == 1 && q.denom() == 1 && q.valid()
    {
        FracPerm { num: 1, den: 1 }
    }

    /// Half read permission `1 / 2`.
    pub open(pub) fn half() -> (q: FracPerm)
        ensures q.numer() == 1 && q.denom() == 2 && q.valid()
    {
        FracPerm { num: 1, den: 2 }
    }

    /// Splits a fractional permission into two equal halves whose sum equals `self`.
    pub open(pub) fn split(self) -> (halves: (FracPerm, FracPerm))
        ensures halves.0.op(halves.1) == self
    {
        let h = FracPerm::new(self.num, self.den * 2);
        (h, h)
    }

    /// Cross-multiplication equality for canonical reduced fractions.
    pub law eq_of_cross_mul(a: FracPerm, b: FracPerm)
        requires a.numer() * b.denom() == b.numer() * a.denom()
        ensures a == b
        by crush([FracPerm::numer, FracPerm::denom, Nat::gcd]);
}

impl GhostRa for FracPerm {
    open(pub) fn valid(self) -> Prop {
        self.num <= self.den
    }

    open(pub) fn op(self, other: FracPerm) -> FracPerm {
        FracPerm::new(self.num * other.den + other.num * self.den, self.den * other.den)
    }

    open(pub) fn core(self) -> Option<FracPerm> {
        Option::None
    }

    law op_assoc(a, b, c) by crush([FracPerm::op, FracPerm::new, FracPerm::eq_of_cross_mul]);
    law op_comm(a, b) by crush([FracPerm::op, FracPerm::new, FracPerm::eq_of_cross_mul]);
    law valid_op_l(a, b) by crush([FracPerm::op, FracPerm::new, FracPerm::valid]);
    law core_id(a, c) by crush([FracPerm::core]);
    law core_idem(a, c) by crush([FracPerm::core]);
    law core_mono(a, b, ca) by crush([FracPerm::core]);
}

/// Splitting any `FracPerm` and recombining its halves recovers the original permission.
#[simp]
pub law frac_split_join(p: FracPerm)
    ensures p.split().0.op(p.split().1) == p
    by crush([FracPerm::split, FracPerm::op, FracPerm::new, FracPerm::eq_of_cross_mul]);

/// Two halves combine to full permission `1`.
#[simp]
pub law frac_half_join()
    ensures FracPerm::half().op(FracPerm::half()) == FracPerm::full()
    by crush([FracPerm::half, FracPerm::full, FracPerm::op, FracPerm::new, FracPerm::eq_of_cross_mul]);

/// Full permission `1` is exclusive: no positive fraction can validly compose with `FracPerm::full()`.
#[simp]
pub law frac_full_exclusive(q: FracPerm)
    ensures !FracPerm::full().op(q).valid()
    by crush([FracPerm::full, FracPerm::op, FracPerm::new, FracPerm::valid]);

// ---- Instance 5: Auth<M> (authoritative/fragmental RA over M: UnitalRa) -----------------------------

/// Authoritative half of an `Auth<M>` resource: absent (`None`), sole authority `Auth(a)`, or
/// conflicting composition of two authorities (`Conflict`).
pub ghost enum AuthState<M> {
    /// No authoritative ownership held.
    None,
    /// Sole authoritative snapshot `● a`.
    Auth(M),
    /// Invalid composition of two authoritative snapshots.
    Conflict,
}

impl<M> Copy for AuthState<M> {
    open(pub) fn copy(&self) -> (r: AuthState<M>)
        ensures r == *self
    {
        *self
    }
}

/// Authoritative resource algebra `Auth<M>` over a unital resource algebra `M: UnitalRa`.
///
/// Combines an optional sole authoritative state `● a` with a composable fragment `◯ b`. Validity
/// enforces that whenever `● a` is present, `a` is valid and the fragment `b` is included in `a`
/// (`included(b, a)`).
pub ghost struct Auth<M> {
    /// Optional authoritative half (`● a`).
    pub auth: AuthState<M>,
    /// Fragmental half (`◯ b`).
    pub frag: M,
}

impl<M> Copy for Auth<M> {
    open(pub) fn copy(&self) -> (r: Auth<M>)
        ensures r == *self
    {
        *self
    }
}

impl<M: UnitalRa> Auth<M> {
    /// Authoritative-only element `● a` (with unit fragment).
    pub open(pub) fn auth_only(a: M) -> Auth<M> {
        Auth { auth: AuthState::Auth(a), frag: M::unit() }
    }

    /// Fragment-only element `◯ b` (with no authority).
    pub open(pub) fn frag_only(b: M) -> Auth<M> {
        Auth { auth: AuthState::None, frag: b }
    }

    /// Combined authoritative-and-fragment element `● a · ◯ b`.
    pub open(pub) fn both(a: M, b: M) -> Auth<M> {
        Auth { auth: AuthState::Auth(a), frag: b }
    }
}

impl<M: UnitalRa> GhostRa for Auth<M> {
    open(pub) fn valid(self) -> Prop {
        match self.auth {
            AuthState::None => self.frag.valid(),
            AuthState::Auth(a) => a.valid() && included(self.frag, a),
            AuthState::Conflict => false,
        }
    }

    open(pub) fn op(self, other: Auth<M>) -> Auth<M> {
        let merged = match (self.auth, other.auth) {
            (AuthState::None, a) => a,
            (a, AuthState::None) => a,
            _ => AuthState::Conflict,
        };
        Auth { auth: merged, frag: self.frag.op(other.frag) }
    }

    open(pub) fn core(self) -> Option<Auth<M>> {
        match self.frag.core() {
            Option::Some(c) => Option::Some(Auth::frag_only(c)),
            Option::None => Option::Some(Auth::frag_only(M::unit())),
        }
    }

    law op_assoc(a, b, c) by crush([Auth::op, M::op_assoc]);
    law op_comm(a, b) by crush([Auth::op, M::op_comm]);
    law valid_op_l(a, b) {
        match (a.auth, b.auth) {
            (AuthState::None, AuthState::None) => by crush([Auth::op, Auth::valid, M::valid_op_l]),
            (AuthState::None, AuthState::Auth(m)) => {
                assert inc: included(a.frag, m) by crush([Auth::op, Auth::valid, included, M::op_assoc]);
                by crush([Auth::valid, included_valid(a.frag, m), inc])
            }
            (AuthState::Auth(m), AuthState::None) => {
                by crush([Auth::op, Auth::valid, included, M::op_assoc])
            }
            _ => by crush([Auth::op, Auth::valid]),
        }
    }
    law core_id(a, c) by crush([Auth::core, Auth::frag_only, Auth::op, M::core_id, M::unit_l]);
    law core_idem(a, c) by crush([Auth::core, Auth::frag_only, M::core_idem, M::core_unit]);
    law core_mono(a, b, ca) by crush([Auth::core, Auth::frag_only, Auth::op, M::core_mono, M::unit_l]);
}

impl<M: UnitalRa> UnitalRa for Auth<M> {
    open(pub) fn unit() -> Auth<M> {
        Auth::frag_only(M::unit())
    }

    law unit_valid() by simp([Auth::unit, Auth::frag_only, Auth::valid, M::unit_valid]);
    law unit_l(a) by crush([Auth::unit, Auth::frag_only, Auth::op, M::unit_l]);
    law core_unit() by simp([Auth::unit, Auth::frag_only, Auth::core, M::core_unit]);
}

/// Validity of `Auth::both(a, b)` holds iff `a.valid() && included(b, a)`.
#[simp]
pub law auth_both_valid<M: UnitalRa>(a: M, b: M)
    ensures Auth::both(a, b).valid() <==> (a.valid() && included(b, a))
    by simp([Auth::both, Auth::valid]);

/// Two authoritative halves `● a` and `● b` cannot validly compose.
#[simp]
pub law auth_auth_exclusive<M: UnitalRa>(a: M, b: M)
    ensures !Auth::auth_only(a).op(Auth::auth_only(b)).valid()
    by simp([Auth::auth_only, Auth::op, Auth::valid]);

/// Composing two fragments composes their underlying resources.
#[simp]
pub law auth_frag_op<M: UnitalRa>(a: M, b: M)
    ensures Auth::frag_only(a).op(Auth::frag_only(b)) == Auth::frag_only(a.op(b))
    by simp([Auth::frag_only, Auth::op]);

/// `Auth::both(a, b)` equals `● a · ◯ b`.
#[simp]
pub law auth_both_eq_op<M: UnitalRa>(a: M, b: M)
    ensures Auth::both(a, b) == Auth::auth_only(a).op(Auth::frag_only(b))
    by simp([Auth::both, Auth::auth_only, Auth::frag_only, Auth::op, M::unit_l]);

/// Fundamental authoritative update theorem: any `local_update(a1, b1, a2, b2)` induces a
/// frame-preserving update `Auth::both(a1, b1) ~~> Auth::both(a2, b2)`.
pub law auth_update<M: UnitalRa>(a1: M, b1: M, a2: M, b2: M)
    requires upd: local_update(a1, b1, a2, b2)
    ensures fpu(Auth::both(a1, b1), Auth::both(a2, b2))
    by crush([fpu, local_update, Auth::both, Auth::op, Auth::valid, included, M::op_assoc, upd]);

/// Authoritative allocation update: `local_update(a1, ε, a2, b2)` yields `● a1 ~~> ● a2 · ◯ b2`.
pub law auth_update_alloc<M: UnitalRa>(a1: M, a2: M, b2: M)
    requires upd: local_update(a1, M::unit(), a2, b2)
    ensures fpu(Auth::auth_only(a1), Auth::both(a2, b2))
    by crush([Auth::auth_only, Auth::both, auth_update(a1, M::unit(), a2, b2), upd]);

/// Authoritative deallocation update: `local_update(a1, b1, a2, ε)` yields `● a1 · ◯ b1 ~~> ● a2`.
pub law auth_update_dealloc<M: UnitalRa>(a1: M, b1: M, a2: M)
    requires upd: local_update(a1, b1, a2, M::unit())
    ensures fpu(Auth::both(a1, b1), Auth::auth_only(a2))
    by crush([Auth::auth_only, Auth::both, auth_update(a1, b1, a2, M::unit()), upd]);

/// Eliminates valid `Auth::both(a, b)` into `a.valid()` and `included(b, a)`.
#[elim]
pub law auth_both_included<M: UnitalRa>(a: M, b: M)
    requires Auth::both(a, b).valid()
    ensures a.valid() && included(b, a)
    by simp([auth_both_valid]);

/// Agreement for `Auth<Option<Excl<T>>>`: valid `● Some(Own(a)) · ◯ Some(Own(b))` forces `a == b`.
#[elim]
pub law auth_option_excl_agree<T>(a: T, b: T)
    requires Auth::both(Option::Some(Excl::Own(a)), Option::Some(Excl::Own(b))).valid()
    ensures a == b
    by crush([auth_both_valid, included, Option::op, Excl::op]);
