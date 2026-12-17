//! Readable proof-model outcomes `Outcome<T>`, fuel monotonicity, and four partiality shapes (`pcb/model/outcome.tl`).
//!
//! Ghost-only definitions and laws bound 1-to-1 to `pcb/lean/Model.lean` (`Pcb.Outcome`,
//! `Pcb.Outcome.traps`, `Pcb.Outcome.isOk`, `Pcb.Outcome.trap_code`, `Pcb.Outcome.trap_site`,
//! `Pcb.Outcome.trap_kind`, `Pcb.Outcome.map`, `Pcb.Outcome.bind`, `Pcb.FuelMono`,
//! `Pcb.fuelMono_const`, `Pcb.fuelMono_bind`, `Pcb.fuelMono_branch`, `Pcb.fuelMono_det`,
//! `Pcb.CoreModelRes`, `Pcb.CoreModelComp`, `Pcb.modelOfTotal`, `Pcb.modelOfTrap`,
//! `Pcb.modelOfDiv`, `Pcb.modelOfDivTrap`, `Pcb.modelSeq`, `Pcb.modelDelay`,
//! `Pcb.ModelTrapFree`, `Pcb.ValCodec`)..
//!

use crate::corelang::trace::CoreTrace;
use crate::corelang::val::Val;
use crate::dialect::{TrapCode, TrapKind};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;

// ============================================================================
// 1. `Outcome<T>` for `trap`-Capable Proof Models
// ============================================================================

/// Outcome of a `trap`-capable function's readable proof model (`Pcb.Outcome`).
#[kernel("Pcb.Outcome")]
pub ghost enum Outcome<T> {
    /// Clean return value `v` (`Pcb.Outcome.ok`).
    Ok(T),
    /// Located runtime trap carrying `TrapCode { kind, fun, site }` (`Pcb.Outcome.trap`).
    Trap(TrapCode),
}

impl<T> Outcome<T> {
    /// Whether `self` trapped (`!g(args).traps()` obligation at `trap` call sites; `Pcb.Outcome.traps`).
    #[kernel("Pcb.Outcome.traps")]
    pub fn traps(self) -> (t: bool)
        ensures t <==> (match self { Outcome::Trap(_) => true, Outcome::Ok(_) => false });

    /// Whether `self` returned normally (`Pcb.Outcome.isOk`).
    #[kernel("Pcb.Outcome.isOk")]
    pub fn is_ok(self) -> (ok: bool)
        ensures ok <==> (match self { Outcome::Ok(_) => true, Outcome::Trap(_) => false });

    /// Extracts the `TrapCode` of a trapped `Outcome`, or `Option::None` on `Outcome::Ok` (`Pcb.Outcome.trap_code`).
    #[kernel("Pcb.Outcome.trap_code")]
    pub fn trap_code(self) -> Option<TrapCode>;

    /// Extracts the site index of a trapped `Outcome` (`f(x).trap_site() != Option::Some(s)`; `Pcb.Outcome.trap_site`).
    #[kernel("Pcb.Outcome.trap_site")]
    pub fn trap_site(self) -> Option<Nat>;

    /// Extracts the `TrapKind` of a trapped `Outcome` (`Pcb.Outcome.trap_kind`).
    #[kernel("Pcb.Outcome.trap_kind")]
    pub fn trap_kind(self) -> Option<TrapKind>;

    /// Functorial map over `Outcome::Ok`, preserving `Outcome::Trap` (`Pcb.Outcome.map`).
    #[kernel("Pcb.Outcome.map")]
    pub fn map<U>(self, f: ghost fn(T) -> U) -> Outcome<U>;

    /// Monadic bind propagating `Outcome::Trap` (`Pcb.Outcome.bind`).
    #[kernel("Pcb.Outcome.bind")]
    pub fn bind<U>(self, f: ghost fn(T) -> Outcome<U>) -> Outcome<U>;

    /// `Outcome::Ok(v).traps() == false` (`Pcb.Outcome.traps_ok`).
    #[kernel("Pcb.Outcome.traps_ok")]
    pub law traps_ok(v: T)
        ensures Outcome::Ok(v).traps() == false;

    /// `Outcome::Trap(c).traps() == true` (`Pcb.Outcome.traps_trap`).
    #[kernel("Pcb.Outcome.traps_trap")]
    pub law traps_trap(c: TrapCode)
        ensures Outcome::<T>::Trap(c).traps() == true;

    /// `o.traps() == false` iff `exists v: T { o == Outcome::Ok(v) }` (`Pcb.Outcome.traps_eq_false_iff`).
    #[kernel("Pcb.Outcome.traps_eq_false_iff")]
    pub law traps_eq_false_iff(o: Outcome<T>)
        ensures (o.traps() == false) <==> (exists v: T { o == Outcome::Ok(v) });

    /// `o.trap_site() != Option::Some(s)` iff no `Outcome::Trap(c)` has `c.site == s` (`Pcb.Outcome.trap_site_ne_some_iff`).
    #[kernel("Pcb.Outcome.trap_site_ne_some_iff")]
    pub law trap_site_ne_some_iff(o: Outcome<T>, s: Nat)
        ensures (o.trap_site() != Option::Some(s))
            <==> (forall c: TrapCode { o == Outcome::Trap(c) ==> c.site != s });
}

// ============================================================================
// 2. Fuel Monotonicity (`FuelMono`) for Fuel-Indexed (`div`) Models
// ============================================================================

/// Fuel monotonicity for fuel-indexed model computations (`ghost fn(Nat) -> Option<T>`):
/// more fuel never alters a finished model result (`Pcb.FuelMono`).
#[kernel("Pcb.FuelMono")]
pub ghost fn fuel_mono<T>(m: ghost fn(Nat) -> Option<T>) -> Prop;

/// Monotonicity Lemma 1: pure / fuel-independent computation (`Pcb.fuelMono_const`).
#[kernel("Pcb.fuelMono_const")]
pub law fuel_mono_const<T>(res: Option<T>)
    ensures fuel_mono(|_k: Nat| -> Option<T> { res });

/// Monotonicity Lemma 2: sequential bind of fuel-monotonic computations (`Pcb.fuelMono_bind`).
#[kernel("Pcb.fuelMono_bind")]
pub law fuel_mono_bind<A, B>(
    m1: ghost fn(Nat) -> Option<A>,
    m2: ghost fn(A) -> ghost fn(Nat) -> Option<B>,
)
    requires fuel_mono(m1) && (forall a: A { fuel_mono(m2(a)) })
    ensures fuel_mono(|k: Nat| -> Option<B> {
        match m1(k) {
            Option::None => Option::None,
            Option::Some(a) => m2(a)(k),
        }
    });

/// Monotonicity Lemma 3: conditional branching of fuel-monotonic computations (`Pcb.fuelMono_branch`).
#[kernel("Pcb.fuelMono_branch")]
pub law fuel_mono_branch<T>(
    cond: bool,
    m_true: ghost fn(Nat) -> Option<T>,
    m_false: ghost fn(Nat) -> Option<T>,
)
    requires fuel_mono(m_true) && fuel_mono(m_false)
    ensures fuel_mono(|k: Nat| -> Option<T> {
        if cond { m_true(k) } else { m_false(k) }
    });

/// Determinism of any `fuel_mono` computation across arbitrary fuel bounds `k1` and `k2` (`Pcb.fuelMono_det`).
#[kernel("Pcb.fuelMono_det")]
pub law fuel_mono_det<T>(
    m: ghost fn(Nat) -> Option<T>,
    k1: Nat,
    k2: Nat,
    v1: T,
    v2: T,
)
    requires fuel_mono(m) && m(k1) == Option::Some(v1) && m(k2) == Option::Some(v2)
    ensures v1 == v2;

// ============================================================================
// 3. Uniform Core₀ Model Computations & All Four Partiality Shapes
// ============================================================================

/// Result of a Core₀ model run over encoded Core values and world trace (`Pcb.CoreModelRes`).
pub ghost type CoreModelRes = Outcome<(Seq<Val>, CoreTrace)>;

/// Fuel-indexed Core₀ model computation (`Option::None` denotes model fuel exhaustion; `Pcb.CoreModelComp`).
pub ghost type CoreModelComp = ghost fn(Nat) -> Option<CoreModelRes>;

/// Row 1: total, trap-free model `X -> T` lifted to `CoreModelComp` (`Pcb.modelOfTotal`).
#[kernel("Pcb.modelOfTotal")]
pub ghost fn model_of_total(
    f: ghost fn(Seq<Val>, CoreTrace) -> (Seq<Val>, CoreTrace),
    args: Seq<Val>,
    tr: CoreTrace,
) -> CoreModelComp;

/// Row 2: `trap`, non-`div` model `X -> Outcome<T>` lifted to `CoreModelComp` (`Pcb.modelOfTrap`).
#[kernel("Pcb.modelOfTrap")]
pub ghost fn model_of_trap(
    f: ghost fn(Seq<Val>, CoreTrace) -> CoreModelRes,
    args: Seq<Val>,
    tr: CoreTrace,
) -> CoreModelComp;

/// Row 3: `div`, trap-free model `Nat -> X -> Option<T>` lifted to `CoreModelComp` (`Pcb.modelOfDiv`).
#[kernel("Pcb.modelOfDiv")]
pub ghost fn model_of_div(
    f: ghost fn(Nat, Seq<Val>, CoreTrace) -> Option<(Seq<Val>, CoreTrace)>,
    args: Seq<Val>,
    tr: CoreTrace,
) -> CoreModelComp;

/// Row 4: `div` and `trap` model `Nat -> X -> Option<Outcome<T>>` (`Pcb.modelOfDivTrap`).
#[kernel("Pcb.modelOfDivTrap")]
pub ghost fn model_of_div_trap(
    f: ghost fn(Nat, Seq<Val>, CoreTrace) -> Option<CoreModelRes>,
    args: Seq<Val>,
    tr: CoreTrace,
) -> CoreModelComp;

/// `model_of_total` is unconditionally fuel-monotonic (`Pcb.fuelMono_modelOfTotal`).
#[kernel("Pcb.fuelMono_modelOfTotal")]
pub law fuel_mono_model_of_total(
    f: ghost fn(Seq<Val>, CoreTrace) -> (Seq<Val>, CoreTrace),
    args: Seq<Val>,
    tr: CoreTrace,
)
    ensures fuel_mono(model_of_total(f, args, tr));

/// `model_of_trap` is unconditionally fuel-monotonic (`Pcb.fuelMono_modelOfTrap`).
#[kernel("Pcb.fuelMono_modelOfTrap")]
pub law fuel_mono_model_of_trap(
    f: ghost fn(Seq<Val>, CoreTrace) -> CoreModelRes,
    args: Seq<Val>,
    tr: CoreTrace,
)
    ensures fuel_mono(model_of_trap(f, args, tr));

/// `model_of_div` inherits fuel monotonicity from `f` (`Pcb.fuelMono_modelOfDiv`).
#[kernel("Pcb.fuelMono_modelOfDiv")]
pub law fuel_mono_model_of_div(
    f: ghost fn(Nat, Seq<Val>, CoreTrace) -> Option<(Seq<Val>, CoreTrace)>,
    args: Seq<Val>,
    tr: CoreTrace,
)
    requires fuel_mono(|k: Nat| -> Option<(Seq<Val>, CoreTrace)> { f(k, args, tr) })
    ensures fuel_mono(model_of_div(f, args, tr));

/// Sequential `Outcome` bind on `CoreModelComp` computations (`Pcb.modelSeq`).
#[kernel("Pcb.modelSeq")]
pub ghost fn model_seq(
    m1: CoreModelComp,
    m2: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
) -> CoreModelComp;

/// One-tick delayed `CoreModelComp` for fuel-indexed (`div`) loop back-edges and recursive calls (`Pcb.modelDelay`).
#[kernel("Pcb.modelDelay")]
pub ghost fn model_delay(m: CoreModelComp) -> CoreModelComp;

/// `model_delay` preserves `fuel_mono` (`Pcb.fuelMono_modelDelay`).
#[kernel("Pcb.fuelMono_modelDelay")]
pub law fuel_mono_model_delay(m: CoreModelComp)
    requires fuel_mono(m)
    ensures fuel_mono(model_delay(m));

/// Trap-free predicate on a `CoreModelComp`: no fuel bound yields `Outcome::Trap` (`Pcb.ModelTrapFree`).
#[kernel("Pcb.ModelTrapFree")]
pub ghost fn model_trap_free(m: CoreModelComp) -> Prop;

/// `model_of_total` is unconditionally trap-free (`Pcb.modelOfTotal_trapFree`).
#[kernel("Pcb.modelOfTotal_trapFree")]
pub law model_of_total_trap_free(
    f: ghost fn(Seq<Val>, CoreTrace) -> (Seq<Val>, CoreTrace),
    args: Seq<Val>,
    tr: CoreTrace,
)
    ensures model_trap_free(model_of_total(f, args, tr));

/// `model_of_div` is unconditionally trap-free (`Pcb.modelOfDiv_trapFree`).
#[kernel("Pcb.modelOfDiv_trapFree")]
pub law model_of_div_trap_free(
    f: ghost fn(Nat, Seq<Val>, CoreTrace) -> Option<(Seq<Val>, CoreTrace)>,
    args: Seq<Val>,
    tr: CoreTrace,
)
    ensures model_trap_free(model_of_div(f, args, tr));

/// Calling a trap-free `m_callee` followed by a trap-free `m_cont` yields a trap-free `model_seq` (`Pcb.modelSeq_trapFree`).
#[kernel("Pcb.modelSeq_trapFree")]
pub law model_seq_trap_free(
    m_callee: CoreModelComp,
    m_cont: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires model_trap_free(m_callee)
        && (forall res_vals: Seq<Val>, s_out: CoreTrace {
            (exists k: Nat { m_callee(k) == Option::Some(Outcome::Ok((res_vals, s_out))) })
                ==> model_trap_free(m_cont(res_vals, s_out))
        })
    ensures model_trap_free(model_seq(m_callee, m_cont));

/// Typed encoding/decoding bridge between a statement-level domain `T` and Core `Seq<Val>` (`Pcb.ValCodec`).
#[kernel("Pcb.ValCodec")]
pub ghost struct ValCodec<T> {
    /// Encodes a statement-level value into Core `Seq<Val>`.
    pub enc: ghost fn(T) -> Seq<Val>,
    /// Decodes a Core `Seq<Val>` back into `Option<T>`.
    pub dec: ghost fn(Seq<Val>) -> Option<T>,
    /// Round-trip identity `dec(enc(x)) == Option::Some(x)`.
    pub dec_enc: Proof[forall x: T { (self.dec)((self.enc)(x)) == Option::Some(x) }],
}
