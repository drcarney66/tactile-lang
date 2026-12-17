//! Requirement-safety extraction from Core₀ model links (`core_eq_safe_req`, `pcb/model/safe.tl`).
//!
//! Ghost-only laws bound 1-to-1 to `pcb/lean/Model.lean` (`Pcb.core_eq_safe_req_of_safe`,
//! `Pcb.core_eq_safe_req`), discharging the `safe_req(p, f, a, s)` source-safety premise of
//! backward refinement.

use crate::blk::syntax::Prog;
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::val::Val;
use crate::dialect::FunId;
pub use crate::model::lemmas::{core_eq, core_eq_model, core_eq_safe, core_eq_safe_model, core_eq_to_safe};
use crate::refine::{prog_req, safe_req};
use lang::ghost_num::Prop;
use lang::seq::Seq;

/// **Safe-Model Requirement Safety (`core_eq_safe_req_of_safe`):**
/// Already `core_eq_safe(p, f)` (`ObsSafe` alone, without `ObsPost`) guarantees `safe_req(p, f, a, s)`
/// from any `prog_req(p, f, a, s)` entry configuration: Core₀ never reaches `Out::Stuck`, and every
/// reached sub-call at any nesting level satisfies its callee's `requires` (`Pcb.core_eq_safe_req_of_safe`).
#[kernel("Pcb.core_eq_safe_req_of_safe")]
pub law core_eq_safe_req_of_safe<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    a: Seq<Val>,
    s: CoreTrace,
)
    requires core_eq_safe(p, f) && prog_req(p, f, a, s)
    ensures safe_req(p, f, a, s);

/// **Model-Link Requirement Safety (`core_eq_safe_req`):**
/// A function whose full model link `core_eq(p, f, ens)` holds executes requirement-safely
/// (`safe_req(p, f, a, s)`) from every `prog_req(p, f, a, s)` initial configuration (`Pcb.core_eq_safe_req`).
#[kernel("Pcb.core_eq_safe_req")]
pub law core_eq_safe_req<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    ens: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
    a: Seq<Val>,
    s: CoreTrace,
)
    requires core_eq(p, f, ens) && prog_req(p, f, a, s)
    ensures safe_req(p, f, a, s);
