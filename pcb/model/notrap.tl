//! Site-safety extraction (`no_trap_of_core_eq`) and `Fact`/`Cites` discharge bridges (`pcb/model/notrap.tl`).
//!
//! Ghost-only definitions and laws bound 1-to-1 to `pcb/lean/NoTrap.lean` (`Pcb.funNoTrapRow`,
//! `Pcb.funNoTrapRow_spec`, `Pcb.wf_fun_exists`, `Pcb.no_trap_any_code_of_core_eq`,
//! `Pcb.no_trap_of_core_eq`, `Pcb.no_trap_of_core_eq_bool`, `Pcb.no_trap_of_full_core_eq`,
//! `Pcb.no_trap_from_pre`, `Pcb.no_trap_of_core_eq_trap_fn`, `Pcb.core_fact_notrap_holds`,
//! `Pcb.core_fact_use_holds`, `Pcb.fact_notrap_of_core_eq`, `Pcb.fact_use_of_core_eq`,
//! `Pcb.cites_hold_prog_of_core_eq`, `Pcb.cites_hold_of_no_facts`).
//!
//! Proves that any `wf` non-`trap` Core function whose safe model link `core_eq_safe` holds
//! never traps at any site `s`, supplying the `NoTrap` facts that lowerings cite to drop runtime
//! checks.

use crate::blk::sem::{Out, run_fun};
use crate::blk::syntax::{Fun, Prog};
use crate::blk::wf::wf;
use crate::check::{Cites, Fact, cites_hold, cites_hold_prog};
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::trace::{CoreTrace, Oracle};
use crate::corelang::val::Val;
use crate::dialect::{DialectReq, FunId, TrapCode, TrapKind};
use crate::model::lemmas::{core_eq, core_eq_safe, core_eq_safe_model};
use crate::model::outcome::{CoreModelComp, CoreModelRes};
use crate::refine::{prog_req, safe_req};
use crate::sim::rule::{Rule, SymEnv, rule_check};
use crate::sim::witness::FactUse;
use crate::spec::{NoTrap, no_trap};
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;

/// Decidable check that `f` exists in `p` and its contract has no `trap` row (`Pcb.funNoTrapRow`).
#[kernel("Pcb.funNoTrapRow")]
pub ghost fn fun_no_trap_row<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>, f: FunId) -> bool;

/// `fun_no_trap_row(p, f) == true` implies `!fd.spec.contract.rows.has_trap` for `f`'s definition (`Pcb.funNoTrapRow_spec`).
#[kernel("Pcb.funNoTrapRow_spec")]
pub law fun_no_trap_row_spec<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fd: Fun<CoreD<Wo, X>>,
)
    requires fun_no_trap_row(p, f) == true && p.funs.get(f) == Option::Some(fd)
    ensures fd.spec.contract.rows.has_trap == false;

/// `wf(p, f) == true` implies `f` exists in `p.funs` (`Pcb.wf_fun_exists`).
#[kernel("Pcb.wf_fun_exists")]
pub law wf_fun_exists<Wo: Oracle, X: Exts>(p: &Prog<CoreD<Wo, X>>, f: FunId)
    requires wf(p, f) == true
    ensures exists fd: Fun<CoreD<Wo, X>> { p.funs.get(f) == Option::Some(fd) };

/// A well-formed non-`trap` Core function with `core_eq_safe` never ends in `Out::Trapped(code)` at any site (`Pcb.no_trap_any_code_of_core_eq`).
#[kernel("Pcb.no_trap_any_code_of_core_eq")]
pub law no_trap_any_code_of_core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    a: Seq<Val>,
    tr: CoreTrace,
    m: Nat,
    code: TrapCode,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
        && safe_req(p, f, a, tr)
    ensures run_fun(p, m, f, a, tr) != Option::Some(Out::Trapped(code));

/// **Site-Safety Extraction (`no_trap_of_core_eq`):**
/// A `wf` non-`trap` function `f` whose safe model link `core_eq_safe(p, f)` holds satisfies
/// `no_trap(p, NoTrap { fun: f, site: s })` at every site `s` (`Pcb.no_trap_of_core_eq`).
#[kernel("Pcb.no_trap_of_core_eq")]
pub law no_trap_of_core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
    ensures no_trap(p, NoTrap { fun: f, site: s });

/// Boolean-hygiene variant of `no_trap_of_core_eq` taking `fun_no_trap_row(p, f) == true` (`Pcb.no_trap_of_core_eq_bool`).
#[kernel("Pcb.no_trap_of_core_eq_bool")]
pub law no_trap_of_core_eq_bool<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
)
    requires wf(p, f) == true && fun_no_trap_row(p, f) == true && core_eq_safe(p, f)
    ensures no_trap(p, NoTrap { fun: f, site: s });

/// Full-model corollary deriving `no_trap` from `core_eq(p, f, ens)` (`Pcb.no_trap_of_full_core_eq`).
#[kernel("Pcb.no_trap_of_full_core_eq")]
pub law no_trap_of_full_core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
    ens: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq(p, f, ens)
    ensures no_trap(p, NoTrap { fun: f, site: s });

/// Direct `prog_req`-to-no-trap corollary combining `core_eq_safe_req_of_safe` and `no_trap_of_core_eq` (`Pcb.no_trap_from_pre`).
#[kernel("Pcb.no_trap_from_pre")]
pub law no_trap_from_pre<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
    a: Seq<Val>,
    tr: CoreTrace,
    m: Nat,
    kind: TrapKind,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
        && prog_req(p, f, a, tr)
    ensures run_fun(p, m, f, a, tr) != Option::Some(Out::Trapped(TrapCode { kind, fun: f, site: s }));

/// **Per-Site `NoTrap` Extraction for `trap` Functions (`no_trap_of_core_eq_trap_fn`):**
/// When a `trap` function's safe model is proved never to trap at site `s` (`out.trap_site() != Some(s)`),
/// `no_trap` holds at `{ fun: f, site: s }` so lowering may elide that single check (`Pcb.no_trap_of_core_eq_trap_fn`).
#[kernel("Pcb.no_trap_of_core_eq_trap_fn")]
pub law no_trap_of_core_eq_trap_fn<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
    model: ghost fn(Seq<Val>, CoreTrace) -> CoreModelComp,
)
    requires wf(p, f) == true
        && core_eq_safe_model(p, f, model)
        && (forall a: Seq<Val>, tr: CoreTrace, k: Nat, out: CoreModelRes {
            (prog_req(p, f, a, tr) && model(a, tr)(k) == Option::Some(out))
                ==> out.trap_site() != Option::Some(s)
        })
    ensures no_trap(p, NoTrap { fun: f, site: s });

/// `CoreD`-specialized `Fact::holds` unfolding for `NoTrap` (`Pcb.core_fact_notrap_holds`).
#[kernel("Pcb.core_fact_notrap_holds")]
pub law core_fact_notrap_holds<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    nt: NoTrap,
)
    ensures nt.holds(p, fid) <==> no_trap(p, nt);

/// `CoreD`-specialized `Fact::holds` unfolding for `FactUse` (`Pcb.core_fact_use_holds`).
#[kernel("Pcb.core_fact_use_holds")]
pub law core_fact_use_holds<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    fid: FunId,
    fu: FactUse,
)
    ensures fu.holds(p, fid) <==> no_trap(p, NoTrap { fun: fid, site: fu.site });

/// Discharges `NoTrap::holds` directly from `no_trap_of_core_eq` (`Pcb.fact_notrap_of_core_eq`).
#[kernel("Pcb.fact_notrap_of_core_eq")]
pub law fact_notrap_of_core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    s: Nat,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
    ensures (NoTrap { fun: f, site: s }).holds(p, f);

/// Discharges `FactUse::holds` directly from `no_trap_of_core_eq` (`Pcb.fact_use_of_core_eq`).
#[kernel("Pcb.fact_use_of_core_eq")]
pub law fact_use_of_core_eq<Wo: Oracle, X: Exts>(
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    fu: FactUse,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
    ensures fu.holds(p, f);

/// Discharges program-scoped `cites_hold_prog` from `no_trap_of_core_eq` (for `c.facts`) and
/// `rule_check` (for `c.rules`) (`Pcb.cites_hold_prog_of_core_eq`).
#[kernel("Pcb.cites_hold_prog_of_core_eq")]
pub law cites_hold_prog_of_core_eq<Wo: Oracle, X: Exts>(
    env: &SymEnv,
    p: &Prog<CoreD<Wo, X>>,
    f: FunId,
    c: &Cites,
)
    requires wf(p, f) == true
        && (forall fd: Fun<CoreD<Wo, X>> {
            p.funs.get(f) == Option::Some(fd) ==> fd.spec.contract.rows.has_trap == false
        })
        && core_eq_safe(p, f)
        && (forall i: Nat { i < c.rules.len() ==> rule_check(&c.rules.index_at(i)) == true })
    ensures cites_hold_prog(env, p, f, c);

/// Discharges `cites_hold` when `c.facts` is empty and every rule in `c.rules` passes `rule_check` (`Pcb.cites_hold_of_no_facts`).
#[kernel("Pcb.cites_hold_of_no_facts")]
pub law cites_hold_of_no_facts<A: DialectReq>(env: &SymEnv, fa: &Fun<A>, c: &Cites)
    requires c.facts == Seq::<FactUse>::empty()
        && (forall i: Nat { i < c.rules.len() ==> rule_check(&c.rules.index_at(i)) == true })
    ensures cites_hold(env, fa, c);
