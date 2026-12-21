//! Executable-to-spec soundness proofs for indexed CIC expressions (`kernel/proofs/expr_sound.tl`).
//!
//! Connects the indexed DAG representation, cached metadata (`loose_bvar_range`, `has_lvl_param`),
//! and stack-safe arena operations in `crate::expr` (`NameArena`, `ExprArena`, `ExprNode`,
//! `ExprMeta`, `mk_*`, `strip_mdata`, `lift_loose_bvars`, `instantiate1`, `instantiate_rev`,
//! `inst_level_params`) to the declarative `lean4lean` specification in `crate::spec::expr`
//! (`VExpr`, `lift_n`, `closed_n`, `level_wf`, `inst_l`, `inst_at`, `inst`, `inst_args`).
//!
//! 100% ghost-only: zero executable items and zero upward crate dependencies.

use crate::bignat::BigNat;
use crate::expr::{BVAR_MAX_EXCLUSIVE, ExprArena, ExprMeta, ExprNode, NAME_ANON, NameArena, NameNode};
use crate::level::{LevelArena, LevelNode};
use crate::proofs::bignat_sound::bignat_denote;
use crate::proofs::level_sound::{denote_level, level_arena_wf};
use crate::spec::env::{AllowedAxiomName, propext_name, quot_sound_name};
use crate::spec::expr::{
    VExpr, closed_inst_at_noop, closed_lift_noop, closed_n_mono, inst_l_commutes_inst,
    level_wf_inst_at, lift_n_compose, lift_n_zero, liftVar,
};
use crate::spec::level::{VLevel, VName, levels_inst, levels_wf, nat_max};
use crate::spec::typing::{nat_succ_name, nat_zero_name};
use lang::bool::bool;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- Section 1: Name, Level & Expression DAG Well-Formedness and Denotation -------------------------

/// Atomic node-level acyclicity for a single `NameNode` at index `id`.
pub open(pub) ghost fn name_node_acyclic_at(node: NameNode, id: Nat) -> Prop {
    match node {
        NameNode::Anon => true,
        NameNode::Str(p, _) => (p as Nat) < id,
        NameNode::Num(p, _) => (p as Nat) < id,
    }
}

/// Every parent index of `nodes[id]` is strictly `< id`, and `NAME_ANON` (`0`) is `NameNode::Anon`.
pub open(pub) ghost fn name_node_acyclic(nodes: Seq<NameNode>, id: Nat) -> Prop {
    id < nodes.len()
        && (id == (NAME_ANON as Nat) ==> nodes.index_at(id) == NameNode::Anon)
        && name_node_acyclic_at(nodes.index_at(id), id)
}

/// Global well-formedness invariant on a `NameNode` sequence.
pub open(pub) ghost fn name_nodes_wf(nodes: Seq<NameNode>) -> Prop {
    nodes.len() > 0
        && nodes.index_at(0) == NameNode::Anon
        && forall id: Nat { id < nodes.len() ==> name_node_acyclic_at(nodes.index_at(id), id) }
}

/// Global well-formedness invariant of `NameArena`.
pub open(pub) ghost fn name_arena_wf(arena: NameArena) -> Prop {
    name_nodes_wf(arena.nodes.view())
}

/// Fuel-bounded structural DAG denotation of `NameNode` (`decreases fuel`).
pub open(pub) ghost fn denote_name_go(fuel: Nat, nodes: Seq<NameNode>, id: Nat) -> VName
    decreases fuel
{
    if fuel == 0 {
        VName::anonymous
    } else if id >= nodes.len() {
        VName::anonymous
    } else {
        match nodes.index_at(id) {
            NameNode::Anon => VName::anonymous,
            NameNode::Str(p, s) => VName::str(denote_name_go(fuel - 1, nodes, p as Nat), s),
            NameNode::Num(p, n) => VName::num(denote_name_go(fuel - 1, nodes, p as Nat), n as Nat),
        }
    }
}

/// Denotes an arena name `id` as a declarative `VName` with sufficient fuel `id + 1`.
pub open(pub) ghost fn denote_name(nodes: Seq<NameNode>, id: Nat) -> VName {
    denote_name_go(id + 1, nodes, id)
}

/// Fuel-bounded structural DAG denotation of `LevelNode` (`decreases fuel`).
pub open(pub) ghost fn denote_level_go(fuel: Nat, lvls: Seq<LevelNode>, id: Nat) -> VLevel
    decreases fuel
{
    if fuel == 0 {
        VLevel::zero
    } else if id >= lvls.len() {
        VLevel::zero
    } else {
        match lvls.index_at(id) {
            LevelNode::Zero => VLevel::zero,
            LevelNode::Succ(a) => VLevel::succ(denote_level_go(fuel - 1, lvls, a as Nat)),
            LevelNode::Max(a, b) =>
                VLevel::max(denote_level_go(fuel - 1, lvls, a as Nat), denote_level_go(fuel - 1, lvls, b as Nat)),
            LevelNode::IMax(a, b) =>
                VLevel::imax(denote_level_go(fuel - 1, lvls, a as Nat), denote_level_go(fuel - 1, lvls, b as Nat)),
            LevelNode::Param(nid) => VLevel::param(nid as Nat),
        }
    }
}

/// Atomic node-level `has_param` accuracy for a single `LevelNode` at index `id`.
pub open(pub) ghost fn level_has_param_node(
    has_param: Seq<bool>,
    node: LevelNode,
    hp: bool,
    id: Nat,
) -> Prop {
    match node {
        LevelNode::Zero => hp == false,
        LevelNode::Param(_) => hp == true,
        LevelNode::Succ(a) => (a as Nat) < id && hp == has_param.index_at(a as Nat),
        LevelNode::Max(a, b) =>
            (a as Nat) < id && (b as Nat) < id
                && hp == (has_param.index_at(a as Nat) || has_param.index_at(b as Nat)),
        LevelNode::IMax(a, b) =>
            (a as Nat) < id && (b as Nat) < id
                && hp == (has_param.index_at(a as Nat) || has_param.index_at(b as Nat)),
    }
}

/// Exact structural recursive accuracy of the cached `has_param` vector on `LevelArena`.
pub open(pub) ghost fn level_has_param_structural(lvls: Seq<LevelNode>, has_param: Seq<bool>) -> Prop {
    has_param.len() == lvls.len()
        && forall id: Nat {
            id < lvls.len() ==> level_has_param_node(has_param, lvls.index_at(id), has_param.index_at(id), id)
        }
}

/// The cached `has_param` vector has one entry for each level node.
pub law level_hp_len_eq(lvls: Seq<LevelNode>, has_param: Seq<bool>)
    requires level_has_param_structural(lvls, has_param)
    ensures has_param.len() == lvls.len()
    by crush([level_has_param_structural]);

/// Accuracy of `has_param` on `LevelArena`: structural disjunction + semantic agreement with `denote_level`.
pub open(pub) ghost fn level_has_param_accurate(lvls: Seq<LevelNode>, has_param: Seq<bool>) -> Prop {
    level_has_param_structural(lvls, has_param)
        && forall id: Nat {
            id < lvls.len() && has_param.index_at(id) == false ==> denote_level(lvls, id).WF(0)
        }
}

/// Pointwise disjunction of `lvl_hp` over a universe argument ID list (mirrors `ExprArena::mk_const`).
pub open(pub) ghost fn levels_any_param(lvl_hp: Seq<bool>, ids: Seq<u32>) -> bool
    decreases ids.len()
{
    if ids.len() == 0 {
        false
    } else {
        let h: Nat = ids.index_at(0) as Nat;
        let hp_h: bool = if h < lvl_hp.len() { lvl_hp.index_at(h) } else { false };
        hp_h || levels_any_param(lvl_hp, ids.subrange(1, ids.len()))
    }
}

/// Pointwise denotation of a sequence of `LevelId`s into `Seq<VLevel>`.
pub open(pub) ghost fn denote_levels(lvls: Seq<LevelNode>, ids: Seq<u32>) -> Seq<VLevel>
    decreases ids.len()
{
    if ids.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(
            denote_level(lvls, ids.index_at(0) as Nat),
            denote_levels(lvls, ids.subrange(1, ids.len())),
        )
    }
}

/// Canonical Peano `VExpr` denotation for natural-number literals (`Nat.zero` / `Nat.succ`).
pub open(pub) ghost fn denote_nat_lit(n: Nat) -> VExpr
    decreases n
{
    if n == 0 {
        VExpr::r#const(nat_zero_name(), Seq::empty())
    } else {
        VExpr::app(VExpr::r#const(nat_succ_name(), Seq::empty()), denote_nat_lit(n - 1))
    }
}

/// Saturating subtraction on mathematical `Nat`.
pub open(pub) ghost fn nat_sat_sub(a: Nat, b: Nat) -> Nat {
    if a >= b { a - b } else { 0 }
}

/// Atomic node-level acyclicity and bounds invariant for a single `ExprNode` at index `id`.
pub open(pub) ghost fn expr_node_acyclic_at(lvls: Seq<LevelNode>, node: ExprNode, id: Nat) -> Prop {
    match node {
        ExprNode::BVar(i) => (i as Nat) < (BVAR_MAX_EXCLUSIVE as Nat),
        ExprNode::FVar(_) => true,
        ExprNode::Sort(l) => (l as Nat) < lvls.len(),
        ExprNode::Const(_, us) =>
            forall k: Nat { k < us.view().len() ==> (us.view().index_at(k) as Nat) < lvls.len() },
        ExprNode::App(f, a) => (f as Nat) < id && (a as Nat) < id,
        ExprNode::Lam(_, ty, body, _) => (ty as Nat) < id && (body as Nat) < id,
        ExprNode::ForallE(_, ty, body, _) => (ty as Nat) < id && (body as Nat) < id,
        ExprNode::LetE(_, ty, val, body, _) =>
            (ty as Nat) < id && (val as Nat) < id && (body as Nat) < id,
        ExprNode::LitNat(_) => true,
        ExprNode::LitStr(_) => true,
        ExprNode::MData(inner) => (inner as Nat) < id,
        ExprNode::Proj(_, _, s) => (s as Nat) < id,
    }
}

/// Acyclicity and bounds invariant for `nodes[id]`:
/// every child `ExprId` is `< id`, every `BVar(i)` has `i < BVAR_MAX_EXCLUSIVE`,
/// and every `LevelId` is `< lvls.len()`.
pub open(pub) ghost fn expr_node_acyclic(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat) -> Prop {
    id < nodes.len() && expr_node_acyclic_at(lvls, nodes.index_at(id), id)
}

/// Conjunction on `0`/`1`-valued domain indicators.
pub open(pub) ghost fn nat_and1(a: Nat, b: Nat) -> Nat {
    if a == 1 { b } else { 0 }
}

/// Fuel-bounded domain indicator: `1` if `nodes[id]` denotes to `Option::Some(_)`
/// (contains no reachable `FVar`, `LitStr`, or `Proj`, and finishes within `fuel`), `0` otherwise.
pub open(pub) ghost fn has_denote_go(fuel: Nat, nodes: Seq<ExprNode>, id: Nat) -> Nat
    decreases fuel
{
    if fuel == 0 {
        0
    } else if id >= nodes.len() {
        0
    } else {
        match nodes.index_at(id) {
            ExprNode::BVar(_) => 1,
            ExprNode::FVar(_) => 0,
            ExprNode::Sort(_) => 1,
            ExprNode::Const(_, _) => 1,
            ExprNode::App(f, a) =>
                nat_and1(has_denote_go(fuel - 1, nodes, f as Nat), has_denote_go(fuel - 1, nodes, a as Nat)),
            ExprNode::Lam(_, ty, body, _) =>
                nat_and1(has_denote_go(fuel - 1, nodes, ty as Nat), has_denote_go(fuel - 1, nodes, body as Nat)),
            ExprNode::ForallE(_, ty, body, _) =>
                nat_and1(has_denote_go(fuel - 1, nodes, ty as Nat), has_denote_go(fuel - 1, nodes, body as Nat)),
            ExprNode::LetE(_, _, val, body, _) =>
                nat_and1(has_denote_go(fuel - 1, nodes, val as Nat), has_denote_go(fuel - 1, nodes, body as Nat)),
            ExprNode::MData(inner) => has_denote_go(fuel - 1, nodes, inner as Nat),
            ExprNode::LitNat(_) => 1,
            ExprNode::LitStr(_) => 0,
            ExprNode::Proj(_, _, _) => 0,
        }
    }
}

/// Fuel-bounded value denotation of `nodes[id]` into `VExpr` (`decreases fuel`).
/// `LetE` denotes via zeta-instantiation `dbody.inst(dval)` and `MData` unwraps transparently.
pub open(pub) ghost fn denote_val_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
) -> VExpr
    decreases fuel
{
    if fuel == 0 {
        VExpr::bvar(0)
    } else if id >= nodes.len() {
        VExpr::bvar(0)
    } else {
        match nodes.index_at(id) {
            ExprNode::BVar(i) => VExpr::bvar(i as Nat),
            ExprNode::FVar(_) => VExpr::bvar(0),
            ExprNode::Sort(l) => VExpr::sort(denote_level(lvls, l as Nat)),
            ExprNode::Const(nid, us) =>
                VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
            ExprNode::App(f, a) =>
                VExpr::app(
                    denote_val_go(fuel - 1, names, lvls, nodes, f as Nat),
                    denote_val_go(fuel - 1, names, lvls, nodes, a as Nat),
                ),
            ExprNode::Lam(_, ty, body, _) =>
                VExpr::lam(
                    denote_val_go(fuel - 1, names, lvls, nodes, ty as Nat),
                    denote_val_go(fuel - 1, names, lvls, nodes, body as Nat),
                ),
            ExprNode::ForallE(_, ty, body, _) =>
                VExpr::forallE(
                    denote_val_go(fuel - 1, names, lvls, nodes, ty as Nat),
                    denote_val_go(fuel - 1, names, lvls, nodes, body as Nat),
                ),
            ExprNode::LetE(_, _, val, body, _) =>
                denote_val_go(fuel - 1, names, lvls, nodes, body as Nat)
                    .inst(denote_val_go(fuel - 1, names, lvls, nodes, val as Nat)),
            ExprNode::MData(inner) => denote_val_go(fuel - 1, names, lvls, nodes, inner as Nat),
            ExprNode::LitNat(bn) => denote_nat_lit(bignat_denote(bn)),
            ExprNode::LitStr(_) => VExpr::bvar(0),
            ExprNode::Proj(_, _, _) => VExpr::bvar(0),
        }
    }
}

/// Recursive DAG denotation of `nodes[id]` into `Option<VExpr>` with exact fuel `id + 1`.
/// `LetE` denotes via zeta-instantiation `dbody.inst(dval)` and `MData` unwraps transparently.
pub open(pub) ghost fn denote_expr(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
) -> Option<VExpr> {
    if has_denote_go(id + 1, nodes, id) == 1 {
        Option::Some(denote_val_go(id + 1, names, lvls, nodes, id))
    } else {
        Option::None
    }
}

/// Atomic node-level metadata accuracy for `node` paired with `m` at index `id`.
pub open(pub) ghost fn expr_meta_node_accurate(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    node: ExprNode,
    m: ExprMeta,
    id: Nat,
) -> Prop {
    match node {
        ExprNode::BVar(i) =>
            (m.loose_bvar_range as Nat) == (i as Nat) + 1
                && m.has_fvar == false
                && m.has_lvl_param == false,
        ExprNode::FVar(_) =>
            (m.loose_bvar_range as Nat) == 0
                && m.has_fvar == true
                && m.has_lvl_param == false,
        ExprNode::Sort(l) =>
            (l as Nat) < lvl_hp.len()
                && (m.loose_bvar_range as Nat) == 0
                && m.has_fvar == false
                && m.has_lvl_param == lvl_hp.index_at(l as Nat),
        ExprNode::Const(_, us) =>
            (m.loose_bvar_range as Nat) == 0
                && m.has_fvar == false
                && m.has_lvl_param == levels_any_param(lvl_hp, us.view()),
        ExprNode::App(f, a) =>
            (f as Nat) < id && (a as Nat) < id
                && (m.loose_bvar_range as Nat)
                    == nat_max(
                        meta.index_at(f as Nat).loose_bvar_range as Nat,
                        meta.index_at(a as Nat).loose_bvar_range as Nat,
                    )
                && m.has_fvar
                    == (meta.index_at(f as Nat).has_fvar || meta.index_at(a as Nat).has_fvar)
                && m.has_lvl_param
                    == (meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param),
        ExprNode::Lam(_, ty, body, _) =>
            (ty as Nat) < id && (body as Nat) < id
                && (m.loose_bvar_range as Nat)
                    == nat_max(
                        meta.index_at(ty as Nat).loose_bvar_range as Nat,
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    )
                && m.has_fvar
                    == (meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar)
                && m.has_lvl_param
                    == (meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param),
        ExprNode::ForallE(_, ty, body, _) =>
            (ty as Nat) < id && (body as Nat) < id
                && (m.loose_bvar_range as Nat)
                    == nat_max(
                        meta.index_at(ty as Nat).loose_bvar_range as Nat,
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    )
                && m.has_fvar
                    == (meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar)
                && m.has_lvl_param
                    == (meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param),
        ExprNode::LetE(_, ty, val, body, _) =>
            (ty as Nat) < id && (val as Nat) < id && (body as Nat) < id
                && (m.loose_bvar_range as Nat)
                    == nat_max(
                        nat_max(
                            meta.index_at(ty as Nat).loose_bvar_range as Nat,
                            meta.index_at(val as Nat).loose_bvar_range as Nat,
                        ),
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    )
                && m.has_fvar
                    == (meta.index_at(ty as Nat).has_fvar
                        || meta.index_at(val as Nat).has_fvar
                        || meta.index_at(body as Nat).has_fvar)
                && m.has_lvl_param
                    == (meta.index_at(ty as Nat).has_lvl_param
                        || meta.index_at(val as Nat).has_lvl_param
                        || meta.index_at(body as Nat).has_lvl_param),
        ExprNode::LitNat(_) =>
            (m.loose_bvar_range as Nat) == 0
                && m.has_fvar == false
                && m.has_lvl_param == false,
        ExprNode::LitStr(_) =>
            (m.loose_bvar_range as Nat) == 0
                && m.has_fvar == false
                && m.has_lvl_param == false,
        ExprNode::MData(inner) => (inner as Nat) < id && m == meta.index_at(inner as Nat),
        ExprNode::Proj(_, _, s) => (s as Nat) < id && m == meta.index_at(s as Nat),
    }
}

/// Exact recursive metadata accuracy for `meta[id]` (`loose_bvar_range`, `has_fvar`, `has_lvl_param`).
pub open(pub) ghost fn expr_meta_accurate(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
) -> Prop {
    id < nodes.len()
        && id < meta.len()
        && expr_meta_node_accurate(lvl_hp, meta, nodes.index_at(id), meta.index_at(id), id)
}

/// All nodes in `nodes` satisfy `expr_node_acyclic_at`.
pub open(pub) ghost fn expr_nodes_acyclic(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>) -> Prop {
    forall id: Nat { id < nodes.len() ==> expr_node_acyclic_at(lvls, nodes.index_at(id), id) }
}

/// All metadata entries in `meta` satisfy `expr_meta_node_accurate`.
pub open(pub) ghost fn expr_metas_accurate(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
) -> Prop {
    forall id: Nat {
        id < nodes.len() ==> expr_meta_node_accurate(lvl_hp, meta, nodes.index_at(id), meta.index_at(id), id)
    }
}

/// Sequence-level expression DAG well-formedness invariant.
pub open(pub) ghost fn expr_dag_wf(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
) -> Prop {
    meta.len() == nodes.len()
        && level_has_param_accurate(lvls, lvl_hp)
        && expr_nodes_acyclic(lvls, nodes)
        && expr_metas_accurate(lvl_hp, nodes, meta)
}

/// Global well-formedness invariant of `ExprArena` paired with `NameArena` and `LevelArena`.
pub open(pub) ghost fn expr_arena_wf(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
) -> Prop {
    name_arena_wf(names)
        && level_arena_wf(lvls)
        && expr_dag_wf(lvls.nodes.view(), lvls.has_param.view(), arena.nodes.view(), arena.meta.view())
}

// ---- Section 2: Pure Functional Specifications of `ExprArena` Operations ----------------------------

/// `1` if `n` is `ExprNode::MData(_)`, `0` otherwise.
pub open(pub) ghost fn is_mdata_node(n: ExprNode) -> Nat {
    match n {
        ExprNode::MData(_) => 1,
        _ => 0,
    }
}

/// Extracts the child `ExprId` of `ExprNode::MData(inner)` (or `0u32` otherwise).
pub open(pub) ghost fn mdata_inner_id(n: ExprNode) -> u32 {
    match n {
        ExprNode::MData(inner) => inner,
        _ => 0u32,
    }
}

/// Fuel-bounded recursive specification of `ExprArena::strip_mdata`.
pub open(pub) ghost fn strip_mdata_go(fuel: Nat, nodes: Seq<ExprNode>, id: Nat) -> Nat
    decreases fuel
{
    if fuel == 0 {
        id
    } else if id >= nodes.len() {
        id
    } else if is_mdata_node(nodes.index_at(id)) == 1 {
        strip_mdata_go(fuel - 1, nodes, mdata_inner_id(nodes.index_at(id)) as Nat)
    } else {
        id
    }
}

/// Pure recursive specification of `ExprArena::strip_mdata`.
pub open(pub) ghost fn strip_mdata_spec(nodes: Seq<ExprNode>, id: Nat) -> Nat {
    strip_mdata_go(id + 1, nodes, id)
}

/// Exact `BVar` index lift formula used by `ExprArena::lift_loose_bvars`.
pub open(pub) ghost fn lift_bvar_nat(i: Nat, start: Nat, delta: Nat) -> Nat {
    if i >= start { i + delta } else { i }
}

/// Fuel-bounded value specification of `ExprArena::lift_loose_bvars` including its `O(1)` fast path.
pub open(pub) ghost fn lift_val_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
) -> VExpr
    decreases fuel
{
    if fuel == 0 {
        VExpr::bvar(0)
    } else if id >= nodes.len() {
        VExpr::bvar(0)
    } else if (meta.index_at(id).loose_bvar_range as Nat) <= start {
        denote_val_go(fuel, names, lvls, nodes, id)
    } else {
        match nodes.index_at(id) {
            ExprNode::BVar(i) => VExpr::bvar(lift_bvar_nat(i as Nat, start, delta)),
            ExprNode::FVar(_) => VExpr::bvar(0),
            ExprNode::Sort(l) => VExpr::sort(denote_level(lvls, l as Nat)),
            ExprNode::Const(nid, us) =>
                VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
            ExprNode::App(f, a) =>
                VExpr::app(
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, f as Nat, start, delta),
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, a as Nat, start, delta),
                ),
            ExprNode::Lam(_, ty, body, _) =>
                VExpr::lam(
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, start, delta),
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, start + 1, delta),
                ),
            ExprNode::ForallE(_, ty, body, _) =>
                VExpr::forallE(
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, start, delta),
                    lift_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, start + 1, delta),
                ),
            ExprNode::LetE(_, _, val, body, _) =>
                lift_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, start + 1, delta)
                    .inst(lift_val_go(fuel - 1, names, lvls, nodes, meta, val as Nat, start, delta)),
            ExprNode::MData(inner) =>
                lift_val_go(fuel - 1, names, lvls, nodes, meta, inner as Nat, start, delta),
            ExprNode::LitNat(bn) => denote_nat_lit(bignat_denote(bn)),
            ExprNode::LitStr(_) => VExpr::bvar(0),
            ExprNode::Proj(_, _, _) => VExpr::bvar(0),
        }
    }
}

/// Pure recursive specification of `ExprArena::lift_loose_bvars` including its `O(1)` fast-path bailouts
/// (`delta == 0` at entry and `loose_bvar_range <= start` per node).
pub open(pub) ghost fn lift_expr_spec(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
) -> Option<VExpr> {
    if has_denote_go(id + 1, nodes, id) == 1 {
        Option::Some(if delta == 0 {
            denote_val_go(id + 1, names, lvls, nodes, id)
        } else {
            lift_val_go(id + 1, names, lvls, nodes, meta, id, start, delta)
        })
    } else {
        Option::None
    }
}

/// Generalized sequential instantiation of outermost-first `args` at binder depth `off`.
pub open(pub) ghost fn inst_args_at(body: VExpr, args: Seq<VExpr>, off: Nat) -> VExpr
    decreases args.len()
{
    if args.len() == 0 {
        body
    } else {
        inst_args_at(body, args.subrange(1, args.len()), off).instN(args.index_at(0), off)
    }
}

/// Every substitution argument in `subst` is closed (`closed_n(0)`).
pub open(pub) ghost fn subst_closed(subst: Seq<VExpr>) -> Prop {
    forall j: Nat { j < subst.len() ==> subst.index_at(j).ClosedN(0) }
}

/// Total `VExpr` sequence lookup defaulting to `VExpr::bvar(0)` out of bounds.
pub open(pub) ghost fn seq_expr_get_or(s: Seq<VExpr>, i: Nat) -> VExpr {
    if i < s.len() { s.index_at(i) } else { VExpr::bvar(0) }
}

/// Exact reverse-order `BVar` substitution formula used by `ExprArena::instantiate_rev`.
pub open(pub) ghost fn bvar_subst_val(idx: Nat, subst: Seq<VExpr>, off: Nat) -> VExpr {
    if idx < off {
        VExpr::bvar(idx)
    } else if idx - off < subst.len() {
        seq_expr_get_or(subst, (subst.len() - 1) - (idx - off)).liftN(off, 0)
    } else {
        VExpr::bvar(idx - subst.len())
    }
}

/// Fuel-bounded value specification of `ExprArena::instantiate_rev` including its `O(1)` fast path.
pub open(pub) ghost fn inst_rev_val_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
) -> VExpr
    decreases fuel
{
    if fuel == 0 {
        VExpr::bvar(0)
    } else if id >= nodes.len() {
        VExpr::bvar(0)
    } else if (meta.index_at(id).loose_bvar_range as Nat) <= off {
        denote_val_go(fuel, names, lvls, nodes, id)
    } else {
        match nodes.index_at(id) {
            ExprNode::BVar(i) => bvar_subst_val(i as Nat, subst, off),
            ExprNode::FVar(_) => VExpr::bvar(0),
            ExprNode::Sort(l) => VExpr::sort(denote_level(lvls, l as Nat)),
            ExprNode::Const(nid, us) =>
                VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
            ExprNode::App(f, a) =>
                VExpr::app(
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, f as Nat, subst, off),
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, a as Nat, subst, off),
                ),
            ExprNode::Lam(_, ty, body, _) =>
                VExpr::lam(
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, subst, off),
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, subst, off + 1),
                ),
            ExprNode::ForallE(_, ty, body, _) =>
                VExpr::forallE(
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, subst, off),
                    inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, subst, off + 1),
                ),
            ExprNode::LetE(_, _, val, body, _) =>
                inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, subst, off + 1)
                    .inst(inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, val as Nat, subst, off)),
            ExprNode::MData(inner) =>
                inst_rev_val_go(fuel - 1, names, lvls, nodes, meta, inner as Nat, subst, off),
            ExprNode::LitNat(bn) => denote_nat_lit(bignat_denote(bn)),
            ExprNode::LitStr(_) => VExpr::bvar(0),
            ExprNode::Proj(_, _, _) => VExpr::bvar(0),
        }
    }
}

/// Pure recursive specification of `ExprArena::instantiate_rev` including its `O(1)` fast-path bailouts
/// (`subst.len() == 0` at entry and `loose_bvar_range <= off` per node) and reverse-order lookup.
pub open(pub) ghost fn inst_rev_spec(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
) -> Option<VExpr> {
    if has_denote_go(id + 1, nodes, id) == 1 {
        Option::Some(if subst.len() == 0 {
            denote_val_go(id + 1, names, lvls, nodes, id)
        } else {
            inst_rev_val_go(id + 1, names, lvls, nodes, meta, id, subst, off)
        })
    } else {
        Option::None
    }
}

/// Fuel-bounded value specification of `ExprArena::inst_level_params` including its `!has_lvl_param` fast path.
pub open(pub) ghost fn inst_lvl_val_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
) -> VExpr
    decreases fuel
{
    if fuel == 0 {
        VExpr::bvar(0)
    } else if id >= nodes.len() {
        VExpr::bvar(0)
    } else if !meta.index_at(id).has_lvl_param {
        denote_val_go(fuel, names, lvls, nodes, id)
    } else {
        match nodes.index_at(id) {
            ExprNode::BVar(i) => VExpr::bvar(i as Nat),
            ExprNode::FVar(_) => VExpr::bvar(0),
            ExprNode::Sort(l) => VExpr::sort(denote_level(lvls, l as Nat).inst(ls)),
            ExprNode::Const(nid, us) =>
                VExpr::r#const(
                    denote_name(names, nid as Nat),
                    levels_inst(denote_levels(lvls, us.view()), ls),
                ),
            ExprNode::App(f, a) =>
                VExpr::app(
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, f as Nat, ls),
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, a as Nat, ls),
                ),
            ExprNode::Lam(_, ty, body, _) =>
                VExpr::lam(
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, ls),
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, ls),
                ),
            ExprNode::ForallE(_, ty, body, _) =>
                VExpr::forallE(
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, ty as Nat, ls),
                    inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, ls),
                ),
            ExprNode::LetE(_, _, val, body, _) =>
                inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, body as Nat, ls)
                    .inst(inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, val as Nat, ls)),
            ExprNode::MData(inner) =>
                inst_lvl_val_go(fuel - 1, names, lvls, nodes, meta, inner as Nat, ls),
            ExprNode::LitNat(bn) => denote_nat_lit(bignat_denote(bn)),
            ExprNode::LitStr(_) => VExpr::bvar(0),
            ExprNode::Proj(_, _, _) => VExpr::bvar(0),
        }
    }
}

/// Pure recursive specification of `ExprArena::inst_level_params` including its `!has_lvl_param` fast path.
pub open(pub) ghost fn inst_level_params_spec(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
) -> Option<VExpr> {
    if has_denote_go(id + 1, nodes, id) == 1 {
        Option::Some(inst_lvl_val_go(id + 1, names, lvls, nodes, meta, id, ls))
    } else {
        Option::None
    }
}

// ---- Section 3: Fundamental `VExpr` & `VLevel` Helper Laws ------------------------------------------

/// Every Peano literal `denote_nat_lit(n)` is closed at every depth `k`.
pub law denote_nat_lit_closed(n: Nat, k: Nat)
    ensures denote_nat_lit(n).ClosedN(k)
    decreases n
{
    if n == 0 {
        by crush([denote_nat_lit, VExpr::ClosedN])
    } else {
        denote_nat_lit_closed(n - 1, k);
        by crush([denote_nat_lit, VExpr::ClosedN])
    }
}

/// Every Peano literal `denote_nat_lit(n)` has zero universe parameters (`level_wf(0)`).
pub law denote_nat_lit_level_wf(n: Nat)
    ensures denote_nat_lit(n).LevelWF(0)
    decreases n
{
    if n == 0 {
        by crush([denote_nat_lit, VExpr::LevelWF, levels_wf])
    } else {
        denote_nat_lit_level_wf(n - 1);
        by crush([denote_nat_lit, VExpr::LevelWF, levels_wf])
    }
}

/// Every Peano literal is invariant under `lift_n`.
pub law denote_nat_lit_lift_n(n: Nat, delta: Nat, start: Nat)
    ensures denote_nat_lit(n).liftN(delta, start) == denote_nat_lit(n)
{
    denote_nat_lit_closed(n, 0);
    closed_lift_noop(denote_nat_lit(n), delta, 0, start);
    by crush
}

/// Every Peano literal is invariant under `inst_at`.
pub law denote_nat_lit_inst_at(n: Nat, arg: VExpr, k: Nat)
    ensures denote_nat_lit(n).instN(arg, k) == denote_nat_lit(n)
{
    denote_nat_lit_closed(n, 0);
    closed_inst_at_noop(denote_nat_lit(n), arg, 0, k);
    by crush
}

/// A universe level with `wf(0)` (no parameters) is unchanged by any `inst(ls)`.
pub law level_wf_zero_inst_noop(l: VLevel, ls: Seq<VLevel>)
    requires l.WF(0)
    ensures l.inst(ls) == l
{
    match l {
        VLevel::zero => by crush([VLevel::inst]),
        VLevel::succ(a) => { level_wf_zero_inst_noop(a, ls); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::max(a, b) => {
            level_wf_zero_inst_noop(a, ls);
            level_wf_zero_inst_noop(b, ls);
            by crush([VLevel::inst, VLevel::WF])
        }
        VLevel::imax(a, b) => {
            level_wf_zero_inst_noop(a, ls);
            level_wf_zero_inst_noop(b, ls);
            by crush([VLevel::inst, VLevel::WF])
        }
        VLevel::param(_) => by crush([VLevel::WF]),
    }
}

/// A level sequence with `levels_wf(us, 0)` is unchanged by any `levels_inst(us, ls)`.
pub law levels_wf_zero_inst_noop(us: Seq<VLevel>, ls: Seq<VLevel>)
    requires levels_wf(us, 0)
    ensures levels_inst(us, ls) == us
    decreases us.len()
{
    if us.len() == 0 {
        by crush([levels_inst])
    } else {
        let hd: VLevel = us.index_at(0);
        let tl: Seq<VLevel> = us.subrange(1, us.len());
        assert(hd.WF(0));
        level_wf_zero_inst_noop(hd, ls);
        assert(levels_wf(tl, 0)) by {
            forall i: Nat {
                if i < tl.len() {
                    assert(tl.index_at(i) == us.index_at(i + 1));
                    assert(us.index_at(i + 1).WF(0));
                    by crush([levels_wf])
                } else {
                    by crush
                }
            }
        };
        levels_wf_zero_inst_noop(tl, ls);
        by crush([levels_inst, Seq::cons, Seq::subrange])
    }
}

/// An expression with `level_wf(0)` (no universe parameters) is unchanged by `inst_l(ls)`.
pub law expr_wf_zero_inst_l_noop(e: VExpr, ls: Seq<VLevel>)
    requires e.LevelWF(0)
    ensures e.instL(ls) == e
{
    match e {
        VExpr::bvar(_) => by crush([VExpr::instL]),
        VExpr::sort(u) => { level_wf_zero_inst_noop(u, ls); by crush([VExpr::instL, VExpr::LevelWF]) }
        VExpr::r#const(_, us) => { levels_wf_zero_inst_noop(us, ls); by crush([VExpr::instL, VExpr::LevelWF]) }
        VExpr::app(f, a) => {
            expr_wf_zero_inst_l_noop(f, ls);
            expr_wf_zero_inst_l_noop(a, ls);
            by crush([VExpr::instL, VExpr::LevelWF])
        }
        VExpr::proj(_, _, s) => {
            expr_wf_zero_inst_l_noop(s, ls);
            by crush([VExpr::instL, VExpr::LevelWF])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            expr_wf_zero_inst_l_noop(ty, ls);
            expr_wf_zero_inst_l_noop(body, ls);
            by crush([VExpr::instL, VExpr::LevelWF])
        }
    }
}

/// Lifting a de Bruijn index `< k` by `delta` yields an index `< delta + k`.
pub law lift_var_preserves_lt(delta: Nat, i: Nat, start: Nat, k: Nat)
    requires i < k
    ensures liftVar(delta, i, start) < delta + k
{
    if i < start {
        assert(liftVar(delta, i, start) == i);
        assert(i < delta + k);
        by crush
    } else {
        assert(liftVar(delta, i, start) == delta + i);
        assert(delta + i < delta + k);
        by crush
    }
}

/// Lifting `e` by `delta` preserves closedness up to `delta + k`.
pub law lift_expr_preserves_closed_aux(e: VExpr, delta: Nat, k: Nat, start: Nat)
    requires e.ClosedN(k)
    ensures e.liftN(delta, start).ClosedN(delta + k)
{
    match e {
        VExpr::bvar(i) => {
            lift_var_preserves_lt(delta, i, start, k);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::ClosedN, VExpr::liftN]),
        VExpr::app(f, a) => {
            lift_expr_preserves_closed_aux(f, delta, k, start);
            lift_expr_preserves_closed_aux(a, delta, k, start);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
        VExpr::proj(_, _, s) => {
            lift_expr_preserves_closed_aux(s, delta, k, start);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            lift_expr_preserves_closed_aux(ty, delta, k, start);
            lift_expr_preserves_closed_aux(body, delta, k + 1, start + 1);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
    }
}

/// Lifting `e` by `delta` preserves closedness up to `k + delta`.
pub law lift_expr_preserves_closed(e: VExpr, k: Nat, start: Nat, delta: Nat)
    requires e.ClosedN(k)
    ensures e.liftN(delta, start).ClosedN(k + delta)
{
    lift_expr_preserves_closed_aux(e, delta, k, start);
    assert(delta + k == k + delta);
    assert(delta + k <= k + delta);
    closed_n_mono(e.liftN(delta, start), delta + k, k + delta);
    by crush
}

/// `a + 1 <= b + 1 ==> a <= b`.
pub law nat_le_of_succ_le_succ(a: Nat, b: Nat)
    requires a + 1 <= b + 1
    ensures a <= b
{
    if b < a {
        assert(b + 1 <= a);
        assert(a < b + 1);
        assert(a < a);
        by crush
    } else {
        by crush
    }
}

/// `a + 1 < b + 1 ==> a < b`.
pub law nat_lt_of_succ_lt_succ(a: Nat, b: Nat)
    requires a + 1 < b + 1
    ensures a < b
{
    if a < b { by crush } else {
        assert(b <= a);
        assert(b + 1 <= a + 1);
        by crush
    }
}

/// `1 <= x ==> (x - 1) + 1 == x`.
pub law nat_sub1_add1(x: Nat) requires 1 <= x ensures (x - 1) + 1 == x by crush;

/// `(z + 1) - 1 == z`.
pub law nat_add1_sub1(z: Nat) ensures (z + 1) - 1 == z by crush;

/// Congruence of `- 1` on `Nat`.
pub law nat_sub1_eq(a: Nat, b: Nat) requires a == b ensures a.saturating_sub(1) == b.saturating_sub(1) by crush;

/// Right congruence of `+` on `Nat`.
pub law nat_add_eq_r(n: Nat, a: Nat, b: Nat) requires a == b ensures n + a == n + b by crush;

/// Weak inequality from equality.
pub law nat_le_of_eq(a: Nat, b: Nat) requires a == b ensures a <= b by crush;

/// Rewriting right operand of `<` by equality.
pub law expr_nat_lt_rw_r(a: Nat, b: Nat, c: Nat)
    requires a < b && b == c
    ensures a < c
{
    nat_le_of_eq(b, c);
    by crush
}

/// Rewriting left operand of `<` by equality.
pub law nat_lt_rw_l(a: Nat, b: Nat, c: Nat)
    requires a < b && c == a
    ensures c < b
{
    nat_le_of_eq(c, a);
    by crush
}

/// `1 <= x ==> (n + x) - 1 == n + (x - 1)`.
pub law nat_add_sub1(n: Nat, x: Nat)
    requires 1 <= x
    ensures (n + x) - 1 == n + (x - 1)
{
    nat_sub1_add1(x);
    nat_add_eq_r(n, (x - 1) + 1, x);
    nat_sub1_eq((n + (x - 1)) + 1, n + x);
    nat_add1_sub1(n + (x - 1));
    by crush
}

/// `k < i ==> 1 <= i`.
pub law nat_pos_of_lt(k: Nat, i: Nat)
    requires k < i
    ensures 1 <= i
{
    assert(0 <= k);
    assert(0 < i);
    by crush
}

/// `k < i ==> k <= i - 1`.
pub law expr_nat_le_sub1_of_lt(i: Nat, k: Nat)
    requires k < i
    ensures k <= i - 1
{
    nat_pos_of_lt(k, i);
    nat_sub1_add1(i);
    assert(i == (i - 1) + 1);
    nat_le_of_eq(i, (i - 1) + 1);
    assert(k + 1 <= i);
    assert(k + 1 <= (i - 1) + 1);
    nat_le_of_succ_le_succ(k, i - 1);
    by crush
}

/// `d <= n && j <= x ==> d + j < (n + 1) + x`.
pub law nat_lt_succ_add(x: Nat, n: Nat, d: Nat, j: Nat)
    requires d <= n && j <= x
    ensures d + j < (n + 1) + x
{
    assert(d + j <= n + x);
    assert((n + 1) + x == (n + x) + 1);
    assert((n + x) + 1 == (n + 1) + x);
    nat_le_of_eq((n + x) + 1, (n + 1) + x);
    assert(d + j < (n + x) + 1);
    by crush
}

/// `((n + 1) + x) - 1 == n + x`.
pub law nat_succ_add_sub1(x: Nat, n: Nat)
    ensures ((n + 1) + x) - 1 == n + x
{
    assert((n + 1) + x == (n + x) + 1);
    nat_sub1_eq((n + 1) + x, (n + x) + 1);
    nat_add1_sub1(n + x);
    by crush
}

/// `a + 1 < i ==> a < i - 1`.
pub law nat_lt_sub1_of_succ_lt(i: Nat, a: Nat)
    requires a + 1 < i
    ensures a < i - 1
{
    nat_pos_of_lt(a + 1, i);
    nat_sub1_add1(i);
    assert(i == (i - 1) + 1);
    nat_le_of_eq(i, (i - 1) + 1);
    assert(a + 1 < (i - 1) + 1);
    nat_lt_of_succ_lt_succ(a, i - 1);
    by crush
}

/// `1 <= i && i < b + 1 ==> i - 1 < b`.
pub law nat_sub1_lt_of_lt_succ(i: Nat, b: Nat)
    requires 1 <= i && i < b + 1
    ensures i - 1 < b
{
    nat_sub1_add1(i);
    nat_le_of_eq((i - 1) + 1, i);
    assert((i - 1) + 1 < b + 1);
    nat_lt_of_succ_lt_succ(i - 1, b);
    by crush
}

/// `a - b + b == a` when `b <= a`.
pub law nat_sub_add_cancel(a: Nat, b: Nat) requires b <= a ensures (a - b) + b == a by crush;

/// `(a + b) - b == a`.
pub law nat_add_sub_cancel(a: Nat, b: Nat) ensures (a + b) - b == a by crush;

/// Left congruence of `-` on `Nat`.
pub law nat_sub_eq_l(a: Nat, b: Nat, c: Nat) requires a == b ensures a.saturating_sub(c) == b.saturating_sub(c) by crush;

/// Left congruence of `+` on `Nat`.
pub law nat_add_eq_l(a: Nat, b: Nat, c: Nat) requires a == b ensures a + c == b + c by crush;

/// `x + (m + 1) == (x + 1) + m`.
pub law nat_add_swap_1(x: Nat, m: Nat) ensures x + (m + 1) == (x + 1) + m by crush;

/// `(x + 1) + k == (x + k) + 1`.
pub law nat_add_swap_1b(x: Nat, k: Nat) ensures (x + 1) + k == (x + k) + 1 by crush;

/// Right cancellation of `+` on `Nat`.
pub law nat_add_cancel_r(x: Nat, y: Nat, c: Nat)
    requires x + c == y + c
    ensures x == y
{
    nat_add_sub_cancel(x, c);
    nat_add_sub_cancel(y, c);
    nat_sub_eq_l(x + c, y + c, c);
    assert(x == (x + c) - c);
    assert((x + c) - c == y);
    by crush
}

/// `m - m == 0`.
pub law nat_sub_self(m: Nat)
    ensures m - m == 0
{
    assert(0 + m == m);
    nat_sub_eq_l(0 + m, m, m);
    nat_add_sub_cancel(0, m);
    by crush
}

/// `m + 1 <= a ==> (a - m) - 1 == a - (m + 1)`.
pub law nat_sub_sub_1_ge(a: Nat, m: Nat)
    requires m + 1 <= a
    ensures a.saturating_sub(m).saturating_sub(1) == a - (m + 1)
{
    assert(m <= m + 1);
    assert(m <= a);
    nat_sub_add_cancel(a, m);
    nat_sub_add_cancel(a, m + 1);
    if 0 < a - m {
        assert(1 <= a - m);
        nat_sub1_add1(a - m);
        nat_add_eq_l(((a - m) - 1) + 1, a - m, m);
        assert((((a - m) - 1) + 1) + m == a);
        nat_add_swap_1((a - m) - 1, m);
        assert(((a - m) - 1) + (m + 1) == (a - (m + 1)) + (m + 1));
        nat_add_cancel_r((a - m) - 1, a - (m + 1), m + 1);
        by crush
    } else {
        assert(a - m <= 0);
        assert(0 <= a - m);
        assert(a - m == 0);
        nat_add_eq_l(a - m, 0, m);
        assert(0 + m == m);
        assert((a - m) + m == m);
        assert(a == (a - m) + m);
        assert(a == m);
        nat_le_of_eq(a, m);
        assert(m < m + 1);
        assert(m + 1 <= m);
        assert(m < m);
        by crush
    }
}

/// `k < m ==> ((m - 1) - k) + 1 == m - k`.
pub law nat_sub_pos_of_lt(k: Nat, m: Nat)
    requires k < m
    ensures ((m - 1) - k) + 1 == m - k
{
    assert(0 <= k);
    assert(0 < m);
    assert(1 <= m);
    expr_nat_le_sub1_of_lt(m, k);
    nat_sub_add_cancel(m, 1);
    nat_sub_add_cancel(m - 1, k);
    nat_sub_add_cancel(m, k);
    nat_add_swap_1b((m - 1) - k, k);
    nat_add_eq_l(((m - 1) - k) + k, m - 1, 1);
    assert((((m - 1) - k) + k) + 1 == m);
    assert((((m - 1) - k) + 1) + k == (m - k) + k);
    nat_add_cancel_r(((m - 1) - k) + 1, m - k, k);
    by crush
}

/// `off <= idx && idx - off == m ==> idx - m == off`.
pub law nat_sub_eq_of_sub_eq(idx: Nat, off: Nat, m: Nat)
    requires off <= idx && idx - off == m
    ensures idx - m == off
{
    nat_sub_add_cancel(idx, off);
    nat_add_eq_l(idx - off, m, off);
    assert(m + off == off + m);
    assert(off + m == idx);
    nat_add_sub_cancel(off, m);
    nat_sub_eq_l(off + m, idx, m);
    by crush
}

/// `off <= idx && m < idx - off ==> off < idx - m`.
pub law nat_gt_of_sub_gt(idx: Nat, off: Nat, m: Nat)
    requires off <= idx && m < idx - off
    ensures off < idx - m
{
    nat_sub_add_cancel(idx, off);
    assert(m + off < (idx - off) + off);
    assert(off + m == m + off);
    nat_le_of_eq(off + m, m + off);
    nat_le_of_eq((idx - off) + off, idx);
    assert(off + m < idx);
    assert(m <= off + m);
    assert(m <= idx);
    nat_sub_add_cancel(idx, m);
    if off < idx - m { by crush } else {
        assert(idx - m <= off);
        assert((idx - m) + m <= off + m);
        assert(idx == (idx - m) + m);
        nat_le_of_eq(idx, (idx - m) + m);
        assert(idx <= off + m);
        assert(idx < idx);
        by crush
    }
}

/// `a - b <= a`.
pub law nat_sub_le(a: Nat, b: Nat) ensures a.saturating_sub(b) <= a by crush;

/// `k < m ==> (m - 1) - k < m`.
pub law nat_sub1_sub_lt(m: Nat, k: Nat)
    requires k < m
    ensures (m - 1) - k < m
{
    assert(0 <= k);
    assert(0 < m);
    assert(1 <= m);
    nat_sub1_add1(m);
    nat_sub_le(m - 1, k);
    assert(m - 1 < (m - 1) + 1);
    nat_le_of_eq((m - 1) + 1, m);
    assert(m - 1 < m);
    by crush
}

/// `!(i < j) && i != j ==> j < i`.
pub law nat_gt_of_not_lt_ne(i: Nat, j: Nat)
    requires !(i < j) && i != j
    ensures j < i
{
    if j < i { by crush } else {
        assert(j <= i);
        assert(i <= j);
        assert(i == j);
        by crush
    }
}

/// Helper for `closed_n_inst_at` on `BVar(i)`.
pub law inst_var_closed_n(i: Nat, arg: VExpr, m: Nat, j: Nat)
    requires i < m + j + 1 && arg.ClosedN(m)
    ensures VExpr::instVar(i, arg, j).ClosedN(m + j)
{
    if i < j {
        assert(VExpr::instVar(i, arg, j) == VExpr::bvar(i));
        assert(j <= m + j);
        assert(i < m + j);
        by crush([VExpr::ClosedN])
    } else if i == j {
        assert(VExpr::instVar(i, arg, j) == arg.liftN(j, 0));
        lift_expr_preserves_closed(arg, m, 0, j);
        by crush
    } else {
        nat_gt_of_not_lt_ne(i, j);
        nat_pos_of_lt(j, i);
        nat_sub1_lt_of_lt_succ(i, m + j);
        assert(i.saturating_sub(1) == i - 1);
        assert(VExpr::instVar(i, arg, j) == VExpr::bvar(i.saturating_sub(1)));
        by crush([VExpr::ClosedN])
    }
}

/// Substitution preserves closedness: `body.ClosedN(m + j + 1) && arg.ClosedN(m) ==> body.instN(arg, j).ClosedN(m + j)`.
pub law closed_n_inst_at(body: VExpr, arg: VExpr, m: Nat, j: Nat)
    requires body.ClosedN(m + j + 1) && arg.ClosedN(m)
    ensures body.instN(arg, j).ClosedN(m + j)
{
    match body {
        VExpr::bvar(i) => {
            inst_var_closed_n(i, arg, m, j);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::ClosedN, VExpr::instN]),
        VExpr::app(f, a) => {
            closed_n_inst_at(f, arg, m, j);
            closed_n_inst_at(a, arg, m, j);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
        VExpr::proj(_, _, s) => {
            closed_n_inst_at(s, arg, m, j);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            closed_n_inst_at(ty, arg, m, j);
            closed_n_inst_at(b, arg, m, j + 1);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
    }
}

/// Specialization of `closed_n_inst_at` at `j = 0`: `body.ClosedN(k + 1) && arg.ClosedN(k) ==> body.inst(arg).ClosedN(k)`.
pub law closed_n_inst(body: VExpr, arg: VExpr, k: Nat)
    requires body.ClosedN(k + 1) && arg.ClosedN(k)
    ensures body.inst(arg).ClosedN(k)
{
    closed_n_inst_at(body, arg, k, 0);
    by crush([VExpr::inst])
}

/// Helper for `lift_n_swap` on `BVar(i)`.
pub law lift_var_swap(n1: Nat, n2: Nat, i: Nat, k1: Nat, k2: Nat)
    requires k1 <= k2
    ensures liftVar(n2, liftVar(n1, i, k1), n1 + k2) == liftVar(n1, liftVar(n2, i, k2), k1)
{
    if i < k1 {
        assert(liftVar(n1, i, k1) == i);
        assert(i < k2);
        assert(k2 <= n1 + k2);
        assert(i < n1 + k2);
        by crush([liftVar])
    } else if i < k2 {
        assert(liftVar(n1, i, k1) == n1 + i);
        assert(n1 + i < n1 + k2);
        assert(liftVar(n2, i, k2) == i);
        by crush([liftVar])
    } else {
        assert(liftVar(n1, i, k1) == n1 + i);
        assert(n1 + k2 <= n1 + i);
        assert(liftVar(n2, i, k2) == n2 + i);
        assert(i <= n2 + i);
        assert(k1 <= n2 + i);
        assert(n2 + (n1 + i) == n1 + (n2 + i));
        by crush([liftVar])
    }
}

/// Commutation of two lifts at separated cutoffs: `e.liftN(n1, k1).liftN(n2, n1 + k2) == e.liftN(n2, k2).liftN(n1, k1)` for `k1 <= k2`.
pub law lift_n_swap(e: VExpr, n1: Nat, n2: Nat, k1: Nat, k2: Nat)
    requires k1 <= k2
    ensures e.liftN(n1, k1).liftN(n2, n1 + k2) == e.liftN(n2, k2).liftN(n1, k1)
{
    match e {
        VExpr::bvar(i) => {
            lift_var_swap(n1, n2, i, k1, k2);
            by crush([VExpr::liftN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN]),
        VExpr::app(f, a) => {
            lift_n_swap(f, n1, n2, k1, k2);
            lift_n_swap(a, n1, n2, k1, k2);
            by crush([VExpr::liftN])
        }
        VExpr::proj(_, _, s) => {
            lift_n_swap(s, n1, n2, k1, k2);
            by crush([VExpr::liftN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            lift_n_swap(ty, n1, n2, k1, k2);
            lift_n_swap(body, n1, n2, k1 + 1, k2 + 1);
            by crush([VExpr::liftN])
        }
    }
}

/// Helper for `inst_at_lift_n_comm` on `BVar(i)`.
pub law inst_var_lift_n_comm(i: Nat, val: VExpr, delta: Nat, m: Nat, j: Nat)
    ensures VExpr::instVar(i, val, j).liftN(delta, m + j)
        == VExpr::instVar(liftVar(delta, i, m + j + 1), val.liftN(delta, m), j)
{
    if i < j {
        assert(j <= m + j);
        assert(i < m + j);
        assert(i < m + j + 1);
        assert(VExpr::instVar(i, val, j) == VExpr::bvar(i));
        assert(VExpr::bvar(i).liftN(delta, m + j) == VExpr::bvar(liftVar(delta, i, m + j)));
        assert(liftVar(delta, i, m + j) == i);
        assert(liftVar(delta, i, m + j + 1) == i);
        assert(VExpr::instVar(i, val.liftN(delta, m), j) == VExpr::bvar(i));
        by crush
    } else if i == j {
        assert(j <= m + j);
        assert(i < m + j + 1);
        assert(VExpr::instVar(i, val, j) == val.liftN(j, 0));
        assert(liftVar(delta, i, m + j + 1) == i);
        assert(VExpr::instVar(i, val.liftN(delta, m), j) == val.liftN(delta, m).liftN(j, 0));
        lift_n_swap(val, j, delta, 0, m);
        assert(j + m == m + j);
        assert(val.liftN(j, 0).liftN(delta, j + m) == val.liftN(j, 0).liftN(delta, m + j));
        by crush
    } else {
        nat_gt_of_not_lt_ne(i, j);
        nat_pos_of_lt(j, i);
        assert(VExpr::instVar(i, val, j) == VExpr::bvar(i - 1));
        assert(VExpr::bvar(i - 1).liftN(delta, m + j) == VExpr::bvar(liftVar(delta, i - 1, m + j)));
        if i < m + j + 1 {
            nat_sub1_lt_of_lt_succ(i, m + j);
            assert(liftVar(delta, i - 1, m + j) == i - 1);
            assert(liftVar(delta, i, m + j + 1) == i);
            assert(VExpr::instVar(i, val.liftN(delta, m), j) == VExpr::bvar(i - 1));
            by crush
        } else {
            assert(m + j + 1 <= i);
            assert(m + j < i);
            expr_nat_le_sub1_of_lt(i, m + j);
            assert(liftVar(delta, i - 1, m + j) == delta + (i - 1));
            assert(liftVar(delta, i, m + j + 1) == delta + i);
            assert(i <= delta + i);
            assert(j < delta + i);
            assert(!(delta + i < j));
            assert(delta + i != j);
            assert(VExpr::instVar(delta + i, val.liftN(delta, m), j) == VExpr::bvar((delta + i) - 1));
            nat_add_sub1(delta, i);
            by crush
        }
    }
}

/// Lifting commutes with substitution at or below the lift cutoff:
/// `body.instN(val, j).liftN(delta, m + j) == body.liftN(delta, m + j + 1).instN(val.liftN(delta, m), j)`.
pub law inst_at_lift_n_comm(body: VExpr, val: VExpr, delta: Nat, m: Nat, j: Nat)
    ensures body.instN(val, j).liftN(delta, m + j)
        == body.liftN(delta, m + j + 1).instN(val.liftN(delta, m), j)
{
    match body {
        VExpr::bvar(i) => {
            inst_var_lift_n_comm(i, val, delta, m, j);
            by crush([VExpr::instN, VExpr::liftN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::instN, VExpr::liftN]),
        VExpr::app(f, a) => {
            inst_at_lift_n_comm(f, val, delta, m, j);
            inst_at_lift_n_comm(a, val, delta, m, j);
            by crush([VExpr::instN, VExpr::liftN])
        }
        VExpr::proj(_, _, s) => {
            inst_at_lift_n_comm(s, val, delta, m, j);
            by crush([VExpr::instN, VExpr::liftN])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            inst_at_lift_n_comm(ty, val, delta, m, j);
            inst_at_lift_n_comm(b, val, delta, m, j + 1);
            by crush([VExpr::instN, VExpr::liftN])
        }
    }
}

/// Specialization of `inst_at_lift_n_comm` at `j = 0` (used for `LetE` zeta-commutation with `lift_n`).
pub law inst_lift_n_comm(body: VExpr, val: VExpr, delta: Nat, start: Nat)
    ensures body.inst(val).liftN(delta, start)
        == body.liftN(delta, start + 1).inst(val.liftN(delta, start))
{
    inst_at_lift_n_comm(body, val, delta, start, 0);
    by crush([VExpr::inst])
}

/// Helper for `lift_n_inst_at_above` on `BVar(x)`.
pub law lift_var_inst_above(x: Nat, arg: VExpr, n: Nat, m: Nat, j: Nat)
    ensures VExpr::instVar(liftVar(n, x, j), arg, n + m + j)
        == VExpr::instVar(x, arg, m + j).liftN(n, j)
{
    if x < j {
        assert(j <= m + j);
        assert(m + j <= n + (m + j));
        assert(n + (m + j) == n + m + j);
        nat_le_of_eq(n + (m + j), n + m + j);
        assert(x < m + j);
        assert(x < n + m + j);
        assert(liftVar(n, x, j) == x);
        assert(VExpr::instVar(x, arg, n + m + j) == VExpr::bvar(x));
        assert(VExpr::instVar(x, arg, m + j) == VExpr::bvar(x));
        assert(VExpr::bvar(x).liftN(n, j) == VExpr::bvar(liftVar(n, x, j)));
        by crush
    } else if x < m + j {
        assert(liftVar(n, x, j) == n + x);
        assert(n + x < n + (m + j));
        assert(n + (m + j) == n + m + j);
        expr_nat_lt_rw_r(n + x, n + (m + j), n + m + j);
        assert(VExpr::instVar(n + x, arg, n + m + j) == VExpr::bvar(n + x));
        assert(VExpr::instVar(x, arg, m + j) == VExpr::bvar(x));
        assert(VExpr::bvar(x).liftN(n, j) == VExpr::bvar(liftVar(n, x, j)));
        by crush
    } else if x == m + j {
        assert(liftVar(n, x, j) == n + (m + j));
        assert(n + (m + j) == n + m + j);
        assert(j <= m + j);
        assert(VExpr::instVar(n + m + j, arg, n + m + j) == arg.liftN(n + m + j, 0));
        assert(VExpr::instVar(x, arg, m + j) == arg.liftN(m + j, 0));
        lift_n_compose(arg, m + j, n, 0, j);
        assert((m + j) + n == n + m + j);
        assert(arg.liftN((m + j) + n, 0) == arg.liftN(n + m + j, 0));
        by crush
    } else {
        nat_gt_of_not_lt_ne(x, m + j);
        nat_pos_of_lt(m + j, x);
        assert(j <= m + j);
        assert(j < x);
        expr_nat_le_sub1_of_lt(x, j);
        assert(liftVar(n, x, j) == n + x);
        assert(n + (m + j) < n + x);
        assert(n + m + j == n + (m + j));
        nat_lt_rw_l(n + (m + j), n + x, n + m + j);
        assert(!(n + x < n + m + j));
        assert(n + x != n + m + j);
        assert(VExpr::instVar(n + x, arg, n + m + j) == VExpr::bvar((n + x) - 1));
        assert(VExpr::instVar(x, arg, m + j) == VExpr::bvar(x - 1));
        assert(VExpr::bvar(x - 1).liftN(n, j) == VExpr::bvar(liftVar(n, x - 1, j)));
        assert(liftVar(n, x - 1, j) == n + (x - 1));
        nat_add_sub1(n, x);
        by crush
    }
}

/// Substitution above a shifted region commutes with the shift:
/// `e.liftN(n, j).instN(arg, n + m + j) == e.instN(arg, m + j).liftN(n, j)`.
pub law lift_n_inst_at_above(e: VExpr, arg: VExpr, n: Nat, m: Nat, j: Nat)
    ensures e.liftN(n, j).instN(arg, n + m + j) == e.instN(arg, m + j).liftN(n, j)
{
    match e {
        VExpr::bvar(x) => {
            lift_var_inst_above(x, arg, n, m, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN, VExpr::instN]),
        VExpr::app(f, a) => {
            lift_n_inst_at_above(f, arg, n, m, j);
            lift_n_inst_at_above(a, arg, n, m, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::proj(_, _, s) => {
            lift_n_inst_at_above(s, arg, n, m, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            lift_n_inst_at_above(ty, arg, n, m, j);
            lift_n_inst_at_above(b, arg, n, m, j + 1);
            by crush([VExpr::liftN, VExpr::instN])
        }
    }
}

/// Helper for `lift_n_inst_at_cancel` on `BVar(x)`.
pub law lift_var_inst_cancel(x: Nat, val: VExpr, n: Nat, d: Nat, j: Nat)
    requires d <= n
    ensures VExpr::instVar(liftVar(n + 1, x, j), val, d + j) == VExpr::bvar(liftVar(n, x, j))
{
    if x < j {
        assert(j <= d + j);
        assert(x < d + j);
        assert(liftVar(n + 1, x, j) == x);
        assert(liftVar(n, x, j) == x);
        assert(VExpr::instVar(x, val, d + j) == VExpr::bvar(x));
        by crush
    } else {
        assert(liftVar(n + 1, x, j) == (n + 1) + x);
        assert(liftVar(n, x, j) == n + x);
        nat_lt_succ_add(x, n, d, j);
        assert(!((n + 1) + x < d + j));
        assert((n + 1) + x != d + j);
        assert(VExpr::instVar((n + 1) + x, val, d + j) == VExpr::bvar(((n + 1) + x) - 1));
        nat_succ_add_sub1(x, n);
        by crush
    }
}

/// Instantiating inside a freshly shifted gap cancels one shift:
/// `d <= n ==> e.liftN(n + 1, j).instN(val, d + j) == e.liftN(n, j)`.
pub law lift_n_inst_at_cancel(e: VExpr, val: VExpr, n: Nat, d: Nat, j: Nat)
    requires d <= n
    ensures e.liftN(n + 1, j).instN(val, d + j) == e.liftN(n, j)
{
    match e {
        VExpr::bvar(x) => {
            lift_var_inst_cancel(x, val, n, d, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN, VExpr::instN]),
        VExpr::app(f, a) => {
            lift_n_inst_at_cancel(f, val, n, d, j);
            lift_n_inst_at_cancel(a, val, n, d, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::proj(_, _, s) => {
            lift_n_inst_at_cancel(s, val, n, d, j);
            by crush([VExpr::liftN, VExpr::instN])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            lift_n_inst_at_cancel(ty, val, n, d, j);
            lift_n_inst_at_cancel(b, val, n, d, j + 1);
            by crush([VExpr::liftN, VExpr::instN])
        }
    }
}

/// Helper for `inst_at_comm` on `BVar(i)`.
pub law inst_var_comm(i: Nat, val: VExpr, arg: VExpr, k: Nat, m: Nat)
    ensures VExpr::instVar(i, val, k).instN(arg, m + k)
        == VExpr::instVar(i, arg, m + k + 1).instN(val.instN(arg, m), k)
{
    if i < k {
        assert(k <= m + k);
        assert(i < m + k);
        assert(i < m + k + 1);
        assert(VExpr::instVar(i, val, k) == VExpr::bvar(i));
        assert(VExpr::instVar(i, arg, m + k + 1) == VExpr::bvar(i));
        assert(VExpr::bvar(i).instN(arg, m + k) == VExpr::instVar(i, arg, m + k));
        assert(VExpr::bvar(i).instN(val.instN(arg, m), k) == VExpr::instVar(i, val.instN(arg, m), k));
        assert(VExpr::instVar(i, arg, m + k) == VExpr::bvar(i));
        assert(VExpr::instVar(i, val.instN(arg, m), k) == VExpr::bvar(i));
        by crush
    } else if i == k {
        assert(k <= m + k);
        assert(i < m + k + 1);
        assert(VExpr::instVar(i, val, k) == val.liftN(k, 0));
        assert(VExpr::instVar(i, arg, m + k + 1) == VExpr::bvar(i));
        assert(VExpr::bvar(i).instN(val.instN(arg, m), k) == VExpr::instVar(i, val.instN(arg, m), k));
        assert(VExpr::instVar(i, val.instN(arg, m), k) == val.instN(arg, m).liftN(k, 0));
        lift_n_inst_at_above(val, arg, k, m, 0);
        assert(k + m == m + k);
        assert(val.liftN(k, 0).instN(arg, k + m) == val.liftN(k, 0).instN(arg, m + k));
        by crush
    } else if i < m + k + 1 {
        nat_gt_of_not_lt_ne(i, k);
        nat_pos_of_lt(k, i);
        nat_sub1_lt_of_lt_succ(i, m + k);
        assert(VExpr::instVar(i, val, k) == VExpr::bvar(i - 1));
        assert(VExpr::bvar(i - 1).instN(arg, m + k) == VExpr::instVar(i - 1, arg, m + k));
        assert(VExpr::instVar(i - 1, arg, m + k) == VExpr::bvar(i - 1));
        assert(VExpr::instVar(i, arg, m + k + 1) == VExpr::bvar(i));
        assert(VExpr::bvar(i).instN(val.instN(arg, m), k) == VExpr::instVar(i, val.instN(arg, m), k));
        assert(VExpr::instVar(i, val.instN(arg, m), k) == VExpr::bvar(i - 1));
        by crush
    } else if i == m + k + 1 {
        assert(k <= m + k);
        assert(k < m + k + 1);
        assert(!(i < k));
        assert(i != k);
        assert(VExpr::instVar(i, val, k) == VExpr::bvar(i - 1));
        nat_add1_sub1(m + k);
        assert(i - 1 == m + k);
        assert(VExpr::bvar(m + k).instN(arg, m + k) == VExpr::instVar(m + k, arg, m + k));
        assert(VExpr::instVar(m + k, arg, m + k) == arg.liftN(m + k, 0));
        assert(VExpr::instVar(i, arg, m + k + 1) == arg.liftN(m + k + 1, 0));
        lift_n_inst_at_cancel(arg, val.instN(arg, m), m + k, k, 0);
        by crush
    } else {
        nat_gt_of_not_lt_ne(i, m + k + 1);
        nat_pos_of_lt(m + k + 1, i);
        assert(k <= m + k);
        assert(k < i);
        assert(!(i < k));
        assert(i != k);
        assert(VExpr::instVar(i, val, k) == VExpr::bvar(i - 1));
        assert(VExpr::instVar(i, arg, m + k + 1) == VExpr::bvar(i - 1));
        nat_lt_sub1_of_succ_lt(i, m + k);
        assert(k < i - 1);
        assert(!(i - 1 < m + k));
        assert(i - 1 != m + k);
        assert(!(i - 1 < k));
        assert(i - 1 != k);
        assert(VExpr::bvar(i - 1).instN(arg, m + k) == VExpr::instVar(i - 1, arg, m + k));
        assert(VExpr::bvar(i - 1).instN(val.instN(arg, m), k) == VExpr::instVar(i - 1, val.instN(arg, m), k));
        assert(VExpr::instVar(i - 1, arg, m + k) == VExpr::bvar((i - 1) - 1));
        assert(VExpr::instVar(i - 1, val.instN(arg, m), k) == VExpr::bvar((i - 1) - 1));
        by crush
    }
}

/// Classical de Bruijn substitution commutation lemma:
/// `body.instN(val, k).instN(arg, m + k) == body.instN(arg, m + k + 1).instN(val.instN(arg, m), k)`.
pub law inst_at_comm(body: VExpr, val: VExpr, arg: VExpr, k: Nat, m: Nat)
    ensures body.instN(val, k).instN(arg, m + k)
        == body.instN(arg, m + k + 1).instN(val.instN(arg, m), k)
{
    match body {
        VExpr::bvar(i) => {
            inst_var_comm(i, val, arg, k, m);
            by crush([VExpr::instN])
        }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::instN]),
        VExpr::app(f, a) => {
            inst_at_comm(f, val, arg, k, m);
            inst_at_comm(a, val, arg, k, m);
            by crush([VExpr::instN])
        }
        VExpr::proj(_, _, s) => {
            inst_at_comm(s, val, arg, k, m);
            by crush([VExpr::instN])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            inst_at_comm(ty, val, arg, k, m);
            inst_at_comm(b, val, arg, k + 1, m);
            by crush([VExpr::instN])
        }
    }
}

/// Specialization of `inst_at_comm` at `k = 0` (used for `LetE` zeta-commutation with `inst_at`).
pub law inst_comm_inst_at(body: VExpr, val: VExpr, arg: VExpr, off: Nat)
    ensures body.inst(val).instN(arg, off)
        == body.instN(arg, off + 1).inst(val.instN(arg, off))
{
    inst_at_comm(body, val, arg, 0, off);
    by crush([VExpr::inst])
}

/// `inst_args_at` at offset `0` coincides identically with `inst_args`.
pub law inst_args_at_zero(body: VExpr, args: Seq<VExpr>)
    ensures inst_args_at(body, args, 0) == VExpr::insts(body, args)
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at, VExpr::insts])
    } else {
        inst_args_at_zero(body, args.subrange(1, args.len()));
        by crush([inst_args_at, inst_args, VExpr::inst])
    }
}

/// Closed expressions at cutoff `<= off` are untouched by `inst_args_at(_, args, off)`.
pub law inst_args_at_closed_noop(e: VExpr, args: Seq<VExpr>, k: Nat, off: Nat)
    requires e.ClosedN(k) && k <= off
    ensures inst_args_at(e, args, off) == e
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at])
    } else {
        inst_args_at_closed_noop(e, args.subrange(1, args.len()), k, off);
        closed_inst_at_noop(e, args.index_at(0), k, off);
        by crush([inst_args_at])
    }
}

/// Structural distribution of `inst_args_at` over `App`.
pub law inst_args_at_app(f: VExpr, a: VExpr, args: Seq<VExpr>, off: Nat)
    ensures inst_args_at(VExpr::app(f, a), args, off)
        == VExpr::app(inst_args_at(f, args, off), inst_args_at(a, args, off))
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at])
    } else {
        inst_args_at_app(f, a, args.subrange(1, args.len()), off);
        by crush([inst_args_at, VExpr::instN])
    }
}

/// Structural distribution of `inst_args_at` over `Lam`.
pub law inst_args_at_lam(ty: VExpr, body: VExpr, args: Seq<VExpr>, off: Nat)
    ensures inst_args_at(VExpr::lam(ty, body), args, off)
        == VExpr::lam(inst_args_at(ty, args, off), inst_args_at(body, args, off + 1))
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at])
    } else {
        inst_args_at_lam(ty, body, args.subrange(1, args.len()), off);
        by crush([inst_args_at, VExpr::instN])
    }
}

/// Structural distribution of `inst_args_at` over `ForallE`.
pub law inst_args_at_forall(ty: VExpr, body: VExpr, args: Seq<VExpr>, off: Nat)
    ensures inst_args_at(VExpr::forallE(ty, body), args, off)
        == VExpr::forallE(inst_args_at(ty, args, off), inst_args_at(body, args, off + 1))
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at])
    } else {
        inst_args_at_forall(ty, body, args.subrange(1, args.len()), off);
        by crush([inst_args_at, VExpr::instN])
    }
}

/// Commutation of `inst_args_at` with zeta `inst` (for `LetE`).
pub law inst_args_at_inst(body: VExpr, val: VExpr, args: Seq<VExpr>, off: Nat)
    ensures inst_args_at(body.inst(val), args, off)
        == inst_args_at(body, args, off + 1).inst(inst_args_at(val, args, off))
    decreases args.len()
{
    if args.len() == 0 {
        by crush([inst_args_at])
    } else {
        let tl: Seq<VExpr> = args.subrange(1, args.len());
        inst_args_at_inst(body, val, tl, off);
        inst_comm_inst_at(inst_args_at(body, tl, off + 1), inst_args_at(val, tl, off), args.index_at(0), off);
        by crush([inst_args_at])
    }
}

/// `seq_expr_get_or` at index `0` of `cons(a0, tl)` is `a0`.
pub law seq_expr_get_or_cons_zero(a0: VExpr, tl: Seq<VExpr>)
    ensures seq_expr_get_or(Seq::cons(a0, tl), 0) == a0
    by crush([seq_expr_get_or, Seq::cons]);

/// `seq_expr_get_or` at index `i + 1` of `cons(a0, tl)` is `seq_expr_get_or(tl, i)`.
pub law seq_expr_get_or_cons_succ(a0: VExpr, tl: Seq<VExpr>, i: Nat)
    ensures seq_expr_get_or(Seq::cons(a0, tl), i + 1) == seq_expr_get_or(tl, i)
{
    if i < tl.len() {
        assert(i + 1 < Seq::cons(a0, tl).len());
        by crush([seq_expr_get_or, Seq::cons])
    } else {
        assert(!(i + 1 < Seq::cons(a0, tl).len()));
        by crush([seq_expr_get_or, Seq::cons])
    }
}

/// Congruence for `seq_expr_get_or`, `VExpr::liftN`, and `VExpr::instN`.
pub law seq_expr_get_eq(s: Seq<VExpr>, i: Nat, j: Nat)
    requires i == j
    ensures seq_expr_get_or(s, i) == seq_expr_get_or(s, j)
    by crush;

pub law vexpr_lift_n_eq(a: VExpr, b: VExpr, n: Nat, k: Nat)
    requires a == b
    ensures a.liftN(n, k) == b.liftN(n, k)
    by crush;

pub law vexpr_inst_at_eq(a: VExpr, b: VExpr, arg: VExpr, k: Nat)
    requires a == b
    ensures a.instN(arg, k) == b.instN(arg, k)
    by crush;

/// Unfolding `bvar_subst_val` in the in-range branch.
pub law bvar_subst_val_in(idx: Nat, s: Seq<VExpr>, off: Nat)
    requires !(idx < off) && idx - off < s.len()
    ensures bvar_subst_val(idx, s, off) == seq_expr_get_or(s, (s.len() - 1) - (idx - off)).liftN(off, 0)
    by crush([bvar_subst_val]);

/// Unfolding `bvar_subst_val` in the out-of-range branch.
pub law bvar_subst_val_out(idx: Nat, s: Seq<VExpr>, off: Nat)
    requires !(idx < off) && !(idx - off < s.len())
    ensures bvar_subst_val(idx, s, off) == VExpr::bvar(idx - s.len())
    by crush([bvar_subst_val]);

/// Closedness of an element fetched via `seq_expr_get_or` from a closed substitution.
pub law subst_closed_get_or(tl: Seq<VExpr>, pos: Nat)
    requires pos < tl.len() && subst_closed(tl)
    ensures seq_expr_get_or(tl, pos).ClosedN(0)
{
    assert(seq_expr_get_or(tl, pos) == tl.index_at(pos));
    assert(tl.index_at(pos).ClosedN(0)) by { by crush([subst_closed]) };
    by crush
}

/// Cons-step of `inst_args_at`.
pub law inst_args_at_cons(body: VExpr, a0: VExpr, tl: Seq<VExpr>, off: Nat)
    ensures inst_args_at(body, Seq::cons(a0, tl), off) == inst_args_at(body, tl, off).instN(a0, off)
    by crush([inst_args_at, Seq::cons, Seq::subrange]);

/// `bvar_subst_val` cons-step for `idx < off`.
pub law bvar_subst_cons_lt(idx: Nat, a0: VExpr, tl: Seq<VExpr>, off: Nat)
    requires idx < off
    ensures bvar_subst_val(idx, tl, off).instN(a0, off) == bvar_subst_val(idx, Seq::cons(a0, tl), off)
{
    assert(bvar_subst_val(idx, tl, off) == VExpr::bvar(idx));
    assert(bvar_subst_val(idx, Seq::cons(a0, tl), off) == VExpr::bvar(idx));
    assert(VExpr::bvar(idx).instN(a0, off) == VExpr::instVar(idx, a0, off));
    assert(VExpr::instVar(idx, a0, off) == VExpr::bvar(idx));
    by crush
}

/// `bvar_subst_val` cons-step for `off <= idx` and `idx - off < tl.len()`.
pub law bvar_subst_cons_in(idx: Nat, a0: VExpr, tl: Seq<VExpr>, off: Nat)
    requires !(idx < off) && idx - off < tl.len() && subst_closed(tl)
    ensures bvar_subst_val(idx, tl, off).instN(a0, off) == bvar_subst_val(idx, Seq::cons(a0, tl), off)
{
    let m: Nat = tl.len();
    let k: Nat = idx - off;
    let pos: Nat = (m - 1) - k;
    let x: VExpr = seq_expr_get_or(tl, pos);
    nat_sub1_sub_lt(m, k);
    nat_sub_pos_of_lt(k, m);
    nat_add1_sub1(m);
    assert(Seq::cons(a0, tl).len() == m + 1);
    assert(Seq::cons(a0, tl).len() - 1 == m);
    nat_sub_eq_l(Seq::cons(a0, tl).len() - 1, m, k);
    assert(pos + 1 == (Seq::cons(a0, tl).len() - 1) - k);
    assert(k < m + 1);
    bvar_subst_val_in(idx, tl, off);
    bvar_subst_val_in(idx, Seq::cons(a0, tl), off);
    subst_closed_get_or(tl, pos);
    closed_lift_noop(x, off, 0, 0);
    closed_inst_at_noop(x, a0, 0, off);
    seq_expr_get_or_cons_succ(a0, tl, pos);
    seq_expr_get_eq(Seq::cons(a0, tl), pos + 1, (Seq::cons(a0, tl).len() - 1) - k);
    assert(seq_expr_get_or(Seq::cons(a0, tl), (Seq::cons(a0, tl).len() - 1) - k) == x);
    vexpr_lift_n_eq(seq_expr_get_or(Seq::cons(a0, tl), (Seq::cons(a0, tl).len() - 1) - k), x, off, 0);
    assert(bvar_subst_val(idx, tl, off) == x);
    assert(bvar_subst_val(idx, Seq::cons(a0, tl), off) == x);
    vexpr_inst_at_eq(bvar_subst_val(idx, tl, off), x, a0, off);
    by crush
}

/// `bvar_subst_val` cons-step for `idx - off == tl.len()`.
pub law bvar_subst_cons_eq(idx: Nat, a0: VExpr, tl: Seq<VExpr>, off: Nat)
    requires !(idx < off) && idx - off == tl.len()
    ensures bvar_subst_val(idx, tl, off).instN(a0, off) == bvar_subst_val(idx, Seq::cons(a0, tl), off)
{
    let m: Nat = tl.len();
    assert(off <= idx);
    nat_sub_eq_of_sub_eq(idx, off, m);
    nat_add1_sub1(m);
    nat_sub_self(m);
    assert(Seq::cons(a0, tl).len() == m + 1);
    assert(Seq::cons(a0, tl).len() - 1 == m);
    assert(!(idx - off < m));
    assert(idx - off < m + 1);
    nat_sub_eq_l(Seq::cons(a0, tl).len() - 1, m, idx - off);
    assert((Seq::cons(a0, tl).len() - 1) - (idx - off) == 0);
    bvar_subst_val_out(idx, tl, off);
    bvar_subst_val_in(idx, Seq::cons(a0, tl), off);
    seq_expr_get_or_cons_zero(a0, tl);
    seq_expr_get_eq(Seq::cons(a0, tl), (Seq::cons(a0, tl).len() - 1) - (idx - off), 0);
    vexpr_lift_n_eq(seq_expr_get_or(Seq::cons(a0, tl), (Seq::cons(a0, tl).len() - 1) - (idx - off)), a0, off, 0);
    assert(bvar_subst_val(idx, tl, off) == VExpr::bvar(off));
    assert(VExpr::bvar(off).instN(a0, off) == VExpr::instVar(off, a0, off));
    assert(VExpr::instVar(off, a0, off) == a0.liftN(off, 0));
    vexpr_inst_at_eq(bvar_subst_val(idx, tl, off), VExpr::bvar(off), a0, off);
    by crush
}

/// `bvar_subst_val` cons-step for `tl.len() < idx - off`.
pub law bvar_subst_cons_gt(idx: Nat, a0: VExpr, tl: Seq<VExpr>, off: Nat)
    requires !(idx < off) && tl.len() < idx - off
    ensures bvar_subst_val(idx, tl, off).instN(a0, off) == bvar_subst_val(idx, Seq::cons(a0, tl), off)
{
    let m: Nat = tl.len();
    assert(off <= idx);
    assert(Seq::cons(a0, tl).len() == m + 1);
    assert(!(idx - off < m));
    assert(m + 1 <= idx - off);
    assert(!(idx - off < Seq::cons(a0, tl).len()));
    nat_gt_of_sub_gt(idx, off, m);
    assert(!(idx - m < off));
    assert(idx - m != off);
    nat_sub_le(idx, off);
    assert(m + 1 <= idx);
    nat_sub_sub_1_ge(idx, m);
    bvar_subst_val_out(idx, tl, off);
    bvar_subst_val_out(idx, Seq::cons(a0, tl), off);
    assert(VExpr::bvar(idx - m).instN(a0, off) == VExpr::instVar(idx - m, a0, off));
    assert(VExpr::instVar(idx - m, a0, off) == VExpr::bvar((idx - m) - 1));
    vexpr_inst_at_eq(bvar_subst_val(idx, tl, off), VExpr::bvar(idx - m), a0, off);
    by crush
}

/// Exact `BVar` formula for `inst_args_at` on closed substitutions (matching reverse-order `instantiate_rev`).
pub law inst_args_at_bvar(idx: Nat, subst: Seq<VExpr>, off: Nat)
    requires subst_closed(subst)
    ensures inst_args_at(VExpr::bvar(idx), subst, off) == bvar_subst_val(idx, subst, off)
    decreases subst.len()
{
    if subst.len() == 0 {
        assert(idx - 0 == idx);
        by crush([inst_args_at, bvar_subst_val])
    } else {
        let a0: VExpr = subst.index_at(0);
        let tl: Seq<VExpr> = subst.subrange(1, subst.len());
        assert(subst == Seq::cons(a0, tl));
        assert(subst_closed(tl)) by {
            forall j: Nat {
                if j < tl.len() {
                    assert(tl.index_at(j) == subst.index_at(j + 1));
                    by crush([subst_closed])
                } else {
                    by crush
                }
            }
        };
        inst_args_at_bvar(idx, tl, off);
        inst_args_at_cons(VExpr::bvar(idx), a0, tl, off);
        if idx < off {
            bvar_subst_cons_lt(idx, a0, tl, off);
            by crush
        } else if idx - off < tl.len() {
            bvar_subst_cons_in(idx, a0, tl, off);
            by crush
        } else if idx - off == tl.len() {
            bvar_subst_cons_eq(idx, a0, tl, off);
            by crush
        } else {
            nat_gt_of_not_lt_ne(idx - off, tl.len());
            bvar_subst_cons_gt(idx, a0, tl, off);
            by crush
        }
    }
}

// ---- Section 4: DAG Monotonicity, `MData` Transparency, `LetE` Zeta & Constructor Preservation ------

/// `p < id && id < k + 1 ==> p < k`.
pub law nat_lt_of_lt_succ_of_lt(p: Nat, id: Nat, k: Nat)
    requires p < id && id < k + 1
    ensures p < k
{
    if p < k { by crush } else {
        assert(k <= p);
        assert(k + 1 <= p + 1);
        assert(p + 1 <= id);
        assert(k + 1 <= id);
        assert(id < id);
        by crush
    }
}

/// `nat_max(a, b) <= k ==> a <= k && b <= k`.
pub law nat_max_le_split(a: Nat, b: Nat, k: Nat)
    requires nat_max(a, b) <= k
    ensures a <= k && b <= k
{
    if a <= b {
        assert(nat_max(a, b) == b) by { by crush([nat_max]) };
        nat_le_of_eq(b, nat_max(a, b));
        assert(b <= k);
        by crush
    } else {
        assert(nat_max(a, b) == a) by { by crush([nat_max]) };
        nat_le_of_eq(a, nat_max(a, b));
        assert(b <= a);
        assert(a <= k);
        by crush
    }
}

/// `nat_sat_sub(b, 1) <= k ==> b <= k + 1`.
pub law nat_sat_sub1_le_inv(b: Nat, k: Nat)
    requires nat_sat_sub(b, 1) <= k
    ensures b <= k + 1
{
    if b >= 1 {
        assert(nat_sat_sub(b, 1) == b - 1) by { by crush([nat_sat_sub]) };
        nat_le_of_eq(b - 1, nat_sat_sub(b, 1));
        assert(b - 1 <= k);
        nat_sub1_add1(b);
        assert((b - 1) + 1 <= k + 1);
        nat_le_of_eq(b, (b - 1) + 1);
        by crush
    } else {
        assert(b == 0);
        by crush
    }
}

/// Eliminator helpers for `Option<VExpr>` injectivity and disjointness.
pub open(pub) ghost fn opt_vexpr_get_or(o: Option<VExpr>, d: VExpr) -> VExpr {
    match o { Option::Some(x) => x, Option::None => d }
}

pub open(pub) ghost fn opt_vexpr_tag(o: Option<VExpr>) -> Nat {
    match o { Option::Some(_) => 1, Option::None => 0 }
}

pub law opt_vexpr_get_or_eq(o1: Option<VExpr>, o2: Option<VExpr>, d: VExpr)
    requires o1 == o2
    ensures opt_vexpr_get_or(o1, d) == opt_vexpr_get_or(o2, d)
    by crush;

pub law opt_vexpr_tag_eq(o1: Option<VExpr>, o2: Option<VExpr>)
    requires o1 == o2
    ensures opt_vexpr_tag(o1) == opt_vexpr_tag(o2)
    by crush;

pub law opt_vexpr_some_inj(a: VExpr, b: VExpr)
    requires Option::Some(a) == Option::Some(b)
    ensures a == b
{
    opt_vexpr_get_or_eq(Option::Some(a), Option::Some(b), b);
    assert(opt_vexpr_get_or(Option::Some(a), b) == a) by { by crush([opt_vexpr_get_or]) };
    assert(opt_vexpr_get_or(Option::Some(b), b) == b) by { by crush([opt_vexpr_get_or]) };
    by crush
}

pub law opt_vexpr_none_ne_some(o: Option<VExpr>, e: VExpr)
    requires o == Option::None && o == Option::Some(e)
    ensures false
{
    opt_vexpr_tag_eq(o, Option::None);
    opt_vexpr_tag_eq(o, Option::Some(e));
    assert(opt_vexpr_tag(Option::None) == 0) by { by crush([opt_vexpr_tag]) };
    assert(opt_vexpr_tag(Option::Some(e)) == 1) by { by crush([opt_vexpr_tag]) };
    assert(opt_vexpr_tag(o) == 0);
    assert(opt_vexpr_tag(o) == 1);
    assert(0 == 1);
    by crush
}

/// Inversion of `denote_expr(...) == Option::Some(e)`.
pub law denote_expr_some_inv(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    e: VExpr,
)
    requires denote_expr(names, lvls, nodes, id) == Option::Some(e)
    ensures has_denote_go(id + 1, nodes, id) == 1
        && denote_val_go(id + 1, names, lvls, nodes, id) == e
{
    if has_denote_go(id + 1, nodes, id) == 1 {
        assert(denote_expr(names, lvls, nodes, id) == Option::Some(denote_val_go(id + 1, names, lvls, nodes, id)))
            by { by crush([denote_expr]) };
        assert(Option::Some(denote_val_go(id + 1, names, lvls, nodes, id)) == Option::Some(e));
        opt_vexpr_some_inj(denote_val_go(id + 1, names, lvls, nodes, id), e);
        by crush
    } else {
        assert(denote_expr(names, lvls, nodes, id) == Option::None) by { by crush([denote_expr]) };
        opt_vexpr_none_ne_some(denote_expr(names, lvls, nodes, id), e);
        by crush
    }
}

/// Canonical boolean helpers (derived constructively from `false`, `true`, `&&`, `||`).
pub open(pub) ghost fn bool_is_canon(b: bool) -> Prop {
    b == false || b == true
}

pub law bool_canon_false()
    ensures bool_is_canon(false)
    by crush([bool_is_canon]);

pub law bool_canon_true()
    ensures bool_is_canon(true)
    by crush([bool_is_canon]);

pub law bool_eq_false_of_canon_not_true(b: bool)
    requires bool_is_canon(b) && !(b == true)
    ensures b == false
    by crush([bool_is_canon]);

pub law bool_or_canon(a: bool, b: bool)
    requires bool_is_canon(a) && bool_is_canon(b)
    ensures bool_is_canon(a || b)
{
    if a == true {
        assert((a || b) == (true || b));
        assert((true || b) == true);
        assert((a || b) == true);
        by crush([bool_is_canon])
    } else {
        bool_eq_false_of_canon_not_true(a);
        assert((a || b) == (false || b));
        assert((false || b) == b);
        assert((a || b) == b);
        by crush([bool_is_canon])
    }
}

pub law bool_and_canon(a: bool, b: bool)
    requires bool_is_canon(a) && bool_is_canon(b)
    ensures bool_is_canon(a && b)
{
    if a == true {
        assert((a && b) == (true && b));
        assert((true && b) == b);
        assert((a && b) == b);
        by crush([bool_is_canon])
    } else {
        bool_eq_false_of_canon_not_true(a);
        assert((a && b) == (false && b));
        assert((false && b) == false);
        assert((a && b) == false);
        by crush([bool_is_canon])
    }
}

pub law bool_or_false_split(a: bool, b: bool)
    requires bool_is_canon(a) && bool_is_canon(b) && (a || b) == false
    ensures a == false && b == false
{
    if a == true {
        assert((a || b) == (true || b));
        assert((true || b) == true);
        by crush
    } else {
        bool_eq_false_of_canon_not_true(a);
        assert((a || b) == (false || b));
        assert((false || b) == b);
        by crush
    }
}

pub law bool_and_true_split(a: bool, b: bool)
    requires bool_is_canon(a) && bool_is_canon(b) && (a && b) == true
    ensures a == true && b == true
{
    if a == true {
        assert((a && b) == (true && b));
        assert((true && b) == b);
        by crush
    } else {
        bool_eq_false_of_canon_not_true(a);
        assert((a && b) == (false && b));
        assert((false && b) == false);
        by crush
    }
}

/// Atomic-predicate instantiation, rewrite, and per-variant projection helpers.
pub law name_nodes_wf_at(nodes: Seq<NameNode>, id: Nat)
    requires name_nodes_wf(nodes) && id < nodes.len()
    ensures name_node_acyclic_at(nodes.index_at(id), id)
    by crush([name_nodes_wf]);

pub law name_node_acyclic_at_rw(a: NameNode, b: NameNode, id: Nat)
    requires a == b && name_node_acyclic_at(a, id)
    ensures name_node_acyclic_at(b, id)
    by crush;

pub law name_acyclic_str(nodes: Seq<NameNode>, id: Nat, p: u32, s: String)
    requires name_nodes_wf(nodes) && id < nodes.len() && nodes.index_at(id) == NameNode::Str(p, s)
    ensures (p as Nat) < id
{
    name_nodes_wf_at(nodes, id);
    name_node_acyclic_at_rw(nodes.index_at(id), NameNode::Str(p, s), id);
    by crush([name_node_acyclic_at])
}

pub law name_acyclic_num(nodes: Seq<NameNode>, id: Nat, p: u32, n: u64)
    requires name_nodes_wf(nodes) && id < nodes.len() && nodes.index_at(id) == NameNode::Num(p, n)
    ensures (p as Nat) < id
{
    name_nodes_wf_at(nodes, id);
    name_node_acyclic_at_rw(nodes.index_at(id), NameNode::Num(p, n), id);
    by crush([name_node_acyclic_at])
}

pub law level_has_param_structural_at(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat)
    requires level_has_param_structural(lvls, hp) && id < lvls.len()
    ensures level_has_param_node(hp, lvls.index_at(id), hp.index_at(id), id)
    by crush([level_has_param_structural]);

pub law level_has_param_node_rw(hp: Seq<bool>, a: LevelNode, b: LevelNode, h: bool, id: Nat)
    requires a == b && level_has_param_node(hp, a, h, id)
    ensures level_has_param_node(hp, b, h, id)
    by crush;

pub law level_hp_param_absurd(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat, nid: u32)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::Param(nid)
        && hp.index_at(id) == false
    ensures false
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::Param(nid), hp.index_at(id), id);
    assert(hp.index_at(id) == true) by { by crush([level_has_param_node]) };
    by crush
}

pub law level_hp_zero(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::Zero
    ensures hp.index_at(id) == false
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::Zero, hp.index_at(id), id);
    by crush([level_has_param_node])
}

pub law level_hp_param(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat, nid: u32)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::Param(nid)
    ensures hp.index_at(id) == true
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::Param(nid), hp.index_at(id), id);
    by crush([level_has_param_node])
}

pub law level_hp_succ(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat, a: u32)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::Succ(a)
    ensures (a as Nat) < id && hp.index_at(id) == hp.index_at(a as Nat)
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::Succ(a), hp.index_at(id), id);
    by crush([level_has_param_node])
}

pub law level_hp_max(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat, a: u32, b: u32)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::Max(a, b)
    ensures (a as Nat) < id && (b as Nat) < id
        && hp.index_at(id) == (hp.index_at(a as Nat) || hp.index_at(b as Nat))
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::Max(a, b), hp.index_at(id), id);
    by crush([level_has_param_node])
}

pub law level_hp_imax(lvls: Seq<LevelNode>, hp: Seq<bool>, id: Nat, a: u32, b: u32)
    requires level_has_param_structural(lvls, hp)
        && id < lvls.len()
        && lvls.index_at(id) == LevelNode::IMax(a, b)
    ensures (a as Nat) < id && (b as Nat) < id
        && hp.index_at(id) == (hp.index_at(a as Nat) || hp.index_at(b as Nat))
{
    level_has_param_structural_at(lvls, hp, id);
    level_has_param_node_rw(hp, lvls.index_at(id), LevelNode::IMax(a, b), hp.index_at(id), id);
    by crush([level_has_param_node])
}

pub law expr_dag_wf_parts(lvls: Seq<LevelNode>, lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
    ensures meta.len() == nodes.len()
        && level_has_param_accurate(lvls, lvl_hp)
        && expr_nodes_acyclic(lvls, nodes)
        && expr_metas_accurate(lvl_hp, nodes, meta)
    by crush([expr_dag_wf]);

pub law expr_nodes_acyclic_at(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures expr_node_acyclic_at(lvls, nodes.index_at(id), id)
    by crush([expr_nodes_acyclic]);

pub law expr_node_acyclic_at_rw(lvls: Seq<LevelNode>, a: ExprNode, b: ExprNode, id: Nat)
    requires a == b && expr_node_acyclic_at(lvls, a, id)
    ensures expr_node_acyclic_at(lvls, b, id)
    by crush;

pub law expr_acyclic_sort(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, l: u32)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && nodes.index_at(id) == ExprNode::Sort(l)
    ensures (l as Nat) < lvls.len()
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::Sort(l), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_const(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, nid: u32, us: Vec<u32>)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures forall k: Nat { k < us.view().len() ==> (us.view().index_at(k) as Nat) < lvls.len() }
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::Const(nid, us), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_app(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, f: u32, a: u32)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && nodes.index_at(id) == ExprNode::App(f, a)
    ensures (f as Nat) < id && (a as Nat) < id
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::App(f, a), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_lam(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures (ty as Nat) < id && (body as Nat) < id
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::Lam(nm, ty, body, bi), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_forall(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures (ty as Nat) < id && (body as Nat) < id
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::ForallE(nm, ty, body, bi), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_let(
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures (ty as Nat) < id && (val as Nat) < id && (body as Nat) < id
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::LetE(nm, ty, val, body, nd), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_acyclic_mdata(lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, inner: u32)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && nodes.index_at(id) == ExprNode::MData(inner)
    ensures (inner as Nat) < id
{
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), ExprNode::MData(inner), id);
    by crush([expr_node_acyclic_at])
}

pub law expr_metas_accurate_at(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len()
    ensures expr_meta_node_accurate(lvl_hp, meta, nodes.index_at(id), meta.index_at(id), id)
    by crush([expr_metas_accurate]);

pub law expr_meta_node_accurate_rw(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    a: ExprNode,
    b: ExprNode,
    m1: ExprMeta,
    m2: ExprMeta,
    id: Nat,
)
    requires a == b && m1 == m2 && expr_meta_node_accurate(lvl_hp, meta, a, m1, id)
    ensures expr_meta_node_accurate(lvl_hp, meta, b, m2, id)
    by crush;

pub law expr_meta_bvar(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, i: u32)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::BVar(i)
    ensures (meta.index_at(id).loose_bvar_range as Nat) == (i as Nat) + 1
        && meta.index_at(id).has_fvar == false
        && meta.index_at(id).has_lvl_param == false
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::BVar(i), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_sort(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, l: u32)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::Sort(l)
    ensures (l as Nat) < lvl_hp.len()
        && (meta.index_at(id).loose_bvar_range as Nat) == 0
        && !meta.index_at(id).has_fvar
        && meta.index_at(id).has_lvl_param == lvl_hp.index_at(l as Nat)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::Sort(l), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_const(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, nid: u32, us: Vec<u32>)
    requires expr_metas_accurate(lvl_hp, nodes, meta)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures (meta.index_at(id).loose_bvar_range as Nat) == 0
        && !meta.index_at(id).has_fvar
        && meta.index_at(id).has_lvl_param == levels_any_param(lvl_hp, us.view())
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::Const(nid, us),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_app(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, f: u32, a: u32)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::App(f, a)
    ensures (f as Nat) < id && (a as Nat) < id
        && (meta.index_at(id).loose_bvar_range as Nat)
            == nat_max(
                meta.index_at(f as Nat).loose_bvar_range as Nat,
                meta.index_at(a as Nat).loose_bvar_range as Nat,
            )
        && meta.index_at(id).has_lvl_param
            == (meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::App(f, a), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_lam(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires expr_metas_accurate(lvl_hp, nodes, meta)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures (ty as Nat) < id && (body as Nat) < id
        && (meta.index_at(id).loose_bvar_range as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
        && meta.index_at(id).has_lvl_param
            == (meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::Lam(nm, ty, body, bi),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_forall(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires expr_metas_accurate(lvl_hp, nodes, meta)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures (ty as Nat) < id && (body as Nat) < id
        && (meta.index_at(id).loose_bvar_range as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
        && meta.index_at(id).has_lvl_param
            == (meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::ForallE(nm, ty, body, bi),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_let(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires expr_metas_accurate(lvl_hp, nodes, meta)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures (ty as Nat) < id && (val as Nat) < id && (body as Nat) < id
        && (meta.index_at(id).loose_bvar_range as Nat)
            == nat_max(
                nat_max(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    meta.index_at(val as Nat).loose_bvar_range as Nat,
                ),
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
        && meta.index_at(id).has_lvl_param
            == (meta.index_at(ty as Nat).has_lvl_param
                || meta.index_at(val as Nat).has_lvl_param
                || meta.index_at(body as Nat).has_lvl_param)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::LetE(nm, ty, val, body, nd),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_mdata(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, inner: u32)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::MData(inner)
    ensures (inner as Nat) < id && meta.index_at(id) == meta.index_at(inner as Nat)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::MData(inner),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

/// One-step unfolding lemmas for `denote_name_go`.
pub law denote_name_go_str(k: Nat, nodes: Seq<NameNode>, id: Nat, p: u32, s: String)
    requires id < nodes.len() && nodes.index_at(id) == NameNode::Str(p, s)
    ensures denote_name_go(k + 1, nodes, id) == VName::str(denote_name_go(k, nodes, p as Nat), s)
    by crush([denote_name_go]);

pub law denote_name_go_num(k: Nat, nodes: Seq<NameNode>, id: Nat, p: u32, n: u64)
    requires id < nodes.len() && nodes.index_at(id) == NameNode::Num(p, n)
    ensures denote_name_go(k + 1, nodes, id) == VName::num(denote_name_go(k, nodes, p as Nat), n as Nat)
    by crush([denote_name_go]);

/// Fuel-indexed monotonicity for `denote_name_go` under well-formed name arenas.
pub law denote_name_go_extend(fuel: Nat, nodes: Seq<NameNode>, extra: NameNode, id: Nat)
    requires name_nodes_wf(nodes) && id < nodes.len()
    ensures denote_name_go(fuel, nodes.push(extra), id) == denote_name_go(fuel, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        by crush([denote_name_go])
    } else {
        let ext: Seq<NameNode> = nodes.push(extra);
        assert(ext.len() == nodes.len() + 1);
        assert(id < ext.len());
        assert(ext.index_at(id) == nodes.index_at(id));
        match nodes.index_at(id) {
            NameNode::Anon => by crush([denote_name_go]),
            NameNode::Str(p, s) => {
                name_acyclic_str(nodes, id, p, s);
                assert((p as Nat) < nodes.len());
                denote_name_go_extend(fuel - 1, nodes, extra, p as Nat);
                denote_name_go_str(fuel - 1, nodes, id, p, s);
                denote_name_go_str(fuel - 1, ext, id, p, s);
                by crush
            }
            NameNode::Num(p, n) => {
                name_acyclic_num(nodes, id, p, n);
                assert((p as Nat) < nodes.len());
                denote_name_go_extend(fuel - 1, nodes, extra, p as Nat);
                denote_name_go_num(fuel - 1, nodes, id, p, n);
                denote_name_go_num(fuel - 1, ext, id, p, n);
                by crush
            }
        }
    }
}

/// Appending a fresh `NameNode` preserves `denote_name` for all existing `id < nodes.len()`.
pub law denote_name_extend(nodes: Seq<NameNode>, extra: NameNode, id: Nat)
    requires name_nodes_wf(nodes) && id < nodes.len()
    ensures denote_name(nodes.push(extra), id) == denote_name(nodes, id)
{
    denote_name_go_extend(id + 1, nodes, extra, id);
    by crush([denote_name])
}

/// One-step unfolding lemmas for `has_denote_go` and `denote_val_go` (leaf & compound).
pub law has_denote_go_bvar(k: Nat, nodes: Seq<ExprNode>, id: Nat, i: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::BVar(i)
    ensures has_denote_go(k + 1, nodes, id) == 1
    by crush([has_denote_go]);

pub law has_denote_go_fvar(k: Nat, nodes: Seq<ExprNode>, id: Nat, fid: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::FVar(fid)
    ensures has_denote_go(k + 1, nodes, id) == 0
    by crush([has_denote_go]);

pub law has_denote_go_sort(k: Nat, nodes: Seq<ExprNode>, id: Nat, l: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Sort(l)
    ensures has_denote_go(k + 1, nodes, id) == 1
    by crush([has_denote_go]);

pub law has_denote_go_const(k: Nat, nodes: Seq<ExprNode>, id: Nat, nid: u32, us: Vec<u32>)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures has_denote_go(k + 1, nodes, id) == 1
    by crush([has_denote_go]);

pub law has_denote_go_lit_nat(k: Nat, nodes: Seq<ExprNode>, id: Nat, bn: crate::bignat::BigNat)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures has_denote_go(k + 1, nodes, id) == 1
    by crush([has_denote_go]);

pub law has_denote_go_lit_str(k: Nat, nodes: Seq<ExprNode>, id: Nat, s: String)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitStr(s)
    ensures has_denote_go(k + 1, nodes, id) == 0
    by crush([has_denote_go]);

pub law has_denote_go_proj(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, idx: u32, s: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Proj(nm, idx, s)
    ensures has_denote_go(k + 1, nodes, id) == 0
    by crush([has_denote_go]);

pub law has_denote_go_app(k: Nat, nodes: Seq<ExprNode>, id: Nat, f: u32, a: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::App(f, a)
    ensures has_denote_go(k + 1, nodes, id)
        == nat_and1(has_denote_go(k, nodes, f as Nat), has_denote_go(k, nodes, a as Nat))
    by crush([has_denote_go]);

pub law has_denote_go_lam(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures has_denote_go(k + 1, nodes, id)
        == nat_and1(has_denote_go(k, nodes, ty as Nat), has_denote_go(k, nodes, body as Nat))
    by crush([has_denote_go]);

pub law has_denote_go_forall(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures has_denote_go(k + 1, nodes, id)
        == nat_and1(has_denote_go(k, nodes, ty as Nat), has_denote_go(k, nodes, body as Nat))
    by crush([has_denote_go]);

pub law has_denote_go_let(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, val: u32, body: u32, nd: bool)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures has_denote_go(k + 1, nodes, id)
        == nat_and1(has_denote_go(k, nodes, val as Nat), has_denote_go(k, nodes, body as Nat))
    by crush([has_denote_go]);

pub law has_denote_go_mdata(k: Nat, nodes: Seq<ExprNode>, id: Nat, inner: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::MData(inner)
    ensures has_denote_go(k + 1, nodes, id) == has_denote_go(k, nodes, inner as Nat)
    by crush([has_denote_go]);

pub law nat_and1_congr(a1: Nat, a2: Nat, b1: Nat, b2: Nat)
    requires a1 == a2 && b1 == b2
    ensures nat_and1(a1, b1) == nat_and1(a2, b2)
    by crush;

pub law nat_and1_inv(a: Nat, b: Nat)
    requires nat_and1(a, b) == 1
    ensures a == 1 && b == 1
{
    if a == 1 {
        assert(nat_and1(a, b) == b) by { by crush([nat_and1]) };
        by crush
    } else {
        assert(nat_and1(a, b) == 0) by { by crush([nat_and1]) };
        by crush
    }
}

pub law has_denote_go_app_inv(k: Nat, nodes: Seq<ExprNode>, id: Nat, f: u32, a: u32)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::App(f, a) && has_denote_go(k + 1, nodes, id) == 1
    ensures has_denote_go(k, nodes, f as Nat) == 1 && has_denote_go(k, nodes, a as Nat) == 1
{
    has_denote_go_app(k, nodes, id, f, a);
    nat_and1_inv(has_denote_go(k, nodes, f as Nat), has_denote_go(k, nodes, a as Nat));
    by crush
}

pub law has_denote_go_lam_inv(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures has_denote_go(k, nodes, ty as Nat) == 1 && has_denote_go(k, nodes, body as Nat) == 1
{
    has_denote_go_lam(k, nodes, id, nm, ty, body, bi);
    nat_and1_inv(has_denote_go(k, nodes, ty as Nat), has_denote_go(k, nodes, body as Nat));
    by crush
}

pub law has_denote_go_forall_inv(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, ty: u32, body: u32, bi: u8)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures has_denote_go(k, nodes, ty as Nat) == 1 && has_denote_go(k, nodes, body as Nat) == 1
{
    has_denote_go_forall(k, nodes, id, nm, ty, body, bi);
    nat_and1_inv(has_denote_go(k, nodes, ty as Nat), has_denote_go(k, nodes, body as Nat));
    by crush
}

pub law has_denote_go_let_inv(
    k: Nat,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures has_denote_go(k, nodes, val as Nat) == 1 && has_denote_go(k, nodes, body as Nat) == 1
{
    has_denote_go_let(k, nodes, id, nm, ty, val, body, nd);
    nat_and1_inv(has_denote_go(k, nodes, val as Nat), has_denote_go(k, nodes, body as Nat));
    by crush
}

pub law has_denote_go_mdata_inv(k: Nat, nodes: Seq<ExprNode>, id: Nat, inner: u32)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::MData(inner)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures has_denote_go(k, nodes, inner as Nat) == 1
{
    has_denote_go_mdata(k, nodes, id, inner);
    by crush
}

pub law has_denote_go_fvar_absurd(k: Nat, nodes: Seq<ExprNode>, id: Nat, fid: u32)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::FVar(fid)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures false
{
    has_denote_go_fvar(k, nodes, id, fid);
    by crush
}

pub law has_denote_go_lit_str_absurd(k: Nat, nodes: Seq<ExprNode>, id: Nat, s: String)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::LitStr(s)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures false
{
    has_denote_go_lit_str(k, nodes, id, s);
    by crush
}

pub law has_denote_go_proj_absurd(k: Nat, nodes: Seq<ExprNode>, id: Nat, nm: u32, idx: u32, s: u32)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Proj(nm, idx, s)
        && has_denote_go(k + 1, nodes, id) == 1
    ensures false
{
    has_denote_go_proj(k, nodes, id, nm, idx, s);
    by crush
}

pub law denote_val_go_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    i: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::BVar(i)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == VExpr::bvar(i as Nat)
    by crush([denote_val_go]);

pub law denote_val_go_fvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    fid: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::FVar(fid)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == VExpr::bvar(0)
    by crush([denote_val_go]);

pub law denote_val_go_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    l: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Sort(l)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == VExpr::sort(denote_level(lvls, l as Nat))
    by crush([denote_val_go]);

pub law denote_val_go_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view()))
    by crush([denote_val_go]);

pub law denote_val_go_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    bn: crate::bignat::BigNat,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == denote_nat_lit(bignat_denote(bn))
    by crush([denote_val_go]);

pub law denote_val_go_lit_str(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    s: String,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitStr(s)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == VExpr::bvar(0)
    by crush([denote_val_go]);

pub law denote_val_go_proj(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    idx: u32,
    s: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Proj(nm, idx, s)
    ensures denote_val_go(k + 1, names, lvls, nodes, id) == VExpr::bvar(0)
    by crush([denote_val_go]);

pub law denote_val_go_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::App(f, a)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == VExpr::app(
            denote_val_go(k, names, lvls, nodes, f as Nat),
            denote_val_go(k, names, lvls, nodes, a as Nat),
        )
    by crush([denote_val_go]);

pub law denote_val_go_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == VExpr::lam(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        )
    by crush([denote_val_go]);

pub law denote_val_go_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        )
    by crush([denote_val_go]);

pub law denote_val_go_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == denote_val_go(k, names, lvls, nodes, body as Nat)
            .inst(denote_val_go(k, names, lvls, nodes, val as Nat))
    by crush([denote_val_go]);

pub law denote_val_go_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    inner: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::MData(inner)
    ensures denote_val_go(k + 1, names, lvls, nodes, id)
        == denote_val_go(k, names, lvls, nodes, inner as Nat)
    by crush([denote_val_go]);

/// Fuel-independence step for `has_denote_go`: any fuel `f > id` yields identical results.
pub law has_denote_go_fuel_step(f: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures has_denote_go(f + 1, nodes, id) == has_denote_go(f, nodes, id)
    decreases f
{
    if f == 0 {
        by crush
    } else {
        assert(1 <= f);
        nat_sub1_add1(f);
        assert(f == (f - 1) + 1);
        nat_le_of_eq(f, (f - 1) + 1);
        assert(id < (f - 1) + 1);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                has_denote_go_bvar(f, nodes, id, i);
                has_denote_go_bvar(f - 1, nodes, id, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar(f, nodes, id, fid);
                has_denote_go_fvar(f - 1, nodes, id, fid);
                by crush
            }
            ExprNode::Sort(l) => {
                has_denote_go_sort(f, nodes, id, l);
                has_denote_go_sort(f - 1, nodes, id, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                has_denote_go_const(f, nodes, id, nid, us);
                has_denote_go_const(f - 1, nodes, id, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                has_denote_go_lit_nat(f, nodes, id, bn);
                has_denote_go_lit_nat(f - 1, nodes, id, bn);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str(f, nodes, id, s);
                has_denote_go_lit_str(f - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj(f, nodes, id, nm, idx, s);
                has_denote_go_proj(f - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::App(fa, aa) => {
                expr_acyclic_app(lvls, nodes, id, fa, aa);
                nat_lt_of_lt_succ_of_lt(fa as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(aa as Nat, id, f - 1);
                has_denote_go_fuel_step(f - 1, lvls, nodes, fa as Nat);
                has_denote_go_fuel_step(f - 1, lvls, nodes, aa as Nat);
                has_denote_go_app(f, nodes, id, fa, aa);
                has_denote_go_app(f - 1, nodes, id, fa, aa);
                nat_and1_congr(
                    has_denote_go(f, nodes, fa as Nat),
                    has_denote_go(f - 1, nodes, fa as Nat),
                    has_denote_go(f, nodes, aa as Nat),
                    has_denote_go(f - 1, nodes, aa as Nat),
                );
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                has_denote_go_fuel_step(f - 1, lvls, nodes, ty as Nat);
                has_denote_go_fuel_step(f - 1, lvls, nodes, body as Nat);
                has_denote_go_lam(f, nodes, id, nm, ty, body, bi);
                has_denote_go_lam(f - 1, nodes, id, nm, ty, body, bi);
                nat_and1_congr(
                    has_denote_go(f, nodes, ty as Nat),
                    has_denote_go(f - 1, nodes, ty as Nat),
                    has_denote_go(f, nodes, body as Nat),
                    has_denote_go(f - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                has_denote_go_fuel_step(f - 1, lvls, nodes, ty as Nat);
                has_denote_go_fuel_step(f - 1, lvls, nodes, body as Nat);
                has_denote_go_forall(f, nodes, id, nm, ty, body, bi);
                has_denote_go_forall(f - 1, nodes, id, nm, ty, body, bi);
                nat_and1_congr(
                    has_denote_go(f, nodes, ty as Nat),
                    has_denote_go(f - 1, nodes, ty as Nat),
                    has_denote_go(f, nodes, body as Nat),
                    has_denote_go(f - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                nat_lt_of_lt_succ_of_lt(val as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                has_denote_go_fuel_step(f - 1, lvls, nodes, val as Nat);
                has_denote_go_fuel_step(f - 1, lvls, nodes, body as Nat);
                has_denote_go_let(f, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let(f - 1, nodes, id, nm, ty, val, body, nd);
                nat_and1_congr(
                    has_denote_go(f, nodes, val as Nat),
                    has_denote_go(f - 1, nodes, val as Nat),
                    has_denote_go(f, nodes, body as Nat),
                    has_denote_go(f - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                nat_lt_of_lt_succ_of_lt(inner as Nat, id, f - 1);
                has_denote_go_fuel_step(f - 1, lvls, nodes, inner as Nat);
                has_denote_go_mdata(f, nodes, id, inner);
                has_denote_go_mdata(f - 1, nodes, id, inner);
                by crush
            }
        }
    }
}

pub law has_denote_go_eq_fuel(a: Nat, b: Nat, nodes: Seq<ExprNode>, id: Nat)
    requires a == b
    ensures has_denote_go(a, nodes, id) == has_denote_go(b, nodes, id)
    by crush;

pub law denote_val_go_eq_fuel(
    a: Nat,
    b: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires a == b
    ensures denote_val_go(a, names, lvls, nodes, id) == denote_val_go(b, names, lvls, nodes, id)
    by crush;

pub law nat_le_add_r(a: Nat, b: Nat)
    ensures a <= a + b
    decreases b
{
    if b == 0 {
        by crush
    } else {
        nat_le_add_r(a, b - 1);
        assert((a + (b - 1)) + 1 == a + b);
        by crush
    }
}

pub law nat_lt_add_r(id: Nat, f: Nat, k: Nat)
    requires id < f
    ensures id < f + k
{
    nat_le_add_r(f, k);
    by crush
}

/// Fuel-independence for `has_denote_go` over arbitrary extra fuel `d`.
pub law has_denote_go_fuel_ge(f: Nat, d: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures has_denote_go(f + d, nodes, id) == has_denote_go(f, nodes, id)
    decreases d
{
    if d == 0 {
        assert(f + 0 == f);
        has_denote_go_eq_fuel(f + 0, f, nodes, id);
        by crush
    } else {
        has_denote_go_fuel_ge(f, d - 1, lvls, nodes, id);
        nat_lt_add_r(id, f, d - 1);
        has_denote_go_fuel_step(f + (d - 1), lvls, nodes, id);
        assert(has_denote_go((f + (d - 1)) + 1, nodes, id) == has_denote_go(f, nodes, id));
        assert(f + d == (f + (d - 1)) + 1);
        has_denote_go_eq_fuel(f + d, (f + (d - 1)) + 1, nodes, id);
        by crush
    }
}

/// Any fuel `f > id` agrees with canonical fuel `id + 1` on `has_denote_go`.
pub law has_denote_go_fuel_eq(f: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures has_denote_go(f, nodes, id) == has_denote_go(id + 1, nodes, id)
{
    assert(id + 1 <= f);
    nat_sub_add_cancel(f, id + 1);
    has_denote_go_fuel_ge(id + 1, f - (id + 1), lvls, nodes, id);
    assert(f == (f - (id + 1)) + (id + 1));
    assert((f - (id + 1)) + (id + 1) == (id + 1) + (f - (id + 1)));
    assert(f == (id + 1) + (f - (id + 1)));
    has_denote_go_eq_fuel(f, (id + 1) + (f - (id + 1)), nodes, id);
    by crush
}

/// Fuel-independence step for `denote_val_go`: any fuel `f > id` yields identical values.
pub law denote_val_go_fuel_step(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures denote_val_go(f + 1, names, lvls, nodes, id) == denote_val_go(f, names, lvls, nodes, id)
    decreases f
{
    if f == 0 {
        by crush
    } else {
        assert(1 <= f);
        nat_sub1_add1(f);
        assert(f == (f - 1) + 1);
        nat_le_of_eq(f, (f - 1) + 1);
        assert(id < (f - 1) + 1);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                denote_val_go_bvar(f, names, lvls, nodes, id, i);
                denote_val_go_bvar(f - 1, names, lvls, nodes, id, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                denote_val_go_fvar(f, names, lvls, nodes, id, fid);
                denote_val_go_fvar(f - 1, names, lvls, nodes, id, fid);
                by crush
            }
            ExprNode::Sort(l) => {
                denote_val_go_sort(f, names, lvls, nodes, id, l);
                denote_val_go_sort(f - 1, names, lvls, nodes, id, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                denote_val_go_const(f, names, lvls, nodes, id, nid, us);
                denote_val_go_const(f - 1, names, lvls, nodes, id, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                denote_val_go_lit_nat(f, names, lvls, nodes, id, bn);
                denote_val_go_lit_nat(f - 1, names, lvls, nodes, id, bn);
                by crush
            }
            ExprNode::LitStr(s) => {
                denote_val_go_lit_str(f, names, lvls, nodes, id, s);
                denote_val_go_lit_str(f - 1, names, lvls, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                denote_val_go_proj(f, names, lvls, nodes, id, nm, idx, s);
                denote_val_go_proj(f - 1, names, lvls, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::App(fa, aa) => {
                expr_acyclic_app(lvls, nodes, id, fa, aa);
                nat_lt_of_lt_succ_of_lt(fa as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(aa as Nat, id, f - 1);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, fa as Nat);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, aa as Nat);
                denote_val_go_app(f, names, lvls, nodes, id, fa, aa);
                denote_val_go_app(f - 1, names, lvls, nodes, id, fa, aa);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, ty as Nat);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, body as Nat);
                denote_val_go_lam(f, names, lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_lam(f - 1, names, lvls, nodes, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, ty as Nat);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, body as Nat);
                denote_val_go_forall(f, names, lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_forall(f - 1, names, lvls, nodes, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                nat_lt_of_lt_succ_of_lt(val as Nat, id, f - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, f - 1);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, val as Nat);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, body as Nat);
                denote_val_go_let(f, names, lvls, nodes, id, nm, ty, val, body, nd);
                denote_val_go_let(f - 1, names, lvls, nodes, id, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                nat_lt_of_lt_succ_of_lt(inner as Nat, id, f - 1);
                denote_val_go_fuel_step(f - 1, names, lvls, nodes, inner as Nat);
                denote_val_go_mdata(f, names, lvls, nodes, id, inner);
                denote_val_go_mdata(f - 1, names, lvls, nodes, id, inner);
                by crush
            }
        }
    }
}

/// Fuel-independence for `denote_val_go` over arbitrary extra fuel `d`.
pub law denote_val_go_fuel_ge(
    f: Nat,
    d: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures denote_val_go(f + d, names, lvls, nodes, id) == denote_val_go(f, names, lvls, nodes, id)
    decreases d
{
    if d == 0 {
        assert(f + 0 == f);
        denote_val_go_eq_fuel(f + 0, f, names, lvls, nodes, id);
        by crush
    } else {
        denote_val_go_fuel_ge(f, d - 1, names, lvls, nodes, id);
        nat_lt_add_r(id, f, d - 1);
        denote_val_go_fuel_step(f + (d - 1), names, lvls, nodes, id);
        assert(denote_val_go((f + (d - 1)) + 1, names, lvls, nodes, id) == denote_val_go(f, names, lvls, nodes, id));
        assert(f + d == (f + (d - 1)) + 1);
        denote_val_go_eq_fuel(f + d, (f + (d - 1)) + 1, names, lvls, nodes, id);
        by crush
    }
}

/// Any fuel `f > id` agrees with canonical fuel `id + 1` on `denote_val_go`.
pub law denote_val_go_fuel_eq(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < f
    ensures denote_val_go(f, names, lvls, nodes, id) == denote_val_go(id + 1, names, lvls, nodes, id)
{
    assert(id + 1 <= f);
    nat_sub_add_cancel(f, id + 1);
    denote_val_go_fuel_ge(id + 1, f - (id + 1), names, lvls, nodes, id);
    assert(f == (f - (id + 1)) + (id + 1));
    assert((f - (id + 1)) + (id + 1) == (id + 1) + (f - (id + 1)));
    assert(f == (id + 1) + (f - (id + 1)));
    denote_val_go_eq_fuel(f, (id + 1) + (f - (id + 1)), names, lvls, nodes, id);
    by crush
}

/// Appending a fresh `ExprNode` preserves `has_denote_go` for all existing `id < nodes.len()`.
pub law has_denote_go_extend(
    fuel: Nat,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    extra: ExprNode,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures has_denote_go(fuel, nodes.push(extra), id) == has_denote_go(fuel, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else {
        let ext: Seq<ExprNode> = nodes.push(extra);
        assert(ext.len() == nodes.len() + 1);
        assert(id < ext.len());
        assert(ext.index_at(id) == nodes.index_at(id));
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                has_denote_go_bvar(fuel - 1, nodes, id, i);
                has_denote_go_bvar(fuel - 1, ext, id, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar(fuel - 1, nodes, id, fid);
                has_denote_go_fvar(fuel - 1, ext, id, fid);
                by crush
            }
            ExprNode::Sort(l) => {
                has_denote_go_sort(fuel - 1, nodes, id, l);
                has_denote_go_sort(fuel - 1, ext, id, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                has_denote_go_const(fuel - 1, nodes, id, nid, us);
                has_denote_go_const(fuel - 1, ext, id, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                has_denote_go_lit_nat(fuel - 1, nodes, id, bn);
                has_denote_go_lit_nat(fuel - 1, ext, id, bn);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str(fuel - 1, nodes, id, s);
                has_denote_go_lit_str(fuel - 1, ext, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj(fuel - 1, nodes, id, nm, idx, s);
                has_denote_go_proj(fuel - 1, ext, id, nm, idx, s);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, f as Nat);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, a as Nat);
                has_denote_go_app(fuel - 1, nodes, id, f, a);
                has_denote_go_app(fuel - 1, ext, id, f, a);
                nat_and1_congr(
                    has_denote_go(fuel - 1, ext, f as Nat),
                    has_denote_go(fuel - 1, nodes, f as Nat),
                    has_denote_go(fuel - 1, ext, a as Nat),
                    has_denote_go(fuel - 1, nodes, a as Nat),
                );
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, ty as Nat);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, body as Nat);
                has_denote_go_lam(fuel - 1, nodes, id, nm, ty, body, bi);
                has_denote_go_lam(fuel - 1, ext, id, nm, ty, body, bi);
                nat_and1_congr(
                    has_denote_go(fuel - 1, ext, ty as Nat),
                    has_denote_go(fuel - 1, nodes, ty as Nat),
                    has_denote_go(fuel - 1, ext, body as Nat),
                    has_denote_go(fuel - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, ty as Nat);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, body as Nat);
                has_denote_go_forall(fuel - 1, nodes, id, nm, ty, body, bi);
                has_denote_go_forall(fuel - 1, ext, id, nm, ty, body, bi);
                nat_and1_congr(
                    has_denote_go(fuel - 1, ext, ty as Nat),
                    has_denote_go(fuel - 1, nodes, ty as Nat),
                    has_denote_go(fuel - 1, ext, body as Nat),
                    has_denote_go(fuel - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, val as Nat);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, body as Nat);
                has_denote_go_let(fuel - 1, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let(fuel - 1, ext, id, nm, ty, val, body, nd);
                nat_and1_congr(
                    has_denote_go(fuel - 1, ext, val as Nat),
                    has_denote_go(fuel - 1, nodes, val as Nat),
                    has_denote_go(fuel - 1, ext, body as Nat),
                    has_denote_go(fuel - 1, nodes, body as Nat),
                );
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                has_denote_go_extend(fuel - 1, lvls, nodes, extra, inner as Nat);
                has_denote_go_mdata(fuel - 1, nodes, id, inner);
                has_denote_go_mdata(fuel - 1, ext, id, inner);
                by crush
            }
        }
    }
}

/// Appending a fresh `ExprNode` preserves `denote_val_go` for all existing `id < nodes.len()`.
pub law denote_val_go_extend(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    extra: ExprNode,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures denote_val_go(fuel, names, lvls, nodes.push(extra), id)
        == denote_val_go(fuel, names, lvls, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        by crush([denote_val_go])
    } else {
        let ext: Seq<ExprNode> = nodes.push(extra);
        assert(ext.len() == nodes.len() + 1);
        assert(id < ext.len());
        assert(ext.index_at(id) == nodes.index_at(id));
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                denote_val_go_bvar(fuel - 1, names, lvls, nodes, id, i);
                denote_val_go_bvar(fuel - 1, names, lvls, ext, id, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                denote_val_go_fvar(fuel - 1, names, lvls, nodes, id, fid);
                denote_val_go_fvar(fuel - 1, names, lvls, ext, id, fid);
                by crush
            }
            ExprNode::Sort(l) => {
                denote_val_go_sort(fuel - 1, names, lvls, nodes, id, l);
                denote_val_go_sort(fuel - 1, names, lvls, ext, id, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                denote_val_go_const(fuel - 1, names, lvls, nodes, id, nid, us);
                denote_val_go_const(fuel - 1, names, lvls, ext, id, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                denote_val_go_lit_nat(fuel - 1, names, lvls, nodes, id, bn);
                denote_val_go_lit_nat(fuel - 1, names, lvls, ext, id, bn);
                by crush
            }
            ExprNode::LitStr(s) => {
                denote_val_go_lit_str(fuel - 1, names, lvls, nodes, id, s);
                denote_val_go_lit_str(fuel - 1, names, lvls, ext, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                denote_val_go_proj(fuel - 1, names, lvls, nodes, id, nm, idx, s);
                denote_val_go_proj(fuel - 1, names, lvls, ext, id, nm, idx, s);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, f as Nat);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, a as Nat);
                denote_val_go_app(fuel - 1, names, lvls, nodes, id, f, a);
                denote_val_go_app(fuel - 1, names, lvls, ext, id, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, ty as Nat);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, body as Nat);
                denote_val_go_lam(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_lam(fuel - 1, names, lvls, ext, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, ty as Nat);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, body as Nat);
                denote_val_go_forall(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi);
                denote_val_go_forall(fuel - 1, names, lvls, ext, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, val as Nat);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, body as Nat);
                denote_val_go_let(fuel - 1, names, lvls, nodes, id, nm, ty, val, body, nd);
                denote_val_go_let(fuel - 1, names, lvls, ext, id, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                denote_val_go_extend(fuel - 1, names, lvls, nodes, extra, inner as Nat);
                denote_val_go_mdata(fuel - 1, names, lvls, nodes, id, inner);
                denote_val_go_mdata(fuel - 1, names, lvls, ext, id, inner);
                by crush
            }
        }
    }
}

/// Appending a fresh `ExprNode` at `nodes.len()` preserves `denote_expr` for all existing `id < nodes.len()`.
pub law denote_expr_extend(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    extra: ExprNode,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures denote_expr(names, lvls, nodes.push(extra), id) == denote_expr(names, lvls, nodes, id)
{
    has_denote_go_extend(id + 1, lvls, nodes, extra, id);
    denote_val_go_extend(id + 1, names, lvls, nodes, extra, id);
    by crush([denote_expr])
}

/// `MData` wrappers are completely transparent under `denote_expr`.
pub law denote_mdata_transparent(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    inner: u32,
)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures denote_expr(names, lvls, nodes, id) == denote_expr(names, lvls, nodes, inner as Nat)
{
    expr_acyclic_mdata(lvls, nodes, id, inner);
    has_denote_go_mdata(id, nodes, id, inner);
    has_denote_go_fuel_eq(id, lvls, nodes, inner as Nat);
    denote_val_go_mdata(id, names, lvls, nodes, id, inner);
    denote_val_go_fuel_eq(id, names, lvls, nodes, inner as Nat);
    by crush([denote_expr])
}

/// Inversion of `is_mdata_node(n) == 1`: recovers `n == ExprNode::MData(mdata_inner_id(n))`.
pub law is_mdata_node_inv(n: ExprNode)
    requires is_mdata_node(n) == 1
    ensures n == ExprNode::MData(mdata_inner_id(n))
{
    match n {
        ExprNode::MData(_) => by crush([mdata_inner_id]),
        _ => {
            assert(is_mdata_node(n) == 0) by { by crush([is_mdata_node]) };
            by crush
        }
    }
}

/// One-step unfolding of `strip_mdata_go` on `MData`.
pub law strip_mdata_go_mdata(k: Nat, nodes: Seq<ExprNode>, id: Nat)
    requires id < nodes.len() && is_mdata_node(nodes.index_at(id)) == 1
    ensures strip_mdata_go(k + 1, nodes, id) == strip_mdata_go(k, nodes, mdata_inner_id(nodes.index_at(id)) as Nat)
    by crush([strip_mdata_go]);

pub law strip_mdata_go_none(k: Nat, nodes: Seq<ExprNode>, id: Nat)
    requires id < nodes.len() && is_mdata_node(nodes.index_at(id)) != 1
    ensures strip_mdata_go(k + 1, nodes, id) == id
    by crush([strip_mdata_go]);

pub law denote_expr_eq_id(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    a: Nat,
    b: Nat,
)
    requires a == b
    ensures denote_expr(names, lvls, nodes, a) == denote_expr(names, lvls, nodes, b)
    by crush;

pub law has_denote_go_mdata_same_fuel(f: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat, inner: u32)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && id < f
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures has_denote_go(f, nodes, id) == has_denote_go(f, nodes, inner as Nat)
{
    expr_acyclic_mdata(lvls, nodes, id, inner);
    has_denote_go_mdata(id, nodes, id, inner);
    has_denote_go_fuel_eq(f, lvls, nodes, id);
    has_denote_go_fuel_eq(id, lvls, nodes, inner as Nat);
    has_denote_go_fuel_eq(f, lvls, nodes, inner as Nat);
    assert(has_denote_go(f, nodes, id) == has_denote_go(id, nodes, inner as Nat));
    assert(has_denote_go(f, nodes, id) == has_denote_go((inner as Nat) + 1, nodes, inner as Nat));
    by crush
}

pub law denote_val_go_mdata_same_fuel(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    inner: u32,
)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && id < f
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures denote_val_go(f, names, lvls, nodes, id) == denote_val_go(f, names, lvls, nodes, inner as Nat)
{
    expr_acyclic_mdata(lvls, nodes, id, inner);
    denote_val_go_mdata(id, names, lvls, nodes, id, inner);
    denote_val_go_fuel_eq(f, names, lvls, nodes, id);
    denote_val_go_fuel_eq(id, names, lvls, nodes, inner as Nat);
    denote_val_go_fuel_eq(f, names, lvls, nodes, inner as Nat);
    assert(denote_val_go(f, names, lvls, nodes, id) == denote_val_go(id, names, lvls, nodes, inner as Nat));
    assert(denote_val_go(f, names, lvls, nodes, id) == denote_val_go((inner as Nat) + 1, names, lvls, nodes, inner as Nat));
    by crush
}

pub law strip_mdata_go_le(fuel: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures strip_mdata_go(fuel, nodes, id) <= id
    decreases fuel
{
    if fuel == 0 {
        assert(strip_mdata_go(0, nodes, id) == id) by { by crush([strip_mdata_go]) };
        nat_le_of_eq(strip_mdata_go(0, nodes, id), id);
        by crush
    } else if is_mdata_node(nodes.index_at(id)) == 1 {
        is_mdata_node_inv(nodes.index_at(id));
        expr_acyclic_mdata(lvls, nodes, id, mdata_inner_id(nodes.index_at(id)));
        assert((mdata_inner_id(nodes.index_at(id)) as Nat) < nodes.len());
        strip_mdata_go_le(fuel - 1, lvls, nodes, mdata_inner_id(nodes.index_at(id)) as Nat);
        strip_mdata_go_mdata(fuel - 1, nodes, id);
        by crush
    } else {
        strip_mdata_go_none(fuel - 1, nodes, id);
        nat_le_of_eq(strip_mdata_go(fuel, nodes, id), id);
        by crush
    }
}

pub law has_denote_go_eq_id(f: Nat, nodes: Seq<ExprNode>, a: Nat, b: Nat)
    requires a == b
    ensures has_denote_go(f, nodes, a) == has_denote_go(f, nodes, b)
    by crush;

pub law denote_val_go_eq_id(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    a: Nat,
    b: Nat,
)
    requires a == b
    ensures denote_val_go(f, names, lvls, nodes, a) == denote_val_go(f, names, lvls, nodes, b)
    by crush;

pub law strip_mdata_go_has_denote(fuel: Nat, mf: Nat, lvls: Seq<LevelNode>, nodes: Seq<ExprNode>, id: Nat)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < mf
    ensures has_denote_go(mf, nodes, strip_mdata_go(fuel, nodes, id)) == has_denote_go(mf, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        assert(strip_mdata_go(0, nodes, id) == id) by { by crush([strip_mdata_go]) };
        has_denote_go_eq_id(mf, nodes, strip_mdata_go(0, nodes, id), id);
        by crush
    } else if is_mdata_node(nodes.index_at(id)) == 1 {
        is_mdata_node_inv(nodes.index_at(id));
        expr_acyclic_mdata(lvls, nodes, id, mdata_inner_id(nodes.index_at(id)));
        assert((mdata_inner_id(nodes.index_at(id)) as Nat) < nodes.len());
        assert((mdata_inner_id(nodes.index_at(id)) as Nat) < mf);
        strip_mdata_go_has_denote(fuel - 1, mf, lvls, nodes, mdata_inner_id(nodes.index_at(id)) as Nat);
        strip_mdata_go_mdata(fuel - 1, nodes, id);
        has_denote_go_eq_id(
            mf,
            nodes,
            strip_mdata_go(fuel, nodes, id),
            strip_mdata_go(fuel - 1, nodes, mdata_inner_id(nodes.index_at(id)) as Nat),
        );
        has_denote_go_mdata_same_fuel(mf, lvls, nodes, id, mdata_inner_id(nodes.index_at(id)));
        assert(has_denote_go(mf, nodes, strip_mdata_go(fuel, nodes, id))
            == has_denote_go(mf, nodes, mdata_inner_id(nodes.index_at(id)) as Nat));
        by crush
    } else {
        strip_mdata_go_none(fuel - 1, nodes, id);
        has_denote_go_eq_id(mf, nodes, strip_mdata_go(fuel, nodes, id), id);
        by crush
    }
}

pub law strip_mdata_go_denote_val(
    fuel: Nat,
    mf: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len() && id < mf
    ensures denote_val_go(mf, names, lvls, nodes, strip_mdata_go(fuel, nodes, id))
        == denote_val_go(mf, names, lvls, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        assert(strip_mdata_go(0, nodes, id) == id) by { by crush([strip_mdata_go]) };
        denote_val_go_eq_id(mf, names, lvls, nodes, strip_mdata_go(0, nodes, id), id);
        by crush
    } else if is_mdata_node(nodes.index_at(id)) == 1 {
        is_mdata_node_inv(nodes.index_at(id));
        expr_acyclic_mdata(lvls, nodes, id, mdata_inner_id(nodes.index_at(id)));
        assert((mdata_inner_id(nodes.index_at(id)) as Nat) < nodes.len());
        assert((mdata_inner_id(nodes.index_at(id)) as Nat) < mf);
        strip_mdata_go_denote_val(fuel - 1, mf, names, lvls, nodes, mdata_inner_id(nodes.index_at(id)) as Nat);
        strip_mdata_go_mdata(fuel - 1, nodes, id);
        denote_val_go_eq_id(
            mf,
            names,
            lvls,
            nodes,
            strip_mdata_go(fuel, nodes, id),
            strip_mdata_go(fuel - 1, nodes, mdata_inner_id(nodes.index_at(id)) as Nat),
        );
        denote_val_go_mdata_same_fuel(mf, names, lvls, nodes, id, mdata_inner_id(nodes.index_at(id)));
        assert(denote_val_go(mf, names, lvls, nodes, strip_mdata_go(fuel, nodes, id))
            == denote_val_go(mf, names, lvls, nodes, mdata_inner_id(nodes.index_at(id)) as Nat));
        by crush
    } else {
        strip_mdata_go_none(fuel - 1, nodes, id);
        denote_val_go_eq_id(mf, names, lvls, nodes, strip_mdata_go(fuel, nodes, id), id);
        by crush
    }
}

/// Fuel-indexed `strip_mdata_go` preserves `denote_expr` identically.
pub law strip_mdata_go_denote_eq(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures denote_expr(names, lvls, nodes, strip_mdata_go(fuel, nodes, id))
        == denote_expr(names, lvls, nodes, id)
{
    let r: Nat = strip_mdata_go(fuel, nodes, id);
    strip_mdata_go_le(fuel, lvls, nodes, id);
    assert(r < nodes.len());
    assert(r < id + 1);
    strip_mdata_go_has_denote(fuel, id + 1, lvls, nodes, id);
    has_denote_go_fuel_eq(id + 1, lvls, nodes, r);
    assert(has_denote_go(r + 1, nodes, r) == has_denote_go(id + 1, nodes, id));
    strip_mdata_go_denote_val(fuel, id + 1, names, lvls, nodes, id);
    denote_val_go_fuel_eq(id + 1, names, lvls, nodes, r);
    assert(denote_val_go(r + 1, names, lvls, nodes, r) == denote_val_go(id + 1, names, lvls, nodes, id));
    by crush([denote_expr])
}

/// Iteratively stripping all leading `MData` wrappers (`strip_mdata_spec`) preserves `denote_expr` identically.
pub law strip_mdata_denote_eq(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
)
    requires expr_nodes_acyclic(lvls, nodes) && id < nodes.len()
    ensures denote_expr(names, lvls, nodes, strip_mdata_spec(nodes, id))
        == denote_expr(names, lvls, nodes, id)
{
    strip_mdata_go_denote_eq(id + 1, names, lvls, nodes, id);
    by crush([strip_mdata_spec])
}

pub law denote_expr_some_intro(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    e: VExpr,
)
    requires has_denote_go(id + 1, nodes, id) == 1
        && denote_val_go(id + 1, names, lvls, nodes, id) == e
    ensures denote_expr(names, lvls, nodes, id) == Option::Some(e)
    by crush([denote_expr]);

pub law denote_expr_congr(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes1: Seq<ExprNode>,
    id1: Nat,
    nodes2: Seq<ExprNode>,
    id2: Nat,
)
    requires has_denote_go(id1 + 1, nodes1, id1) == has_denote_go(id2 + 1, nodes2, id2)
        && denote_val_go(id1 + 1, names, lvls, nodes1, id1) == denote_val_go(id2 + 1, names, lvls, nodes2, id2)
    ensures denote_expr(names, lvls, nodes1, id1) == denote_expr(names, lvls, nodes2, id2)
    by crush([denote_expr]);

/// `LetE` denotes via exact zeta-reduction `dbody.inst(dval)`.
pub law denote_let_zeta(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    non_dep: bool,
    dval: VExpr,
    dbody: VExpr,
)
    requires expr_nodes_acyclic(lvls, nodes)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, non_dep)
        && denote_expr(names, lvls, nodes, val as Nat) == Option::Some(dval)
        && denote_expr(names, lvls, nodes, body as Nat) == Option::Some(dbody)
    ensures denote_expr(names, lvls, nodes, id) == Option::Some(dbody.inst(dval))
{
    expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, non_dep);
    denote_expr_some_inv(names, lvls, nodes, val as Nat, dval);
    denote_expr_some_inv(names, lvls, nodes, body as Nat, dbody);
    has_denote_go_fuel_eq(id, lvls, nodes, val as Nat);
    has_denote_go_fuel_eq(id, lvls, nodes, body as Nat);
    has_denote_go_let(id, nodes, id, nm, ty, val, body, non_dep);
    assert(has_denote_go(id, nodes, val as Nat) == 1);
    assert(has_denote_go(id, nodes, body as Nat) == 1);
    nat_and1_congr(has_denote_go(id, nodes, val as Nat), 1, has_denote_go(id, nodes, body as Nat), 1);
    assert(has_denote_go(id + 1, nodes, id) == 1) by { by crush([nat_and1]) };
    denote_val_go_fuel_eq(id, names, lvls, nodes, val as Nat);
    denote_val_go_fuel_eq(id, names, lvls, nodes, body as Nat);
    denote_val_go_let(id, names, lvls, nodes, id, nm, ty, val, body, non_dep);
    assert(denote_val_go(id, names, lvls, nodes, val as Nat) == dval);
    assert(denote_val_go(id, names, lvls, nodes, body as Nat) == dbody);
    assert(denote_val_go(id + 1, names, lvls, nodes, id) == dbody.inst(dval));
    denote_expr_some_intro(names, lvls, nodes, id, dbody.inst(dval));
    by crush
}

pub law expr_meta_eq_fields(a: ExprMeta, b: ExprMeta)
    requires a == b
    ensures (a.loose_bvar_range as Nat) == (b.loose_bvar_range as Nat)
        && a.has_fvar == b.has_fvar
        && a.has_lvl_param == b.has_lvl_param
    by crush;

pub law nat_max_congr(a1: Nat, a2: Nat, b1: Nat, b2: Nat)
    requires a1 == a2 && b1 == b2
    ensures nat_max(a1, b1) == nat_max(a2, b2)
    by crush;

pub law nat_sat_sub_congr(a1: Nat, a2: Nat, b: Nat)
    requires a1 == a2
    ensures nat_sat_sub(a1, b) == nat_sat_sub(a2, b)
    by crush;

pub law bool_or_congr(a1: bool, a2: bool, b1: bool, b2: bool)
    requires a1 == a2 && b1 == b2
    ensures (a1 || b1) == (a2 || b2)
    by crush;

pub law expr_meta_push_bvar(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    i: u32,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::BVar(i), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::BVar(i), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_fvar(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    fid: u32,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::FVar(fid), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::FVar(fid), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_sort(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    l: u32,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::Sort(l), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::Sort(l), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_const(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    nid: u32,
    us: Vec<u32>,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::Const(nid, us), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::Const(nid, us), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_lit_nat(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    bn: crate::bignat::BigNat,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::LitNat(bn), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::LitNat(bn), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_lit_str(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    s: String,
    m: ExprMeta,
    id: Nat,
)
    requires expr_meta_node_accurate(lvl_hp, meta, ExprNode::LitStr(s), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::LitStr(s), m, id)
    by crush([expr_meta_node_accurate]);

pub law expr_meta_push_mdata(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    inner: u32,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::MData(inner), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::MData(inner), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((inner as Nat) < id && m == meta.index_at(inner as Nat)) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(inner as Nat) == meta.index_at(inner as Nat));
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_push_proj(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    nm: u32,
    idx: u32,
    s: u32,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::Proj(nm, idx, s), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::Proj(nm, idx, s), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((s as Nat) < id && m == meta.index_at(s as Nat)) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(s as Nat) == meta.index_at(s as Nat));
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_push_app(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    f: u32,
    a: u32,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::App(f, a), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::App(f, a), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((f as Nat) < id && (a as Nat) < id) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(f as Nat) == meta.index_at(f as Nat));
    assert(m2.index_at(a as Nat) == meta.index_at(a as Nat));
    expr_meta_eq_fields(m2.index_at(f as Nat), meta.index_at(f as Nat));
    expr_meta_eq_fields(m2.index_at(a as Nat), meta.index_at(a as Nat));
    nat_max_congr(
        m2.index_at(f as Nat).loose_bvar_range as Nat,
        meta.index_at(f as Nat).loose_bvar_range as Nat,
        m2.index_at(a as Nat).loose_bvar_range as Nat,
        meta.index_at(a as Nat).loose_bvar_range as Nat,
    );
    bool_or_congr(
        m2.index_at(f as Nat).has_fvar,
        meta.index_at(f as Nat).has_fvar,
        m2.index_at(a as Nat).has_fvar,
        meta.index_at(a as Nat).has_fvar,
    );
    bool_or_congr(
        m2.index_at(f as Nat).has_lvl_param,
        meta.index_at(f as Nat).has_lvl_param,
        m2.index_at(a as Nat).has_lvl_param,
        meta.index_at(a as Nat).has_lvl_param,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_push_lam(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::Lam(nm, ty, body, bi), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::Lam(nm, ty, body, bi), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((ty as Nat) < id && (body as Nat) < id) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(ty as Nat) == meta.index_at(ty as Nat));
    assert(m2.index_at(body as Nat) == meta.index_at(body as Nat));
    expr_meta_eq_fields(m2.index_at(ty as Nat), meta.index_at(ty as Nat));
    expr_meta_eq_fields(m2.index_at(body as Nat), meta.index_at(body as Nat));
    nat_sat_sub_congr(
        m2.index_at(body as Nat).loose_bvar_range as Nat,
        meta.index_at(body as Nat).loose_bvar_range as Nat,
        1,
    );
    nat_max_congr(
        m2.index_at(ty as Nat).loose_bvar_range as Nat,
        meta.index_at(ty as Nat).loose_bvar_range as Nat,
        nat_sat_sub(m2.index_at(body as Nat).loose_bvar_range as Nat, 1),
        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_fvar,
        meta.index_at(ty as Nat).has_fvar,
        m2.index_at(body as Nat).has_fvar,
        meta.index_at(body as Nat).has_fvar,
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_lvl_param,
        meta.index_at(ty as Nat).has_lvl_param,
        m2.index_at(body as Nat).has_lvl_param,
        meta.index_at(body as Nat).has_lvl_param,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_push_forall(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::ForallE(nm, ty, body, bi), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::ForallE(nm, ty, body, bi), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((ty as Nat) < id && (body as Nat) < id) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(ty as Nat) == meta.index_at(ty as Nat));
    assert(m2.index_at(body as Nat) == meta.index_at(body as Nat));
    expr_meta_eq_fields(m2.index_at(ty as Nat), meta.index_at(ty as Nat));
    expr_meta_eq_fields(m2.index_at(body as Nat), meta.index_at(body as Nat));
    nat_sat_sub_congr(
        m2.index_at(body as Nat).loose_bvar_range as Nat,
        meta.index_at(body as Nat).loose_bvar_range as Nat,
        1,
    );
    nat_max_congr(
        m2.index_at(ty as Nat).loose_bvar_range as Nat,
        meta.index_at(ty as Nat).loose_bvar_range as Nat,
        nat_sat_sub(m2.index_at(body as Nat).loose_bvar_range as Nat, 1),
        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_fvar,
        meta.index_at(ty as Nat).has_fvar,
        m2.index_at(body as Nat).has_fvar,
        meta.index_at(body as Nat).has_fvar,
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_lvl_param,
        meta.index_at(ty as Nat).has_lvl_param,
        m2.index_at(body as Nat).has_lvl_param,
        meta.index_at(body as Nat).has_lvl_param,
    );
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_push_let(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, ExprNode::LetE(nm, ty, val, body, nd), m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), ExprNode::LetE(nm, ty, val, body, nd), m, id)
{
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert((ty as Nat) < id && (val as Nat) < id && (body as Nat) < id) by { by crush([expr_meta_node_accurate]) };
    assert(m2.index_at(ty as Nat) == meta.index_at(ty as Nat));
    assert(m2.index_at(val as Nat) == meta.index_at(val as Nat));
    assert(m2.index_at(body as Nat) == meta.index_at(body as Nat));
    expr_meta_eq_fields(m2.index_at(ty as Nat), meta.index_at(ty as Nat));
    expr_meta_eq_fields(m2.index_at(val as Nat), meta.index_at(val as Nat));
    expr_meta_eq_fields(m2.index_at(body as Nat), meta.index_at(body as Nat));
    nat_max_congr(
        m2.index_at(ty as Nat).loose_bvar_range as Nat,
        meta.index_at(ty as Nat).loose_bvar_range as Nat,
        m2.index_at(val as Nat).loose_bvar_range as Nat,
        meta.index_at(val as Nat).loose_bvar_range as Nat,
    );
    nat_sat_sub_congr(
        m2.index_at(body as Nat).loose_bvar_range as Nat,
        meta.index_at(body as Nat).loose_bvar_range as Nat,
        1,
    );
    nat_max_congr(
        nat_max(
            m2.index_at(ty as Nat).loose_bvar_range as Nat,
            m2.index_at(val as Nat).loose_bvar_range as Nat,
        ),
        nat_max(
            meta.index_at(ty as Nat).loose_bvar_range as Nat,
            meta.index_at(val as Nat).loose_bvar_range as Nat,
        ),
        nat_sat_sub(m2.index_at(body as Nat).loose_bvar_range as Nat, 1),
        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_fvar,
        meta.index_at(ty as Nat).has_fvar,
        m2.index_at(val as Nat).has_fvar,
        meta.index_at(val as Nat).has_fvar,
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_fvar || m2.index_at(val as Nat).has_fvar,
        meta.index_at(ty as Nat).has_fvar || meta.index_at(val as Nat).has_fvar,
        m2.index_at(body as Nat).has_fvar,
        meta.index_at(body as Nat).has_fvar,
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_lvl_param,
        meta.index_at(ty as Nat).has_lvl_param,
        m2.index_at(val as Nat).has_lvl_param,
        meta.index_at(val as Nat).has_lvl_param,
    );
    bool_or_congr(
        m2.index_at(ty as Nat).has_lvl_param || m2.index_at(val as Nat).has_lvl_param,
        meta.index_at(ty as Nat).has_lvl_param || meta.index_at(val as Nat).has_lvl_param,
        m2.index_at(body as Nat).has_lvl_param,
        meta.index_at(body as Nat).has_lvl_param,
    );
    by crush([expr_meta_node_accurate])
}

/// Pushing an extra entry onto `meta` preserves `expr_meta_node_accurate` for any `id <= meta.len()`.
pub law expr_meta_node_accurate_push(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    extra_meta: ExprMeta,
    node: ExprNode,
    m: ExprMeta,
    id: Nat,
)
    requires id <= meta.len() && expr_meta_node_accurate(lvl_hp, meta, node, m, id)
    ensures expr_meta_node_accurate(lvl_hp, meta.push(extra_meta), node, m, id)
{
    match node {
        ExprNode::BVar(i) => {
            expr_meta_push_bvar(lvl_hp, meta, extra_meta, i, m, id);
            by crush
        }
        ExprNode::FVar(fid) => {
            expr_meta_push_fvar(lvl_hp, meta, extra_meta, fid, m, id);
            by crush
        }
        ExprNode::Sort(l) => {
            expr_meta_push_sort(lvl_hp, meta, extra_meta, l, m, id);
            by crush
        }
        ExprNode::Const(nid, us) => {
            expr_meta_push_const(lvl_hp, meta, extra_meta, nid, us, m, id);
            by crush
        }
        ExprNode::LitNat(bn) => {
            expr_meta_push_lit_nat(lvl_hp, meta, extra_meta, bn, m, id);
            by crush
        }
        ExprNode::LitStr(s) => {
            expr_meta_push_lit_str(lvl_hp, meta, extra_meta, s, m, id);
            by crush
        }
        ExprNode::App(f, a) => {
            expr_meta_push_app(lvl_hp, meta, extra_meta, f, a, m, id);
            by crush
        }
        ExprNode::Lam(nm, ty, body, bi) => {
            expr_meta_push_lam(lvl_hp, meta, extra_meta, nm, ty, body, bi, m, id);
            by crush
        }
        ExprNode::ForallE(nm, ty, body, bi) => {
            expr_meta_push_forall(lvl_hp, meta, extra_meta, nm, ty, body, bi, m, id);
            by crush
        }
        ExprNode::LetE(nm, ty, val, body, nd) => {
            expr_meta_push_let(lvl_hp, meta, extra_meta, nm, ty, val, body, nd, m, id);
            by crush
        }
        ExprNode::MData(inner) => {
            expr_meta_push_mdata(lvl_hp, meta, extra_meta, inner, m, id);
            by crush
        }
        ExprNode::Proj(nm, idx, s) => {
            expr_meta_push_proj(lvl_hp, meta, extra_meta, nm, idx, s, m, id);
            by crush
        }
    }
}

/// Pushing a fresh `(node, m)` preserves `expr_node_acyclic_at` and `expr_meta_node_accurate` at all existing `id < nodes.len()`.
pub law expr_dag_wf_push_preserves_old(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta) && id < nodes.len()
    ensures expr_node_acyclic_at(lvls, nodes.push(extra_node).index_at(id), id)
        && expr_meta_node_accurate(
            lvl_hp,
            meta.push(extra_meta),
            nodes.push(extra_node).index_at(id),
            meta.push(extra_meta).index_at(id),
            id,
        )
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let n2: Seq<ExprNode> = nodes.push(extra_node);
    let m2: Seq<ExprMeta> = meta.push(extra_meta);
    assert(n2.index_at(id) == nodes.index_at(id));
    assert(m2.index_at(id) == meta.index_at(id));
    expr_nodes_acyclic_at(lvls, nodes, id);
    expr_node_acyclic_at_rw(lvls, nodes.index_at(id), n2.index_at(id), id);
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_push(lvl_hp, meta, extra_meta, nodes.index_at(id), meta.index_at(id), id);
    expr_meta_node_accurate_rw(lvl_hp, m2, nodes.index_at(id), n2.index_at(id), meta.index_at(id), m2.index_at(id), id);
    by crush
}

pub law expr_node_acyclic_at_rw_id(lvls: Seq<LevelNode>, a: ExprNode, b: ExprNode, id1: Nat, id2: Nat)
    requires a == b && id1 == id2 && expr_node_acyclic_at(lvls, a, id1)
    ensures expr_node_acyclic_at(lvls, b, id2)
    by crush;

pub law expr_meta_node_accurate_rw_id(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    a: ExprNode,
    b: ExprNode,
    m1: ExprMeta,
    m2: ExprMeta,
    id1: Nat,
    id2: Nat,
)
    requires a == b && m1 == m2 && id1 == id2 && expr_meta_node_accurate(lvl_hp, meta, a, m1, id1)
    ensures expr_meta_node_accurate(lvl_hp, meta, b, m2, id2)
    by crush;

pub law expr_nat_eq_of_lt_succ_not_lt(a: Nat, b: Nat)
    requires a < b + 1 && !(a < b)
    ensures a == b
{
    assert(a + 1 <= b + 1);
    nat_le_of_succ_le_succ(a, b);
    if b <= a {
        by crush
    } else {
        assert(a < b);
        by crush
    }
}

pub law expr_nodes_acyclic_push_at(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && expr_node_acyclic_at(lvls, extra_node, nodes.len())
        && id < nodes.push(extra_node).len()
    ensures expr_node_acyclic_at(lvls, nodes.push(extra_node).index_at(id), id)
{
    assert(nodes.push(extra_node).len() == nodes.len() + 1);
    expr_nat_lt_rw_r(id, nodes.push(extra_node).len(), nodes.len() + 1);
    if id < nodes.len() {
        expr_dag_wf_push_preserves_old(lvls, lvl_hp, nodes, meta, extra_node, extra_meta, id);
        by crush
    } else {
        expr_nat_eq_of_lt_succ_not_lt(id, nodes.len());
        assert(nodes.push(extra_node).index_at(nodes.len()) == extra_node);
        assert(nodes.push(extra_node).index_at(id) == extra_node);
        expr_node_acyclic_at_rw_id(lvls, extra_node, nodes.push(extra_node).index_at(id), nodes.len(), id);
        by crush
    }
}

pub law expr_nodes_acyclic_push(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && expr_node_acyclic_at(lvls, extra_node, nodes.len())
    ensures expr_nodes_acyclic(lvls, nodes.push(extra_node))
{
    assert(forall id: Nat {
        id < nodes.push(extra_node).len() ==> expr_node_acyclic_at(lvls, nodes.push(extra_node).index_at(id), id)
    }) by {
        forall id: Nat {
            if id < nodes.push(extra_node).len() {
                expr_nodes_acyclic_push_at(lvls, lvl_hp, nodes, meta, extra_node, extra_meta, id);
                by crush
            } else {
                by crush
            }
        }
    };
    by crush([expr_nodes_acyclic])
}

pub law expr_metas_accurate_push_at(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && expr_meta_node_accurate(lvl_hp, meta, extra_node, extra_meta, nodes.len())
        && id < nodes.push(extra_node).len()
    ensures expr_meta_node_accurate(
        lvl_hp,
        meta.push(extra_meta),
        nodes.push(extra_node).index_at(id),
        meta.push(extra_meta).index_at(id),
        id,
    )
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    assert(nodes.push(extra_node).len() == nodes.len() + 1);
    expr_nat_lt_rw_r(id, nodes.push(extra_node).len(), nodes.len() + 1);
    if id < nodes.len() {
        expr_dag_wf_push_preserves_old(lvls, lvl_hp, nodes, meta, extra_node, extra_meta, id);
        by crush
    } else {
        expr_nat_eq_of_lt_succ_not_lt(id, nodes.len());
        assert(nodes.push(extra_node).index_at(nodes.len()) == extra_node);
        assert(meta.push(extra_meta).index_at(nodes.len()) == extra_meta);
        assert(nodes.push(extra_node).index_at(id) == extra_node);
        assert(meta.push(extra_meta).index_at(id) == extra_meta);
        expr_meta_node_accurate_push(lvl_hp, meta, extra_meta, extra_node, extra_meta, nodes.len());
        expr_meta_node_accurate_rw_id(
            lvl_hp,
            meta.push(extra_meta),
            extra_node,
            nodes.push(extra_node).index_at(id),
            extra_meta,
            meta.push(extra_meta).index_at(id),
            nodes.len(),
            id,
        );
        by crush
    }
}

pub law expr_metas_accurate_push(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && expr_meta_node_accurate(lvl_hp, meta, extra_node, extra_meta, nodes.len())
    ensures expr_metas_accurate(lvl_hp, nodes.push(extra_node), meta.push(extra_meta))
{
    assert(forall id: Nat {
        id < nodes.push(extra_node).len()
            ==> expr_meta_node_accurate(
                lvl_hp,
                meta.push(extra_meta),
                nodes.push(extra_node).index_at(id),
                meta.push(extra_meta).index_at(id),
                id,
            )
    }) by {
        forall id: Nat {
            if id < nodes.push(extra_node).len() {
                expr_metas_accurate_push_at(lvls, lvl_hp, nodes, meta, extra_node, extra_meta, id);
                by crush
            } else {
                by crush
            }
        }
    };
    by crush([expr_metas_accurate])
}

/// Generic push-preservation step: if the new top node is acyclic and metadata-accurate, the extended DAG is well-formed.
pub law expr_dag_wf_push(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    extra_node: ExprNode,
    extra_meta: ExprMeta,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && expr_node_acyclic_at(lvls, extra_node, nodes.len())
        && expr_meta_node_accurate(lvl_hp, meta, extra_node, extra_meta, nodes.len())
    ensures expr_dag_wf(lvls, lvl_hp, nodes.push(extra_node), meta.push(extra_meta))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    expr_nodes_acyclic_push(lvls, lvl_hp, nodes, meta, extra_node, extra_meta);
    expr_metas_accurate_push(lvls, lvl_hp, nodes, meta, extra_node, extra_meta);
    assert(meta.push(extra_meta).len() == meta.len() + 1);
    assert(nodes.push(extra_node).len() == nodes.len() + 1);
    assert(meta.push(extra_meta).len() == nodes.push(extra_node).len());
    by crush([expr_dag_wf])
}

/// Constructor soundness for `ExprArena::mk_bvar`.
pub law mk_bvar_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    idx: u32,
    lbr: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && (idx as Nat) < (BVAR_MAX_EXCLUSIVE as Nat)
        && (lbr as Nat) == (idx as Nat) + 1
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::BVar(idx)),
            meta.push(ExprMeta { loose_bvar_range: lbr, has_fvar: false, has_lvl_param: false }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::BVar(idx)), nodes.len())
            == Option::Some(VExpr::bvar(idx as Nat))
{
    let nd: ExprNode = ExprNode::BVar(idx);
    let md: ExprMeta = ExprMeta { loose_bvar_range: lbr, has_fvar: false, has_lvl_param: false };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::BVar(idx), nodes.len())) by { by crush([expr_node_acyclic_at]) };
    assert(expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::BVar(idx),
        ExprMeta { loose_bvar_range: lbr, has_fvar: false, has_lvl_param: false },
        nodes.len(),
    )) by { by crush([expr_meta_node_accurate]) };
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::BVar(idx));
    has_denote_go_bvar(nodes.len(), n2, nodes.len(), idx);
    denote_val_go_bvar(nodes.len(), names, lvls, n2, nodes.len(), idx);
    denote_expr_some_intro(names, lvls, n2, nodes.len(), VExpr::bvar(idx as Nat));
    by crush
}

/// Constructor soundness for `ExprArena::mk_sort`.
pub law mk_sort_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    lvl: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta) && (lvl as Nat) < lvls.len()
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::Sort(lvl)),
            meta.push(ExprMeta {
                loose_bvar_range: 0u32,
                has_fvar: false,
                has_lvl_param: lvl_hp.index_at(lvl as Nat),
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::Sort(lvl)), nodes.len())
            == Option::Some(VExpr::sort(denote_level(lvls, lvl as Nat)))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    level_hp_len_eq(lvls, lvl_hp);
    expr_nat_lt_rw_r(lvl as Nat, lvls.len(), lvl_hp.len());
    let nd: ExprNode = ExprNode::Sort(lvl);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: 0u32,
        has_fvar: false,
        has_lvl_param: lvl_hp.index_at(lvl as Nat),
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::Sort(lvl), nodes.len())) by { by crush([expr_node_acyclic_at]) };
    assert(expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::Sort(lvl),
        ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: lvl_hp.index_at(lvl as Nat) },
        nodes.len(),
    )) by { by crush([expr_meta_node_accurate]) };
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::Sort(lvl));
    has_denote_go_sort(nodes.len(), n2, nodes.len(), lvl);
    denote_val_go_sort(nodes.len(), names, lvls, n2, nodes.len(), lvl);
    denote_expr_some_intro(names, lvls, n2, nodes.len(), VExpr::sort(denote_level(lvls, lvl as Nat)));
    by crush
}

/// Constructor soundness for `ExprArena::mk_const`.
pub law mk_const_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    nid: u32,
    us: Vec<u32>,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && forall k: Nat { k < us.view().len() ==> (us.view().index_at(k) as Nat) < lvls.len() }
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::Const(nid, us)),
            meta.push(ExprMeta {
                loose_bvar_range: 0u32,
                has_fvar: false,
                has_lvl_param: levels_any_param(lvl_hp, us.view()),
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::Const(nid, us)), nodes.len())
            == Option::Some(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())))
{
    let nd: ExprNode = ExprNode::Const(nid, us);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: 0u32,
        has_fvar: false,
        has_lvl_param: levels_any_param(lvl_hp, us.view()),
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::Const(nid, us), nodes.len())) by { by crush([expr_node_acyclic_at]) };
    assert(expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::Const(nid, us),
        ExprMeta { loose_bvar_range: 0u32, has_fvar: false, has_lvl_param: levels_any_param(lvl_hp, us.view()) },
        nodes.len(),
    )) by { by crush([expr_meta_node_accurate]) };
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::Const(nid, us));
    has_denote_go_const(nodes.len(), n2, nodes.len(), nid, us);
    denote_val_go_const(nodes.len(), names, lvls, n2, nodes.len(), nid, us);
    denote_expr_some_intro(
        names,
        lvls,
        n2,
        nodes.len(),
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
    );
    by crush
}

pub law denote_child_push(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    extra: ExprNode,
    child: u32,
    d: VExpr,
)
    requires expr_nodes_acyclic(lvls, nodes)
        && (child as Nat) < nodes.len()
        && denote_expr(names, lvls, nodes, child as Nat) == Option::Some(d)
    ensures has_denote_go(nodes.len(), nodes.push(extra), child as Nat) == 1
        && denote_val_go(nodes.len(), names, lvls, nodes.push(extra), child as Nat) == d
{
    denote_expr_some_inv(names, lvls, nodes, child as Nat, d);
    has_denote_go_extend(nodes.len(), lvls, nodes, extra, child as Nat);
    has_denote_go_fuel_eq(nodes.len(), lvls, nodes, child as Nat);
    assert(has_denote_go(nodes.len(), nodes, child as Nat) == 1);
    assert(has_denote_go(nodes.len(), nodes.push(extra), child as Nat) == 1);
    denote_val_go_extend(nodes.len(), names, lvls, nodes, extra, child as Nat);
    denote_val_go_fuel_eq(nodes.len(), names, lvls, nodes, child as Nat);
    assert(denote_val_go(nodes.len(), names, lvls, nodes, child as Nat) == d);
    assert(denote_val_go(nodes.len(), names, lvls, nodes.push(extra), child as Nat) == d);
    by crush
}

pub law expr_meta_mk_app(lvl_hp: Seq<bool>, meta: Seq<ExprMeta>, f: u32, a: u32, lbr: u32, id: Nat)
    requires (f as Nat) < id
        && (a as Nat) < id
        && (lbr as Nat)
            == nat_max(
                meta.index_at(f as Nat).loose_bvar_range as Nat,
                meta.index_at(a as Nat).loose_bvar_range as Nat,
            )
    ensures expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::App(f, a),
        ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: meta.index_at(f as Nat).has_fvar || meta.index_at(a as Nat).has_fvar,
            has_lvl_param: meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param,
        },
        id,
    )
    by crush([expr_meta_node_accurate]);

pub law expr_meta_mk_lam(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    lbr: u32,
    id: Nat,
)
    requires (ty as Nat) < id
        && (body as Nat) < id
        && (lbr as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::Lam(nm, ty, body, bi),
        ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
            has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
        },
        id,
    )
    by crush([expr_meta_node_accurate]);

pub law expr_meta_mk_forall(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    lbr: u32,
    id: Nat,
)
    requires (ty as Nat) < id
        && (body as Nat) < id
        && (lbr as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::ForallE(nm, ty, body, bi),
        ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
            has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
        },
        id,
    )
    by crush([expr_meta_node_accurate]);

pub law expr_meta_mk_let(
    lvl_hp: Seq<bool>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
    lbr: u32,
    id: Nat,
)
    requires (ty as Nat) < id
        && (val as Nat) < id
        && (body as Nat) < id
        && (lbr as Nat)
            == nat_max(
                nat_max(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    meta.index_at(val as Nat).loose_bvar_range as Nat,
                ),
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_meta_node_accurate(
        lvl_hp,
        meta,
        ExprNode::LetE(nm, ty, val, body, nd),
        ExprMeta {
            loose_bvar_range: lbr,
            has_fvar: meta.index_at(ty as Nat).has_fvar
                || meta.index_at(val as Nat).has_fvar
                || meta.index_at(body as Nat).has_fvar,
            has_lvl_param: meta.index_at(ty as Nat).has_lvl_param
                || meta.index_at(val as Nat).has_lvl_param
                || meta.index_at(body as Nat).has_lvl_param,
        },
        id,
    )
    by crush([expr_meta_node_accurate]);

pub law expr_meta_mk_mdata(lvl_hp: Seq<bool>, meta: Seq<ExprMeta>, inner: u32, id: Nat)
    requires (inner as Nat) < id
    ensures expr_meta_node_accurate(lvl_hp, meta, ExprNode::MData(inner), meta.index_at(inner as Nat), id)
    by crush([expr_meta_node_accurate]);

/// Constructor soundness for `ExprArena::mk_app`.
pub law mk_app_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    f: u32,
    a: u32,
    df: VExpr,
    da: VExpr,
    lbr: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && (f as Nat) < nodes.len()
        && (a as Nat) < nodes.len()
        && denote_expr(names, lvls, nodes, f as Nat) == Option::Some(df)
        && denote_expr(names, lvls, nodes, a as Nat) == Option::Some(da)
        && (lbr as Nat)
            == nat_max(
                meta.index_at(f as Nat).loose_bvar_range as Nat,
                meta.index_at(a as Nat).loose_bvar_range as Nat,
            )
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::App(f, a)),
            meta.push(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: meta.index_at(f as Nat).has_fvar || meta.index_at(a as Nat).has_fvar,
                has_lvl_param: meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param,
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::App(f, a)), nodes.len())
            == Option::Some(VExpr::app(df, da))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let nd: ExprNode = ExprNode::App(f, a);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: lbr,
        has_fvar: meta.index_at(f as Nat).has_fvar || meta.index_at(a as Nat).has_fvar,
        has_lvl_param: meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param,
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::App(f, a), nodes.len())) by { by crush([expr_node_acyclic_at]) };
    expr_meta_mk_app(lvl_hp, meta, f, a, lbr, nodes.len());
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    denote_child_push(names, lvls, nodes, nd, f, df);
    denote_child_push(names, lvls, nodes, nd, a, da);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::App(f, a));
    has_denote_go_app(nodes.len(), n2, nodes.len(), f, a);
    nat_and1_congr(has_denote_go(nodes.len(), n2, f as Nat), 1, has_denote_go(nodes.len(), n2, a as Nat), 1);
    assert(has_denote_go(nodes.len() + 1, n2, nodes.len()) == 1) by { by crush([nat_and1]) };
    denote_val_go_app(nodes.len(), names, lvls, n2, nodes.len(), f, a);
    assert(denote_val_go(nodes.len() + 1, names, lvls, n2, nodes.len()) == VExpr::app(df, da));
    denote_expr_some_intro(names, lvls, n2, nodes.len(), VExpr::app(df, da));
    by crush
}

/// Constructor soundness for `ExprArena::mk_lam`.
pub law mk_lam_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    dt: VExpr,
    db: VExpr,
    lbr: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && (ty as Nat) < nodes.len()
        && (body as Nat) < nodes.len()
        && denote_expr(names, lvls, nodes, ty as Nat) == Option::Some(dt)
        && denote_expr(names, lvls, nodes, body as Nat) == Option::Some(db)
        && (lbr as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::Lam(nm, ty, body, bi)),
            meta.push(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
                has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::Lam(nm, ty, body, bi)), nodes.len())
            == Option::Some(VExpr::lam(dt, db))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let nd: ExprNode = ExprNode::Lam(nm, ty, body, bi);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: lbr,
        has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
        has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::Lam(nm, ty, body, bi), nodes.len())) by {
        by crush([expr_node_acyclic_at])
    };
    expr_meta_mk_lam(lvl_hp, meta, nm, ty, body, bi, lbr, nodes.len());
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    denote_child_push(names, lvls, nodes, nd, ty, dt);
    denote_child_push(names, lvls, nodes, nd, body, db);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::Lam(nm, ty, body, bi));
    has_denote_go_lam(nodes.len(), n2, nodes.len(), nm, ty, body, bi);
    nat_and1_congr(has_denote_go(nodes.len(), n2, ty as Nat), 1, has_denote_go(nodes.len(), n2, body as Nat), 1);
    assert(has_denote_go(nodes.len() + 1, n2, nodes.len()) == 1) by { by crush([nat_and1]) };
    denote_val_go_lam(nodes.len(), names, lvls, n2, nodes.len(), nm, ty, body, bi);
    assert(denote_val_go(nodes.len() + 1, names, lvls, n2, nodes.len()) == VExpr::lam(dt, db));
    denote_expr_some_intro(names, lvls, n2, nodes.len(), VExpr::lam(dt, db));
    by crush
}

/// Constructor soundness for `ExprArena::mk_forall`.
pub law mk_forall_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    dt: VExpr,
    db: VExpr,
    lbr: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && (ty as Nat) < nodes.len()
        && (body as Nat) < nodes.len()
        && denote_expr(names, lvls, nodes, ty as Nat) == Option::Some(dt)
        && denote_expr(names, lvls, nodes, body as Nat) == Option::Some(db)
        && (lbr as Nat)
            == nat_max(
                meta.index_at(ty as Nat).loose_bvar_range as Nat,
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::ForallE(nm, ty, body, bi)),
            meta.push(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
                has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::ForallE(nm, ty, body, bi)), nodes.len())
            == Option::Some(VExpr::forallE(dt, db))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let nd: ExprNode = ExprNode::ForallE(nm, ty, body, bi);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: lbr,
        has_fvar: meta.index_at(ty as Nat).has_fvar || meta.index_at(body as Nat).has_fvar,
        has_lvl_param: meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::ForallE(nm, ty, body, bi), nodes.len())) by {
        by crush([expr_node_acyclic_at])
    };
    expr_meta_mk_forall(lvl_hp, meta, nm, ty, body, bi, lbr, nodes.len());
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    denote_child_push(names, lvls, nodes, nd, ty, dt);
    denote_child_push(names, lvls, nodes, nd, body, db);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::ForallE(nm, ty, body, bi));
    has_denote_go_forall(nodes.len(), n2, nodes.len(), nm, ty, body, bi);
    nat_and1_congr(has_denote_go(nodes.len(), n2, ty as Nat), 1, has_denote_go(nodes.len(), n2, body as Nat), 1);
    assert(has_denote_go(nodes.len() + 1, n2, nodes.len()) == 1) by { by crush([nat_and1]) };
    denote_val_go_forall(nodes.len(), names, lvls, n2, nodes.len(), nm, ty, body, bi);
    assert(denote_val_go(nodes.len() + 1, names, lvls, n2, nodes.len()) == VExpr::forallE(dt, db));
    denote_expr_some_intro(names, lvls, n2, nodes.len(), VExpr::forallE(dt, db));
    by crush
}

/// Constructor soundness for `ExprArena::mk_let` (preserving exact zeta-denotation `db.inst(dv)`).
pub law mk_let_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    non_dep: bool,
    dv: VExpr,
    db: VExpr,
    lbr: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && (ty as Nat) < nodes.len()
        && (val as Nat) < nodes.len()
        && (body as Nat) < nodes.len()
        && denote_expr(names, lvls, nodes, val as Nat) == Option::Some(dv)
        && denote_expr(names, lvls, nodes, body as Nat) == Option::Some(db)
        && (lbr as Nat)
            == nat_max(
                nat_max(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    meta.index_at(val as Nat).loose_bvar_range as Nat,
                ),
                nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
            )
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::LetE(nm, ty, val, body, non_dep)),
            meta.push(ExprMeta {
                loose_bvar_range: lbr,
                has_fvar: meta.index_at(ty as Nat).has_fvar
                    || meta.index_at(val as Nat).has_fvar
                    || meta.index_at(body as Nat).has_fvar,
                has_lvl_param: meta.index_at(ty as Nat).has_lvl_param
                    || meta.index_at(val as Nat).has_lvl_param
                    || meta.index_at(body as Nat).has_lvl_param,
            }),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::LetE(nm, ty, val, body, non_dep)), nodes.len())
            == Option::Some(db.inst(dv))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let nd: ExprNode = ExprNode::LetE(nm, ty, val, body, non_dep);
    let md: ExprMeta = ExprMeta {
        loose_bvar_range: lbr,
        has_fvar: meta.index_at(ty as Nat).has_fvar
            || meta.index_at(val as Nat).has_fvar
            || meta.index_at(body as Nat).has_fvar,
        has_lvl_param: meta.index_at(ty as Nat).has_lvl_param
            || meta.index_at(val as Nat).has_lvl_param
            || meta.index_at(body as Nat).has_lvl_param,
    };
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::LetE(nm, ty, val, body, non_dep), nodes.len())) by {
        by crush([expr_node_acyclic_at])
    };
    expr_meta_mk_let(lvl_hp, meta, nm, ty, val, body, non_dep, lbr, nodes.len());
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    denote_child_push(names, lvls, nodes, nd, val, dv);
    denote_child_push(names, lvls, nodes, nd, body, db);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::LetE(nm, ty, val, body, non_dep));
    has_denote_go_let(nodes.len(), n2, nodes.len(), nm, ty, val, body, non_dep);
    nat_and1_congr(has_denote_go(nodes.len(), n2, val as Nat), 1, has_denote_go(nodes.len(), n2, body as Nat), 1);
    assert(has_denote_go(nodes.len() + 1, n2, nodes.len()) == 1) by { by crush([nat_and1]) };
    denote_val_go_let(nodes.len(), names, lvls, n2, nodes.len(), nm, ty, val, body, non_dep);
    assert(denote_val_go(nodes.len() + 1, names, lvls, n2, nodes.len()) == db.inst(dv));
    denote_expr_some_intro(names, lvls, n2, nodes.len(), db.inst(dv));
    by crush
}

/// Constructor soundness for `ExprArena::mk_mdata` (transparent metadata preservation).
pub law mk_mdata_sound(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    inner: u32,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta) && (inner as Nat) < nodes.len()
    ensures expr_dag_wf(
            lvls,
            lvl_hp,
            nodes.push(ExprNode::MData(inner)),
            meta.push(meta.index_at(inner as Nat)),
        )
        && denote_expr(names, lvls, nodes.push(ExprNode::MData(inner)), nodes.len())
            == denote_expr(names, lvls, nodes, inner as Nat)
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    let nd: ExprNode = ExprNode::MData(inner);
    let md: ExprMeta = meta.index_at(inner as Nat);
    let n2: Seq<ExprNode> = nodes.push(nd);
    assert(expr_node_acyclic_at(lvls, ExprNode::MData(inner), nodes.len())) by { by crush([expr_node_acyclic_at]) };
    expr_meta_mk_mdata(lvl_hp, meta, inner, nodes.len());
    expr_dag_wf_push(lvls, lvl_hp, nodes, meta, nd, md);
    has_denote_go_extend(nodes.len(), lvls, nodes, nd, inner as Nat);
    has_denote_go_fuel_eq(nodes.len(), lvls, nodes, inner as Nat);
    assert(n2.len() == nodes.len() + 1);
    assert(nodes.len() < nodes.len() + 1);
    expr_nat_lt_rw_r(nodes.len(), nodes.len() + 1, n2.len());
    assert(n2.index_at(nodes.len()) == ExprNode::MData(inner));
    has_denote_go_mdata(nodes.len(), n2, nodes.len(), inner);
    denote_val_go_extend(nodes.len(), names, lvls, nodes, nd, inner as Nat);
    denote_val_go_fuel_eq(nodes.len(), names, lvls, nodes, inner as Nat);
    denote_val_go_mdata(nodes.len(), names, lvls, n2, nodes.len(), inner);
    assert(has_denote_go(nodes.len() + 1, n2, nodes.len()) == has_denote_go((inner as Nat) + 1, nodes, inner as Nat));
    assert(denote_val_go(nodes.len() + 1, names, lvls, n2, nodes.len())
        == denote_val_go((inner as Nat) + 1, names, lvls, nodes, inner as Nat));
    denote_expr_congr(names, lvls, n2, nodes.len(), nodes, inner as Nat);
    by crush
}

// ---- Section 5: `loose_bvar_range` Soundness & Fast-Path Bailouts -----------------------------------

pub law nat_le_rw_l(a: Nat, b: Nat, c: Nat)
    requires a == b && a <= c
    ensures b <= c
    by crush;

pub law vexpr_closed_n_rw(a: VExpr, b: VExpr, k: Nat)
    requires a == b && a.ClosedN(k)
    ensures b.ClosedN(k)
    by crush;

pub law vexpr_level_wf_rw(a: VExpr, b: VExpr, n: Nat)
    requires a == b && a.LevelWF(n)
    ensures b.LevelWF(n)
    by crush;

pub law vlevel_wf_rw(a: VLevel, b: VLevel, n: Nat)
    requires a == b && a.WF(n)
    ensures b.WF(n)
    by crush;

pub law expr_arena_wf_dag(names: NameArena, lvls: LevelArena, arena: ExprArena)
    requires expr_arena_wf(names, lvls, arena)
    ensures expr_dag_wf(lvls.nodes.view(), lvls.has_param.view(), arena.nodes.view(), arena.meta.view())
    by crush([expr_arena_wf]);

/// Fuel-indexed `loose_bvar_range` soundness: `meta[id].loose_bvar_range <= k ==> denote_val_go(...).ClosedN(k)`.
pub law closed_step_bvar(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    i: u32,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::BVar(i)
        && (i as Nat) < n
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_bvar(f, names, lvls, nodes, id, i);
    assert(VExpr::bvar(i as Nat).ClosedN(n)) by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(VExpr::bvar(i as Nat), denote_val_go(f + 1, names, lvls, nodes, id), n);
    by crush
}

pub law closed_step_sort(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    l: u32,
    n: Nat,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Sort(l)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_sort(f, names, lvls, nodes, id, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).ClosedN(n)) by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(
        VExpr::sort(denote_level(lvls, l as Nat)),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_const(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nid: u32,
    us: Vec<u32>,
    n: Nat,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_const(f, names, lvls, nodes, id, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).ClosedN(n))
        by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_lit_nat(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    bn: BigNat,
    n: Nat,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_lit_nat(f, names, lvls, nodes, id, bn);
    denote_nat_lit_closed(bignat_denote(bn), n);
    vexpr_closed_n_rw(denote_nat_lit(bignat_denote(bn)), denote_val_go(f + 1, names, lvls, nodes, id), n);
    by crush
}

pub law closed_step_app(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    fa: u32,
    aa: u32,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::App(fa, aa)
        && denote_val_go(f, names, lvls, nodes, fa as Nat).ClosedN(n)
        && denote_val_go(f, names, lvls, nodes, aa as Nat).ClosedN(n)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_app(f, names, lvls, nodes, id, fa, aa);
    assert(VExpr::app(
        denote_val_go(f, names, lvls, nodes, fa as Nat),
        denote_val_go(f, names, lvls, nodes, aa as Nat),
    ).ClosedN(n)) by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(
        VExpr::app(
            denote_val_go(f, names, lvls, nodes, fa as Nat),
            denote_val_go(f, names, lvls, nodes, aa as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_lam(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && denote_val_go(f, names, lvls, nodes, ty as Nat).ClosedN(n)
        && denote_val_go(f, names, lvls, nodes, body as Nat).ClosedN(n + 1)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_lam(f, names, lvls, nodes, id, nm, ty, body, bi);
    assert(VExpr::lam(
        denote_val_go(f, names, lvls, nodes, ty as Nat),
        denote_val_go(f, names, lvls, nodes, body as Nat),
    ).ClosedN(n)) by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(
        VExpr::lam(
            denote_val_go(f, names, lvls, nodes, ty as Nat),
            denote_val_go(f, names, lvls, nodes, body as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_forall(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && denote_val_go(f, names, lvls, nodes, ty as Nat).ClosedN(n)
        && denote_val_go(f, names, lvls, nodes, body as Nat).ClosedN(n + 1)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_forall(f, names, lvls, nodes, id, nm, ty, body, bi);
    assert(VExpr::forallE(
        denote_val_go(f, names, lvls, nodes, ty as Nat),
        denote_val_go(f, names, lvls, nodes, body as Nat),
    ).ClosedN(n)) by { by crush([VExpr::ClosedN]) };
    vexpr_closed_n_rw(
        VExpr::forallE(
            denote_val_go(f, names, lvls, nodes, ty as Nat),
            denote_val_go(f, names, lvls, nodes, body as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_let(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && denote_val_go(f, names, lvls, nodes, val as Nat).ClosedN(n)
        && denote_val_go(f, names, lvls, nodes, body as Nat).ClosedN(n + 1)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_let(f, names, lvls, nodes, id, nm, ty, val, body, nd);
    closed_n_inst(
        denote_val_go(f, names, lvls, nodes, body as Nat),
        denote_val_go(f, names, lvls, nodes, val as Nat),
        n,
    );
    vexpr_closed_n_rw(
        denote_val_go(f, names, lvls, nodes, body as Nat)
            .inst(denote_val_go(f, names, lvls, nodes, val as Nat)),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law closed_step_mdata(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    inner: u32,
    n: Nat,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::MData(inner)
        && denote_val_go(f, names, lvls, nodes, inner as Nat).ClosedN(n)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).ClosedN(n)
{
    denote_val_go_mdata(f, names, lvls, nodes, id, inner);
    vexpr_closed_n_rw(
        denote_val_go(f, names, lvls, nodes, inner as Nat),
        denote_val_go(f + 1, names, lvls, nodes, id),
        n,
    );
    by crush
}

pub law loose_bvar_range_sound_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    k: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
        && (meta.index_at(id).loose_bvar_range as Nat) <= k
    ensures denote_val_go(fuel, names, lvls, nodes, id).ClosedN(k)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                expr_meta_bvar(lvl_hp, nodes, meta, id, i);
                nat_le_rw_l(meta.index_at(id).loose_bvar_range as Nat, (i as Nat) + 1, k);
                closed_step_bvar(fuel - 1, names, lvls, nodes, id, i, k);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                closed_step_sort(fuel - 1, names, lvls, nodes, id, l, k);
                by crush
            }
            ExprNode::Const(nid, us) => {
                closed_step_const(fuel - 1, names, lvls, nodes, id, nid, us, k);
                by crush
            }
            ExprNode::LitNat(bn) => {
                closed_step_lit_nat(fuel - 1, names, lvls, nodes, id, bn, k);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_meta_app(lvl_hp, nodes, meta, id, f, a);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                nat_le_rw_l(
                    meta.index_at(id).loose_bvar_range as Nat,
                    nat_max(
                        meta.index_at(f as Nat).loose_bvar_range as Nat,
                        meta.index_at(a as Nat).loose_bvar_range as Nat,
                    ),
                    k,
                );
                nat_max_le_split(
                    meta.index_at(f as Nat).loose_bvar_range as Nat,
                    meta.index_at(a as Nat).loose_bvar_range as Nat,
                    k,
                );
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat, k);
                closed_step_app(fuel - 1, names, lvls, nodes, id, f, a, k);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_meta_lam(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                nat_le_rw_l(
                    meta.index_at(id).loose_bvar_range as Nat,
                    nat_max(
                        meta.index_at(ty as Nat).loose_bvar_range as Nat,
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    ),
                    k,
                );
                nat_max_le_split(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    k,
                );
                nat_sat_sub1_le_inv(meta.index_at(body as Nat).loose_bvar_range as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, k + 1);
                closed_step_lam(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi, k);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_meta_forall(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                nat_le_rw_l(
                    meta.index_at(id).loose_bvar_range as Nat,
                    nat_max(
                        meta.index_at(ty as Nat).loose_bvar_range as Nat,
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    ),
                    k,
                );
                nat_max_le_split(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    k,
                );
                nat_sat_sub1_le_inv(meta.index_at(body as Nat).loose_bvar_range as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, k + 1);
                closed_step_forall(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi, k);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_meta_let(lvl_hp, nodes, meta, id, nm, ty, val, body, nd);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                nat_le_rw_l(
                    meta.index_at(id).loose_bvar_range as Nat,
                    nat_max(
                        nat_max(
                            meta.index_at(ty as Nat).loose_bvar_range as Nat,
                            meta.index_at(val as Nat).loose_bvar_range as Nat,
                        ),
                        nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    ),
                    k,
                );
                nat_max_le_split(
                    nat_max(
                        meta.index_at(ty as Nat).loose_bvar_range as Nat,
                        meta.index_at(val as Nat).loose_bvar_range as Nat,
                    ),
                    nat_sat_sub(meta.index_at(body as Nat).loose_bvar_range as Nat, 1),
                    k,
                );
                nat_max_le_split(
                    meta.index_at(ty as Nat).loose_bvar_range as Nat,
                    meta.index_at(val as Nat).loose_bvar_range as Nat,
                    k,
                );
                nat_sat_sub1_le_inv(meta.index_at(body as Nat).loose_bvar_range as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat, k);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, k + 1);
                closed_step_let(fuel - 1, names, lvls, nodes, id, nm, ty, val, body, nd, k);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_meta_mdata(lvl_hp, nodes, meta, id, inner);
                expr_meta_eq_fields(meta.index_at(id), meta.index_at(inner as Nat));
                nat_le_rw_l(
                    meta.index_at(id).loose_bvar_range as Nat,
                    meta.index_at(inner as Nat).loose_bvar_range as Nat,
                    k,
                );
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                loose_bvar_range_sound_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat, k);
                closed_step_mdata(fuel - 1, names, lvls, nodes, id, inner, k);
                by crush
            }
        }
    }
}

/// DAG-level `loose_bvar_range` soundness: `meta[id].loose_bvar_range <= k ==> e.ClosedN(k)`.
pub law loose_bvar_range_sound_dag(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    e: VExpr,
    k: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && denote_expr(names, lvls, nodes, id) == Option::Some(e)
        && (meta.index_at(id).loose_bvar_range as Nat) <= k
    ensures e.ClosedN(k)
{
    denote_expr_some_inv(names, lvls, nodes, id, e);
    loose_bvar_range_sound_go(id + 1, names, lvls, lvl_hp, nodes, meta, id, k);
    by crush
}

/// Arena-level `loose_bvar_range` soundness theorem.
pub law loose_bvar_range_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    e: VExpr,
    k: Nat,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(e)
        && (arena.meta.view().index_at(id).loose_bvar_range as Nat) <= k
    ensures e.ClosedN(k)
{
    expr_arena_wf_dag(names, lvls, arena);
    loose_bvar_range_sound_dag(
        names.nodes.view(),
        lvls.nodes.view(),
        lvls.has_param.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        e,
        k,
    );
    by crush
}

/// Corollary justifying the `O(1)` `loose_bvar_range == 0` fast-path bailouts in `lift_loose_bvars`
/// and `instantiate_rev`: closed expressions are invariant under all lifts and substitutions.
pub law loose_bvar_range_zero_closed(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    e: VExpr,
    delta: Nat,
    start: Nat,
    arg: VExpr,
    k: Nat,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(e)
        && arena.meta.view().index_at(id).loose_bvar_range == 0u32
    ensures e.ClosedN(0) && e.liftN(delta, start) == e && e.instN(arg, k) == e
{
    loose_bvar_range_sound(names, lvls, arena, id, e, 0);
    closed_lift_noop(e, delta, 0, start);
    closed_inst_at_noop(e, arg, 0, k);
    by crush
}

// ---- Section 6: `lift_loose_bvars` Soundness --------------------------------------------------------

/// One-step unfolding lemmas for `lift_val_go` (fast path, leaves & compounds).
pub law lift_bvar_nat_eq_lift_var(i: Nat, start: Nat, delta: Nat)
    ensures lift_bvar_nat(i, start, delta) == liftVar(delta, i, start)
{
    if i < start {
        assert(!(i >= start));
        by crush([lift_bvar_nat, liftVar])
    } else {
        assert(i >= start);
        assert(i + delta == delta + i);
        by crush([lift_bvar_nat, liftVar])
    }
}

pub law lift_val_go_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires id < nodes.len()
        && (meta.index_at(id).loose_bvar_range as Nat) <= start
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id)
    by crush([lift_val_go]);

pub law lift_val_go_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    i: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::bvar(lift_bvar_nat(i as Nat, start, delta))
    by crush([lift_val_go]);

pub law lift_val_go_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    l: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::sort(denote_level(lvls, l as Nat))
    by crush([lift_val_go]);

pub law lift_val_go_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view()))
    by crush([lift_val_go]);

pub law lift_val_go_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    bn: crate::bignat::BigNat,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_nat_lit(bignat_denote(bn))
    by crush([lift_val_go]);

pub law lift_val_go_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::App(f, a)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::app(
            lift_val_go(k, names, lvls, nodes, meta, f as Nat, start, delta),
            lift_val_go(k, names, lvls, nodes, meta, a as Nat, start, delta),
        )
    by crush([lift_val_go]);

pub law lift_val_go_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::lam(
            lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta),
            lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta),
        )
    by crush([lift_val_go]);

pub law lift_val_go_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == VExpr::forallE(
            lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta),
            lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta),
        )
    by crush([lift_val_go]);

pub law lift_val_go_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta)
            .inst(lift_val_go(k, names, lvls, nodes, meta, val as Nat, start, delta))
    by crush([lift_val_go]);

pub law lift_val_go_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == lift_val_go(k, names, lvls, nodes, meta, inner as Nat, start, delta)
    by crush([lift_val_go]);

pub law vexpr_app_congr(f1: VExpr, f2: VExpr, a1: VExpr, a2: VExpr)
    requires f1 == f2 && a1 == a2
    ensures VExpr::app(f1, a1) == VExpr::app(f2, a2)
    by crush;

pub law vexpr_lam_congr(t1: VExpr, t2: VExpr, b1: VExpr, b2: VExpr)
    requires t1 == t2 && b1 == b2
    ensures VExpr::lam(t1, b1) == VExpr::lam(t2, b2)
    by crush;

pub law vexpr_forall_congr(t1: VExpr, t2: VExpr, b1: VExpr, b2: VExpr)
    requires t1 == t2 && b1 == b2
    ensures VExpr::forallE(t1, b1) == VExpr::forallE(t2, b2)
    by crush;

pub law vexpr_inst_congr(b1: VExpr, b2: VExpr, v1: VExpr, v2: VExpr)
    requires b1 == b2 && v1 == v2
    ensures b1.inst(v1) == b2.inst(v2)
    by crush;

pub law vexpr_inst_l_eq(e1: VExpr, e2: VExpr, ls: Seq<VLevel>)
    requires e1 == e2
    ensures e1.instL(ls) == e2.instL(ls)
    by crush;

pub law inst_args_at_eq_arg(e1: VExpr, e2: VExpr, subst: Seq<VExpr>, off: Nat)
    requires e1 == e2
    ensures inst_args_at(e1, subst, off) == inst_args_at(e2, subst, off)
    by crush;

pub law lift_val_go_eq_fuel(
    a: Nat,
    b: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires a == b
    ensures lift_val_go(a, names, lvls, nodes, meta, id, start, delta)
        == lift_val_go(b, names, lvls, nodes, meta, id, start, delta)
    by crush;

/// Per-variant step lemmas for `lift_val_go_sound`.
pub law lift_step_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    i: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_bvar(k, names, lvls, nodes, id, i);
    lift_val_go_bvar(k, names, lvls, nodes, meta, id, start, delta, i);
    lift_bvar_nat_eq_lift_var(i as Nat, start, delta);
    assert(VExpr::bvar(i as Nat).liftN(delta, start) == VExpr::bvar(liftVar(delta, i as Nat, start)))
        by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(denote_val_go(k + 1, names, lvls, nodes, id), VExpr::bvar(i as Nat), delta, start);
    by crush
}

pub law lift_step_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::App(f, a)
        && lift_val_go(k, names, lvls, nodes, meta, f as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, f as Nat).liftN(delta, start)
        && lift_val_go(k, names, lvls, nodes, meta, a as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, a as Nat).liftN(delta, start)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_app(k, names, lvls, nodes, id, f, a);
    lift_val_go_app(k, names, lvls, nodes, meta, id, start, delta, f, a);
    vexpr_app_congr(
        lift_val_go(k, names, lvls, nodes, meta, f as Nat, start, delta),
        denote_val_go(k, names, lvls, nodes, f as Nat).liftN(delta, start),
        lift_val_go(k, names, lvls, nodes, meta, a as Nat, start, delta),
        denote_val_go(k, names, lvls, nodes, a as Nat).liftN(delta, start),
    );
    assert(VExpr::app(
        denote_val_go(k, names, lvls, nodes, f as Nat),
        denote_val_go(k, names, lvls, nodes, a as Nat),
    ).liftN(delta, start)
        == VExpr::app(
            denote_val_go(k, names, lvls, nodes, f as Nat).liftN(delta, start),
            denote_val_go(k, names, lvls, nodes, a as Nat).liftN(delta, start),
        )) by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::app(denote_val_go(k, names, lvls, nodes, f as Nat), denote_val_go(k, names, lvls, nodes, a as Nat)),
        delta,
        start,
    );
    by crush
}

pub law lift_step_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start)
        && lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta)
            == denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_lam(k, names, lvls, nodes, id, nm, ty, body, bi);
    lift_val_go_lam(k, names, lvls, nodes, meta, id, start, delta, nm, ty, body, bi);
    vexpr_lam_congr(
        lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta),
        denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start),
        lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta),
        denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1),
    );
    assert(VExpr::lam(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).liftN(delta, start)
        == VExpr::lam(
            denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start),
            denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1),
        )) by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::lam(denote_val_go(k, names, lvls, nodes, ty as Nat), denote_val_go(k, names, lvls, nodes, body as Nat)),
        delta,
        start,
    );
    by crush
}

pub law lift_step_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start)
        && lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta)
            == denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_forall(k, names, lvls, nodes, id, nm, ty, body, bi);
    lift_val_go_forall(k, names, lvls, nodes, meta, id, start, delta, nm, ty, body, bi);
    vexpr_forall_congr(
        lift_val_go(k, names, lvls, nodes, meta, ty as Nat, start, delta),
        denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start),
        lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta),
        denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1),
    );
    assert(VExpr::forallE(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).liftN(delta, start)
        == VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat).liftN(delta, start),
            denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1),
        )) by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        ),
        delta,
        start,
    );
    by crush
}

pub law lift_step_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && lift_val_go(k, names, lvls, nodes, meta, val as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, val as Nat).liftN(delta, start)
        && lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta)
            == denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_let(k, names, lvls, nodes, id, nm, ty, val, body, nd);
    lift_val_go_let(k, names, lvls, nodes, meta, id, start, delta, nm, ty, val, body, nd);
    vexpr_inst_congr(
        lift_val_go(k, names, lvls, nodes, meta, body as Nat, start + 1, delta),
        denote_val_go(k, names, lvls, nodes, body as Nat).liftN(delta, start + 1),
        lift_val_go(k, names, lvls, nodes, meta, val as Nat, start, delta),
        denote_val_go(k, names, lvls, nodes, val as Nat).liftN(delta, start),
    );
    inst_lift_n_comm(
        denote_val_go(k, names, lvls, nodes, body as Nat),
        denote_val_go(k, names, lvls, nodes, val as Nat),
        delta,
        start,
    );
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, body as Nat).inst(denote_val_go(k, names, lvls, nodes, val as Nat)),
        delta,
        start,
    );
    by crush
}

pub law lift_step_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::MData(inner)
        && lift_val_go(k, names, lvls, nodes, meta, inner as Nat, start, delta)
            == denote_val_go(k, names, lvls, nodes, inner as Nat).liftN(delta, start)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_mdata(k, names, lvls, nodes, id, inner);
    lift_val_go_mdata(k, names, lvls, nodes, meta, id, start, delta, inner);
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, inner as Nat),
        delta,
        start,
    );
    by crush
}

pub law lift_step_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires id < nodes.len()
        && (meta.index_at(id).loose_bvar_range as Nat) <= start
        && denote_val_go(k + 1, names, lvls, nodes, id).ClosedN(start)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    lift_val_go_fast(k, names, lvls, nodes, meta, id, start, delta);
    closed_lift_noop(denote_val_go(k + 1, names, lvls, nodes, id), delta, start, start);
    by crush
}

pub law lift_step_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    l: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_sort(k, names, lvls, nodes, id, l);
    lift_val_go_sort(k, names, lvls, nodes, meta, id, start, delta, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).liftN(delta, start)
        == VExpr::sort(denote_level(lvls, l as Nat))) by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::sort(denote_level(lvls, l as Nat)),
        delta,
        start,
    );
    by crush
}

pub law lift_step_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_const(k, names, lvls, nodes, id, nid, us);
    lift_val_go_const(k, names, lvls, nodes, meta, id, start, delta, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).liftN(delta, start)
        == VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())))
        by { by crush([VExpr::liftN]) };
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        delta,
        start,
    );
    by crush
}

pub law lift_step_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
    bn: BigNat,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= start)
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures lift_val_go(k + 1, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(k + 1, names, lvls, nodes, id).liftN(delta, start)
{
    denote_val_go_lit_nat(k, names, lvls, nodes, id, bn);
    lift_val_go_lit_nat(k, names, lvls, nodes, meta, id, start, delta, bn);
    denote_nat_lit_lift_n(bignat_denote(bn), delta, start);
    vexpr_lift_n_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_nat_lit(bignat_denote(bn)),
        delta,
        start,
    );
    by crush
}

/// Fuel-indexed soundness of `lift_val_go` against `VExpr::liftN(delta, start)`.
pub law lift_val_go_sound(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
    ensures lift_val_go(fuel, names, lvls, nodes, meta, id, start, delta)
        == denote_val_go(fuel, names, lvls, nodes, id).liftN(delta, start)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else if (meta.index_at(id).loose_bvar_range as Nat) <= start {
        loose_bvar_range_sound_go(fuel, names, lvls, lvl_hp, nodes, meta, id, start);
        lift_step_fast(fuel - 1, names, lvls, nodes, meta, id, start, delta);
        by crush
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                lift_step_bvar(fuel - 1, names, lvls, nodes, meta, id, start, delta, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                lift_step_sort(fuel - 1, names, lvls, nodes, meta, id, start, delta, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                lift_step_const(fuel - 1, names, lvls, nodes, meta, id, start, delta, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                lift_step_lit_nat(fuel - 1, names, lvls, nodes, meta, id, start, delta, bn);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat, start, delta);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat, start, delta);
                lift_step_app(fuel - 1, names, lvls, nodes, meta, id, start, delta, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, start, delta);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, start + 1, delta);
                lift_step_lam(fuel - 1, names, lvls, nodes, meta, id, start, delta, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, start, delta);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, start + 1, delta);
                lift_step_forall(fuel - 1, names, lvls, nodes, meta, id, start, delta, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat, start, delta);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, start + 1, delta);
                lift_step_let(fuel - 1, names, lvls, nodes, meta, id, start, delta, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                lift_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat, start, delta);
                lift_step_mdata(fuel - 1, names, lvls, nodes, meta, id, start, delta, inner);
                by crush
            }
        }
    }
}

pub law lift_expr_spec_zero(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires id < nodes.len()
        && id < meta.len()
        && has_denote_go(id + 1, nodes, id) == 1
        && delta == 0
    ensures lift_expr_spec(names, lvls, nodes, meta, id, start, delta)
        == Option::Some(denote_val_go(id + 1, names, lvls, nodes, id))
    by crush([lift_expr_spec]);

pub law lift_expr_spec_nonzero(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    start: Nat,
    delta: Nat,
)
    requires id < nodes.len()
        && id < meta.len()
        && has_denote_go(id + 1, nodes, id) == 1
        && delta != 0
    ensures lift_expr_spec(names, lvls, nodes, meta, id, start, delta)
        == Option::Some(lift_val_go(id + 1, names, lvls, nodes, meta, id, start, delta))
    by crush([lift_expr_spec]);

/// DAG-level soundness of `lift_expr_spec` against `VExpr::liftN(delta, start)`.
pub law lift_expr_sound_dag(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    e: VExpr,
    start: Nat,
    delta: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && denote_expr(names, lvls, nodes, id) == Option::Some(e)
    ensures lift_expr_spec(names, lvls, nodes, meta, id, start, delta)
        == Option::Some(e.liftN(delta, start))
{
    expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
    expr_nat_lt_rw_r(id, nodes.len(), meta.len());
    denote_expr_some_inv(names, lvls, nodes, id, e);
    if delta == 0 {
        lift_n_zero(e, start);
        lift_expr_spec_zero(names, lvls, nodes, meta, id, start, delta);
        by crush
    } else {
        lift_val_go_sound(id + 1, names, lvls, lvl_hp, nodes, meta, id, start, delta);
        lift_expr_spec_nonzero(names, lvls, nodes, meta, id, start, delta);
        by crush
    }
}

/// Arena-level soundness of `ExprArena::lift_loose_bvars` against `VExpr::liftN`.
pub law lift_expr_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    e: VExpr,
    start: Nat,
    delta: Nat,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(e)
    ensures lift_expr_spec(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            start,
            delta,
        )
        == Option::Some(e.liftN(delta, start))
{
    expr_arena_wf_dag(names, lvls, arena);
    lift_expr_sound_dag(
        names.nodes.view(),
        lvls.nodes.view(),
        lvls.has_param.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        e,
        start,
        delta,
    );
    by crush
}

// ---- Section 7: `instantiate1` & `instantiate_rev` Soundness ----------------------------------------

pub law nat_zero_add(n: Nat)
    ensures 0 + n == n
    decreases n
{
    if n == 0 {
        by crush
    } else {
        nat_zero_add(n - 1);
        by crush
    }
}

pub law nat_eq_zero_of_lt1(x: Nat)
    requires x < 1
    ensures x == 0
{
    assert(x + 1 <= 0 + 1);
    nat_le_of_succ_le_succ(x, 0);
    assert(0 <= x);
    by crush
}

/// `bvar_subst_val` for a singleton substitution `[arg]` agrees identically with `instVar`.
pub law bvar_subst_singleton(idx: Nat, arg: VExpr, off: Nat)
    ensures bvar_subst_val(idx, Seq::singleton(arg), off) == VExpr::instVar(idx, arg, off)
{
    let s: Seq<VExpr> = Seq::singleton(arg);
    assert(s.len() == 1);
    assert(0 < 1);
    expr_nat_lt_rw_r(0, 1, s.len());
    assert(s.index_at(0) == arg);
    assert(seq_expr_get_or(s, 0) == arg) by { by crush([seq_expr_get_or]) };
    if idx < off {
        assert(bvar_subst_val(idx, s, off) == VExpr::bvar(idx)) by { by crush([bvar_subst_val]) };
        assert(VExpr::instVar(idx, arg, off) == VExpr::bvar(idx)) by { by crush([VExpr::instVar]) };
        by crush
    } else if idx == off {
        nat_sub_self(off);
        assert(idx - off == off - off);
        assert(idx - off == 0);
        nat_lt_rw_l(0, s.len(), idx - off);
        assert(s.len() - 1 == 0);
        assert((s.len() - 1) - (idx - off) == 0);
        bvar_subst_val_in(idx, s, off);
        seq_expr_get_eq(s, (s.len() - 1) - (idx - off), 0);
        assert(seq_expr_get_or(s, (s.len() - 1) - (idx - off)) == arg);
        vexpr_lift_n_eq(seq_expr_get_or(s, (s.len() - 1) - (idx - off)), arg, off, 0);
        assert(VExpr::instVar(idx, arg, off) == arg.liftN(off, 0)) by { by crush([VExpr::instVar]) };
        by crush
    } else {
        nat_gt_of_not_lt_ne(idx, off);
        assert(off <= idx);
        nat_sub_add_cancel(idx, off);
        if idx - off < s.len() {
            expr_nat_lt_rw_r(idx - off, s.len(), 1);
            nat_eq_zero_of_lt1(idx - off);
            nat_add_eq_l(idx - off, 0, off);
            nat_zero_add(off);
            assert((idx - off) + off == off);
            assert(idx == off);
            by crush
        } else {
            bvar_subst_val_out(idx, s, off);
            assert(VExpr::instVar(idx, arg, off) == VExpr::bvar(idx.saturating_sub(1))) by { by crush([VExpr::instVar]) };
            assert(idx - s.len() == idx.saturating_sub(1));
            by crush
        }
    }
}

/// One-step unfolding lemmas for `inst_rev_val_go` (fast path, leaves & compounds).
pub law inst_rev_val_go_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires id < nodes.len()
        && (meta.index_at(id).loose_bvar_range as Nat) <= off
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == denote_val_go(k + 1, names, lvls, nodes, id)
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    i: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == bvar_subst_val(i as Nat, subst, off)
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    l: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == VExpr::sort(denote_level(lvls, l as Nat))
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view()))
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    bn: crate::bignat::BigNat,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == denote_nat_lit(bignat_denote(bn))
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::App(f, a)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == VExpr::app(
            inst_rev_val_go(k, names, lvls, nodes, meta, f as Nat, subst, off),
            inst_rev_val_go(k, names, lvls, nodes, meta, a as Nat, subst, off),
        )
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == VExpr::lam(
            inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off),
            inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1),
        )
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == VExpr::forallE(
            inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off),
            inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1),
        )
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1)
            .inst(inst_rev_val_go(k, names, lvls, nodes, meta, val as Nat, subst, off))
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_rev_val_go(k, names, lvls, nodes, meta, inner as Nat, subst, off)
    by crush([inst_rev_val_go]);

pub law inst_rev_val_go_eq_fuel(
    a: Nat,
    b: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires a == b
    ensures inst_rev_val_go(a, names, lvls, nodes, meta, id, subst, off)
        == inst_rev_val_go(b, names, lvls, nodes, meta, id, subst, off)
    by crush;

/// Per-variant step lemmas for `inst_rev_singleton_val_go_sound`.
pub law inst1_step_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    i: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_bvar(k, names, lvls, nodes, id, i);
    inst_rev_val_go_bvar(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, i);
    bvar_subst_singleton(i as Nat, arg, off);
    assert(VExpr::bvar(i as Nat).instN(arg, off) == VExpr::instVar(i as Nat, arg, off))
        by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(denote_val_go(k + 1, names, lvls, nodes, id), VExpr::bvar(i as Nat), arg, off);
    by crush
}

pub law inst1_step_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::App(f, a)
        && inst_rev_val_go(k, names, lvls, nodes, meta, f as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, f as Nat).instN(arg, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, a as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, a as Nat).instN(arg, off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_app(k, names, lvls, nodes, id, f, a);
    inst_rev_val_go_app(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, f, a);
    vexpr_app_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, f as Nat, Seq::singleton(arg), off),
        denote_val_go(k, names, lvls, nodes, f as Nat).instN(arg, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, a as Nat, Seq::singleton(arg), off),
        denote_val_go(k, names, lvls, nodes, a as Nat).instN(arg, off),
    );
    assert(VExpr::app(
        denote_val_go(k, names, lvls, nodes, f as Nat),
        denote_val_go(k, names, lvls, nodes, a as Nat),
    ).instN(arg, off)
        == VExpr::app(
            denote_val_go(k, names, lvls, nodes, f as Nat).instN(arg, off),
            denote_val_go(k, names, lvls, nodes, a as Nat).instN(arg, off),
        )) by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::app(denote_val_go(k, names, lvls, nodes, f as Nat), denote_val_go(k, names, lvls, nodes, a as Nat)),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_lam(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_rev_val_go_lam(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, nm, ty, body, bi);
    vexpr_lam_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, Seq::singleton(arg), off),
        denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1),
        denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1),
    );
    assert(VExpr::lam(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).instN(arg, off)
        == VExpr::lam(
            denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off),
            denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1),
        )) by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::lam(denote_val_go(k, names, lvls, nodes, ty as Nat), denote_val_go(k, names, lvls, nodes, body as Nat)),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_forall(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_rev_val_go_forall(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, nm, ty, body, bi);
    vexpr_forall_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, Seq::singleton(arg), off),
        denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1),
        denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1),
    );
    assert(VExpr::forallE(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).instN(arg, off)
        == VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat).instN(arg, off),
            denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1),
        )) by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        ),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && inst_rev_val_go(k, names, lvls, nodes, meta, val as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, val as Nat).instN(arg, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_let(k, names, lvls, nodes, id, nm, ty, val, body, nd);
    inst_rev_val_go_let(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, nm, ty, val, body, nd);
    vexpr_inst_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, Seq::singleton(arg), off + 1),
        denote_val_go(k, names, lvls, nodes, body as Nat).instN(arg, off + 1),
        inst_rev_val_go(k, names, lvls, nodes, meta, val as Nat, Seq::singleton(arg), off),
        denote_val_go(k, names, lvls, nodes, val as Nat).instN(arg, off),
    );
    inst_comm_inst_at(
        denote_val_go(k, names, lvls, nodes, body as Nat),
        denote_val_go(k, names, lvls, nodes, val as Nat),
        arg,
        off,
    );
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, body as Nat).inst(denote_val_go(k, names, lvls, nodes, val as Nat)),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::MData(inner)
        && inst_rev_val_go(k, names, lvls, nodes, meta, inner as Nat, Seq::singleton(arg), off)
            == denote_val_go(k, names, lvls, nodes, inner as Nat).instN(arg, off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_mdata(k, names, lvls, nodes, id, inner);
    inst_rev_val_go_mdata(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, inner);
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, inner as Nat),
        arg,
        off,
    );
    by crush
}

/// Fuel-indexed soundness of `inst_rev_val_go` for singleton `[arg]` at any offset `off`
/// (requires no closedness hypothesis on `arg`).
pub law inst1_step_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
)
    requires id < nodes.len()
        && (meta.index_at(id).loose_bvar_range as Nat) <= off
        && denote_val_go(k + 1, names, lvls, nodes, id).ClosedN(off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    inst_rev_val_go_fast(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off);
    closed_inst_at_noop(denote_val_go(k + 1, names, lvls, nodes, id), arg, off, off);
    by crush
}

pub law inst1_step_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    l: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_sort(k, names, lvls, nodes, id, l);
    inst_rev_val_go_sort(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).instN(arg, off)
        == VExpr::sort(denote_level(lvls, l as Nat))) by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::sort(denote_level(lvls, l as Nat)),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_const(k, names, lvls, nodes, id, nid, us);
    inst_rev_val_go_const(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).instN(arg, off)
        == VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())))
        by { by crush([VExpr::instN]) };
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        arg,
        off,
    );
    by crush
}

pub law inst1_step_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
    bn: BigNat,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(k + 1, names, lvls, nodes, id).instN(arg, off)
{
    denote_val_go_lit_nat(k, names, lvls, nodes, id, bn);
    inst_rev_val_go_lit_nat(k, names, lvls, nodes, meta, id, Seq::singleton(arg), off, bn);
    denote_nat_lit_inst_at(bignat_denote(bn), arg, off);
    vexpr_inst_at_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_nat_lit(bignat_denote(bn)),
        arg,
        off,
    );
    by crush
}

pub law inst_rev_singleton_val_go_sound(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    arg: VExpr,
    off: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
    ensures inst_rev_val_go(fuel, names, lvls, nodes, meta, id, Seq::singleton(arg), off)
        == denote_val_go(fuel, names, lvls, nodes, id).instN(arg, off)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else if (meta.index_at(id).loose_bvar_range as Nat) <= off {
        loose_bvar_range_sound_go(fuel, names, lvls, lvl_hp, nodes, meta, id, off);
        inst1_step_fast(fuel - 1, names, lvls, nodes, meta, id, arg, off);
        by crush
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                inst1_step_bvar(fuel - 1, names, lvls, nodes, meta, id, arg, off, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                inst1_step_sort(fuel - 1, names, lvls, nodes, meta, id, arg, off, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                inst1_step_const(fuel - 1, names, lvls, nodes, meta, id, arg, off, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                inst1_step_lit_nat(fuel - 1, names, lvls, nodes, meta, id, arg, off, bn);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat, arg, off);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat, arg, off);
                inst1_step_app(fuel - 1, names, lvls, nodes, meta, id, arg, off, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, arg, off);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, arg, off + 1);
                inst1_step_lam(fuel - 1, names, lvls, nodes, meta, id, arg, off, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, arg, off);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, arg, off + 1);
                inst1_step_forall(fuel - 1, names, lvls, nodes, meta, id, arg, off, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat, arg, off);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, arg, off + 1);
                inst1_step_let(fuel - 1, names, lvls, nodes, meta, id, arg, off, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                inst_rev_singleton_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat, arg, off);
                inst1_step_mdata(fuel - 1, names, lvls, nodes, meta, id, arg, off, inner);
                by crush
            }
        }
    }
}

pub law inst_rev_spec_empty(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires id < nodes.len()
        && id < meta.len()
        && has_denote_go(id + 1, nodes, id) == 1
        && subst.len() == 0
    ensures inst_rev_spec(names, lvls, nodes, meta, id, subst, off)
        == Option::Some(denote_val_go(id + 1, names, lvls, nodes, id))
    by crush([inst_rev_spec]);

pub law inst_rev_spec_nonempty(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires id < nodes.len()
        && id < meta.len()
        && has_denote_go(id + 1, nodes, id) == 1
        && subst.len() != 0
    ensures inst_rev_spec(names, lvls, nodes, meta, id, subst, off)
        == Option::Some(inst_rev_val_go(id + 1, names, lvls, nodes, meta, id, subst, off))
    by crush([inst_rev_spec]);

/// Arena-level soundness of `ExprArena::instantiate1` against `VExpr::inst`.
pub law instantiate1_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    body: VExpr,
    arg: VExpr,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(body)
    ensures inst_rev_spec(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            Seq::singleton(arg),
            0,
        )
        == Option::Some(body.inst(arg))
{
    expr_arena_wf_dag(names, lvls, arena);
    expr_dag_wf_parts(lvls.nodes.view(), lvls.has_param.view(), arena.nodes.view(), arena.meta.view());
    expr_nat_lt_rw_r(id, arena.nodes.view().len(), arena.meta.view().len());
    denote_expr_some_inv(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id, body);
    assert(Seq::singleton(arg).len() == 1);
    inst_rev_singleton_val_go_sound(
        id + 1,
        names.nodes.view(),
        lvls.nodes.view(),
        lvls.has_param.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        arg,
        0,
    );
    vexpr_inst_at_eq(
        denote_val_go(id + 1, names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id),
        body,
        arg,
        0,
    );
    assert(body.inst(arg) == body.instN(arg, 0)) by { by crush([VExpr::inst]) };
    inst_rev_spec_nonempty(
        names.nodes.view(),
        lvls.nodes.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        Seq::singleton(arg),
        0,
    );
    assert(inst_rev_val_go(
        id + 1,
        names.nodes.view(),
        lvls.nodes.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        Seq::singleton(arg),
        0,
    ) == body.instN(arg, 0));
    assert(inst_rev_val_go(
        id + 1,
        names.nodes.view(),
        lvls.nodes.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        Seq::singleton(arg),
        0,
    ) == body.inst(arg));
    by crush
}

/// Per-variant step lemmas for `inst_rev_val_go_sound`.
pub law inst_rev_step_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    i: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::BVar(i)
        && subst_closed(subst)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_bvar(k, names, lvls, nodes, id, i);
    inst_rev_val_go_bvar(k, names, lvls, nodes, meta, id, subst, off, i);
    inst_args_at_bvar(i as Nat, subst, off);
    inst_args_at_eq_arg(denote_val_go(k + 1, names, lvls, nodes, id), VExpr::bvar(i as Nat), subst, off);
    by crush
}

pub law inst_rev_step_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::App(f, a)
        && inst_rev_val_go(k, names, lvls, nodes, meta, f as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, f as Nat), subst, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, a as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, a as Nat), subst, off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_app(k, names, lvls, nodes, id, f, a);
    inst_rev_val_go_app(k, names, lvls, nodes, meta, id, subst, off, f, a);
    vexpr_app_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, f as Nat, subst, off),
        inst_args_at(denote_val_go(k, names, lvls, nodes, f as Nat), subst, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, a as Nat, subst, off),
        inst_args_at(denote_val_go(k, names, lvls, nodes, a as Nat), subst, off),
    );
    inst_args_at_app(
        denote_val_go(k, names, lvls, nodes, f as Nat),
        denote_val_go(k, names, lvls, nodes, a as Nat),
        subst,
        off,
    );
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::app(denote_val_go(k, names, lvls, nodes, f as Nat), denote_val_go(k, names, lvls, nodes, a as Nat)),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, ty as Nat), subst, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_lam(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_rev_val_go_lam(k, names, lvls, nodes, meta, id, subst, off, nm, ty, body, bi);
    vexpr_lam_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off),
        inst_args_at(denote_val_go(k, names, lvls, nodes, ty as Nat), subst, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1),
        inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1),
    );
    inst_args_at_lam(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
        subst,
        off,
    );
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::lam(denote_val_go(k, names, lvls, nodes, ty as Nat), denote_val_go(k, names, lvls, nodes, body as Nat)),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, ty as Nat), subst, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_forall(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_rev_val_go_forall(k, names, lvls, nodes, meta, id, subst, off, nm, ty, body, bi);
    vexpr_forall_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, ty as Nat, subst, off),
        inst_args_at(denote_val_go(k, names, lvls, nodes, ty as Nat), subst, off),
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1),
        inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1),
    );
    inst_args_at_forall(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
        subst,
        off,
    );
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        ),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && inst_rev_val_go(k, names, lvls, nodes, meta, val as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, val as Nat), subst, off)
        && inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_let(k, names, lvls, nodes, id, nm, ty, val, body, nd);
    inst_rev_val_go_let(k, names, lvls, nodes, meta, id, subst, off, nm, ty, val, body, nd);
    vexpr_inst_congr(
        inst_rev_val_go(k, names, lvls, nodes, meta, body as Nat, subst, off + 1),
        inst_args_at(denote_val_go(k, names, lvls, nodes, body as Nat), subst, off + 1),
        inst_rev_val_go(k, names, lvls, nodes, meta, val as Nat, subst, off),
        inst_args_at(denote_val_go(k, names, lvls, nodes, val as Nat), subst, off),
    );
    inst_args_at_inst(
        denote_val_go(k, names, lvls, nodes, body as Nat),
        denote_val_go(k, names, lvls, nodes, val as Nat),
        subst,
        off,
    );
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, body as Nat).inst(denote_val_go(k, names, lvls, nodes, val as Nat)),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::MData(inner)
        && inst_rev_val_go(k, names, lvls, nodes, meta, inner as Nat, subst, off)
            == inst_args_at(denote_val_go(k, names, lvls, nodes, inner as Nat), subst, off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_mdata(k, names, lvls, nodes, id, inner);
    inst_rev_val_go_mdata(k, names, lvls, nodes, meta, id, subst, off, inner);
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, inner as Nat),
        subst,
        off,
    );
    by crush
}

/// Fuel-indexed soundness of `inst_rev_val_go` against `inst_args_at` for closed substitutions.
pub law inst_rev_step_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires id < nodes.len()
        && (meta.index_at(id).loose_bvar_range as Nat) <= off
        && denote_val_go(k + 1, names, lvls, nodes, id).ClosedN(off)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    inst_rev_val_go_fast(k, names, lvls, nodes, meta, id, subst, off);
    inst_args_at_closed_noop(denote_val_go(k + 1, names, lvls, nodes, id), subst, off, off);
    by crush
}

pub law inst_rev_step_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    l: u32,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_sort(k, names, lvls, nodes, id, l);
    inst_rev_val_go_sort(k, names, lvls, nodes, meta, id, subst, off, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).ClosedN(0)) by { by crush([VExpr::ClosedN]) };
    inst_args_at_closed_noop(VExpr::sort(denote_level(lvls, l as Nat)), subst, 0, off);
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::sort(denote_level(lvls, l as Nat)),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_const(k, names, lvls, nodes, id, nid, us);
    inst_rev_val_go_const(k, names, lvls, nodes, meta, id, subst, off, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).ClosedN(0))
        by { by crush([VExpr::ClosedN]) };
    inst_args_at_closed_noop(
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        subst,
        0,
        off,
    );
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_step_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
    bn: BigNat,
)
    requires id < nodes.len()
        && !((meta.index_at(id).loose_bvar_range as Nat) <= off)
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures inst_rev_val_go(k + 1, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(k + 1, names, lvls, nodes, id), subst, off)
{
    denote_val_go_lit_nat(k, names, lvls, nodes, id, bn);
    inst_rev_val_go_lit_nat(k, names, lvls, nodes, meta, id, subst, off, bn);
    denote_nat_lit_closed(bignat_denote(bn), 0);
    inst_args_at_closed_noop(denote_nat_lit(bignat_denote(bn)), subst, 0, off);
    inst_args_at_eq_arg(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_nat_lit(bignat_denote(bn)),
        subst,
        off,
    );
    by crush
}

pub law inst_rev_val_go_sound(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    subst: Seq<VExpr>,
    off: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
        && subst_closed(subst)
    ensures inst_rev_val_go(fuel, names, lvls, nodes, meta, id, subst, off)
        == inst_args_at(denote_val_go(fuel, names, lvls, nodes, id), subst, off)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else if (meta.index_at(id).loose_bvar_range as Nat) <= off {
        loose_bvar_range_sound_go(fuel, names, lvls, lvl_hp, nodes, meta, id, off);
        inst_rev_step_fast(fuel - 1, names, lvls, nodes, meta, id, subst, off);
        by crush
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                inst_rev_step_bvar(fuel - 1, names, lvls, nodes, meta, id, subst, off, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                inst_rev_step_sort(fuel - 1, names, lvls, nodes, meta, id, subst, off, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                inst_rev_step_const(fuel - 1, names, lvls, nodes, meta, id, subst, off, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                inst_rev_step_lit_nat(fuel - 1, names, lvls, nodes, meta, id, subst, off, bn);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat, subst, off);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat, subst, off);
                inst_rev_step_app(fuel - 1, names, lvls, nodes, meta, id, subst, off, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, subst, off);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, subst, off + 1);
                inst_rev_step_lam(fuel - 1, names, lvls, nodes, meta, id, subst, off, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, subst, off);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, subst, off + 1);
                inst_rev_step_forall(fuel - 1, names, lvls, nodes, meta, id, subst, off, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat, subst, off);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, subst, off + 1);
                inst_rev_step_let(fuel - 1, names, lvls, nodes, meta, id, subst, off, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                inst_rev_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat, subst, off);
                inst_rev_step_mdata(fuel - 1, names, lvls, nodes, meta, id, subst, off, inner);
                by crush
            }
        }
    }
}

pub law inst_args_empty(body: VExpr, subst: Seq<VExpr>)
    requires subst.len() == 0
    ensures VExpr::insts(body, subst) == body
    decreases subst.len()
{
    if subst.len() == 0 {
        by crush([VExpr::insts])
    } else {
        by crush
    }
}

/// Arena-level soundness of `ExprArena::instantiate_rev` against `inst_args` for closed substitutions.
pub law instantiate_rev_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    body: VExpr,
    subst: Seq<VExpr>,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(body)
        && subst_closed(subst)
    ensures inst_rev_spec(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        )
        == Option::Some(VExpr::insts(body, subst))
{
    expr_arena_wf_dag(names, lvls, arena);
    expr_dag_wf_parts(lvls.nodes.view(), lvls.has_param.view(), arena.nodes.view(), arena.meta.view());
    expr_nat_lt_rw_r(id, arena.nodes.view().len(), arena.meta.view().len());
    denote_expr_some_inv(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id, body);
    if subst.len() == 0 {
        inst_args_empty(body, subst);
        inst_rev_spec_empty(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        );
        assert(denote_val_go(id + 1, names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id)
            == VExpr::insts(body, subst));
        by crush
    } else {
        inst_args_at_zero(body, subst);
        inst_rev_val_go_sound(
            id + 1,
            names.nodes.view(),
            lvls.nodes.view(),
            lvls.has_param.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        );
        inst_args_at_eq_arg(
            denote_val_go(id + 1, names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id),
            body,
            subst,
            0,
        );
        inst_rev_spec_nonempty(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        );
        assert(inst_rev_val_go(
            id + 1,
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        ) == inst_args_at(body, subst, 0));
        assert(inst_rev_val_go(
            id + 1,
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            subst,
            0,
        ) == VExpr::insts(body, subst));
        by crush
    }
}

// ---- Section 8: `has_lvl_param` & `inst_level_params` Soundness -------------------------------------

pub law bool_is_canon_rw(b: bool, a: bool)
    requires b == a && bool_is_canon(a)
    ensures bool_is_canon(b)
    by crush;

pub law level_hp_structural_of_accurate(lvls: Seq<LevelNode>, has_param: Seq<bool>)
    requires level_has_param_accurate(lvls, has_param)
    ensures level_has_param_structural(lvls, has_param)
    by crush([level_has_param_accurate]);

/// Every cached `has_param[id]` entry under `level_has_param_structural` is a canonical boolean.
pub law level_has_param_canon_go(fuel: Nat, lvls: Seq<LevelNode>, has_param: Seq<bool>, id: Nat)
    requires level_has_param_structural(lvls, has_param) && id < lvls.len() && id < fuel
    ensures bool_is_canon(has_param.index_at(id))
    decreases fuel
{
    if fuel == 0 {
        by crush
    } else {
        assert(1 <= fuel);
        nat_sub1_add1(fuel);
        nat_le_of_eq(fuel, (fuel - 1) + 1);
        assert(id < (fuel - 1) + 1);
        match lvls.index_at(id) {
            LevelNode::Zero => {
                level_hp_zero(lvls, has_param, id);
                bool_canon_false();
                bool_is_canon_rw(has_param.index_at(id), false);
                by crush
            }
            LevelNode::Param(nid) => {
                level_hp_param(lvls, has_param, id, nid);
                bool_canon_true();
                bool_is_canon_rw(has_param.index_at(id), true);
                by crush
            }
            LevelNode::Succ(a) => {
                level_hp_succ(lvls, has_param, id, a);
                nat_lt_of_lt_succ_of_lt(a as Nat, id, fuel - 1);
                level_has_param_canon_go(fuel - 1, lvls, has_param, a as Nat);
                bool_is_canon_rw(has_param.index_at(id), has_param.index_at(a as Nat));
                by crush
            }
            LevelNode::Max(a, b) => {
                level_hp_max(lvls, has_param, id, a, b);
                nat_lt_of_lt_succ_of_lt(a as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(b as Nat, id, fuel - 1);
                level_has_param_canon_go(fuel - 1, lvls, has_param, a as Nat);
                level_has_param_canon_go(fuel - 1, lvls, has_param, b as Nat);
                bool_or_canon(has_param.index_at(a as Nat), has_param.index_at(b as Nat));
                bool_is_canon_rw(
                    has_param.index_at(id),
                    has_param.index_at(a as Nat) || has_param.index_at(b as Nat),
                );
                by crush
            }
            LevelNode::IMax(a, b) => {
                level_hp_imax(lvls, has_param, id, a, b);
                nat_lt_of_lt_succ_of_lt(a as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(b as Nat, id, fuel - 1);
                level_has_param_canon_go(fuel - 1, lvls, has_param, a as Nat);
                level_has_param_canon_go(fuel - 1, lvls, has_param, b as Nat);
                bool_or_canon(has_param.index_at(a as Nat), has_param.index_at(b as Nat));
                bool_is_canon_rw(
                    has_param.index_at(id),
                    has_param.index_at(a as Nat) || has_param.index_at(b as Nat),
                );
                by crush
            }
        }
    }
}

pub law level_has_param_canon(lvls: Seq<LevelNode>, has_param: Seq<bool>, id: Nat)
    requires level_has_param_structural(lvls, has_param) && id < lvls.len()
    ensures bool_is_canon(has_param.index_at(id))
{
    level_has_param_canon_go(id + 1, lvls, has_param, id);
    by crush
}

/// If `has_param[id] == false`, then `denote_level(lvls, id)` has no universe parameters (`wf(0)`).
pub law level_no_param_implies_wf_zero(lvls: Seq<LevelNode>, has_param: Seq<bool>, id: Nat)
    requires level_has_param_accurate(lvls, has_param)
        && id < lvls.len()
        && has_param.index_at(id) == false
    ensures denote_level(lvls, id).WF(0)
    by crush([level_has_param_accurate]);

pub law seq_u32_eq_cons(ids: Seq<u32>)
    requires 0 < ids.len()
    ensures Seq::cons(ids.index_at(0), ids.subrange(1, ids.len())) == ids
    decreases ids.len()
{
    if ids.len() == 0 {
        by crush
    } else {
        by crush
    }
}

pub law levels_any_param_eq_ids(has_param: Seq<bool>, a: Seq<u32>, b: Seq<u32>)
    requires a == b
    ensures levels_any_param(has_param, a) == levels_any_param(has_param, b)
    by crush;

pub law denote_levels_eq_ids(lvls: Seq<LevelNode>, a: Seq<u32>, b: Seq<u32>)
    requires a == b
    ensures denote_levels(lvls, a) == denote_levels(lvls, b)
    by crush;

pub law levels_any_param_cons_in_raw(has_param: Seq<bool>, h: u32, tl: Seq<u32>)
    requires (h as Nat) < has_param.len()
    ensures levels_any_param(has_param, Seq::cons(h, tl))
        == (has_param.index_at(h as Nat) || levels_any_param(has_param, tl))
    by crush([levels_any_param]);

pub law levels_any_param_cons_out_raw(has_param: Seq<bool>, h: u32, tl: Seq<u32>)
    requires !((h as Nat) < has_param.len())
    ensures levels_any_param(has_param, Seq::cons(h, tl))
        == (false || levels_any_param(has_param, tl))
    by crush([levels_any_param]);

pub law denote_levels_cons_raw(lvls: Seq<LevelNode>, h: u32, tl: Seq<u32>)
    ensures denote_levels(lvls, Seq::cons(h, tl))
        == Seq::cons(denote_level(lvls, h as Nat), denote_levels(lvls, tl))
    by crush([denote_levels]);

pub law levels_any_param_nil(has_param: Seq<bool>, ids: Seq<u32>)
    requires ids.len() == 0
    ensures levels_any_param(has_param, ids) == false
    decreases ids.len()
{
    if ids.len() == 0 {
        by crush([levels_any_param])
    } else {
        by crush
    }
}

pub law levels_any_param_cons_in(has_param: Seq<bool>, ids: Seq<u32>)
    requires 0 < ids.len() && (ids.index_at(0) as Nat) < has_param.len()
    ensures levels_any_param(has_param, ids)
        == (has_param.index_at(ids.index_at(0) as Nat)
            || levels_any_param(has_param, ids.subrange(1, ids.len())))
{
    seq_u32_eq_cons(ids);
    levels_any_param_eq_ids(has_param, Seq::cons(ids.index_at(0), ids.subrange(1, ids.len())), ids);
    levels_any_param_cons_in_raw(has_param, ids.index_at(0), ids.subrange(1, ids.len()));
    by crush
}

pub law levels_any_param_cons_out(has_param: Seq<bool>, ids: Seq<u32>)
    requires 0 < ids.len() && !((ids.index_at(0) as Nat) < has_param.len())
    ensures levels_any_param(has_param, ids)
        == (false || levels_any_param(has_param, ids.subrange(1, ids.len())))
{
    seq_u32_eq_cons(ids);
    levels_any_param_eq_ids(has_param, Seq::cons(ids.index_at(0), ids.subrange(1, ids.len())), ids);
    levels_any_param_cons_out_raw(has_param, ids.index_at(0), ids.subrange(1, ids.len()));
    by crush
}

pub law denote_levels_cons(lvls: Seq<LevelNode>, ids: Seq<u32>)
    requires 0 < ids.len()
    ensures denote_levels(lvls, ids)
        == Seq::cons(denote_level(lvls, ids.index_at(0) as Nat), denote_levels(lvls, ids.subrange(1, ids.len())))
{
    seq_u32_eq_cons(ids);
    denote_levels_eq_ids(lvls, Seq::cons(ids.index_at(0), ids.subrange(1, ids.len())), ids);
    denote_levels_cons_raw(lvls, ids.index_at(0), ids.subrange(1, ids.len()));
    by crush
}

/// Every output of `levels_any_param` under `level_has_param_structural` is a canonical boolean.
pub law levels_any_param_canon(lvls: Seq<LevelNode>, has_param: Seq<bool>, ids: Seq<u32>)
    requires level_has_param_structural(lvls, has_param)
    ensures bool_is_canon(levels_any_param(has_param, ids))
    decreases ids.len()
{
    if ids.len() == 0 {
        levels_any_param_nil(has_param, ids);
        bool_canon_false();
        by crush
    } else {
        assert(0 < ids.len());
        level_hp_len_eq(lvls, has_param);
        levels_any_param_canon(lvls, has_param, ids.subrange(1, ids.len()));
        if (ids.index_at(0) as Nat) < has_param.len() {
            expr_nat_lt_rw_r(ids.index_at(0) as Nat, has_param.len(), lvls.len());
            level_has_param_canon(lvls, has_param, ids.index_at(0) as Nat);
            levels_any_param_cons_in(has_param, ids);
            bool_or_canon(
                has_param.index_at(ids.index_at(0) as Nat),
                levels_any_param(has_param, ids.subrange(1, ids.len())),
            );
            by crush
        } else {
            levels_any_param_cons_out(has_param, ids);
            bool_canon_false();
            bool_or_canon(false, levels_any_param(has_param, ids.subrange(1, ids.len())));
            by crush
        }
    }
}

pub law levels_wf_cons_at(h: VLevel, tl: Seq<VLevel>, i: Nat)
    requires h.WF(0) && levels_wf(tl, 0) && i < Seq::cons(h, tl).len()
    ensures Seq::cons(h, tl).index_at(i).WF(0)
{
    if i == 0 {
        assert(Seq::cons(h, tl).index_at(0) == h);
        by crush
    } else {
        assert(1 <= i);
        assert(Seq::cons(h, tl).len() == tl.len() + 1);
        expr_nat_lt_rw_r(i, Seq::cons(h, tl).len(), tl.len() + 1);
        nat_sub1_add1(i);
        assert(i == (i - 1) + 1);
        assert((i - 1) + 1 < tl.len() + 1);
        nat_lt_of_succ_lt_succ(i - 1, tl.len());
        assert(Seq::cons(h, tl).index_at(i) == tl.index_at(i - 1));
        assert(tl.index_at(i - 1).WF(0)) by { by crush([levels_wf]) };
        by crush
    }
}

pub law levels_wf_cons(h: VLevel, tl: Seq<VLevel>)
    requires h.WF(0) && levels_wf(tl, 0)
    ensures levels_wf(Seq::cons(h, tl), 0)
{
    assert(forall i: Nat { i < Seq::cons(h, tl).len() ==> Seq::cons(h, tl).index_at(i).WF(0) }) by {
        forall i: Nat {
            if i < Seq::cons(h, tl).len() {
                levels_wf_cons_at(h, tl, i);
                by crush
            } else {
                by crush
            }
        }
    };
    by crush([levels_wf])
}

pub law levels_wf_nil()
    ensures levels_wf(Seq::empty(), 0)
    by crush([levels_wf]);

pub law denote_levels_nil(lvls: Seq<LevelNode>, ids: Seq<u32>)
    requires ids.len() == 0
    ensures denote_levels(lvls, ids) == Seq::empty()
    decreases ids.len()
{
    if ids.len() == 0 {
        by crush([denote_levels])
    } else {
        by crush
    }
}

pub law seq_all_lt_tail(ids: Seq<u32>, bound: Nat)
    requires 0 < ids.len()
        && (forall k: Nat { k < ids.len() ==> (ids.index_at(k) as Nat) < bound })
    ensures forall k: Nat { k < ids.subrange(1, ids.len()).len() ==> (ids.subrange(1, ids.len()).index_at(k) as Nat) < bound }
    decreases ids.len()
{
    if ids.len() == 0 {
        by crush
    } else {
        forall k: Nat {
            if k < ids.subrange(1, ids.len()).len() {
                assert(ids.subrange(1, ids.len()).len() == ids.len() - 1);
                expr_nat_lt_rw_r(k, ids.subrange(1, ids.len()).len(), ids.len() - 1);
                assert(1 <= ids.len());
                nat_sub1_add1(ids.len());
                assert(k + 1 < ids.len());
                assert(ids.subrange(1, ids.len()).index_at(k) == ids.index_at(k + 1));
                by crush
            } else {
                by crush
            }
        }
    }
}

/// If `levels_any_param(has_param, ids) == false`, every denoted level in `denote_levels(lvls, ids)` satisfies `wf(0)`.
pub law levels_no_param_implies_wf_zero(lvls: Seq<LevelNode>, has_param: Seq<bool>, ids: Seq<u32>)
    requires level_has_param_accurate(lvls, has_param)
        && (forall k: Nat { k < ids.len() ==> (ids.index_at(k) as Nat) < lvls.len() })
        && levels_any_param(has_param, ids) == false
    ensures levels_wf(denote_levels(lvls, ids), 0)
    decreases ids.len()
{
    if ids.len() == 0 {
        denote_levels_nil(lvls, ids);
        levels_wf_nil();
        by crush
    } else {
        level_hp_structural_of_accurate(lvls, has_param);
        level_hp_len_eq(lvls, has_param);
        assert(0 < ids.len());
        assert((ids.index_at(0) as Nat) < lvls.len());
        expr_nat_lt_rw_r(ids.index_at(0) as Nat, lvls.len(), has_param.len());
        levels_any_param_cons_in(has_param, ids);
        assert((has_param.index_at(ids.index_at(0) as Nat)
            || levels_any_param(has_param, ids.subrange(1, ids.len()))) == false);
        level_has_param_canon(lvls, has_param, ids.index_at(0) as Nat);
        levels_any_param_canon(lvls, has_param, ids.subrange(1, ids.len()));
        bool_or_false_split(
            has_param.index_at(ids.index_at(0) as Nat),
            levels_any_param(has_param, ids.subrange(1, ids.len())),
        );
        level_no_param_implies_wf_zero(lvls, has_param, ids.index_at(0) as Nat);
        seq_all_lt_tail(ids, lvls.len());
        levels_no_param_implies_wf_zero(lvls, has_param, ids.subrange(1, ids.len()));
        denote_levels_cons(lvls, ids);
        levels_wf_cons(
            denote_level(lvls, ids.index_at(0) as Nat),
            denote_levels(lvls, ids.subrange(1, ids.len())),
        );
        by crush
    }
}

pub law expr_meta_fvar(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, fid: u32)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::FVar(fid)
    ensures meta.index_at(id).has_lvl_param == false
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::FVar(fid), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_lit_nat(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    bn: crate::bignat::BigNat,
)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures meta.index_at(id).has_lvl_param == false
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::LitNat(bn), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_lit_str(lvl_hp: Seq<bool>, nodes: Seq<ExprNode>, meta: Seq<ExprMeta>, id: Nat, s: String)
    requires expr_metas_accurate(lvl_hp, nodes, meta) && id < nodes.len() && nodes.index_at(id) == ExprNode::LitStr(s)
    ensures meta.index_at(id).has_lvl_param == false
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(lvl_hp, meta, nodes.index_at(id), ExprNode::LitStr(s), meta.index_at(id), meta.index_at(id), id);
    by crush([expr_meta_node_accurate])
}

pub law expr_meta_proj(
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    nm: u32,
    idx: u32,
    s: u32,
)
    requires expr_metas_accurate(lvl_hp, nodes, meta)
        && id < nodes.len()
        && nodes.index_at(id) == ExprNode::Proj(nm, idx, s)
    ensures (s as Nat) < id && meta.index_at(id) == meta.index_at(s as Nat)
{
    expr_metas_accurate_at(lvl_hp, nodes, meta, id);
    expr_meta_node_accurate_rw(
        lvl_hp,
        meta,
        nodes.index_at(id),
        ExprNode::Proj(nm, idx, s),
        meta.index_at(id),
        meta.index_at(id),
        id,
    );
    by crush([expr_meta_node_accurate])
}

/// Every cached `meta[id].has_lvl_param` entry under `expr_dag_wf` is a canonical boolean.
pub law expr_meta_lvl_hp_canon_go(
    fuel: Nat,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta) && id < nodes.len() && id < fuel
    ensures bool_is_canon(meta.index_at(id).has_lvl_param)
    decreases fuel
{
    if fuel == 0 {
        by crush
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        level_hp_structural_of_accurate(lvls, lvl_hp);
        assert(1 <= fuel);
        nat_sub1_add1(fuel);
        nat_le_of_eq(fuel, (fuel - 1) + 1);
        assert(id < (fuel - 1) + 1);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                expr_meta_bvar(lvl_hp, nodes, meta, id, i);
                bool_canon_false();
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, false);
                by crush
            }
            ExprNode::FVar(fid) => {
                expr_meta_fvar(lvl_hp, nodes, meta, id, fid);
                bool_canon_false();
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, false);
                by crush
            }
            ExprNode::Sort(l) => {
                expr_acyclic_sort(lvls, nodes, id, l);
                expr_meta_sort(lvl_hp, nodes, meta, id, l);
                level_has_param_canon(lvls, lvl_hp, l as Nat);
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, lvl_hp.index_at(l as Nat));
                by crush
            }
            ExprNode::Const(nid, us) => {
                expr_meta_const(lvl_hp, nodes, meta, id, nid, us);
                levels_any_param_canon(lvls, lvl_hp, us.view());
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, levels_any_param(lvl_hp, us.view()));
                by crush
            }
            ExprNode::LitNat(bn) => {
                expr_meta_lit_nat(lvl_hp, nodes, meta, id, bn);
                bool_canon_false();
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, false);
                by crush
            }
            ExprNode::LitStr(s) => {
                expr_meta_lit_str(lvl_hp, nodes, meta, id, s);
                bool_canon_false();
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, false);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_meta_app(lvl_hp, nodes, meta, id, f, a);
                nat_lt_of_lt_succ_of_lt(f as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(a as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, f as Nat);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, a as Nat);
                bool_or_canon(meta.index_at(f as Nat).has_lvl_param, meta.index_at(a as Nat).has_lvl_param);
                bool_is_canon_rw(
                    meta.index_at(id).has_lvl_param,
                    meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param,
                );
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_meta_lam(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_canon(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(body as Nat).has_lvl_param);
                bool_is_canon_rw(
                    meta.index_at(id).has_lvl_param,
                    meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
                );
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_meta_forall(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_canon(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(body as Nat).has_lvl_param);
                bool_is_canon_rw(
                    meta.index_at(id).has_lvl_param,
                    meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param,
                );
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_meta_let(lvl_hp, nodes, meta, id, nm, ty, val, body, nd);
                nat_lt_of_lt_succ_of_lt(ty as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(val as Nat, id, fuel - 1);
                nat_lt_of_lt_succ_of_lt(body as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, val as Nat);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_canon(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(val as Nat).has_lvl_param);
                bool_or_canon(
                    meta.index_at(ty as Nat).has_lvl_param || meta.index_at(val as Nat).has_lvl_param,
                    meta.index_at(body as Nat).has_lvl_param,
                );
                bool_is_canon_rw(
                    meta.index_at(id).has_lvl_param,
                    (meta.index_at(ty as Nat).has_lvl_param || meta.index_at(val as Nat).has_lvl_param)
                        || meta.index_at(body as Nat).has_lvl_param,
                );
                by crush
            }
            ExprNode::MData(inner) => {
                expr_meta_mdata(lvl_hp, nodes, meta, id, inner);
                expr_meta_eq_fields(meta.index_at(id), meta.index_at(inner as Nat));
                nat_lt_of_lt_succ_of_lt(inner as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, inner as Nat);
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, meta.index_at(inner as Nat).has_lvl_param);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                expr_meta_proj(lvl_hp, nodes, meta, id, nm, idx, s);
                expr_meta_eq_fields(meta.index_at(id), meta.index_at(s as Nat));
                nat_lt_of_lt_succ_of_lt(s as Nat, id, fuel - 1);
                expr_meta_lvl_hp_canon_go(fuel - 1, lvls, lvl_hp, nodes, meta, s as Nat);
                bool_is_canon_rw(meta.index_at(id).has_lvl_param, meta.index_at(s as Nat).has_lvl_param);
                by crush
            }
        }
    }
}

pub law expr_meta_lvl_hp_canon(
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta) && id < nodes.len()
    ensures bool_is_canon(meta.index_at(id).has_lvl_param)
{
    expr_meta_lvl_hp_canon_go(id + 1, lvls, lvl_hp, nodes, meta, id);
    by crush
}

pub law lvl_wf_step_bvar(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    i: u32,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::BVar(i)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_bvar(f, names, lvls, nodes, id, i);
    assert(VExpr::bvar(i as Nat).LevelWF(0)) by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(VExpr::bvar(i as Nat), denote_val_go(f + 1, names, lvls, nodes, id), 0);
    by crush
}

pub law lvl_wf_step_sort(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    l: u32,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Sort(l)
        && denote_level(lvls, l as Nat).WF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_sort(f, names, lvls, nodes, id, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).LevelWF(0)) by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(
        VExpr::sort(denote_level(lvls, l as Nat)),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_const(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Const(nid, us)
        && levels_wf(denote_levels(lvls, us.view()), 0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_const(f, names, lvls, nodes, id, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).LevelWF(0))
        by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_lit_nat(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    bn: BigNat,
)
    requires id < nodes.len() && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_lit_nat(f, names, lvls, nodes, id, bn);
    denote_nat_lit_level_wf(bignat_denote(bn));
    vexpr_level_wf_rw(denote_nat_lit(bignat_denote(bn)), denote_val_go(f + 1, names, lvls, nodes, id), 0);
    by crush
}

pub law lvl_wf_step_app(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    fa: u32,
    aa: u32,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::App(fa, aa)
        && denote_val_go(f, names, lvls, nodes, fa as Nat).LevelWF(0)
        && denote_val_go(f, names, lvls, nodes, aa as Nat).LevelWF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_app(f, names, lvls, nodes, id, fa, aa);
    assert(VExpr::app(
        denote_val_go(f, names, lvls, nodes, fa as Nat),
        denote_val_go(f, names, lvls, nodes, aa as Nat),
    ).LevelWF(0)) by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(
        VExpr::app(
            denote_val_go(f, names, lvls, nodes, fa as Nat),
            denote_val_go(f, names, lvls, nodes, aa as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_lam(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && denote_val_go(f, names, lvls, nodes, ty as Nat).LevelWF(0)
        && denote_val_go(f, names, lvls, nodes, body as Nat).LevelWF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_lam(f, names, lvls, nodes, id, nm, ty, body, bi);
    assert(VExpr::lam(
        denote_val_go(f, names, lvls, nodes, ty as Nat),
        denote_val_go(f, names, lvls, nodes, body as Nat),
    ).LevelWF(0)) by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(
        VExpr::lam(
            denote_val_go(f, names, lvls, nodes, ty as Nat),
            denote_val_go(f, names, lvls, nodes, body as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_forall(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && denote_val_go(f, names, lvls, nodes, ty as Nat).LevelWF(0)
        && denote_val_go(f, names, lvls, nodes, body as Nat).LevelWF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_forall(f, names, lvls, nodes, id, nm, ty, body, bi);
    assert(VExpr::forallE(
        denote_val_go(f, names, lvls, nodes, ty as Nat),
        denote_val_go(f, names, lvls, nodes, body as Nat),
    ).LevelWF(0)) by { by crush([VExpr::LevelWF]) };
    vexpr_level_wf_rw(
        VExpr::forallE(
            denote_val_go(f, names, lvls, nodes, ty as Nat),
            denote_val_go(f, names, lvls, nodes, body as Nat),
        ),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_let(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && denote_val_go(f, names, lvls, nodes, val as Nat).LevelWF(0)
        && denote_val_go(f, names, lvls, nodes, body as Nat).LevelWF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_let(f, names, lvls, nodes, id, nm, ty, val, body, nd);
    level_wf_inst_at(
        denote_val_go(f, names, lvls, nodes, body as Nat),
        denote_val_go(f, names, lvls, nodes, val as Nat),
        0,
        0,
    );
    assert(denote_val_go(f, names, lvls, nodes, body as Nat)
        .inst(denote_val_go(f, names, lvls, nodes, val as Nat))
        .LevelWF(0)) by { by crush([VExpr::inst]) };
    vexpr_level_wf_rw(
        denote_val_go(f, names, lvls, nodes, body as Nat)
            .inst(denote_val_go(f, names, lvls, nodes, val as Nat)),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

pub law lvl_wf_step_mdata(
    f: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    id: Nat,
    inner: u32,
)
    requires id < nodes.len()
        && nodes.index_at(id) == ExprNode::MData(inner)
        && denote_val_go(f, names, lvls, nodes, inner as Nat).LevelWF(0)
    ensures denote_val_go(f + 1, names, lvls, nodes, id).LevelWF(0)
{
    denote_val_go_mdata(f, names, lvls, nodes, id, inner);
    vexpr_level_wf_rw(
        denote_val_go(f, names, lvls, nodes, inner as Nat),
        denote_val_go(f + 1, names, lvls, nodes, id),
        0,
    );
    by crush
}

/// Fuel-indexed soundness of `has_lvl_param == false`: implies `denote_val_go(...).LevelWF(0)`.
pub law has_lvl_param_false_go(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
        && meta.index_at(id).has_lvl_param == false
    ensures denote_val_go(fuel, names, lvls, nodes, id).LevelWF(0)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                lvl_wf_step_bvar(fuel - 1, names, lvls, nodes, id, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                expr_acyclic_sort(lvls, nodes, id, l);
                expr_meta_sort(lvl_hp, nodes, meta, id, l);
                level_no_param_implies_wf_zero(lvls, lvl_hp, l as Nat);
                lvl_wf_step_sort(fuel - 1, names, lvls, nodes, id, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                expr_acyclic_const(lvls, nodes, id, nid, us);
                expr_meta_const(lvl_hp, nodes, meta, id, nid, us);
                levels_no_param_implies_wf_zero(lvls, lvl_hp, us.view());
                lvl_wf_step_const(fuel - 1, names, lvls, nodes, id, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                lvl_wf_step_lit_nat(fuel - 1, names, lvls, nodes, id, bn);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_meta_app(lvl_hp, nodes, meta, id, f, a);
                assert((meta.index_at(f as Nat).has_lvl_param || meta.index_at(a as Nat).has_lvl_param) == false);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, f as Nat);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, a as Nat);
                bool_or_false_split(meta.index_at(f as Nat).has_lvl_param, meta.index_at(a as Nat).has_lvl_param);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat);
                lvl_wf_step_app(fuel - 1, names, lvls, nodes, id, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_meta_lam(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                assert((meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param) == false);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_false_split(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(body as Nat).has_lvl_param);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat);
                lvl_wf_step_lam(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_meta_forall(lvl_hp, nodes, meta, id, nm, ty, body, bi);
                assert((meta.index_at(ty as Nat).has_lvl_param || meta.index_at(body as Nat).has_lvl_param) == false);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_false_split(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(body as Nat).has_lvl_param);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat);
                lvl_wf_step_forall(fuel - 1, names, lvls, nodes, id, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_meta_let(lvl_hp, nodes, meta, id, nm, ty, val, body, nd);
                assert(((meta.index_at(ty as Nat).has_lvl_param || meta.index_at(val as Nat).has_lvl_param)
                    || meta.index_at(body as Nat).has_lvl_param) == false);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, ty as Nat);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, val as Nat);
                expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, body as Nat);
                bool_or_canon(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(val as Nat).has_lvl_param);
                bool_or_false_split(
                    meta.index_at(ty as Nat).has_lvl_param || meta.index_at(val as Nat).has_lvl_param,
                    meta.index_at(body as Nat).has_lvl_param,
                );
                bool_or_false_split(meta.index_at(ty as Nat).has_lvl_param, meta.index_at(val as Nat).has_lvl_param);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat);
                lvl_wf_step_let(fuel - 1, names, lvls, nodes, id, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_meta_mdata(lvl_hp, nodes, meta, id, inner);
                expr_meta_eq_fields(meta.index_at(id), meta.index_at(inner as Nat));
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                has_lvl_param_false_go(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat);
                lvl_wf_step_mdata(fuel - 1, names, lvls, nodes, id, inner);
                by crush
            }
        }
    }
}

/// Arena-level fast-path bailout soundness for `ExprArena::inst_level_params`:
/// `has_lvl_param == false ==> e.LevelWF(0) && e.instL(ls) == e`.
pub law has_lvl_param_false_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    e: VExpr,
    ls: Seq<VLevel>,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(e)
        && arena.meta.view().index_at(id).has_lvl_param == false
    ensures e.LevelWF(0) && e.instL(ls) == e
{
    expr_arena_wf_dag(names, lvls, arena);
    denote_expr_some_inv(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id, e);
    has_lvl_param_false_go(
        id + 1,
        names.nodes.view(),
        lvls.nodes.view(),
        lvls.has_param.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
    );
    vexpr_level_wf_rw(
        denote_val_go(id + 1, names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id),
        e,
        0,
    );
    expr_wf_zero_inst_l_noop(e, ls);
    by crush
}

/// One-step unfolding lemmas for `inst_lvl_val_go` (fast path, leaves & compounds).
pub law inst_lvl_val_go_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
)
    requires id < nodes.len() && !meta.index_at(id).has_lvl_param
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id)
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    i: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls) == VExpr::bvar(i as Nat)
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    l: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == VExpr::sort(denote_level(lvls, l as Nat).inst(ls))
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == VExpr::r#const(denote_name(names, nid as Nat), levels_inst(denote_levels(lvls, us.view()), ls))
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    bn: crate::bignat::BigNat,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_nat_lit(bignat_denote(bn))
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::App(f, a)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == VExpr::app(
            inst_lvl_val_go(k, names, lvls, nodes, meta, f as Nat, ls),
            inst_lvl_val_go(k, names, lvls, nodes, meta, a as Nat, ls),
        )
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == VExpr::lam(
            inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls),
            inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls),
        )
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == VExpr::forallE(
            inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls),
            inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls),
        )
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls)
            .inst(inst_lvl_val_go(k, names, lvls, nodes, meta, val as Nat, ls))
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    inner: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::MData(inner)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == inst_lvl_val_go(k, names, lvls, nodes, meta, inner as Nat, ls)
    by crush([inst_lvl_val_go]);

pub law inst_lvl_val_go_eq_fuel(
    a: Nat,
    b: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
)
    requires a == b
    ensures inst_lvl_val_go(a, names, lvls, nodes, meta, id, ls)
        == inst_lvl_val_go(b, names, lvls, nodes, meta, id, ls)
    by crush;

/// Per-variant step lemmas for `inst_lvl_val_go_sound`.
pub law inst_lvl_step_app(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    f: u32,
    a: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::App(f, a)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, f as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, f as Nat).instL(ls)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, a as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, a as Nat).instL(ls)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_app(k, names, lvls, nodes, id, f, a);
    inst_lvl_val_go_app(k, names, lvls, nodes, meta, id, ls, f, a);
    vexpr_app_congr(
        inst_lvl_val_go(k, names, lvls, nodes, meta, f as Nat, ls),
        denote_val_go(k, names, lvls, nodes, f as Nat).instL(ls),
        inst_lvl_val_go(k, names, lvls, nodes, meta, a as Nat, ls),
        denote_val_go(k, names, lvls, nodes, a as Nat).instL(ls),
    );
    assert(VExpr::app(
        denote_val_go(k, names, lvls, nodes, f as Nat),
        denote_val_go(k, names, lvls, nodes, a as Nat),
    ).instL(ls)
        == VExpr::app(
            denote_val_go(k, names, lvls, nodes, f as Nat).instL(ls),
            denote_val_go(k, names, lvls, nodes, a as Nat).instL(ls),
        )) by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::app(denote_val_go(k, names, lvls, nodes, f as Nat), denote_val_go(k, names, lvls, nodes, a as Nat)),
        ls,
    );
    by crush
}

pub law inst_lvl_step_lam(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Lam(nm, ty, body, bi)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_lam(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_lvl_val_go_lam(k, names, lvls, nodes, meta, id, ls, nm, ty, body, bi);
    vexpr_lam_congr(
        inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls),
        denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls),
        inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls),
        denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls),
    );
    assert(VExpr::lam(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).instL(ls)
        == VExpr::lam(
            denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls),
            denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls),
        )) by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::lam(denote_val_go(k, names, lvls, nodes, ty as Nat), denote_val_go(k, names, lvls, nodes, body as Nat)),
        ls,
    );
    by crush
}

pub law inst_lvl_step_forall(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    body: u32,
    bi: u8,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::ForallE(nm, ty, body, bi)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_forall(k, names, lvls, nodes, id, nm, ty, body, bi);
    inst_lvl_val_go_forall(k, names, lvls, nodes, meta, id, ls, nm, ty, body, bi);
    vexpr_forall_congr(
        inst_lvl_val_go(k, names, lvls, nodes, meta, ty as Nat, ls),
        denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls),
        inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls),
        denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls),
    );
    assert(VExpr::forallE(
        denote_val_go(k, names, lvls, nodes, ty as Nat),
        denote_val_go(k, names, lvls, nodes, body as Nat),
    ).instL(ls)
        == VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat).instL(ls),
            denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls),
        )) by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::forallE(
            denote_val_go(k, names, lvls, nodes, ty as Nat),
            denote_val_go(k, names, lvls, nodes, body as Nat),
        ),
        ls,
    );
    by crush
}

pub law inst_lvl_step_let(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nm: u32,
    ty: u32,
    val: u32,
    body: u32,
    nd: bool,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::LetE(nm, ty, val, body, nd)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, val as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, val as Nat).instL(ls)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_let(k, names, lvls, nodes, id, nm, ty, val, body, nd);
    inst_lvl_val_go_let(k, names, lvls, nodes, meta, id, ls, nm, ty, val, body, nd);
    vexpr_inst_congr(
        inst_lvl_val_go(k, names, lvls, nodes, meta, body as Nat, ls),
        denote_val_go(k, names, lvls, nodes, body as Nat).instL(ls),
        inst_lvl_val_go(k, names, lvls, nodes, meta, val as Nat, ls),
        denote_val_go(k, names, lvls, nodes, val as Nat).instL(ls),
    );
    inst_l_commutes_inst(
        denote_val_go(k, names, lvls, nodes, body as Nat),
        denote_val_go(k, names, lvls, nodes, val as Nat),
        ls,
    );
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, body as Nat).inst(denote_val_go(k, names, lvls, nodes, val as Nat)),
        ls,
    );
    by crush
}

pub law inst_lvl_step_mdata(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    inner: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::MData(inner)
        && inst_lvl_val_go(k, names, lvls, nodes, meta, inner as Nat, ls)
            == denote_val_go(k, names, lvls, nodes, inner as Nat).instL(ls)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_mdata(k, names, lvls, nodes, id, inner);
    inst_lvl_val_go_mdata(k, names, lvls, nodes, meta, id, ls, inner);
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_val_go(k, names, lvls, nodes, inner as Nat),
        ls,
    );
    by crush
}

/// Fuel-indexed soundness of `inst_lvl_val_go` against `VExpr::instL(ls)`.
pub law inst_lvl_step_fast(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
)
    requires id < nodes.len()
        && !meta.index_at(id).has_lvl_param
        && denote_val_go(k + 1, names, lvls, nodes, id).LevelWF(0)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    inst_lvl_val_go_fast(k, names, lvls, nodes, meta, id, ls);
    expr_wf_zero_inst_l_noop(denote_val_go(k + 1, names, lvls, nodes, id), ls);
    by crush
}

pub law inst_lvl_step_bvar(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    i: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::BVar(i)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_bvar(k, names, lvls, nodes, id, i);
    inst_lvl_val_go_bvar(k, names, lvls, nodes, meta, id, ls, i);
    assert(VExpr::bvar(i as Nat).instL(ls) == VExpr::bvar(i as Nat)) by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(denote_val_go(k + 1, names, lvls, nodes, id), VExpr::bvar(i as Nat), ls);
    by crush
}

pub law inst_lvl_step_sort(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    l: u32,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Sort(l)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_sort(k, names, lvls, nodes, id, l);
    inst_lvl_val_go_sort(k, names, lvls, nodes, meta, id, ls, l);
    assert(VExpr::sort(denote_level(lvls, l as Nat)).instL(ls)
        == VExpr::sort(denote_level(lvls, l as Nat).inst(ls))) by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::sort(denote_level(lvls, l as Nat)),
        ls,
    );
    by crush
}

pub law inst_lvl_step_const(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    nid: u32,
    us: Vec<u32>,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::Const(nid, us)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_const(k, names, lvls, nodes, id, nid, us);
    inst_lvl_val_go_const(k, names, lvls, nodes, meta, id, ls, nid, us);
    assert(VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())).instL(ls)
        == VExpr::r#const(denote_name(names, nid as Nat), levels_inst(denote_levels(lvls, us.view()), ls)))
        by { by crush([VExpr::instL]) };
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        VExpr::r#const(denote_name(names, nid as Nat), denote_levels(lvls, us.view())),
        ls,
    );
    by crush
}

pub law inst_lvl_step_lit_nat(
    k: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
    bn: BigNat,
)
    requires id < nodes.len()
        && meta.index_at(id).has_lvl_param
        && nodes.index_at(id) == ExprNode::LitNat(bn)
    ensures inst_lvl_val_go(k + 1, names, lvls, nodes, meta, id, ls)
        == denote_val_go(k + 1, names, lvls, nodes, id).instL(ls)
{
    denote_val_go_lit_nat(k, names, lvls, nodes, id, bn);
    inst_lvl_val_go_lit_nat(k, names, lvls, nodes, meta, id, ls, bn);
    denote_nat_lit_level_wf(bignat_denote(bn));
    expr_wf_zero_inst_l_noop(denote_nat_lit(bignat_denote(bn)), ls);
    vexpr_inst_l_eq(
        denote_val_go(k + 1, names, lvls, nodes, id),
        denote_nat_lit(bignat_denote(bn)),
        ls,
    );
    by crush
}

pub law inst_lvl_val_go_sound(
    fuel: Nat,
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    lvl_hp: Seq<bool>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
)
    requires expr_dag_wf(lvls, lvl_hp, nodes, meta)
        && id < nodes.len()
        && has_denote_go(fuel, nodes, id) == 1
    ensures inst_lvl_val_go(fuel, names, lvls, nodes, meta, id, ls)
        == denote_val_go(fuel, names, lvls, nodes, id).instL(ls)
    decreases fuel
{
    if fuel == 0 {
        by crush([has_denote_go])
    } else if meta.index_at(id).has_lvl_param {
        expr_dag_wf_parts(lvls, lvl_hp, nodes, meta);
        match nodes.index_at(id) {
            ExprNode::BVar(i) => {
                inst_lvl_step_bvar(fuel - 1, names, lvls, nodes, meta, id, ls, i);
                by crush
            }
            ExprNode::FVar(fid) => {
                has_denote_go_fvar_absurd(fuel - 1, nodes, id, fid);
                by crush
            }
            ExprNode::LitStr(s) => {
                has_denote_go_lit_str_absurd(fuel - 1, nodes, id, s);
                by crush
            }
            ExprNode::Proj(nm, idx, s) => {
                has_denote_go_proj_absurd(fuel - 1, nodes, id, nm, idx, s);
                by crush
            }
            ExprNode::Sort(l) => {
                inst_lvl_step_sort(fuel - 1, names, lvls, nodes, meta, id, ls, l);
                by crush
            }
            ExprNode::Const(nid, us) => {
                inst_lvl_step_const(fuel - 1, names, lvls, nodes, meta, id, ls, nid, us);
                by crush
            }
            ExprNode::LitNat(bn) => {
                inst_lvl_step_lit_nat(fuel - 1, names, lvls, nodes, meta, id, ls, bn);
                by crush
            }
            ExprNode::App(f, a) => {
                expr_acyclic_app(lvls, nodes, id, f, a);
                has_denote_go_app_inv(fuel - 1, nodes, id, f, a);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, f as Nat, ls);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, a as Nat, ls);
                inst_lvl_step_app(fuel - 1, names, lvls, nodes, meta, id, ls, f, a);
                by crush
            }
            ExprNode::Lam(nm, ty, body, bi) => {
                expr_acyclic_lam(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_lam_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, ls);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, ls);
                inst_lvl_step_lam(fuel - 1, names, lvls, nodes, meta, id, ls, nm, ty, body, bi);
                by crush
            }
            ExprNode::ForallE(nm, ty, body, bi) => {
                expr_acyclic_forall(lvls, nodes, id, nm, ty, body, bi);
                has_denote_go_forall_inv(fuel - 1, nodes, id, nm, ty, body, bi);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, ty as Nat, ls);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, ls);
                inst_lvl_step_forall(fuel - 1, names, lvls, nodes, meta, id, ls, nm, ty, body, bi);
                by crush
            }
            ExprNode::LetE(nm, ty, val, body, nd) => {
                expr_acyclic_let(lvls, nodes, id, nm, ty, val, body, nd);
                has_denote_go_let_inv(fuel - 1, nodes, id, nm, ty, val, body, nd);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, val as Nat, ls);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, body as Nat, ls);
                inst_lvl_step_let(fuel - 1, names, lvls, nodes, meta, id, ls, nm, ty, val, body, nd);
                by crush
            }
            ExprNode::MData(inner) => {
                expr_acyclic_mdata(lvls, nodes, id, inner);
                has_denote_go_mdata_inv(fuel - 1, nodes, id, inner);
                inst_lvl_val_go_sound(fuel - 1, names, lvls, lvl_hp, nodes, meta, inner as Nat, ls);
                inst_lvl_step_mdata(fuel - 1, names, lvls, nodes, meta, id, ls, inner);
                by crush
            }
        }
    } else {
        expr_meta_lvl_hp_canon(lvls, lvl_hp, nodes, meta, id);
        bool_eq_false_of_canon_not_true(meta.index_at(id).has_lvl_param);
        has_lvl_param_false_go(fuel, names, lvls, lvl_hp, nodes, meta, id);
        inst_lvl_step_fast(fuel - 1, names, lvls, nodes, meta, id, ls);
        by crush
    }
}

pub law inst_level_params_spec_some(
    names: Seq<NameNode>,
    lvls: Seq<LevelNode>,
    nodes: Seq<ExprNode>,
    meta: Seq<ExprMeta>,
    id: Nat,
    ls: Seq<VLevel>,
)
    requires id < nodes.len()
        && id < meta.len()
        && has_denote_go(id + 1, nodes, id) == 1
    ensures inst_level_params_spec(names, lvls, nodes, meta, id, ls)
        == Option::Some(inst_lvl_val_go(id + 1, names, lvls, nodes, meta, id, ls))
    by crush([inst_level_params_spec]);

/// Arena-level soundness of `ExprArena::inst_level_params` against `VExpr::instL`.
pub law inst_level_params_sound(
    names: NameArena,
    lvls: LevelArena,
    arena: ExprArena,
    id: Nat,
    e: VExpr,
    ls: Seq<VLevel>,
)
    requires expr_arena_wf(names, lvls, arena)
        && id < arena.nodes.view().len()
        && denote_expr(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id) == Option::Some(e)
    ensures inst_level_params_spec(
            names.nodes.view(),
            lvls.nodes.view(),
            arena.nodes.view(),
            arena.meta.view(),
            id,
            ls,
        )
        == Option::Some(e.instL(ls))
{
    expr_arena_wf_dag(names, lvls, arena);
    expr_dag_wf_parts(lvls.nodes.view(), lvls.has_param.view(), arena.nodes.view(), arena.meta.view());
    expr_nat_lt_rw_r(id, arena.nodes.view().len(), arena.meta.view().len());
    denote_expr_some_inv(names.nodes.view(), lvls.nodes.view(), arena.nodes.view(), id, e);
    inst_lvl_val_go_sound(
        id + 1,
        names.nodes.view(),
        lvls.nodes.view(),
        lvls.has_param.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        ls,
    );
    inst_level_params_spec_some(
        names.nodes.view(),
        lvls.nodes.view(),
        arena.nodes.view(),
        arena.meta.view(),
        id,
        ls,
    );
    by crush
}

/// `denote_name` distinguishes `Quot.sound` from `Classical.choice`:
/// `[Anon, Str(0, "Quot"), Str(1, "sound")]` denotes to `quot_sound_name()`, differs from
/// `[Anon, Str(0, "Classical"), Str(1, "choice")]`, and `Classical.choice` is rejected by `AllowedAxiomName`.
pub law denote_name_distinguishes_quot_sound_from_choice()
    ensures denote_name(
            Seq::cons(
                NameNode::Anon,
                Seq::cons(
                    NameNode::Str(0u32, String::from_str("Quot")),
                    Seq::singleton(NameNode::Str(1u32, String::from_str("sound"))),
                ),
            ),
            2,
        ) == quot_sound_name()
        && denote_name(
            Seq::cons(
                NameNode::Anon,
                Seq::cons(
                    NameNode::Str(0u32, String::from_str("Quot")),
                    Seq::singleton(NameNode::Str(1u32, String::from_str("sound"))),
                ),
            ),
            2,
        ) != denote_name(
            Seq::cons(
                NameNode::Anon,
                Seq::cons(
                    NameNode::Str(0u32, String::from_str("Classical")),
                    Seq::singleton(NameNode::Str(1u32, String::from_str("choice"))),
                ),
            ),
            2,
        )
        && !AllowedAxiomName(
            denote_name(
                Seq::cons(
                    NameNode::Anon,
                    Seq::cons(
                        NameNode::Str(0u32, String::from_str("Classical")),
                        Seq::singleton(NameNode::Str(1u32, String::from_str("choice"))),
                    ),
                ),
                2,
            ),
        )
    by crush([
        denote_name, denote_name_go,
        AllowedAxiomName, propext_name, quot_sound_name,
    ]);
