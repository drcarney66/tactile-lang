//! Genuine HIR-to-CIC Specification & Law Elaborator (`compiler/model/spec_elab.tl`).
//!
//! Lowers `HirItemKind::{Enum, Struct, Fn, Const, Law}` declarations into genuine Lean 4
//! `InductiveBlock`, `Def`, and `Thm` declarations in `lean4export 3.1.0` NDJSON and constructs
//! real CIC proof terms accepted by all 3 CIC kernels (`stage3/tlc --kernel-check`,
//! `build/bin/tl_replay`, and `nanoda_bin`) under strict `{propext, Quot.sound}` only.
//!
//! Architecture & Soundness Guarantees:
//! - **Zero placeholders / zero silent fallbacks**: every `law` elaborates its EXACT mathematical
//!   proposition `forall (p1 : T1) ... (pn : Tn), req_1 -> ... -> req_k -> (ens_1 /\ ... /\ ens_m)`
//!   and MUST produce a real CIC proof term for that exact type; otherwise `elaborate_item_law`
//!   returns `Result::Err(SpecElabErr::ProofFailed { .. })`.
//! - **Zero custom axioms / zero `sorry`**: all foundational `Nat`/`Iff`/`Eq` helper theorems are
//!   proved directly from `init_closure.ndjson` (`{propext, Quot.sound}` only).
//! - **Zero hardcoded law/module/file names**: all inductive lowering, structural recursion
//!   elaboration, and proof-term synthesis operate generically over `HirArena` structure.
//! - **Locally-nameless term construction**: all binder telescopes (`InductiveBlock` types,
//!   constructors, recursors, reduction rules, recursive definitions, and proof terms) are built
//!   using fresh `FVarId` handles and closed via `term::debruijn::close_binder`, guaranteeing exact
//!   parity with Lean 4's kernel derive-and-compare recursor rules.

use compiler::model::model_proofs::ModelProofs;
use compiler::model::proof_diag::{ProofDiag, push_dec};
use door::types::Digest;
use export::ndjson::{
    CtorSpec, DeclPayload, DefHints, ExportErr, InductTypeSpec, NdjsonExporter, RecRuleSpec,
    RecSpec,
};
use compiler::model::spec_lit::big_lit_le;
use lang::bool::bool;
use lang::char::char;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i64, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use term::arena::{BinderInfo, FVarId, LevelId, LevelRange, NatLitData, TermArena, TermId, TermNode};
use term::build::Build;
use term::debruijn::{close_binder, instantiate1, instantiate_levels, open_binder};
use term::names::{Name, NameId};

// ---- Errors, Declaration IR, and Elaboration Report -------------------------------------------------

/// Failure returned when HIR-to-CIC specification lowering or genuine proof synthesis cannot
/// discharge a declaration soundly.
pub enum SpecElabErr {
    /// Encountered an HIR type that cannot be lowered into CIC.
    UnsupportedType(String),
    /// Encountered an HIR expression or pattern that cannot be lowered into CIC.
    UnsupportedExpr(String),
    /// Encountered a `law` signature or clause shape that cannot be lowered.
    UnsupportedLaw {
        law_name: String,
        detail: String,
    },
    /// Soundness refusal: no genuine CIC proof term could be constructed for the law's exact type.
    ProofFailed {
        law_name: String,
        detail: String,
        /// Extra lines for the person reading: source lines, goals, dropped lemma calls.
        notes: String,
    },
    /// A partial operator in a specification whose definedness could not be proved.
    Obligation(String),
    /// Cyclic item dependency prevented topological elaboration.
    CyclicItem(String),
    /// Underlying `NdjsonExporter` error.
    Export(ExportErr),
}

impl Drop for SpecElabErr {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            SpecElabErr::UnsupportedType(s)
            | SpecElabErr::UnsupportedExpr(s)
            | SpecElabErr::Obligation(s)
            | SpecElabErr::CyclicItem(s) => {
                let _ = s;
            }
            SpecElabErr::UnsupportedLaw { law_name, detail } => {
                let _ = (law_name, detail);
            }
            SpecElabErr::ProofFailed { law_name, detail, notes } => {
                let _ = (law_name, detail, notes);
            }
            SpecElabErr::Export(e) => {
                let _ = e;
            }
        }
    }
}

impl SpecElabErr {
    /// The lines that go with `message`: empty, or each ending in a newline.
    pub fn notes(&self) -> String with Alloc {
        match self {
            SpecElabErr::ProofFailed { notes, .. } => notes.clone(),
            _ => String::new(),
        }
    }

    /// Formats a human-readable diagnostic summary of `self`.
    pub fn message(&self) -> String with Alloc {
        match self {
            SpecElabErr::UnsupportedType(s) => {
                let mut out = String::from_str("unsupported type: ");
                out.push_str(s.as_str());
                out
            }
            SpecElabErr::UnsupportedExpr(s) => {
                let mut out = String::from_str("unsupported expr: ");
                out.push_str(s.as_str());
                out
            }
            SpecElabErr::UnsupportedLaw { law_name, detail } => {
                let mut out = String::from_str("unsupported law `");
                out.push_str(law_name.as_str());
                out.push_str("`: ");
                out.push_str(detail.as_str());
                out
            }
            SpecElabErr::ProofFailed { law_name, detail, notes: _ } => {
                let mut out = String::from_str("proof failed for law `");
                out.push_str(law_name.as_str());
                out.push_str("`: ");
                out.push_str(detail.as_str());
                out
            }
            SpecElabErr::Obligation(s) => {
                let mut out = String::from_str("unproved specification obligation: ");
                out.push_str(s.as_str());
                out
            }
            SpecElabErr::CyclicItem(s) => {
                let mut out = String::from_str("cyclic item dependency: ");
                out.push_str(s.as_str());
                out
            }
            SpecElabErr::Export(_) => String::from_str("NDJSON export error"),
        }
    }
}

/// Arena-indexed recursor reduction rule inside a `SpecRec`.
pub struct SpecRecRule {
    pub ctor: NameId,
    pub nfields: u32,
    pub rhs: TermId,
}

impl Copy for SpecRecRule {
    open(pub) fn copy(&self) -> (r: SpecRecRule)
        ensures r == *self
    {
        SpecRecRule { ctor: self.ctor.copy(), nfields: self.nfields, rhs: self.rhs.copy() }
    }
}

impl Clone for SpecRecRule {
    open(pub) fn clone(&self) -> (c: SpecRecRule)
        ensures c == *self
    {
        self.copy()
    }
}

/// Arena-indexed inductive type entry inside `SpecDecl::InductiveBlock`.
pub struct SpecInductType {
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: TermId,
    pub num_params: u32,
    pub num_indices: u32,
    pub all: Vec<NameId>,
    pub ctors: Vec<NameId>,
    pub num_nested: u32,
    pub is_rec: bool,
    pub is_reflexive: bool,
}

impl Drop for SpecInductType {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecInductType {
            name: _,
            level_params,
            ty: _,
            num_params: _,
            num_indices: _,
            all,
            ctors,
            num_nested: _,
            is_rec: _,
            is_reflexive: _,
        } = self;
        let _ = (level_params, all, ctors);
    }
}

/// Arena-indexed constructor entry inside `SpecDecl::InductiveBlock`.
pub struct SpecCtor {
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: TermId,
    pub induct: NameId,
    pub cidx: u32,
    pub num_params: u32,
    pub num_fields: u32,
}

impl Drop for SpecCtor {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecCtor {
            name: _,
            level_params,
            ty: _,
            induct: _,
            cidx: _,
            num_params: _,
            num_fields: _,
        } = self;
        let _ = level_params;
    }
}

/// Arena-indexed recursor entry inside `SpecDecl::InductiveBlock`.
pub struct SpecRec {
    pub name: NameId,
    pub level_params: Vec<NameId>,
    pub ty: TermId,
    pub all: Vec<NameId>,
    pub num_params: u32,
    pub num_indices: u32,
    pub num_motives: u32,
    pub num_minors: u32,
    pub rules: Vec<SpecRecRule>,
    pub k: bool,
}

impl Drop for SpecRec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecRec {
            name: _,
            level_params,
            ty: _,
            all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } = self;
        let _ = (level_params, all, rules);
    }
}

/// Single elaborated Lean 4 kernel declaration stored in topological order in `SpecElabCtx.decls`.
pub enum SpecDecl {
    /// Safe mutual/single inductive block (`types`, `ctors`, `recs`).
    InductiveBlock {
        primary_name: NameId,
        types: Vec<SpecInductType>,
        ctors: Vec<SpecCtor>,
        recs: Vec<SpecRec>,
    },
    /// Safe definition (`DefHints::Abbrev` for non-recursive `open ghost fn`, `Regular(h)` for recursive).
    Def {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        val: TermId,
        hints: DefHints,
    },
    /// Safe theorem (proved strictly from `init_closure.ndjson` + earlier unit decls).
    Thm {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        val: TermId,
    },
}

impl Drop for SpecDecl {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            SpecDecl::InductiveBlock { primary_name: _, types, ctors, recs } => {
                let _ = (types, ctors, recs);
            }
            SpecDecl::Def { name: _, level_params, ty: _, val: _, hints: _ } => {
                let _ = level_params;
            }
            SpecDecl::Thm { name: _, level_params, ty: _, val: _ } => {
                let _ = level_params;
            }
        }
    }
}

/// Summary report produced by elaborating an `HirArena` unit.
pub struct SpecElabReport {
    pub inductives_emitted: usize,
    pub defs_emitted: usize,
    pub helper_thms_emitted: usize,
    pub laws_proved: usize,
    pub decl_names: Vec<Name>,
}

impl Drop for SpecElabReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecElabReport {
            inductives_emitted: _,
            defs_emitted: _,
            helper_thms_emitted: _,
            laws_proved: _,
            decl_names,
        } = self;
        let _ = decl_names;
    }
}

impl SpecElabReport {
    pub fn new() -> SpecElabReport {
        SpecElabReport {
            inductives_emitted: 0usize,
            defs_emitted: 0usize,
            helper_thms_emitted: 0usize,
            laws_proved: 0usize,
            decl_names: Vec::new(),
        }
    }
}

// ---- Internal Metadata Tables -----------------------------------------------------------------------

pub(crate) struct CtorFieldMeta {
    pub(crate) name: NameId,
    pub(crate) ty: TermId,
    pub(crate) is_rec: bool,
}

impl Copy for CtorFieldMeta {
    open(pub) fn copy(&self) -> (r: CtorFieldMeta)
        ensures r == *self
    {
        CtorFieldMeta { name: self.name.copy(), ty: self.ty.copy(), is_rec: self.is_rec }
    }
}

impl Clone for CtorFieldMeta {
    open(pub) fn clone(&self) -> (c: CtorFieldMeta)
        ensures c == *self
    {
        self.copy()
    }
}

pub(crate) struct CtorMeta {
    pub(crate) hir_variant: Option<u32>,
    pub(crate) short_name: String,
    pub(crate) cic_name: NameId,
    pub(crate) cidx: u32,
    pub(crate) fields: Vec<CtorFieldMeta>,
    pub(crate) field_names: Vec<String>,
}

impl Drop for CtorMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CtorMeta {
            hir_variant: _,
            short_name,
            cic_name: _,
            cidx: _,
            fields,
            field_names,
        } = self;
        let _ = (short_name, fields, field_names);
    }
}

pub(crate) struct InductMeta {
    pub(crate) cic_name: NameId,
    pub(crate) rec_name: NameId,
    pub(crate) num_params: u32,
    pub(crate) is_struct: bool,
    pub(crate) is_rec: bool,
    pub(crate) ctors: Vec<CtorMeta>,
}

impl Drop for InductMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let InductMeta {
            cic_name: _,
            rec_name: _,
            num_params: _,
            is_struct: _,
            is_rec: _,
            ctors,
        } = self;
        let _ = ctors;
    }
}

/// A constructor field that mentions no type of its block.
const NOT_REC: usize = 4294967295usize;

/// One declared type of a block given to `emit_nested_block`.
pub(crate) struct BlockMember {
    pub(crate) key_id: u32,
    pub(crate) ind_name: NameId,
    /// The type applied to the block's parameters.
    pub(crate) applied: TermId,
    pub(crate) is_struct: bool,
    pub(crate) ctors: Vec<CtorMeta>,
}

impl Drop for BlockMember {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let BlockMember { key_id: _, ind_name: _, applied: _, is_struct: _, ctors } = self;
        let _ = ctors;
    }
}

/// A field `forall x_1 .. x_depth, T` of the expanded block; `target` is `T`'s place in it.
struct NestField {
    ty: TermId,
    target: usize,
    depth: usize,
}

/// A constructor of the expanded block; `head` is it applied to its type's parameters.
struct NestCtor {
    name: NameId,
    head: TermId,
    owner: usize,
    fields: Vec<NestField>,
}

impl Drop for NestCtor {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let NestCtor { name: _, head: _, owner: _, fields } = self;
        let _ = fields;
    }
}

/// `Int.tdiv` / `tmod` / `ediv` / `emod` (`emod` when no flag is set) on `(negative, magnitude)`
/// operands, by Lean's definitions; a zero divisor gives `0` for the quotient, the dividend else.
fn ground_int_div(tdiv: bool, tmod: bool, ediv: bool, an: bool, am: u64, bn: bool, bm: u64) -> Option<(bool, u64)> {
    let q = if bm == 0u64 { 0u64 } else { am / bm };
    let r = if bm == 0u64 { am } else { am % bm };
    if tdiv {
        return Option::Some((an != bn, q));
    }
    if tmod {
        return Option::Some((an, r));
    }
    // Euclidean: the remainder is non-negative.
    let up = an && r != 0u64;
    if ediv {
        if bm == 0u64 || !up {
            return Option::Some((an != bn, q));
        }
        if q == 0xffff_ffff_ffff_ffffu64 {
            return Option::None;
        }
        return Option::Some((!bn, q + 1u64));
    }
    if !up {
        return Option::Some((false, r));
    }
    if bm == 0u64 {
        return Option::Some((true, am));
    }
    Option::Some((false, bm - r))
}

fn copy_names(xs: &[NameId]) -> Vec<NameId> with Alloc {
    let mut out = Vec::<NameId>::with_capacity(xs.len());
    for i in 0usize..xs.len() { out.push(xs[i]); }
    out
}

pub(crate) struct DefMeta {
    pub(crate) cic_name: NameId,
    pub(crate) param_tys: Vec<TermId>,
    pub(crate) ret_ty: TermId,
    pub(crate) ty: TermId,
    pub(crate) val: TermId,
    pub(crate) is_rec: bool,
}

impl Drop for DefMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let DefMeta { cic_name: _, param_tys, ret_ty: _, ty: _, val: _, is_rec: _ } = self;
        let _ = param_tys;
    }
}

pub(crate) struct LawMeta {
    pub(crate) cic_name: NameId,
    pub(crate) prop_ty: TermId,
    pub(crate) param_count: usize,
    pub(crate) req_count: usize,
}

impl Copy for LawMeta {
    open(pub) fn copy(&self) -> (r: LawMeta)
        ensures r == *self
    {
        LawMeta {
            cic_name: self.cic_name.copy(),
            prop_ty: self.prop_ty.copy(),
            param_count: self.param_count,
            req_count: self.req_count,
        }
    }
}

impl Clone for LawMeta {
    open(pub) fn clone(&self) -> (c: LawMeta)
        ensures c == *self
    {
        self.copy()
    }
}

pub(crate) struct RecRuleEval {
    pub(crate) rec_name: NameId,
    pub(crate) ctor_name: NameId,
    pub(crate) num_params: u32,
    pub(crate) num_minors: u32,
    pub(crate) nfields: u32,
    pub(crate) rhs: TermId,
}

impl Copy for RecRuleEval {
    open(pub) fn copy(&self) -> (r: RecRuleEval)
        ensures r == *self
    {
        RecRuleEval {
            rec_name: self.rec_name.copy(),
            ctor_name: self.ctor_name.copy(),
            num_params: self.num_params,
            num_minors: self.num_minors,
            nfields: self.nfields,
            rhs: self.rhs.copy(),
        }
    }
}

impl Clone for RecRuleEval {
    open(pub) fn clone(&self) -> (c: RecRuleEval)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Pinned `init_closure.ndjson` Constant Cache ----------------------------------------------------

pub(crate) struct BaseConsts {
    pub(crate) lvl_zero: LevelId,
    pub(crate) lvl_one: LevelId,
    pub(crate) lvl_two: LevelId,
    pub(crate) prop_ty: TermId,
    pub(crate) type0_ty: TermId,
    pub(crate) nat_ty: TermId,
    pub(crate) int_ty: TermId,
    pub(crate) bool_ty: TermId,
    pub(crate) char_ty: TermId,
    pub(crate) string_ty: TermId,
    pub(crate) unit_ty: TermId,
    pub(crate) unit_val: TermId,
    pub(crate) bool_false: TermId,
    pub(crate) bool_true: TermId,
    pub(crate) bool_and: TermId,
    pub(crate) bool_or: TermId,
    pub(crate) bool_not: TermId,
    pub(crate) bool_rec_0: TermId,
    pub(crate) bool_rec_1: TermId,
    pub(crate) bool_dec_eq: TermId,
    pub(crate) bool_ne_true_of_eq_false: TermId,
    pub(crate) true_ty: TermId,
    pub(crate) true_intro: TermId,
    pub(crate) false_ty: TermId,
    pub(crate) false_elim_0: TermId,
    pub(crate) false_elim_1: TermId,
    pub(crate) not_c: TermId,
    pub(crate) and_c: TermId,
    pub(crate) and_intro: TermId,
    pub(crate) and_left: TermId,
    pub(crate) and_right: TermId,
    pub(crate) or_c: TermId,
    pub(crate) or_inl: TermId,
    pub(crate) or_inr: TermId,
    pub(crate) or_elim: TermId,
    pub(crate) iff_c: TermId,
    pub(crate) iff_intro: TermId,
    pub(crate) iff_rec_0: TermId,
    pub(crate) propext: TermId,
    pub(crate) absurd_0: TermId,
    pub(crate) eq_1: TermId,
    pub(crate) eq_0: TermId,
    pub(crate) eq_refl_1: TermId,
    pub(crate) eq_refl_0: TermId,
    pub(crate) eq_symm_1: TermId,
    pub(crate) eq_trans_1: TermId,
    pub(crate) eq_ndrec_0_1: TermId,
    pub(crate) ne_1: TermId,
    pub(crate) congr_arg_1_1: TermId,
    pub(crate) congr_1_1: TermId,
    pub(crate) exists_1: TermId,
    pub(crate) exists_intro_1: TermId,
    pub(crate) exists_rec_1: TermId,
    pub(crate) decidable_c: TermId,
    pub(crate) decidable_intro: TermId,
    pub(crate) bool_reflects: TermId,
    pub(crate) decidable_is_false: TermId,
    pub(crate) decidable_is_true: TermId,
    pub(crate) decidable_decide: TermId,
    pub(crate) decidable_by_cases_0: TermId,
    pub(crate) decidable_by_cases_1: TermId,
    pub(crate) decidable_rec_0: TermId,
    pub(crate) dite_1: TermId,
    pub(crate) inst_dec_and: TermId,
    pub(crate) inst_dec_or: TermId,
    pub(crate) inst_dec_true: TermId,
    pub(crate) inst_dec_false: TermId,
    pub(crate) ite_1: TermId,
    pub(crate) ite_eq_left_1: TermId,
    pub(crate) ite_eq_right_1: TermId,
    pub(crate) nat_zero: TermId,
    pub(crate) nat_succ: TermId,
    pub(crate) nat_rec_0: TermId,
    pub(crate) nat_rec_1: TermId,
    pub(crate) nat_add: TermId,
    pub(crate) nat_sub: TermId,
    pub(crate) nat_mul: TermId,
    pub(crate) nat_div: TermId,
    pub(crate) nat_mod: TermId,
    pub(crate) nat_pow: TermId,
    pub(crate) nat_pred: TermId,
    pub(crate) nat_le: TermId,
    pub(crate) nat_lt: TermId,
    pub(crate) nat_ble: TermId,
    pub(crate) nat_beq: TermId,
    pub(crate) nat_dec_eq: TermId,
    pub(crate) nat_dec_le: TermId,
    pub(crate) nat_dec_lt: TermId,
    pub(crate) nat_le_refl: TermId,
    pub(crate) nat_le_trans: TermId,
    pub(crate) nat_zero_le: TermId,
    pub(crate) nat_le_succ: TermId,
    pub(crate) nat_le_succ_of_le: TermId,
    pub(crate) nat_succ_le_succ: TermId,
    pub(crate) nat_le_of_succ_le: TermId,
    pub(crate) nat_le_of_succ_le_succ: TermId,
    pub(crate) nat_lt_irrefl: TermId,
    pub(crate) nat_lt_trans: TermId,
    pub(crate) nat_lt_of_le_of_lt: TermId,
    pub(crate) nat_lt_of_lt_of_le: TermId,
    pub(crate) nat_lt_succ_self: TermId,
    pub(crate) nat_lt_succ_of_le: TermId,
    pub(crate) nat_lt_of_succ_le: TermId,
    pub(crate) nat_lt_of_succ_lt_succ: TermId,
    pub(crate) nat_lt_or_ge: TermId,
    pub(crate) nat_lt_of_not_le: TermId,
    pub(crate) nat_lt_add_one: TermId,
    pub(crate) nat_zero_lt_succ: TermId,
    pub(crate) nat_not_succ_le_zero: TermId,
    pub(crate) nat_not_lt_zero: TermId,
    pub(crate) nat_sub_le: TermId,
    pub(crate) nat_div_le_self: TermId,
    pub(crate) nat_pred_le: TermId,
    pub(crate) nat_mod_lt: TermId,
    pub(crate) nat_le_add_right: TermId,
    pub(crate) nat_add_le_add_left: TermId,
    pub(crate) nat_add_lt_add_left: TermId,
    pub(crate) nat_add_pos_right: TermId,
    pub(crate) nat_mul_pos: TermId,
    pub(crate) nat_pow_pos: TermId,
    pub(crate) nat_zero_add: TermId,
    pub(crate) nat_add_comm: TermId,
    pub(crate) nat_add_assoc: TermId,
    pub(crate) nat_add_left_comm: TermId,
    pub(crate) nat_add_succ: TermId,
    pub(crate) nat_succ_add: TermId,
    pub(crate) nat_sub_add_cancel: TermId,
    pub(crate) nat_add_sub_of_le: TermId,
    pub(crate) nat_eq_or_lt_of_le: TermId,
    pub(crate) nat_le_of_ble_eq_true: TermId,
    pub(crate) nat_ble_eq_true_of_le: TermId,
    pub(crate) nat_add_le_of_le_sub: TermId,
    pub(crate) nat_zero_lt_of_ne_zero: TermId,
    pub(crate) nat_eq_of_beq_eq_true: TermId,
    pub(crate) nat_ne_of_beq_eq_false: TermId,
    pub(crate) nat_strong_rec_on_0: TermId,
    pub(crate) nat_div_eq_ite: TermId,
    pub(crate) nat_div_rec_fuel_lemma: TermId,
    pub(crate) nat_mod_core: TermId,
    pub(crate) nat_mod_core_go: TermId,
    pub(crate) nat_succ_sub_succ_eq_sub: TermId,
    pub(crate) nat_sub_lt: TermId,
    pub(crate) int_of_nat: TermId,
    pub(crate) int_neg_succ: TermId,
    pub(crate) int_neg: TermId,
    pub(crate) int_neg_of_nat: TermId,
    pub(crate) int_sub_nat_nat: TermId,
    pub(crate) int_nat_abs: TermId,
    pub(crate) int_rec_0: TermId,
    pub(crate) int_rec_1: TermId,
    pub(crate) list_0: TermId,
    pub(crate) list_nil_0: TermId,
    pub(crate) list_cons_0: TermId,
    pub(crate) list_append_0: TermId,
    pub(crate) list_rec_0_0: TermId,
    pub(crate) list_rec_1_0: TermId,
    pub(crate) nm_nat_add: NameId,
    pub(crate) nm_nat_sub: NameId,
    pub(crate) nm_nat_mul: NameId,
    pub(crate) nm_nat_div: NameId,
    pub(crate) nm_nat_mod: NameId,
    pub(crate) nm_nat_pow: NameId,
    pub(crate) nm_nat_succ: NameId,
    pub(crate) nm_nat_zero: NameId,
    pub(crate) nm_nat_le: NameId,
    pub(crate) nm_nat_lt: NameId,
    pub(crate) nm_nat_ble: NameId,
    pub(crate) nm_nat_beq: NameId,
    pub(crate) nm_nat_rec: NameId,
    pub(crate) nm_bool_and: NameId,
    pub(crate) nm_bool_or: NameId,
    pub(crate) nm_bool_not: NameId,
    pub(crate) nm_bool_true: NameId,
    pub(crate) nm_bool_false: NameId,
    pub(crate) nm_bool_rec: NameId,
    pub(crate) nm_eq: NameId,
    pub(crate) nm_and: NameId,
    pub(crate) nm_or: NameId,
    pub(crate) nm_iff: NameId,
    pub(crate) nm_not: NameId,
    pub(crate) nm_true: NameId,
    pub(crate) nm_false: NameId,
    pub(crate) nm_exists: NameId,
    pub(crate) nm_ite: NameId,
    pub(crate) nm_decidable_decide: NameId,
    pub(crate) nm_int_of_nat: NameId,
    pub(crate) nm_int_neg_succ: NameId,
    pub(crate) nm_int_neg: NameId,
    pub(crate) nm_int_neg_of_nat: NameId,
    pub(crate) nm_int_sub_nat_nat: NameId,
    pub(crate) nm_int_nat_abs: NameId,
    pub(crate) nm_int_tdiv: NameId,
    pub(crate) nm_int_tmod: NameId,
    pub(crate) nm_int_ediv: NameId,
    pub(crate) nm_int_emod: NameId,
    pub(crate) nm_int_rec: NameId,
    pub(crate) nm_list_nil: NameId,
    pub(crate) nm_list_cons: NameId,
    pub(crate) nm_list_append: NameId,
    pub(crate) nm_list_rec: NameId,
    pub(crate) nm_x: NameId,
    pub(crate) nm_y: NameId,
    pub(crate) nm_z: NameId,
    pub(crate) nm_a: NameId,
    pub(crate) nm_b: NameId,
    pub(crate) nm_c: NameId,
    pub(crate) nm_h: NameId,
    pub(crate) nm_t: NameId,
    pub(crate) nm_motive: NameId,
    pub(crate) nm_minor: NameId,
    pub(crate) nm_ih: NameId,
    pub(crate) nm_u: NameId,
    pub(crate) nm_u1: NameId,
    pub(crate) nm_v: NameId,
}

impl BaseConsts {
    fn build(arena: &mut TermArena) -> BaseConsts with Alloc {
        let lvl_zero = LevelId::ZERO;
        let lvl_one = arena.level_succ(lvl_zero);
        let lvl_two = arena.level_succ(lvl_one);
        let prop_ty = arena.sort(lvl_zero);
        let type0_ty = arena.sort(lvl_one);

        let nm_nat = arena.intern_name(&Name::str1("Nat"));
        let nm_int = arena.intern_name(&Name::str1("Int"));
        let nm_bool = arena.intern_name(&Name::str1("Bool"));
        let nm_char = arena.intern_name(&Name::str1("Char"));
        let nm_string = arena.intern_name(&Name::str1("String"));
        let nm_unit = arena.intern_name(&Name::str1("Unit"));
        let nm_unit_val = arena.intern_name(&Name::str2("Unit", "unit"));

        let nm_bool_false = arena.intern_name(&Name::str2("Bool", "false"));
        let nm_bool_true = arena.intern_name(&Name::str2("Bool", "true"));
        let nm_bool_and = arena.intern_name(&Name::str2("Bool", "and"));
        let nm_bool_or = arena.intern_name(&Name::str2("Bool", "or"));
        let nm_bool_not = arena.intern_name(&Name::str2("Bool", "not"));
        let nm_bool_rec = arena.intern_name(&Name::str2("Bool", "rec"));
        let nm_bool_dec_eq = arena.intern_name(&Name::str2("Bool", "decEq"));
        let nm_bool_ne_tf = arena.intern_name(&Name::str2("Bool", "ne_true_of_eq_false"));

        let nm_true = arena.intern_name(&Name::str1("True"));
        let nm_true_intro = arena.intern_name(&Name::str2("True", "intro"));
        let nm_false = arena.intern_name(&Name::str1("False"));
        let nm_false_elim = arena.intern_name(&Name::str2("False", "elim"));
        let nm_not = arena.intern_name(&Name::str1("Not"));
        let nm_and = arena.intern_name(&Name::str1("And"));
        let nm_and_intro = arena.intern_name(&Name::str2("And", "intro"));
        let nm_and_left = arena.intern_name(&Name::str2("And", "left"));
        let nm_and_right = arena.intern_name(&Name::str2("And", "right"));
        let nm_or = arena.intern_name(&Name::str1("Or"));
        let nm_or_inl = arena.intern_name(&Name::str2("Or", "inl"));
        let nm_or_inr = arena.intern_name(&Name::str2("Or", "inr"));
        let nm_or_elim = arena.intern_name(&Name::str2("Or", "elim"));
        let nm_iff = arena.intern_name(&Name::str1("Iff"));
        let nm_iff_intro = arena.intern_name(&Name::str2("Iff", "intro"));
        let nm_iff_rec = arena.intern_name(&Name::str2("Iff", "rec"));
        let nm_propext = arena.intern_name(&Name::str1("propext"));
        let nm_absurd = arena.intern_name(&Name::str1("absurd"));

        let nm_eq = arena.intern_name(&Name::str1("Eq"));
        let nm_eq_refl = arena.intern_name(&Name::str2("Eq", "refl"));
        let nm_eq_symm = arena.intern_name(&Name::str2("Eq", "symm"));
        let nm_eq_trans = arena.intern_name(&Name::str2("Eq", "trans"));
        let nm_eq_ndrec = arena.intern_name(&Name::str2("Eq", "ndrec"));
        let nm_ne = arena.intern_name(&Name::str1("Ne"));
        let nm_congr_arg = arena.intern_name(&Name::str1("congrArg"));
        let nm_congr = arena.intern_name(&Name::str1("congr"));

        let nm_exists = arena.intern_name(&Name::str1("Exists"));
        let nm_exists_intro = arena.intern_name(&Name::str2("Exists", "intro"));
        let nm_exists_rec = arena.intern_name(&Name::str2("Exists", "rec"));

        let nm_dec = arena.intern_name(&Name::str1("Decidable"));
        let nm_dec_intro = arena.intern_name(&Name::str2("Decidable", "intro"));
        let nm_bool_reflects = arena.intern_name(&Name::str2("Bool", "Reflects"));
        let nm_dec_is_f = arena.intern_name(&Name::str2("Decidable", "isFalse"));
        let nm_dec_is_t = arena.intern_name(&Name::str2("Decidable", "isTrue"));
        let nm_dec_decide = arena.intern_name(&Name::str2("Decidable", "decide"));
        let nm_dec_bc = arena.intern_name(&Name::str2("Decidable", "byCases"));
        let nm_dec_rec = arena.intern_name(&Name::str2("Decidable", "rec"));
        let nm_dite = arena.intern_name(&Name::str1("dite"));
        let nm_inst_da = arena.intern_name(&Name::str1("instDecidableAnd"));
        let nm_inst_do = arena.intern_name(&Name::str1("instDecidableOr"));
        let nm_inst_dt = arena.intern_name(&Name::str1("instDecidableTrue"));
        let nm_inst_df = arena.intern_name(&Name::str1("instDecidableFalse"));
        let nm_ite = arena.intern_name(&Name::str1("ite"));
        let nm_ite_l = arena.intern_name(&Name::str1("ite_eq_left"));
        let nm_ite_r = arena.intern_name(&Name::str1("ite_eq_right"));

        let nm_nat_zero = arena.intern_name(&Name::str2("Nat", "zero"));
        let nm_nat_succ = arena.intern_name(&Name::str2("Nat", "succ"));
        let nm_nat_rec = arena.intern_name(&Name::str2("Nat", "rec"));
        let nm_nat_add = arena.intern_name(&Name::str2("Nat", "add"));
        let nm_nat_sub = arena.intern_name(&Name::str2("Nat", "sub"));
        let nm_nat_mul = arena.intern_name(&Name::str2("Nat", "mul"));
        let nm_nat_div = arena.intern_name(&Name::str2("Nat", "div"));
        let nm_nat_mod = arena.intern_name(&Name::str2("Nat", "mod"));
        let nm_nat_pow = arena.intern_name(&Name::str2("Nat", "pow"));
        let nm_nat_pred = arena.intern_name(&Name::str2("Nat", "pred"));
        let nm_nat_le = arena.intern_name(&Name::str2("Nat", "le"));
        let nm_nat_lt = arena.intern_name(&Name::str2("Nat", "lt"));
        let nm_nat_ble = arena.intern_name(&Name::str2("Nat", "ble"));
        let nm_nat_beq = arena.intern_name(&Name::str2("Nat", "beq"));

        let nm_nat_dec_eq = arena.intern_name(&Name::str2("Nat", "decEq"));
        let nm_nat_dec_le = arena.intern_name(&Name::str2("Nat", "decLe"));
        let nm_nat_dec_lt = arena.intern_name(&Name::str2("Nat", "decLt"));
        let nm_le_refl = arena.intern_name(&Name::str2("Nat", "le_refl"));
        let nm_le_trans = arena.intern_name(&Name::str2("Nat", "le_trans"));
        let nm_zero_le = arena.intern_name(&Name::str2("Nat", "zero_le"));
        let nm_le_succ = arena.intern_name(&Name::str2("Nat", "le_succ"));
        let nm_le_succ_of = arena.intern_name(&Name::str2("Nat", "le_succ_of_le"));
        let nm_succ_le_succ = arena.intern_name(&Name::str2("Nat", "succ_le_succ"));
        let nm_le_of_succ = arena.intern_name(&Name::str2("Nat", "le_of_succ_le"));
        let nm_le_of_ss = arena.intern_name(&Name::str2("Nat", "le_of_succ_le_succ"));
        let nm_lt_irrefl = arena.intern_name(&Name::str2("Nat", "lt_irrefl"));
        let nm_lt_trans = arena.intern_name(&Name::str2("Nat", "lt_trans"));
        let nm_lt_le_lt = arena.intern_name(&Name::str2("Nat", "lt_of_le_of_lt"));
        let nm_lt_lt_le = arena.intern_name(&Name::str2("Nat", "lt_of_lt_of_le"));
        let nm_lt_ss = arena.intern_name(&Name::str2("Nat", "lt_succ_self"));
        let nm_lt_succ_of = arena.intern_name(&Name::str2("Nat", "lt_succ_of_le"));
        let nm_lt_of_succ = arena.intern_name(&Name::str2("Nat", "lt_of_succ_le"));
        let nm_lt_of_ss = arena.intern_name(&Name::str2("Nat", "lt_of_succ_lt_succ"));
        let nm_lt_or_ge = arena.intern_name(&Name::str2("Nat", "lt_or_ge"));
        let nm_lt_not_le = arena.intern_name(&Name::str2("Nat", "lt_of_not_le"));
        let nm_lt_add1 = arena.intern_name(&Name::str2("Nat", "lt_add_one"));
        let nm_z_lt_s = arena.intern_name(&Name::str2("Nat", "zero_lt_succ"));
        let nm_not_s_le_z = arena.intern_name(&Name::str2("Nat", "not_succ_le_zero"));
        let nm_not_lt_z = arena.intern_name(&Name::str2("Nat", "not_lt_zero"));
        let nm_sub_le = arena.intern_name(&Name::str2("Nat", "sub_le"));
        let nm_div_le = arena.intern_name(&Name::str2("Nat", "div_le_self"));
        let nm_pred_le = arena.intern_name(&Name::str2("Nat", "pred_le"));
        let nm_mod_lt = arena.intern_name(&Name::str2("Nat", "mod_lt"));
        let nm_le_add_r = arena.intern_name(&Name::str2("Nat", "le_add_right"));
        let nm_add_le_l = arena.intern_name(&Name::str2("Nat", "add_le_add_left"));
        let nm_add_lt_l = arena.intern_name(&Name::str2("Nat", "add_lt_add_left"));
        let nm_add_pos_r = arena.intern_name(&Name::str2("Nat", "add_pos_right"));
        let nm_mul_pos = arena.intern_name(&Name::str2("Nat", "mul_pos"));
        let nm_pow_pos = arena.intern_name(&Name::str2("Nat", "pow_pos"));
        let nm_zero_add = arena.intern_name(&Name::str2("Nat", "zero_add"));
        let nm_add_comm = arena.intern_name(&Name::str2("Nat", "add_comm"));
        let nm_add_assoc = arena.intern_name(&Name::str2("Nat", "add_assoc"));
        let nm_add_lcomm = arena.intern_name(&Name::str2("Nat", "add_left_comm"));
        let nm_add_succ = arena.intern_name(&Name::str2("Nat", "add_succ"));
        let nm_succ_add = arena.intern_name(&Name::str2("Nat", "succ_add"));
        let nm_sub_add_c = arena.intern_name(&Name::str2("Nat", "sub_add_cancel"));
        let nm_add_sub_le = arena.intern_name(&Name::str2("Nat", "add_sub_of_le"));
        let nm_eq_or_lt = arena.intern_name(&Name::str2("Nat", "eq_or_lt_of_le"));
        let nm_le_ble = arena.intern_name(&Name::str2("Nat", "le_of_ble_eq_true"));
        let nm_ble_le = arena.intern_name(&Name::str2("Nat", "ble_eq_true_of_le"));
        let nm_add_le_sub = arena.intern_name(&Name::str2("Nat", "add_le_of_le_sub"));
        let nm_zero_lt_ne = arena.intern_name(&Name::str2("Nat", "zero_lt_of_ne_zero"));
        let nm_eq_beq = arena.intern_name(&Name::str2("Nat", "eq_of_beq_eq_true"));
        let nm_ne_beq = arena.intern_name(&Name::str2("Nat", "ne_of_beq_eq_false"));
        let nm_strong_rec = arena.intern_name(&Name::str2("Nat", "strongRecOn"));
        let nm_div_eq_ite = arena.intern_name(&Name::str2("Nat", "div_eq_ite"));
        let nm_div_rec_fuel = arena.intern_name(&Name::str2("Nat", "div_rec_fuel_lemma"));
        let nm_mod_core = arena.intern_name(&Name::str2("Nat", "modCore"));
        let nm_mod_core_go = arena.name_str(nm_mod_core, "go");
        let nm_succ_sub_succ = arena.intern_name(&Name::str2("Nat", "succ_sub_succ_eq_sub"));
        let nm_sub_lt = arena.intern_name(&Name::str2("Nat", "sub_lt"));

        let nm_int_of_nat = arena.intern_name(&Name::str2("Int", "ofNat"));
        let nm_int_neg_succ = arena.intern_name(&Name::str2("Int", "negSucc"));
        let nm_int_neg = arena.intern_name(&Name::str2("Int", "neg"));
        let nm_int_neg_of_nat = arena.intern_name(&Name::str2("Int", "negOfNat"));
        let nm_int_sub_nat_nat = arena.intern_name(&Name::str2("Int", "subNatNat"));
        let nm_int_nat_abs = arena.intern_name(&Name::str2("Int", "natAbs"));
        let nm_int_tdiv = arena.intern_name(&Name::str2("Int", "tdiv"));
        let nm_int_tmod = arena.intern_name(&Name::str2("Int", "tmod"));
        let nm_int_ediv = arena.intern_name(&Name::str2("Int", "ediv"));
        let nm_int_emod = arena.intern_name(&Name::str2("Int", "emod"));
        let nm_int_rec = arena.intern_name(&Name::str2("Int", "rec"));

        let nm_list = arena.intern_name(&Name::str1("List"));
        let nm_list_nil = arena.intern_name(&Name::str2("List", "nil"));
        let nm_list_cons = arena.intern_name(&Name::str2("List", "cons"));
        let nm_list_append = arena.intern_name(&Name::str2("List", "append"));
        let nm_list_rec = arena.intern_name(&Name::str2("List", "rec"));

        let nm_x = arena.intern_name(&Name::str1("x"));
        let nm_y = arena.intern_name(&Name::str1("y"));
        let nm_z = arena.intern_name(&Name::str1("z"));
        let nm_a = arena.intern_name(&Name::str1("a"));
        let nm_b = arena.intern_name(&Name::str1("b"));
        let nm_c = arena.intern_name(&Name::str1("c"));
        let nm_h = arena.intern_name(&Name::str1("h"));
        let nm_t = arena.intern_name(&Name::str1("t"));
        let nm_motive = arena.intern_name(&Name::str1("motive"));
        let nm_minor = arena.intern_name(&Name::str1("minor"));
        let nm_ih = arena.intern_name(&Name::str1("ih"));
        let nm_u = arena.intern_name(&Name::str1("u"));
        let nm_u1 = arena.intern_name(&Name::str1("u_1"));
        let nm_v = arena.intern_name(&Name::str1("v"));

        let nat_ty = arena.const_term(nm_nat, &[]);
        let int_ty = arena.const_term(nm_int, &[]);
        let bool_ty = arena.const_term(nm_bool, &[]);
        let char_ty = arena.const_term(nm_char, &[]);
        let string_ty = arena.const_term(nm_string, &[]);
        let unit_ty = arena.const_term(nm_unit, &[]);
        let unit_val = arena.const_term(nm_unit_val, &[]);

        let bool_false = arena.const_term(nm_bool_false, &[]);
        let bool_true = arena.const_term(nm_bool_true, &[]);
        let bool_and = arena.const_term(nm_bool_and, &[]);
        let bool_or = arena.const_term(nm_bool_or, &[]);
        let bool_not = arena.const_term(nm_bool_not, &[]);
        let bool_rec_0 = arena.const_term(nm_bool_rec, &[lvl_zero]);
        let bool_rec_1 = arena.const_term(nm_bool_rec, &[lvl_one]);
        let bool_dec_eq = arena.const_term(nm_bool_dec_eq, &[]);
        let bool_ne_true_of_eq_false = arena.const_term(nm_bool_ne_tf, &[]);

        let true_ty = arena.const_term(nm_true, &[]);
        let true_intro = arena.const_term(nm_true_intro, &[]);
        let false_ty = arena.const_term(nm_false, &[]);
        let false_elim_0 = arena.const_term(nm_false_elim, &[lvl_zero]);
        let false_elim_1 = arena.const_term(nm_false_elim, &[lvl_one]);
        let not_c = arena.const_term(nm_not, &[]);
        let and_c = arena.const_term(nm_and, &[]);
        let and_intro = arena.const_term(nm_and_intro, &[]);
        let and_left = arena.const_term(nm_and_left, &[]);
        let and_right = arena.const_term(nm_and_right, &[]);
        let or_c = arena.const_term(nm_or, &[]);
        let or_inl = arena.const_term(nm_or_inl, &[]);
        let or_inr = arena.const_term(nm_or_inr, &[]);
        let or_elim = arena.const_term(nm_or_elim, &[]);
        let iff_c = arena.const_term(nm_iff, &[]);
        let iff_intro = arena.const_term(nm_iff_intro, &[]);
        let iff_rec_0 = arena.const_term(nm_iff_rec, &[lvl_zero]);
        let propext = arena.const_term(nm_propext, &[]);
        let absurd_0 = arena.const_term(nm_absurd, &[lvl_zero]);

        let eq_1 = arena.const_term(nm_eq, &[lvl_one]);
        let eq_0 = arena.const_term(nm_eq, &[lvl_zero]);
        let eq_refl_1 = arena.const_term(nm_eq_refl, &[lvl_one]);
        let eq_refl_0 = arena.const_term(nm_eq_refl, &[lvl_zero]);
        let eq_symm_1 = arena.const_term(nm_eq_symm, &[lvl_one]);
        let eq_trans_1 = arena.const_term(nm_eq_trans, &[lvl_one]);
        let eq_ndrec_0_1 = arena.const_term(nm_eq_ndrec, &[lvl_zero, lvl_one]);
        let ne_1 = arena.const_term(nm_ne, &[lvl_one]);
        let congr_arg_1_1 = arena.const_term(nm_congr_arg, &[lvl_one, lvl_one]);
        let congr_1_1 = arena.const_term(nm_congr, &[lvl_one, lvl_one]);

        let exists_1 = arena.const_term(nm_exists, &[lvl_one]);
        let exists_intro_1 = arena.const_term(nm_exists_intro, &[lvl_one]);
        let exists_rec_1 = arena.const_term(nm_exists_rec, &[lvl_one]);

        let decidable_c = arena.const_term(nm_dec, &[]);
        let decidable_intro = arena.const_term(nm_dec_intro, &[]);
        let bool_reflects = arena.const_term(nm_bool_reflects, &[]);
        let decidable_is_false = arena.const_term(nm_dec_is_f, &[]);
        let decidable_is_true = arena.const_term(nm_dec_is_t, &[]);
        let decidable_decide = arena.const_term(nm_dec_decide, &[]);
        let decidable_by_cases_0 = arena.const_term(nm_dec_bc, &[lvl_zero]);
        let decidable_by_cases_1 = arena.const_term(nm_dec_bc, &[lvl_one]);
        let decidable_rec_0 = arena.const_term(nm_dec_rec, &[lvl_zero]);
        let dite_1 = arena.const_term(nm_dite, &[lvl_one]);
        let inst_dec_and = arena.const_term(nm_inst_da, &[]);
        let inst_dec_or = arena.const_term(nm_inst_do, &[]);
        let inst_dec_true = arena.const_term(nm_inst_dt, &[]);
        let inst_dec_false = arena.const_term(nm_inst_df, &[]);
        let ite_1 = arena.const_term(nm_ite, &[lvl_one]);
        let ite_eq_left_1 = arena.const_term(nm_ite_l, &[lvl_one]);
        let ite_eq_right_1 = arena.const_term(nm_ite_r, &[lvl_one]);

        let nat_zero = arena.const_term(nm_nat_zero, &[]);
        let nat_succ = arena.const_term(nm_nat_succ, &[]);
        let nat_rec_0 = arena.const_term(nm_nat_rec, &[lvl_zero]);
        let nat_rec_1 = arena.const_term(nm_nat_rec, &[lvl_one]);
        let nat_add = arena.const_term(nm_nat_add, &[]);
        let nat_sub = arena.const_term(nm_nat_sub, &[]);
        let nat_mul = arena.const_term(nm_nat_mul, &[]);
        let nat_div = arena.const_term(nm_nat_div, &[]);
        let nat_mod = arena.const_term(nm_nat_mod, &[]);
        let nat_pow = arena.const_term(nm_nat_pow, &[]);
        let nat_pred = arena.const_term(nm_nat_pred, &[]);
        let nat_le = arena.const_term(nm_nat_le, &[]);
        let nat_lt = arena.const_term(nm_nat_lt, &[]);
        let nat_ble = arena.const_term(nm_nat_ble, &[]);
        let nat_beq = arena.const_term(nm_nat_beq, &[]);

        let nat_dec_eq = arena.const_term(nm_nat_dec_eq, &[]);
        let nat_dec_le = arena.const_term(nm_nat_dec_le, &[]);
        let nat_dec_lt = arena.const_term(nm_nat_dec_lt, &[]);
        let nat_le_refl = arena.const_term(nm_le_refl, &[]);
        let nat_le_trans = arena.const_term(nm_le_trans, &[]);
        let nat_zero_le = arena.const_term(nm_zero_le, &[]);
        let nat_le_succ = arena.const_term(nm_le_succ, &[]);
        let nat_le_succ_of_le = arena.const_term(nm_le_succ_of, &[]);
        let nat_succ_le_succ = arena.const_term(nm_succ_le_succ, &[]);
        let nat_le_of_succ_le = arena.const_term(nm_le_of_succ, &[]);
        let nat_le_of_succ_le_succ = arena.const_term(nm_le_of_ss, &[]);
        let nat_lt_irrefl = arena.const_term(nm_lt_irrefl, &[]);
        let nat_lt_trans = arena.const_term(nm_lt_trans, &[]);
        let nat_lt_of_le_of_lt = arena.const_term(nm_lt_le_lt, &[]);
        let nat_lt_of_lt_of_le = arena.const_term(nm_lt_lt_le, &[]);
        let nat_lt_succ_self = arena.const_term(nm_lt_ss, &[]);
        let nat_lt_succ_of_le = arena.const_term(nm_lt_succ_of, &[]);
        let nat_lt_of_succ_le = arena.const_term(nm_lt_of_succ, &[]);
        let nat_lt_of_succ_lt_succ = arena.const_term(nm_lt_of_ss, &[]);
        let nat_lt_or_ge = arena.const_term(nm_lt_or_ge, &[]);
        let nat_lt_of_not_le = arena.const_term(nm_lt_not_le, &[]);
        let nat_lt_add_one = arena.const_term(nm_lt_add1, &[]);
        let nat_zero_lt_succ = arena.const_term(nm_z_lt_s, &[]);
        let nat_not_succ_le_zero = arena.const_term(nm_not_s_le_z, &[]);
        let nat_not_lt_zero = arena.const_term(nm_not_lt_z, &[]);
        let nat_sub_le = arena.const_term(nm_sub_le, &[]);
        let nat_div_le_self = arena.const_term(nm_div_le, &[]);
        let nat_pred_le = arena.const_term(nm_pred_le, &[]);
        let nat_mod_lt = arena.const_term(nm_mod_lt, &[]);
        let nat_le_add_right = arena.const_term(nm_le_add_r, &[]);
        let nat_add_le_add_left = arena.const_term(nm_add_le_l, &[]);
        let nat_add_lt_add_left = arena.const_term(nm_add_lt_l, &[]);
        let nat_add_pos_right = arena.const_term(nm_add_pos_r, &[]);
        let nat_mul_pos = arena.const_term(nm_mul_pos, &[]);
        let nat_pow_pos = arena.const_term(nm_pow_pos, &[]);
        let nat_zero_add = arena.const_term(nm_zero_add, &[]);
        let nat_add_comm = arena.const_term(nm_add_comm, &[]);
        let nat_add_assoc = arena.const_term(nm_add_assoc, &[]);
        let nat_add_left_comm = arena.const_term(nm_add_lcomm, &[]);
        let nat_add_succ = arena.const_term(nm_add_succ, &[]);
        let nat_succ_add = arena.const_term(nm_succ_add, &[]);
        let nat_sub_add_cancel = arena.const_term(nm_sub_add_c, &[]);
        let nat_add_sub_of_le = arena.const_term(nm_add_sub_le, &[]);
        let nat_eq_or_lt_of_le = arena.const_term(nm_eq_or_lt, &[]);
        let nat_le_of_ble_eq_true = arena.const_term(nm_le_ble, &[]);
        let nat_ble_eq_true_of_le = arena.const_term(nm_ble_le, &[]);
        let nat_add_le_of_le_sub = arena.const_term(nm_add_le_sub, &[]);
        let nat_zero_lt_of_ne_zero = arena.const_term(nm_zero_lt_ne, &[]);
        let nat_eq_of_beq_eq_true = arena.const_term(nm_eq_beq, &[]);
        let nat_ne_of_beq_eq_false = arena.const_term(nm_ne_beq, &[]);
        let nat_strong_rec_on_0 = arena.const_term(nm_strong_rec, &[lvl_zero]);
        let nat_div_eq_ite = arena.const_term(nm_div_eq_ite, &[]);
        let nat_div_rec_fuel_lemma = arena.const_term(nm_div_rec_fuel, &[]);
        let nat_mod_core = arena.const_term(nm_mod_core, &[]);
        let nat_mod_core_go = arena.const_term(nm_mod_core_go, &[]);
        let nat_succ_sub_succ_eq_sub = arena.const_term(nm_succ_sub_succ, &[]);
        let nat_sub_lt = arena.const_term(nm_sub_lt, &[]);

        let int_of_nat = arena.const_term(nm_int_of_nat, &[]);
        let int_neg_succ = arena.const_term(nm_int_neg_succ, &[]);
        let int_neg = arena.const_term(nm_int_neg, &[]);
        let int_neg_of_nat = arena.const_term(nm_int_neg_of_nat, &[]);
        let int_sub_nat_nat = arena.const_term(nm_int_sub_nat_nat, &[]);
        let int_nat_abs = arena.const_term(nm_int_nat_abs, &[]);
        let int_rec_0 = arena.const_term(nm_int_rec, &[lvl_zero]);
        let int_rec_1 = arena.const_term(nm_int_rec, &[lvl_one]);

        let list_0 = arena.const_term(nm_list, &[lvl_zero]);
        let list_nil_0 = arena.const_term(nm_list_nil, &[lvl_zero]);
        let list_cons_0 = arena.const_term(nm_list_cons, &[lvl_zero]);
        let list_append_0 = arena.const_term(nm_list_append, &[lvl_zero]);
        let list_rec_0_0 = arena.const_term(nm_list_rec, &[lvl_zero, lvl_zero]);
        let list_rec_1_0 = arena.const_term(nm_list_rec, &[lvl_one, lvl_zero]);

        BaseConsts {
            lvl_zero,
            lvl_one,
            lvl_two,
            prop_ty,
            type0_ty,
            nat_ty,
            int_ty,
            bool_ty,
            char_ty,
            string_ty,
            unit_ty,
            unit_val,
            bool_false,
            bool_true,
            bool_and,
            bool_or,
            bool_not,
            bool_rec_0,
            bool_rec_1,
            bool_dec_eq,
            bool_ne_true_of_eq_false,
            true_ty,
            true_intro,
            false_ty,
            false_elim_0,
            false_elim_1,
            not_c,
            and_c,
            and_intro,
            and_left,
            and_right,
            or_c,
            or_inl,
            or_inr,
            or_elim,
            iff_c,
            iff_intro,
            iff_rec_0,
            propext,
            absurd_0,
            eq_1,
            eq_0,
            eq_refl_1,
            eq_refl_0,
            eq_symm_1,
            eq_trans_1,
            eq_ndrec_0_1,
            ne_1,
            congr_arg_1_1,
            congr_1_1,
            exists_1,
            exists_intro_1,
            exists_rec_1,
            decidable_c,
            decidable_intro,
            bool_reflects,
            decidable_is_false,
            decidable_is_true,
            decidable_decide,
            decidable_by_cases_0,
            decidable_by_cases_1,
            decidable_rec_0,
            dite_1,
            inst_dec_and,
            inst_dec_or,
            inst_dec_true,
            inst_dec_false,
            ite_1,
            ite_eq_left_1,
            ite_eq_right_1,
            nat_zero,
            nat_succ,
            nat_rec_0,
            nat_rec_1,
            nat_add,
            nat_sub,
            nat_mul,
            nat_div,
            nat_mod,
            nat_pow,
            nat_pred,
            nat_le,
            nat_lt,
            nat_ble,
            nat_beq,
            nat_dec_eq,
            nat_dec_le,
            nat_dec_lt,
            nat_le_refl,
            nat_le_trans,
            nat_zero_le,
            nat_le_succ,
            nat_le_succ_of_le,
            nat_succ_le_succ,
            nat_le_of_succ_le,
            nat_le_of_succ_le_succ,
            nat_lt_irrefl,
            nat_lt_trans,
            nat_lt_of_le_of_lt,
            nat_lt_of_lt_of_le,
            nat_lt_succ_self,
            nat_lt_succ_of_le,
            nat_lt_of_succ_le,
            nat_lt_of_succ_lt_succ,
            nat_lt_or_ge,
            nat_lt_of_not_le,
            nat_lt_add_one,
            nat_zero_lt_succ,
            nat_not_succ_le_zero,
            nat_not_lt_zero,
            nat_sub_le,
            nat_div_le_self,
            nat_pred_le,
            nat_mod_lt,
            nat_le_add_right,
            nat_add_le_add_left,
            nat_add_lt_add_left,
            nat_add_pos_right,
            nat_mul_pos,
            nat_pow_pos,
            nat_zero_add,
            nat_add_comm,
            nat_add_assoc,
            nat_add_left_comm,
            nat_add_succ,
            nat_succ_add,
            nat_sub_add_cancel,
            nat_add_sub_of_le,
            nat_eq_or_lt_of_le,
            nat_le_of_ble_eq_true,
            nat_ble_eq_true_of_le,
            nat_add_le_of_le_sub,
            nat_zero_lt_of_ne_zero,
            nat_eq_of_beq_eq_true,
            nat_ne_of_beq_eq_false,
            nat_strong_rec_on_0,
            nat_div_eq_ite,
            nat_div_rec_fuel_lemma,
            nat_mod_core,
            nat_mod_core_go,
            nat_succ_sub_succ_eq_sub,
            nat_sub_lt,
            int_of_nat,
            int_neg_succ,
            int_neg,
            int_neg_of_nat,
            int_sub_nat_nat,
            int_nat_abs,
            int_rec_0,
            int_rec_1,
            list_0,
            list_nil_0,
            list_cons_0,
            list_append_0,
            list_rec_0_0,
            list_rec_1_0,
            nm_nat_add,
            nm_nat_sub,
            nm_nat_mul,
            nm_nat_div,
            nm_nat_mod,
            nm_nat_pow,
            nm_nat_succ,
            nm_nat_zero,
            nm_nat_le,
            nm_nat_lt,
            nm_nat_ble,
            nm_nat_beq,
            nm_nat_rec,
            nm_bool_and,
            nm_bool_or,
            nm_bool_not,
            nm_bool_true,
            nm_bool_false,
            nm_bool_rec,
            nm_eq,
            nm_and,
            nm_or,
            nm_iff,
            nm_not,
            nm_true,
            nm_false,
            nm_exists,
            nm_ite,
            nm_decidable_decide: nm_dec_decide,
            nm_int_of_nat,
            nm_int_neg_succ,
            nm_int_neg,
            nm_int_neg_of_nat,
            nm_int_sub_nat_nat,
            nm_int_nat_abs,
            nm_int_tdiv,
            nm_int_tmod,
            nm_int_ediv,
            nm_int_emod,
            nm_int_rec,
            nm_list_nil,
            nm_list_cons,
            nm_list_append,
            nm_list_rec,
            nm_x,
            nm_y,
            nm_z,
            nm_a,
            nm_b,
            nm_c,
            nm_h,
            nm_t,
            nm_motive,
            nm_minor,
            nm_ih,
            nm_u,
            nm_u1,
            nm_v,
        }
    }
}

/// Cached handles for unit-emitted polymorphic container inductives and zero-axiom helper theorems.
pub(crate) struct HelperConsts {
    pub(crate) opt_emitted: bool,
    pub(crate) opt_name: NameId,
    pub(crate) opt_none_name: NameId,
    pub(crate) opt_some_name: NameId,
    pub(crate) opt_0: TermId,
    pub(crate) opt_none_0: TermId,
    pub(crate) opt_some_0: TermId,
    pub(crate) opt_rec_0_0: TermId,
    pub(crate) opt_rec_1_0: TermId,
    pub(crate) prod_emitted: bool,
    pub(crate) prod_name: NameId,
    pub(crate) prod_mk_name: NameId,
    pub(crate) prod_0_0: TermId,
    pub(crate) prod_mk_0_0: TermId,
    pub(crate) prod_rec_0_0_0: TermId,
    pub(crate) helpers_emitted: bool,
    pub(crate) iff_mp: TermId,
    pub(crate) iff_mpr: TermId,
    pub(crate) iff_refl: TermId,
    pub(crate) nat_le_antisymm: TermId,
    pub(crate) nat_add_zero: TermId,
    pub(crate) nat_le_add_left: TermId,
    pub(crate) nat_add_le_add_right: TermId,
    pub(crate) nat_mul_zero: TermId,
    pub(crate) nat_zero_mul: TermId,
    pub(crate) nat_succ_mul: TermId,
    pub(crate) nat_mul_comm: TermId,
    pub(crate) nat_left_distrib: TermId,
    pub(crate) nat_right_distrib: TermId,
    pub(crate) nat_mul_assoc: TermId,
    pub(crate) nat_mul_left_comm: TermId,
    pub(crate) nat_pow_add: TermId,
    pub(crate) nat_max_def: TermId,
    pub(crate) nat_max_name: NameId,
    pub(crate) nat_le_max_left: TermId,
    pub(crate) nat_le_max_right: TermId,
    pub(crate) nat_max_comm: TermId,
    pub(crate) nat_max_assoc: TermId,
    pub(crate) nat_succ_inj: TermId,
    pub(crate) nat_not_lt_of_le: TermId,
    pub(crate) nat_le_of_not_lt: TermId,
    pub(crate) nat_max_zero_left: TermId,
    pub(crate) nat_max_zero_right: TermId,
    pub(crate) nat_add_sub_cancel: TermId,
    pub(crate) nat_lt_of_add_lt_add_right: TermId,
    pub(crate) nat_mul_le_mul_right: TermId,
    pub(crate) nat_mul_le_mul_left: TermId,
    pub(crate) nat_pow_mono: TermId,
    pub(crate) nat_div_eq_zero_of_lt: TermId,
    pub(crate) nat_mul_div_le: TermId,
    pub(crate) nat_lt_mul_div_succ: TermId,
    pub(crate) nat_div_add_mul: TermId,
    pub(crate) nat_div_div: TermId,
    pub(crate) inst_dec_not: TermId,
    pub(crate) list_helpers_emitted: bool,
    pub(crate) list_len_name: NameId,
    pub(crate) list_len_def: TermId,
    pub(crate) list_get_name: NameId,
    pub(crate) list_get_def: TermId,
    pub(crate) list_tail_name: NameId,
    pub(crate) list_tail_def: TermId,
    pub(crate) list_snoc_name: NameId,
    pub(crate) list_snoc_def: TermId,
    pub(crate) list_drop_name: NameId,
    pub(crate) list_drop_def: TermId,
    pub(crate) list_take_name: NameId,
    pub(crate) list_take_def: TermId,
    pub(crate) list_map_name: NameId,
    pub(crate) list_map_def: TermId,
    pub(crate) list_foldl_name: NameId,
    pub(crate) list_foldl_def: TermId,
    pub(crate) list_len_append: TermId,
    pub(crate) list_len_snoc: TermId,
    pub(crate) list_get_snoc_lt: TermId,
    pub(crate) list_get_snoc_eq: TermId,
    pub(crate) list_cons_inj_head: TermId,
    pub(crate) list_cons_inj_tail: TermId,
    pub(crate) list_take_len: TermId,
    pub(crate) list_take_helpers_emitted: bool,
    pub(crate) list_len_take: TermId,
    pub(crate) list_get_take: TermId,
    pub(crate) string_bytes_emitted: bool,
    pub(crate) string_bytes_def: TermId,
    pub(crate) nat_mod_helpers_emitted: bool,
    pub(crate) nat_mod_add_self: TermId,
    pub(crate) nat_mod_add_mul_right: TermId,
    pub(crate) nat_mod_eq_of_lt: TermId,
    pub(crate) int_arith_emitted: bool,
    pub(crate) int_add_name: NameId,
    pub(crate) int_add_def: TermId,
    pub(crate) int_sub_name: NameId,
    pub(crate) int_sub_def: TermId,
    pub(crate) int_mul_name: NameId,
    pub(crate) int_mul_def: TermId,
    pub(crate) int_le_name: NameId,
    pub(crate) int_le_def: TermId,
    pub(crate) int_lt_name: NameId,
    pub(crate) int_lt_def: TermId,
}

impl HelperConsts {
    fn empty(dummy: TermId) -> HelperConsts {
        HelperConsts {
            opt_emitted: false,
            opt_name: NameId::ANONYMOUS,
            opt_none_name: NameId::ANONYMOUS,
            opt_some_name: NameId::ANONYMOUS,
            opt_0: dummy,
            opt_none_0: dummy,
            opt_some_0: dummy,
            opt_rec_0_0: dummy,
            opt_rec_1_0: dummy,
            prod_emitted: false,
            prod_name: NameId::ANONYMOUS,
            prod_mk_name: NameId::ANONYMOUS,
            prod_0_0: dummy,
            prod_mk_0_0: dummy,
            prod_rec_0_0_0: dummy,
            helpers_emitted: false,
            iff_mp: dummy,
            iff_mpr: dummy,
            iff_refl: dummy,
            nat_le_antisymm: dummy,
            nat_add_zero: dummy,
            nat_le_add_left: dummy,
            nat_add_le_add_right: dummy,
            nat_mul_zero: dummy,
            nat_zero_mul: dummy,
            nat_succ_mul: dummy,
            nat_mul_comm: dummy,
            nat_left_distrib: dummy,
            nat_right_distrib: dummy,
            nat_mul_assoc: dummy,
            nat_mul_left_comm: dummy,
            nat_pow_add: dummy,
            nat_max_def: dummy,
            nat_max_name: NameId::ANONYMOUS,
            nat_le_max_left: dummy,
            nat_le_max_right: dummy,
            nat_max_comm: dummy,
            nat_max_assoc: dummy,
            nat_succ_inj: dummy,
            nat_not_lt_of_le: dummy,
            nat_le_of_not_lt: dummy,
            nat_max_zero_left: dummy,
            nat_max_zero_right: dummy,
            nat_add_sub_cancel: dummy,
            nat_lt_of_add_lt_add_right: dummy,
            nat_mul_le_mul_right: dummy,
            nat_mul_le_mul_left: dummy,
            nat_pow_mono: dummy,
            nat_div_eq_zero_of_lt: dummy,
            nat_mul_div_le: dummy,
            nat_lt_mul_div_succ: dummy,
            nat_div_add_mul: dummy,
            nat_div_div: dummy,
            inst_dec_not: dummy,
            list_helpers_emitted: false,
            list_len_name: NameId::ANONYMOUS,
            list_len_def: dummy,
            list_get_name: NameId::ANONYMOUS,
            list_get_def: dummy,
            list_tail_name: NameId::ANONYMOUS,
            list_tail_def: dummy,
            list_snoc_name: NameId::ANONYMOUS,
            list_snoc_def: dummy,
            list_drop_name: NameId::ANONYMOUS,
            list_drop_def: dummy,
            list_take_name: NameId::ANONYMOUS,
            list_take_def: dummy,
            list_map_name: NameId::ANONYMOUS,
            list_map_def: dummy,
            list_foldl_name: NameId::ANONYMOUS,
            list_foldl_def: dummy,
            list_len_append: dummy,
            list_len_snoc: dummy,
            list_get_snoc_lt: dummy,
            list_get_snoc_eq: dummy,
            list_cons_inj_head: dummy,
            list_cons_inj_tail: dummy,
            list_take_len: dummy,
            list_take_helpers_emitted: false,
            list_len_take: dummy,
            list_get_take: dummy,
            string_bytes_emitted: false,
            string_bytes_def: dummy,
            nat_mod_helpers_emitted: false,
            nat_mod_add_self: dummy,
            nat_mod_add_mul_right: dummy,
            nat_mod_eq_of_lt: dummy,
            int_arith_emitted: false,
            int_add_name: NameId::ANONYMOUS,
            int_add_def: dummy,
            int_sub_name: NameId::ANONYMOUS,
            int_sub_def: dummy,
            int_mul_name: NameId::ANONYMOUS,
            int_mul_def: dummy,
            int_le_name: NameId::ANONYMOUS,
            int_le_def: dummy,
            int_lt_name: NameId::ANONYMOUS,
            int_lt_def: dummy,
        }
    }
}

// ---- Local Environments for Expression Lowering & Proof Construction --------------------------------

/// Active recursion substitution when lowering a structurally recursive `open ghost fn` body.
struct RecSelfContext {
    callee_item: u32,
    rec_param_local: u32,
    ih_entries: Vec<(u32, TermId)>,
}

impl Drop for RecSelfContext {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let RecSelfContext { callee_item: _, rec_param_local: _, ih_entries } = self;
        let _ = ih_entries;
    }
}

pub(crate) struct HypBind {
    pub(crate) proof_term: TermId,
    pub(crate) prop_term: TermId,
}

impl Copy for HypBind {
    open(pub) fn copy(&self) -> (r: HypBind)
        ensures r == *self
    {
        HypBind { proof_term: self.proof_term.copy(), prop_term: self.prop_term.copy() }
    }
}

impl Clone for HypBind {
    open(pub) fn clone(&self) -> (c: HypBind)
        ensures c == *self
    {
        self.copy()
    }
}

pub(crate) struct VarBind {
    pub(crate) fvar: FVarId,
    pub(crate) term: TermId,
    pub(crate) ty: TermId,
}

impl Copy for VarBind {
    open(pub) fn copy(&self) -> (r: VarBind)
        ensures r == *self
    {
        VarBind { fvar: self.fvar.copy(), term: self.term.copy(), ty: self.ty.copy() }
    }
}

impl Clone for VarBind {
    open(pub) fn clone(&self) -> (c: VarBind)
        ensures c == *self
    {
        self.copy()
    }
}

pub(crate) struct ProofState {
    pub(crate) vars: Vec<VarBind>,
    pub(crate) hyps: Vec<HypBind>,
    pub(crate) law_item: Option<u32>,
    pub(crate) contra_checked_len: usize,
}

impl Drop for ProofState {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ProofState { vars, hyps, law_item: _, contra_checked_len: _ } = self;
        let _ = (vars, hyps);
    }
}

impl ProofState {
    pub(crate) fn new(law_item: Option<u32>) -> ProofState {
        ProofState {
            vars: Vec::new(),
            hyps: Vec::new(),
            law_item,
            contra_checked_len: 0usize,
        }
    }

    pub(crate) fn clone_state(&self) -> ProofState with Alloc {
        let mut vars = Vec::<VarBind>::with_capacity(self.vars.len());
        for i in 0usize..self.vars.len() {
            vars.push(self.vars[i].copy());
        }
        let mut hyps = Vec::<HypBind>::with_capacity(self.hyps.len());
        for i in 0usize..self.hyps.len() {
            hyps.push(self.hyps[i].copy());
        }
        ProofState {
            vars,
            hyps,
            law_item: self.law_item,
            contra_checked_len: self.contra_checked_len,
        }
    }

    pub(crate) fn state_goal_fingerprint(&self, goal: TermId) -> (u64, u32) {
        let mut h1: u64 = 14695981039346656037u64 ^ (goal.index() as u64);
        let mut h2: u64 = 1099511628211u64 ^ ((goal.index() as u64) << 17u32);
        h1 = h1.wrapping_mul(1099511628211u64) ^ (self.hyps.len() as u64);
        h2 = h2.wrapping_mul(6364136223846793005u64).wrapping_add(self.vars.len() as u64);
        for i in 0usize..self.hyps.len() {
            let p = self.hyps[i].prop_term.index() as u64;
            h1 = (h1 ^ p).wrapping_mul(1099511628211u64);
            h2 = h2.wrapping_mul(6364136223846793005u64).wrapping_add(p ^ 2654435761u64);
        }
        for i in 0usize..self.vars.len() {
            let v = self.vars[i].term.index() as u64;
            h1 = (h1 ^ v).wrapping_mul(1099511628211u64);
            h2 = h2.wrapping_mul(6364136223846793005u64).wrapping_add(v ^ 2246822519u64);
        }
        (h1, u32::truncate(h2 ^ (h2 >> 32u32)))
    }
}

// ---- Main Specification & Law Elaboration Context ---------------------------------------------------

/// Genuine HIR-to-CIC Specification & Law Elaboration context (`compiler/model/spec_elab.tl`).
///
/// Accumulates elaborated `InductiveBlock`, `Def`, and `Thm` declarations in strict topological
/// order inside `self.decls` backed by `self.arena`, ready to emit directly onto `NdjsonExporter`.
#[derive(Copy, Eq)]
pub(crate) struct FnEnsuresMeta {
    pub fn_cic: NameId,
    pub thm_name: NameId,
    pub thm_ty: TermId,
    pub param_count: usize,
    pub req_count: usize,
}

pub(crate) struct KernelFnMeta {
    pub name: String,
    /// `FunId` of the HIR item for entries matched by identity (0 for law-side entries).
    pub ext_raw: u64,
    pub fvar: FVarId,
    pub fvar_term: TermId,
    pub fn_ty: TermId,
    pub ret_ty: TermId,
}

impl Drop for KernelFnMeta {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let KernelFnMeta { name, ext_raw: _, fvar: _, fvar_term: _, fn_ty: _, ret_ty: _ } = self;
        let _ = name;
    }
}

pub struct SpecElabCtx {
    pub unit_ns: String,
    pub ns_name: NameId,
    pub arena: TermArena,
    pub decls: Vec<SpecDecl>,
    pub report: SpecElabReport,
    pub safety_obs_proved: usize,
    pub(crate) base: BaseConsts,
    pub(crate) helpers: HelperConsts,
    pub(crate) next_fvar: u32,
    pub(crate) emitted_names: HashMap<u32, bool>,
    pub(crate) in_progress_items: HashMap<u32, bool>,
    pub(crate) inducts: HashMap<u32, InductMeta>,
    pub(crate) induct_by_cic_name: HashMap<u32, u32>,
    pub(crate) induct_by_short: HashMap<String, u32>,
    pub(crate) ctor_to_induct: HashMap<u32, u32>,
    pub(crate) defs: HashMap<u32, DefMeta>,
    pub(crate) def_by_path: HashMap<String, NameId>,
    pub(crate) def_by_cic_name: HashMap<u32, TermId>,
    pub(crate) abbrev_by_cic_name: HashMap<u32, TermId>,
    pub(crate) def_ret_by_cic: HashMap<u32, TermId>,
    pub(crate) laws: HashMap<u32, LawMeta>,
    pub(crate) fn_ensures: Vec<FnEnsuresMeta>,
    pub(crate) fn_ensures_by_cic: HashMap<u32, usize>,
    pub(crate) kernel_fn_fvars: Vec<KernelFnMeta>,
    /// `FunId` to HIR item index for the references `core_safety` binds by identity, filled per
    /// crate (`local_refs_crates`).
    pub(crate) local_refs: HashMap<u64, u32>,
    pub(crate) local_refs_crates: Vec<u64>,
    /// `FunId`s whose whole `ensures` has been proven (or left to a certificate) by `core_safety`.
    pub(crate) ensured_fids: HashMap<u64, bool>,
    /// Law-side definitions of an ambiguous name, and which function each executable definition is.
    pub(crate) ambiguous_defs: HashMap<u32, bool>,
    /// The type formers of indexed families, which executable contracts may name.
    pub(crate) families: HashMap<u32, bool>,
    pub(crate) exec_def_owner: HashMap<u32, u64>,
    pub(crate) next_core_def_key: u32,
    pub(crate) next_def_height: u32,
    pub(crate) rec_rules: Vec<RecRuleEval>,
    pub(crate) rec_rule_spans: HashMap<u32, u64>,
    pub(crate) nat_max_names: HashMap<u32, bool>,
    pub(crate) whnf_reducible_names: HashMap<u32, u8>,
    pub(crate) whnf_cache: HashMap<u32, TermId>,
    pub(crate) norm_cache: HashMap<u32, TermId>,
    pub(crate) abbrev_cache: HashMap<u32, TermId>,
    pub(crate) def_eq_cache: HashMap<u64, bool>,
    pub(crate) failed_goals: HashMap<u64, u64>,
    pub(crate) whnf_hit_limit: bool,
    pub(crate) norm_hit_limit: bool,
    pub(crate) abbrev_hit_limit: bool,
    /// What the functional model proved (`core_safety`).
    pub(crate) model_proofs: ModelProofs,
    /// What to tell about a failed proof. Never read by the prover.
    pub(crate) diag: ProofDiag,
    /// The ghost methods checked by `check_other_ghost_methods`, as `(file id << 32) | offset`.
    pub checked_bodies: Vec<u64>,
}

impl Drop for SpecElabCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let SpecElabCtx {
            unit_ns,
            ns_name: _,
            arena,
            decls,
            report,
            safety_obs_proved: _,
            base: _,
            helpers: _,
            next_fvar: _,
            emitted_names,
            in_progress_items,
            inducts,
            induct_by_cic_name,
            induct_by_short,
            ctor_to_induct,
            defs,
            def_by_path,
            def_by_cic_name,
            abbrev_by_cic_name,
            def_ret_by_cic,
            laws,
            fn_ensures,
            fn_ensures_by_cic,
            kernel_fn_fvars,
            local_refs,
            local_refs_crates,
            ensured_fids,
            ambiguous_defs,
            families,
            exec_def_owner,
            next_core_def_key: _,
            next_def_height: _,
            rec_rules,
            rec_rule_spans,
            nat_max_names,
            whnf_reducible_names,
            whnf_cache,
            norm_cache,
            abbrev_cache,
            def_eq_cache,
            failed_goals,
            whnf_hit_limit: _,
            norm_hit_limit: _,
            abbrev_hit_limit: _,
            model_proofs,
            diag,
            checked_bodies,
        } = self;
        let _ = (
            unit_ns,
            arena,
            decls,
            report,
            emitted_names,
            in_progress_items,
            inducts,
            induct_by_cic_name,
            induct_by_short,
            ctor_to_induct,
            defs,
            def_by_path,
            def_by_cic_name,
            abbrev_by_cic_name,
            def_ret_by_cic,
            laws,
            fn_ensures,
            fn_ensures_by_cic,
            kernel_fn_fvars,
            local_refs,
            local_refs_crates,
            ensured_fids,
            ambiguous_defs,
            families,
            exec_def_owner,
            rec_rules,
            rec_rule_spans,
            nat_max_names,
            whnf_reducible_names,
            whnf_cache,
            norm_cache,
            abbrev_cache,
            def_eq_cache,
            failed_goals,
            model_proofs,
            diag,
            checked_bodies,
        );
    }
}

// ---- Core `SpecElabCtx` Term Builders & Locally-Nameless Helpers ------------------------------------

impl SpecElabCtx {
    /// Creates a fresh `SpecElabCtx` whose unit declarations are namespaced under `unit_ns`.
    pub fn new(unit_ns: &str) -> SpecElabCtx with Alloc {
        let mut arena = TermArena::new();
        let base = BaseConsts::build(&mut arena);
        let ns_name = arena.intern_name(&Name::str1(unit_ns));
        let helpers = HelperConsts::empty(base.prop_ty);
        let mut whnf_reducible_names = HashMap::<u32, u8>::with_capacity(64usize);
        let _ = whnf_reducible_names.insert(base.nm_nat_add.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_sub.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_mul.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_div.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_mod.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_pow.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_ble.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_beq.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_bool_not.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_bool_and.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_bool_or.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_bool_rec.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_nat_rec.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_list_rec.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_list_append.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_ite.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_rec.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_nat_abs.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_neg.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_neg_of_nat.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_sub_nat_nat.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_tdiv.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_tmod.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_ediv.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_int_emod.index(), 1u8);
        let _ = whnf_reducible_names.insert(base.nm_decidable_decide.index(), 6u8);
        SpecElabCtx {
            unit_ns: String::from_str(unit_ns),
            ns_name,
            arena,
            decls: Vec::new(),
            report: SpecElabReport::new(),
            safety_obs_proved: 0usize,
            base,
            helpers,
            next_fvar: 1u32,
            emitted_names: HashMap::new(),
            in_progress_items: HashMap::new(),
            inducts: HashMap::new(),
            induct_by_cic_name: HashMap::new(),
            induct_by_short: HashMap::new(),
            ctor_to_induct: HashMap::new(),
            defs: HashMap::new(),
            def_by_path: HashMap::new(),
            def_by_cic_name: HashMap::new(),
            abbrev_by_cic_name: HashMap::new(),
            def_ret_by_cic: HashMap::new(),
            laws: HashMap::new(),
            fn_ensures: Vec::new(),
            fn_ensures_by_cic: HashMap::new(),
            kernel_fn_fvars: Vec::new(),
            local_refs: HashMap::new(),
            local_refs_crates: Vec::new(),
            ensured_fids: HashMap::new(),
            ambiguous_defs: HashMap::new(),
            families: HashMap::new(),
            exec_def_owner: HashMap::new(),
            next_core_def_key: 100_000u32,
            next_def_height: 10u32,
            rec_rules: Vec::new(),
            rec_rule_spans: HashMap::new(),
            nat_max_names: HashMap::new(),
            whnf_reducible_names,
            whnf_cache: HashMap::with_capacity(1024usize),
            norm_cache: HashMap::with_capacity(1024usize),
            abbrev_cache: HashMap::with_capacity(1024usize),
            def_eq_cache: HashMap::with_capacity(2048usize),
            failed_goals: HashMap::with_capacity(1024usize),
            model_proofs: ModelProofs::new(),
            diag: ProofDiag::new(),
            checked_bodies: Vec::new(),
            whnf_hit_limit: false,
            norm_hit_limit: false,
            abbrev_hit_limit: false,
        }
    }

    pub(crate) fn fresh_fvar(&mut self) -> (FVarId, TermId) with Alloc {
        let id = FVarId::from_raw(self.next_fvar);
        self.next_fvar = self.next_fvar.wrapping_add(1u32);
        let t = self.arena.fvar(id);
        (id, t)
    }

    pub(crate) fn mk_app2(&mut self, f: TermId, a: TermId, b: TermId) -> TermId with Alloc {
        let fa = self.arena.app(f, a);
        self.arena.app(fa, b)
    }

    pub(crate) fn mk_app3(&mut self, f: TermId, a: TermId, b: TermId, c: TermId) -> TermId with Alloc {
        let fab = self.mk_app2(f, a, b);
        self.arena.app(fab, c)
    }

    pub(crate) fn mk_app4(&mut self, f: TermId, a: TermId, b: TermId, c: TermId, d: TermId) -> TermId with Alloc {
        let fabc = self.mk_app3(f, a, b, c);
        self.arena.app(fabc, d)
    }

    pub(crate) fn mk_app5(
        &mut self,
        f: TermId,
        a: TermId,
        b: TermId,
        c: TermId,
        d: TermId,
        e: TermId,
    ) -> TermId with Alloc {
        let fabcd = self.mk_app4(f, a, b, c, d);
        self.arena.app(fabcd, e)
    }

    pub(crate) fn mk_app6(
        &mut self,
        f: TermId,
        a: TermId,
        b: TermId,
        c: TermId,
        d: TermId,
        e: TermId,
        g: TermId,
    ) -> TermId with Alloc {
        let fabcde = self.mk_app5(f, a, b, c, d, e);
        self.arena.app(fabcde, g)
    }

    pub(crate) fn mk_app_n(&mut self, head: TermId, args: &[TermId]) -> TermId with Alloc {
        let mut cur = head;
        for i in 0usize..args.len() {
            cur = self.arena.app(cur, args[i]);
        }
        cur
    }

    pub(crate) fn mk_lam_fv(&mut self, nm: NameId, bi: BinderInfo, dom: TermId, fv: FVarId, body: TermId) -> TermId with Alloc {
        let closed = match close_binder(&mut self.arena, body, fv) {
            Result::Ok(t) => t,
            Result::Err(_) => body,
        };
        self.arena.lam(nm, bi, dom, closed)
    }

    pub(crate) fn mk_forall_fv(&mut self, nm: NameId, bi: BinderInfo, dom: TermId, fv: FVarId, body: TermId) -> TermId with Alloc {
        let closed = match close_binder(&mut self.arena, body, fv) {
            Result::Ok(t) => t,
            Result::Err(_) => body,
        };
        self.arena.forall_e(nm, bi, dom, closed)
    }

    pub(crate) fn mk_arrow(&mut self, dom: TermId, cod: TermId) -> TermId with Alloc {
        self.arena.forall_e(self.base.nm_h, BinderInfo::Default, dom, cod)
    }

    pub(crate) fn mk_eq(&mut self, ty: TermId, lhs: TermId, rhs: TermId) -> TermId with Alloc {
        let eq_c = if self.is_prop_type_term(ty) { self.base.eq_0 } else { self.base.eq_1 };
        self.mk_app3(eq_c, ty, lhs, rhs)
    }

    pub(crate) fn mk_eq_refl(&mut self, ty: TermId, val: TermId) -> TermId with Alloc {
        let refl_c = if self.is_prop_type_term(ty) { self.base.eq_refl_0 } else { self.base.eq_refl_1 };
        self.mk_app2(refl_c, ty, val)
    }

    pub(crate) fn mk_eq_symm(&mut self, ty: TermId, a: TermId, b: TermId, h: TermId) -> TermId with Alloc {
        self.mk_app4(self.base.eq_symm_1, ty, a, b, h)
    }

    pub(crate) fn mk_eq_trans(&mut self, ty: TermId, a: TermId, b: TermId, c: TermId, h1: TermId, h2: TermId) -> TermId with Alloc {
        self.mk_app6(self.base.eq_trans_1, ty, a, b, c, h1, h2)
    }

    pub(crate) fn mk_congr_arg(
        &mut self,
        ty_a: TermId,
        ty_b: TermId,
        a1: TermId,
        a2: TermId,
        f: TermId,
        h: TermId,
    ) -> TermId with Alloc {
        self.mk_app6(self.base.congr_arg_1_1, ty_a, ty_b, a1, a2, f, h)
    }

    pub(crate) fn mk_eq_ndrec(
        &mut self,
        ty: TermId,
        a: TermId,
        motive: TermId,
        m: TermId,
        b: TermId,
        h: TermId,
    ) -> TermId with Alloc {
        self.mk_app6(self.base.eq_ndrec_0_1, ty, a, motive, m, b, h)
    }

    pub(crate) fn clear_red_caches(&mut self) {
        self.whnf_cache.clear();
        self.norm_cache.clear();
        self.abbrev_cache.clear();
        self.def_eq_cache.clear();
        self.failed_goals.clear();
    }

    pub(crate) fn push_rec_rule(&mut self, rule: RecRuleEval) with Alloc {
        let rec_key = rule.rec_name.index();
        let idx = self.rec_rules.len();
        self.rec_rules.push(rule);
        let next_end = idx + 1usize;
        let new_packed = match self.rec_rule_spans.get(&rec_key) {
            Option::Some(packed) => {
                let start = (*packed >> 32u32) as usize;
                ((start as u64) << 32u32) | (next_end as u64)
            }
            Option::None => ((idx as u64) << 32u32) | (next_end as u64),
        };
        let _ = self.rec_rule_spans.insert(rec_key, new_packed);
        let _ = self.whnf_reducible_names.insert(rec_key, 5u8);
        self.clear_red_caches();
    }

    pub(crate) fn app_head(&self, t: TermId) -> TermId {
        let mut cur = t;
        for _ in 0usize..64usize {
            match self.arena.term_node(cur) {
                TermNode::App { fun, .. } => cur = fun,
                _ => return cur,
            }
        }
        cur
    }

    pub(crate) fn app_head_and_arity(&self, t: TermId) -> (TermId, usize) {
        let mut cur = t;
        let mut n: usize = 0usize;
        for _ in 0usize..64usize {
            match self.arena.term_node(cur) {
                TermNode::App { fun, .. } => {
                    cur = fun;
                    n += 1usize;
                }
                _ => return (cur, n),
            }
        }
        (cur, n)
    }

    pub(crate) fn unfold_app1(&self, t: TermId) -> Option<(TermId, TermId)> {
        if let TermNode::App { fun: h, arg: a0 } = self.arena.term_node(t) {
            if let TermNode::App { .. } = self.arena.term_node(h) {
                return Option::None;
            }
            return Option::Some((h, a0));
        }
        Option::None
    }

    pub(crate) fn unfold_app2(&self, t: TermId) -> Option<(TermId, TermId, TermId)> {
        if let TermNode::App { fun: f1, arg: a1 } = self.arena.term_node(t) {
            if let TermNode::App { fun: h, arg: a0 } = self.arena.term_node(f1) {
                if let TermNode::App { .. } = self.arena.term_node(h) {
                    return Option::None;
                }
                return Option::Some((h, a0, a1));
            }
        }
        Option::None
    }

    pub(crate) fn unfold_app3(&self, t: TermId) -> Option<(TermId, TermId, TermId, TermId)> {
        if let TermNode::App { fun: f2, arg: a2 } = self.arena.term_node(t) {
            if let TermNode::App { fun: f1, arg: a1 } = self.arena.term_node(f2) {
                if let TermNode::App { fun: h, arg: a0 } = self.arena.term_node(f1) {
                    if let TermNode::App { .. } = self.arena.term_node(h) {
                        return Option::None;
                    }
                    return Option::Some((h, a0, a1, a2));
                }
            }
        }
        Option::None
    }

    pub(crate) fn unfold_app4(&self, t: TermId) -> Option<(TermId, TermId, TermId, TermId, TermId)> {
        if let TermNode::App { fun: f3, arg: a3 } = self.arena.term_node(t) {
            if let TermNode::App { fun: f2, arg: a2 } = self.arena.term_node(f3) {
                if let TermNode::App { fun: f1, arg: a1 } = self.arena.term_node(f2) {
                    if let TermNode::App { fun: h, arg: a0 } = self.arena.term_node(f1) {
                        if let TermNode::App { .. } = self.arena.term_node(h) {
                            return Option::None;
                        }
                        return Option::Some((h, a0, a1, a2, a3));
                    }
                }
            }
        }
        Option::None
    }

    pub(crate) fn unfold_app5(&self, t: TermId) -> Option<(TermId, TermId, TermId, TermId, TermId, TermId)> {
        if let TermNode::App { fun: f4, arg: a4 } = self.arena.term_node(t) {
            if let TermNode::App { fun: f3, arg: a3 } = self.arena.term_node(f4) {
                if let TermNode::App { fun: f2, arg: a2 } = self.arena.term_node(f3) {
                    if let TermNode::App { fun: f1, arg: a1 } = self.arena.term_node(f2) {
                        if let TermNode::App { fun: h, arg: a0 } = self.arena.term_node(f1) {
                            if let TermNode::App { .. } = self.arena.term_node(h) {
                                return Option::None;
                            }
                            return Option::Some((h, a0, a1, a2, a3, a4));
                        }
                    }
                }
            }
        }
        Option::None
    }

    pub(crate) fn prop_head_class(&self, t: TermId) -> u8 {
        match self.arena.term_node(t) {
            TermNode::ForallE { .. } => 9u8,
            TermNode::Const { name, .. } => {
                if name == self.base.nm_true {
                    6u8
                } else if name == self.base.nm_false {
                    7u8
                } else {
                    0u8
                }
            }
            TermNode::App { .. } => {
                let h = self.app_head(t);
                match self.arena.term_node(h) {
                    TermNode::Const { name, .. } => {
                        if name == self.base.nm_eq {
                            1u8
                        } else if name == self.base.nm_and {
                            2u8
                        } else if name == self.base.nm_or {
                            3u8
                        } else if name == self.base.nm_iff {
                            4u8
                        } else if name == self.base.nm_exists {
                            5u8
                        } else if name == self.base.nm_nat_le || name == self.base.nm_nat_lt {
                            8u8
                        } else if name == self.base.nm_not {
                            9u8
                        } else {
                            0u8
                        }
                    }
                    _ => 0u8,
                }
            }
            _ => 0u8,
        }
    }

    pub(crate) fn prop_head_compatible(&self, a: TermId, b: TermId) -> bool {
        let ca = self.prop_head_class(a);
        if ca == 0u8 {
            return true;
        }
        let cb = self.prop_head_class(b);
        if cb == 0u8 {
            return true;
        }
        if ca != cb {
            return false;
        }
        if ca == 1u8 {
            if let (Option::Some((_, tya, _, _)), Option::Some((_, tyb, _, _))) =
                (self.unfold_app3(a), self.unfold_app3(b))
            {
                if tya != tyb
                    && self.arena.loose_bvar_bound(tya) == 0u32
                    && self.arena.loose_bvar_bound(tyb) == 0u32
                {
                    let ha = self.app_head(tya);
                    let hb = self.app_head(tyb);
                    if let (TermNode::Const { name: na, .. }, TermNode::Const { name: nb, .. }) =
                        (self.arena.term_node(ha), self.arena.term_node(hb))
                    {
                        if na != nb
                            && !self.whnf_reducible_names.contains_key(&na.index())
                            && !self.whnf_reducible_names.contains_key(&nb.index())
                        {
                            return false;
                        }
                    }
                }
            }
        }
        true
    }

    pub(crate) fn hyp_can_specialize_to_goal(&self, hp: TermId, goal: TermId, max_binders: u32) -> bool {
        let g_cls = self.prop_head_class(goal);
        if g_cls == 0u8 {
            return true;
        }
        let mut cur = hp;
        for _ in 0u32..(max_binders + 1u32) {
            if self.prop_head_compatible(cur, goal) {
                return true;
            }
            match self.arena.term_node(cur) {
                TermNode::ForallE { body, .. } => cur = body,
                _ => return false,
            }
        }
        false
    }

    pub(crate) fn is_prop_type_term(&self, ty: TermId) -> bool {
        // `Sort 0` itself has type `Sort 1`, so equality on `Prop` uses `Eq.{1}`, not `Eq.{0}`.
        // Only inhabitants of a proposition (like `And`, `Or`, `Eq`, `Nat.le`) live in `Sort 0`.
        match self.arena.term_node(ty) {
            TermNode::Const { name, .. } => {
                name == self.base.nm_true || name == self.base.nm_false
            }
            TermNode::App { .. } => {
                let head = self.app_head(ty);
                match self.arena.term_node(head) {
                    TermNode::Const { name, .. } => {
                        name == self.base.nm_eq
                            || name == self.base.nm_and
                            || name == self.base.nm_or
                            || name == self.base.nm_iff
                            || name == self.base.nm_not
                            || name == self.base.nm_nat_le
                            || name == self.base.nm_nat_lt
                            || name == self.base.nm_exists
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    pub(crate) fn unfold_app_head(&self, t: TermId) -> (TermId, Vec<TermId>) with Alloc {
        // Single-allocation in-place reverse.
        let mut cur = t;
        let mut args = Vec::<TermId>::new();
        for _ in 0usize..64usize {
            match self.arena.term_node(cur) {
                TermNode::App { fun, arg } => {
                    args.push(arg);
                    cur = fun;
                }
                _ => break,
            }
        }
        let mut lo = 0usize;
        let mut hi = args.len();
        while lo + 1usize < hi decreases hi - lo {
            hi -= 1usize;
            let tmp = args[lo];
            args[lo] = args[hi];
            args[hi] = tmp;
            lo += 1usize;
        }
        (cur, args)
    }

    /// `goal` as printed in a failure message.
    pub(crate) fn goal_text(&self, goal: TermId) -> String with Alloc + div {
        self.diag.term(&self.arena, self.base.prop_ty, self.unit_ns.as_str(), goal)
    }

    /// Records that `what` happened at `at` in `owner`, with the goal in question.
    pub(crate) fn note_goal(&mut self, owner: &str, at: u32, what: &str, goal: TermId) with Alloc + div {
        let mut text = String::from_str(what);
        text.push_str("\n    goal: ");
        let g = self.goal_text(goal);
        text.push_str(g.as_str());
        self.diag.note(owner, at, text);
    }

    /// Records that the lemma call of `callee` added nothing, and why. `arg` is the argument at
    /// fault, counted from 1, or `0`.
    pub(crate) fn note_dropped(&mut self, owner: &str, at: u32, callee: &str, why: &str, arg: usize)
        with Alloc + div
    {
        let mut text = String::from_str("lemma call `");
        text.push_str(callee);
        text.push_str("` dropped: ");
        if arg > 0usize {
            text.push_str("argument ");
            crate::proof_diag::push_dec(&mut text, arg as u64);
            text.push_str(" ");
        }
        text.push_str(why);
        self.diag.note(owner, at, text);
    }

    pub(crate) fn unit_child_name(&mut self, seg: &str) -> NameId with Alloc {
        self.arena.name_str(self.ns_name, seg)
    }

    pub(crate) fn record_def(&mut self, name: NameId, lps: Vec<NameId>, ty: TermId, val: TermId, hints: DefHints) with Alloc {
        if self.emitted_names.contains_key(&name.index()) {
            return;
        }
        let overwriting = self.def_by_cic_name.contains_key(&name.index())
            || self.abbrev_by_cic_name.contains_key(&name.index());
        let _ = self.emitted_names.insert(name.index(), true);
        let _ = self.def_by_cic_name.insert(name.index(), val);
        let is_max = self.is_nat_max_body(val);
        if is_max {
            let _ = self.nat_max_names.insert(name.index(), true);
            let _ = self.whnf_reducible_names.insert(name.index(), 3u8);
        } else {
            let _ = self.whnf_reducible_names.insert(name.index(), 2u8);
        }
        if let DefHints::Abbrev = hints {
            if !is_max {
                let _ = self.abbrev_by_cic_name.insert(name.index(), val);
            }
        }
        if overwriting {
            self.clear_red_caches();
        }
        let emitted_hints = match hints {
            DefHints::Regular(_) => {
                let h = self.next_def_height;
                self.next_def_height += 1u32;
                DefHints::Regular(h)
            }
            other => other,
        };
        let mat = self.arena.names().materialize(name);
        self.report.decl_names.push(mat);
        self.report.defs_emitted += 1usize;
        self.decls.push(SpecDecl::Def { name, level_params: lps, ty, val, hints: emitted_hints });
    }

    pub(crate) fn record_thm(&mut self, name: NameId, lps: Vec<NameId>, ty: TermId, val: TermId, is_helper: bool) with Alloc {
        if self.emitted_names.contains_key(&name.index()) {
            return;
        }
        let _ = self.emitted_names.insert(name.index(), true);
        let mat = self.arena.names().materialize(name);
        self.report.decl_names.push(mat);
        if is_helper {
            self.report.helper_thms_emitted += 1usize;
        } else {
            self.report.laws_proved += 1usize;
        }
        self.decls.push(SpecDecl::Thm { name, level_params: lps, ty, val });
    }

    // ---- On-Demand Polymorphic `Option.{u}` & `Prod.{u, v}` Inductives ------------------------------

    /// Emits polymorphic `<unit_ns>.Option.{u}` once on demand when referenced.
    pub(crate) fn ensure_option_inductive(&mut self) with Alloc {
        if self.helpers.opt_emitted {
            return;
        }
        let opt_nm = self.unit_child_name("Option");
        let none_nm = self.arena.name_str(opt_nm, "none");
        let some_nm = self.arena.name_str(opt_nm, "some");
        let rec_nm = self.arena.name_str(opt_nm, "rec");

        let u_nm = self.base.nm_u;
        let u1_nm = self.base.nm_u1;
        let u_lvl = self.arena.level_param(u_nm);
        let u1_lvl = self.arena.level_param(u1_nm);
        let u_succ = self.arena.level_succ(u_lvl);
        let type_u = self.arena.sort(u_succ);
        let sort_u1 = self.arena.sort(u1_lvl);

        // Option.{u} : (a : Type u) -> Type u
        let (fv_a, a_t) = self.fresh_fvar();
        let opt_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, type_u);

        let opt_u = self.arena.const_term(opt_nm, &[u_lvl]);
        let opt_a = self.arena.app(opt_u, a_t);

        // Option.none.{u} : (a : Type u) -> Option.{u} a
        let none_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, opt_a);
        // Option.some.{u} : (a : Type u) -> (x : a) -> Option.{u} a
        let (fv_x, x_t) = self.fresh_fvar();
        let some_inner = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, opt_a);
        let some_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, some_inner);

        // Option.rec.{u_1, u}
        let (fv_m, m_t) = self.fresh_fvar();
        let (fv_t, t_t) = self.fresh_fvar();
        let motive_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, opt_a, fv_t, sort_u1);

        let none_u_a = self.arena.app(self.arena.const_term(none_nm, &[u_lvl]), a_t);
        let minor_none_ty = self.arena.app(m_t, none_u_a);
        let (fv_mn, mn_t) = self.fresh_fvar();

        let some_u_a_x = self.mk_app2(self.arena.const_term(some_nm, &[u_lvl]), a_t, x_t);
        let minor_some_ret = self.arena.app(m_t, some_u_a_x);
        let minor_some_ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, minor_some_ret);
        let (fv_ms, ms_t) = self.fresh_fvar();

        let rec_ret = self.arena.app(m_t, t_t);
        let r4 = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, opt_a, fv_t, rec_ret);
        let r3 = self.mk_forall_fv(self.base.nm_minor, BinderInfo::Default, minor_some_ty, fv_ms, r4);
        let r2 = self.mk_forall_fv(self.base.nm_minor, BinderInfo::Default, minor_none_ty, fv_mn, r3);
        let r1 = self.mk_forall_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, r2);
        let rec_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, r1);

        // Rule none: fun a motive mn ms => mn
        let rn3 = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_some_ty, fv_ms, mn_t);
        let rn2 = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_none_ty, fv_mn, rn3);
        let rn1 = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, rn2);
        let rhs_none = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, rn1);

        // Rule some: fun a motive mn ms x => ms x
        let ms_x = self.arena.app(ms_t, x_t);
        let rs4 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, ms_x);
        let rs3 = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_some_ty, fv_ms, rs4);
        let rs2 = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_none_ty, fv_mn, rs3);
        let rs1 = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, rs2);
        let rhs_some = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, rs1);

        let mut lp1 = Vec::<NameId>::with_capacity(1usize);
        lp1.push(u_nm);
        let mut lp1_c0 = Vec::<NameId>::with_capacity(1usize);
        lp1_c0.push(u_nm);
        let mut lp1_c1 = Vec::<NameId>::with_capacity(1usize);
        lp1_c1.push(u_nm);
        let mut lp_rec = Vec::<NameId>::with_capacity(2usize);
        lp_rec.push(u1_nm);
        lp_rec.push(u_nm);

        let mut all_t = Vec::<NameId>::with_capacity(1usize);
        all_t.push(opt_nm);
        let mut all_r = Vec::<NameId>::with_capacity(1usize);
        all_r.push(opt_nm);
        let mut ctor_nms = Vec::<NameId>::with_capacity(2usize);
        ctor_nms.push(none_nm);
        ctor_nms.push(some_nm);

        let mut types = Vec::<SpecInductType>::with_capacity(1usize);
        types.push(SpecInductType {
            name: opt_nm,
            level_params: lp1,
            ty: opt_ty,
            num_params: 1u32,
            num_indices: 0u32,
            all: all_t,
            ctors: ctor_nms,
            num_nested: 0u32,
            is_rec: false,
            is_reflexive: false,
        });
        let mut ctors = Vec::<SpecCtor>::with_capacity(2usize);
        ctors.push(SpecCtor {
            name: none_nm,
            level_params: lp1_c0,
            ty: none_ty,
            induct: opt_nm,
            cidx: 0u32,
            num_params: 1u32,
            num_fields: 0u32,
        });
        ctors.push(SpecCtor {
            name: some_nm,
            level_params: lp1_c1,
            ty: some_ty,
            induct: opt_nm,
            cidx: 1u32,
            num_params: 1u32,
            num_fields: 1u32,
        });
        let mut rules = Vec::<SpecRecRule>::with_capacity(2usize);
        rules.push(SpecRecRule { ctor: none_nm, nfields: 0u32, rhs: rhs_none });
        rules.push(SpecRecRule { ctor: some_nm, nfields: 1u32, rhs: rhs_some });
        let mut recs = Vec::<SpecRec>::with_capacity(1usize);
        recs.push(SpecRec {
            name: rec_nm,
            level_params: lp_rec,
            ty: rec_ty,
            all: all_r,
            num_params: 1u32,
            num_indices: 0u32,
            num_motives: 1u32,
            num_minors: 2u32,
            rules,
            k: false,
        });

        self.decls.push(SpecDecl::InductiveBlock { primary_name: opt_nm, types, ctors, recs });
        let _ = self.emitted_names.insert(opt_nm.index(), true);
        self.report.inductives_emitted += 1usize;
        let mat = self.arena.names().materialize(opt_nm);
        self.report.decl_names.push(mat);

        self.push_rec_rule(RecRuleEval {
            rec_name: rec_nm,
            ctor_name: none_nm,
            num_params: 1u32,
            num_minors: 2u32,
            nfields: 0u32,
            rhs: rhs_none,
        });
        self.push_rec_rule(RecRuleEval {
            rec_name: rec_nm,
            ctor_name: some_nm,
            num_params: 1u32,
            num_minors: 2u32,
            nfields: 1u32,
            rhs: rhs_some,
        });

        let lz = self.base.lvl_zero;
        let lo = self.base.lvl_one;
        self.helpers.opt_emitted = true;
        self.helpers.opt_name = opt_nm;
        self.helpers.opt_none_name = none_nm;
        self.helpers.opt_some_name = some_nm;
        self.helpers.opt_0 = self.arena.const_term(opt_nm, &[lz]);
        self.helpers.opt_none_0 = self.arena.const_term(none_nm, &[lz]);
        self.helpers.opt_some_0 = self.arena.const_term(some_nm, &[lz]);
        self.helpers.opt_rec_0_0 = self.arena.const_term(rec_nm, &[lz, lz]);
        self.helpers.opt_rec_1_0 = self.arena.const_term(rec_nm, &[lo, lz]);
    }

    /// Emits polymorphic `<unit_ns>.Prod.{u, v}` once on demand when referenced.
    pub(crate) fn ensure_prod_inductive(&mut self) with Alloc {
        if self.helpers.prod_emitted {
            return;
        }
        let prod_nm = self.unit_child_name("Prod");
        let mk_nm = self.arena.name_str(prod_nm, "mk");
        let rec_nm = self.arena.name_str(prod_nm, "rec");

        let u_nm = self.base.nm_u;
        let v_nm = self.base.nm_v;
        let u1_nm = self.base.nm_u1;
        let u_lvl = self.arena.level_param(u_nm);
        let v_lvl = self.arena.level_param(v_nm);
        let u1_lvl = self.arena.level_param(u1_nm);
        let u_succ = self.arena.level_succ(u_lvl);
        let v_succ = self.arena.level_succ(v_lvl);
        let uv_max = self.arena.level_max(u_lvl, v_lvl);
        let uv_succ = self.arena.level_succ(uv_max);
        let type_u = self.arena.sort(u_succ);
        let type_v = self.arena.sort(v_succ);
        let type_uv = self.arena.sort(uv_succ);
        let sort_u1 = self.arena.sort(u1_lvl);

        let (fv_a, a_t) = self.fresh_fvar();
        let (fv_b, b_t) = self.fresh_fvar();
        let (fv_x, x_t) = self.fresh_fvar();
        let (fv_y, y_t) = self.fresh_fvar();
        let (fv_m, m_t) = self.fresh_fvar();
        let (fv_mk, mk_f) = self.fresh_fvar();
        let (fv_t, t_t) = self.fresh_fvar();

        // Prod.{u, v} : Type u -> Type v -> Type (max u v)
        let p_inner = self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, type_v, fv_b, type_uv);
        let prod_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, p_inner);

        let prod_uv = self.arena.const_term(prod_nm, &[u_lvl, v_lvl]);
        let prod_ab = self.mk_app2(prod_uv, a_t, b_t);

        // Prod.mk.{u, v} : (a : Type u) -> (b : Type v) -> a -> b -> Prod.{u, v} a b
        let c3 = self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, b_t, fv_y, prod_ab);
        let c2 = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, c3);
        let c1 = self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, type_v, fv_b, c2);
        let mk_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, c1);

        // Prod.rec.{u_1, u, v}
        let motive_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, prod_ab, fv_t, sort_u1);
        let mk_val = self.mk_app4(self.arena.const_term(mk_nm, &[u_lvl, v_lvl]), a_t, b_t, x_t, y_t);
        let minor_ret = self.arena.app(m_t, mk_val);
        let minor_y = self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, b_t, fv_y, minor_ret);
        let minor_ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, minor_y);

        let rec_ret = self.arena.app(m_t, t_t);
        let r4 = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, prod_ab, fv_t, rec_ret);
        let r3 = self.mk_forall_fv(self.base.nm_minor, BinderInfo::Default, minor_ty, fv_mk, r4);
        let r2 = self.mk_forall_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, r3);
        let r1 = self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, type_v, fv_b, r2);
        let rec_ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, r1);

        // Rule mk: fun a b motive mk x y => mk x y
        let mk_xy = self.mk_app2(mk_f, x_t, y_t);
        let l5 = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, b_t, fv_y, mk_xy);
        let l4 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a_t, fv_x, l5);
        let l3 = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_ty, fv_mk, l4);
        let l2 = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, l3);
        let l1 = self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, type_v, fv_b, l2);
        let rhs_mk = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type_u, fv_a, l1);

        let mut lp_uv = Vec::<NameId>::with_capacity(2usize);
        lp_uv.push(u_nm);
        lp_uv.push(v_nm);
        let mut lp_c = Vec::<NameId>::with_capacity(2usize);
        lp_c.push(u_nm);
        lp_c.push(v_nm);
        let mut lp_r = Vec::<NameId>::with_capacity(3usize);
        lp_r.push(u1_nm);
        lp_r.push(u_nm);
        lp_r.push(v_nm);

        let mut all_t = Vec::<NameId>::with_capacity(1usize);
        all_t.push(prod_nm);
        let mut all_r = Vec::<NameId>::with_capacity(1usize);
        all_r.push(prod_nm);
        let mut ctor_nms = Vec::<NameId>::with_capacity(1usize);
        ctor_nms.push(mk_nm);

        let mut types = Vec::<SpecInductType>::with_capacity(1usize);
        types.push(SpecInductType {
            name: prod_nm,
            level_params: lp_uv,
            ty: prod_ty,
            num_params: 2u32,
            num_indices: 0u32,
            all: all_t,
            ctors: ctor_nms,
            num_nested: 0u32,
            is_rec: false,
            is_reflexive: false,
        });
        let mut ctors = Vec::<SpecCtor>::with_capacity(1usize);
        ctors.push(SpecCtor {
            name: mk_nm,
            level_params: lp_c,
            ty: mk_ty,
            induct: prod_nm,
            cidx: 0u32,
            num_params: 2u32,
            num_fields: 2u32,
        });
        let mut rules = Vec::<SpecRecRule>::with_capacity(1usize);
        rules.push(SpecRecRule { ctor: mk_nm, nfields: 2u32, rhs: rhs_mk });
        let mut recs = Vec::<SpecRec>::with_capacity(1usize);
        recs.push(SpecRec {
            name: rec_nm,
            level_params: lp_r,
            ty: rec_ty,
            all: all_r,
            num_params: 2u32,
            num_indices: 0u32,
            num_motives: 1u32,
            num_minors: 1u32,
            rules,
            k: false,
        });

        self.decls.push(SpecDecl::InductiveBlock { primary_name: prod_nm, types, ctors, recs });
        let _ = self.emitted_names.insert(prod_nm.index(), true);
        self.report.inductives_emitted += 1usize;
        let mat = self.arena.names().materialize(prod_nm);
        self.report.decl_names.push(mat);

        self.push_rec_rule(RecRuleEval {
            rec_name: rec_nm,
            ctor_name: mk_nm,
            num_params: 2u32,
            num_minors: 1u32,
            nfields: 2u32,
            rhs: rhs_mk,
        });

        let lz = self.base.lvl_zero;
        let lo = self.base.lvl_one;
        self.helpers.prod_emitted = true;
        self.helpers.prod_name = prod_nm;
        self.helpers.prod_mk_name = mk_nm;
        self.helpers.prod_0_0 = self.arena.const_term(prod_nm, &[lz, lz]);
        self.helpers.prod_mk_0_0 = self.arena.const_term(mk_nm, &[lz, lz]);
        self.helpers.prod_rec_0_0_0 = self.arena.const_term(rec_nm, &[lz, lz, lz]);
    }

    /// Emits `<unit_ns>.Ordering` once on demand (shared by `spec_ast` and `core_safety`).
    pub(crate) fn ensure_ordering_inductive(&mut self) -> NameId with Alloc {
        let ord_key_s = String::from_str("Ordering");
        if let Option::Some(ik) = self.induct_by_short.get(&ord_key_s) {
            if let Option::Some(im) = self.inducts.get(ik) {
                return im.cic_name;
            }
        }
        let key_id = self.next_core_def_key;
        self.next_core_def_key += 1u32;
        let ind_nm = self.unit_child_name("Ordering");
        let rec_nm = self.arena.name_str(ind_nm, "rec");
        let lt_nm = self.arena.name_str(ind_nm, "Less");
        let eq_nm = self.arena.name_str(ind_nm, "Equal");
        let gt_nm = self.arena.name_str(ind_nm, "Greater");
        let ind_t = self.arena.const_term(ind_nm, &[]);
        let mut ctors = Vec::<CtorMeta>::with_capacity(3usize);
        ctors.push(CtorMeta {
            hir_variant: Option::None,
            short_name: String::from_str("Less"),
            cic_name: lt_nm,
            cidx: 0u32,
            fields: Vec::new(),
            field_names: Vec::new(),
        });
        ctors.push(CtorMeta {
            hir_variant: Option::None,
            short_name: String::from_str("Equal"),
            cic_name: eq_nm,
            cidx: 1u32,
            fields: Vec::new(),
            field_names: Vec::new(),
        });
        ctors.push(CtorMeta {
            hir_variant: Option::None,
            short_name: String::from_str("Greater"),
            cic_name: gt_nm,
            cidx: 2u32,
            fields: Vec::new(),
            field_names: Vec::new(),
        });
        self.emit_inductive_from_metas(key_id, ind_nm, rec_nm, &[], ind_t, false, false, ctors);
        let _ = self.induct_by_short.insert(ord_key_s, key_id);
        ind_nm
    }

    /// The type of a raw pointer: an address, unrelated to its pointee's type. As the pointee's
    /// type it would equate pointers, or leave `struct N { next: *const N }` with no values.
    pub(crate) fn raw_ptr_ty(&mut self) -> TermId with Alloc {
        // No source identifier holds a `'`, so no user type takes the name.
        let key = String::from_str("RawPtr'");
        if let Option::Some(ik) = self.induct_by_short.get(&key) {
            if let Option::Some(im) = self.inducts.get(ik) {
                let name = im.cic_name;
                return self.arena.const_term(name, &[]);
            }
        }
        let key_id = self.next_core_def_key;
        self.next_core_def_key += 1u32;
        let ind_nm = self.unit_child_name("RawPtr'");
        let rec_nm = self.arena.name_str(ind_nm, "rec");
        let ind_t = self.arena.const_term(ind_nm, &[]);
        let mut fields = Vec::<CtorFieldMeta>::with_capacity(1usize);
        fields.push(CtorFieldMeta { name: self.base.nm_x, ty: self.base.nat_ty, is_rec: false });
        let mut field_names = Vec::<String>::with_capacity(1usize);
        field_names.push(String::from_str("addr"));
        let mut ctors = Vec::<CtorMeta>::with_capacity(1usize);
        ctors.push(CtorMeta {
            hir_variant: Option::None,
            short_name: String::from_str("mk"),
            cic_name: self.arena.name_str(ind_nm, "mk"),
            cidx: 0u32,
            fields,
            field_names,
        });
        self.emit_inductive_from_metas(key_id, ind_nm, rec_nm, &[], ind_t, false, false, ctors);
        let _ = self.induct_by_short.insert(key, key_id);
        ind_t
    }

    /// Returns a canonical default value of CIC type `ty` (used for total `Seq::index_at` via `_list_getD`).
    pub(crate) fn default_val_of_ty(&mut self, ty: TermId, depth: u32) -> Option<TermId> with Alloc
        decreases depth
    {
        if depth == 0u32 {
            return Option::None;
        }
        if ty == self.base.nat_ty {
            return Option::Some(self.arena.nat_lit(0u64));
        }
        if ty == self.base.int_ty {
            return Option::Some(self.arena.app(self.base.int_of_nat, self.arena.nat_lit(0u64)));
        }
        if ty == self.base.bool_ty {
            return Option::Some(self.base.bool_false);
        }
        if ty == self.base.prop_ty {
            return Option::Some(self.base.false_ty);
        }
        if ty == self.base.unit_ty {
            return Option::Some(self.base.unit_val);
        }
        if ty == self.base.string_ty {
            return Option::Some(self.arena.str_lit(""));
        }
        match self.arena.term_node(ty) {
            TermNode::ForallE { dom, body, .. } => {
                if self.arena.loose_bvar_bound(body) == 0u32 {
                    let cod_d = self.default_val_of_ty(body, depth - 1u32)?;
                    let (fx, _) = self.fresh_fvar();
                    return Option::Some(self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, dom, fx, cod_d));
                }
                return Option::None;
            }
            _ => {}
        }
        let (head, args) = self.unfold_app_head(ty);
        if let TermNode::Const { name, .. } = self.arena.term_node(head) {
            if head == self.base.list_0 && args.len() == 1usize {
                return Option::Some(self.arena.app(self.base.list_nil_0, args[0usize]));
            }
            if self.helpers.opt_emitted && name == self.helpers.opt_name && args.len() == 1usize {
                return Option::Some(self.arena.app(self.helpers.opt_none_0, args[0usize]));
            }
            if self.helpers.prod_emitted && name == self.helpers.prod_name && args.len() == 2usize {
                let da = self.default_val_of_ty(args[0usize], depth - 1u32)?;
                let db = self.default_val_of_ty(args[1usize], depth - 1u32)?;
                return Option::Some(self.mk_app4(self.helpers.prod_mk_0_0, args[0usize], args[1usize], da, db));
            }
            if let Option::Some(ind_key) = self.induct_by_cic_name.get(&name.index()) {
                let k = *ind_key;
                let mut best_ctor: Option<(NameId, Vec<TermId>)> = Option::None;
                if let Option::Some(im) = self.inducts.get(&k) {
                    let mut best_len: usize = 9999usize;
                    for ci in 0usize..im.ctors.len() {
                        let cm = &im.ctors[ci];
                        let mut has_rec = false;
                        for fi in 0usize..cm.fields.len() {
                            if cm.fields[fi].is_rec {
                                has_rec = true;
                            }
                        }
                        if !has_rec && cm.fields.len() < best_len {
                            best_len = cm.fields.len();
                            let mut ftys = Vec::<TermId>::with_capacity(cm.fields.len());
                            for fi in 0usize..cm.fields.len() {
                                ftys.push(cm.fields[fi].ty);
                            }
                            best_ctor = Option::Some((cm.cic_name, ftys));
                        }
                    }
                }
                if let Option::Some((cnm, ftys)) = best_ctor {
                    let mut acc = self.arena.const_term(cnm, &[]);
                    for ai in 0usize..args.len() {
                        acc = self.arena.app(acc, args[ai]);
                    }
                    for fi in 0usize..ftys.len() {
                        let dv = self.default_val_of_ty(ftys[fi], depth - 1u32)?;
                        acc = self.arena.app(acc, dv);
                    }
                    return Option::Some(acc);
                }
            }
        }
        Option::None
    }

    /// Instantiates registered `<fn>.ensures` theorems for every matching call inside `t`.
    pub(crate) fn register_fn_ensures(&mut self, meta: FnEnsuresMeta) with Alloc {
        let idx = self.fn_ensures.len();
        let key = meta.fn_cic.index();
        self.fn_ensures.push(meta);
        let _ = self.fn_ensures_by_cic.insert(key, idx);
    }

    pub(crate) fn instantiate_fn_ensures_in_term(&mut self, t: TermId, st: &mut ProofState, limit: u32) with Alloc + div {
        if limit == 0u32 || self.fn_ensures.is_empty() {
            return;
        }
        let mut seen = HashMap::<u32, bool>::new();
        self.instantiate_fn_ensures_dag(t, st, &mut seen, limit);
    }

    fn instantiate_fn_ensures_dag(
        &mut self,
        t: TermId,
        st: &mut ProofState,
        seen: &mut HashMap<u32, bool>,
        limit: u32,
    ) with Alloc + div
        decreases limit
    {
        if limit == 0u32 || seen.contains_key(&t.index()) {
            return;
        }
        let _ = seen.insert(t.index(), true);
        let next = limit - 1u32;
        let (head, args) = self.unfold_app_head(t);
        for ai in 0usize..args.len() {
            self.instantiate_fn_ensures_dag(args[ai], st, seen, next);
        }
        if let TermNode::Const { name, .. } = self.arena.term_node(head) {
            if let Option::Some(ei_ref) = self.fn_ensures_by_cic.get(&name.index()) {
                let ei = *ei_ref;
                if args.len() == self.fn_ensures[ei].param_count {
                    let thm_nm = self.fn_ensures[ei].thm_name;
                    let req_cnt = self.fn_ensures[ei].req_count;
                    let mut cur_pf = self.arena.const_term(thm_nm, &[]);
                    let mut cur_ty = self.fn_ensures[ei].thm_ty;
                    let mut ok = true;
                    for ai in 0usize..args.len() {
                        if let TermNode::ForallE { body, .. } = self.arena.term_node(cur_ty) {
                            cur_pf = self.arena.app(cur_pf, args[ai]);
                            cur_ty = match instantiate1(&mut self.arena, body, args[ai]) {
                                Result::Ok(r) => r,
                                Result::Err(_) => { ok = false; break; }
                            };
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if ok {
                        for _ in 0usize..req_cnt {
                            if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(cur_ty) {
                                if let Result::Ok(rpf) = self.prove_goal(st, dom, 4u32) {
                                    cur_pf = self.arena.app(cur_pf, rpf);
                                    cur_ty = body;
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                        }
                    }
                    if ok {
                        self.assume_hyp(st, cur_pf, cur_ty, 4u32);
                    }
                }
            }
        }
    }

    // ---- Zero-Axiom Foundational `Iff` / `Nat` Helper Theorems --------------------------------------

    /// Emits reusable foundational `Iff` and `Nat` helper theorems proved strictly from
    /// `init_closure.ndjson` (ZERO axioms, ZERO `sorry`).
    pub fn ensure_foundational_helpers(&mut self) with Alloc {
        if self.helpers.helpers_emitted {
            return;
        }
        self.helpers.helpers_emitted = true;

        let prop = self.base.prop_ty;
        let nat = self.base.nat_ty;
        let zero = self.arena.nat_lit(0u64);

        // 1. iff_mp : forall (a b : Prop), Iff a b -> a -> b
        let nm_iff_mp = self.unit_child_name("_iff_mp");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fh, h) = self.fresh_fvar();
            let iff_ab = self.mk_app2(self.base.iff_c, a, b);
            let ab = self.mk_arrow(a, b);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, prop, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, prop, fb,
                    self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, iff_ab, fh, ab)));
            let (ft, _) = self.fresh_fvar();
            let motive = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, iff_ab, ft, ab);
            let (fmp, mp) = self.fresh_fvar();
            let (fmpr, _) = self.fresh_fvar();
            let ba = self.mk_arrow(b, a);
            let minor = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, ab, fmp,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, ba, fmpr, mp));
            let body = self.mk_app5(self.base.iff_rec_0, a, b, motive, minor, h);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, prop, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, prop, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, iff_ab, fh, body)));
            self.record_thm(nm_iff_mp, Vec::new(), ty, pf, true);
        }
        self.helpers.iff_mp = self.arena.const_term(nm_iff_mp, &[]);

        // 2. iff_mpr : forall (a b : Prop), Iff a b -> b -> a
        let nm_iff_mpr = self.unit_child_name("_iff_mpr");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fh, h) = self.fresh_fvar();
            let iff_ab = self.mk_app2(self.base.iff_c, a, b);
            let ab = self.mk_arrow(a, b);
            let ba = self.mk_arrow(b, a);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, prop, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, prop, fb,
                    self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, iff_ab, fh, ba)));
            let (ft, _) = self.fresh_fvar();
            let motive = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, iff_ab, ft, ba);
            let (fmp, _) = self.fresh_fvar();
            let (fmpr, mpr) = self.fresh_fvar();
            let minor = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, ab, fmp,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, ba, fmpr, mpr));
            let body = self.mk_app5(self.base.iff_rec_0, a, b, motive, minor, h);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, prop, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, prop, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, iff_ab, fh, body)));
            self.record_thm(nm_iff_mpr, Vec::new(), ty, pf, true);
        }
        self.helpers.iff_mpr = self.arena.const_term(nm_iff_mpr, &[]);

        // 3. iff_refl : forall (a : Prop), Iff a a
        let nm_iff_refl = self.unit_child_name("_iff_refl");
        {
            let (fa, a) = self.fresh_fvar();
            let (fh, h) = self.fresh_fvar();
            let id_a = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, a, fh, h);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, prop, fa, self.mk_app2(self.base.iff_c, a, a));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, prop, fa, self.mk_app4(self.base.iff_intro, a, a, id_a, id_a));
            self.record_thm(nm_iff_refl, Vec::new(), ty, pf, true);
        }
        self.helpers.iff_refl = self.arena.const_term(nm_iff_refl, &[]);

        // 4. nat_le_antisymm : forall (a b : Nat), Nat.le a b -> Nat.le b a -> Eq Nat a b
        let nm_le_anti = self.unit_child_name("_nat_le_antisymm");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let le_ab = self.mk_app2(self.base.nat_le, a, b);
            let le_ba = self.mk_app2(self.base.nat_le, b, a);
            let eq_ab = self.mk_eq(nat, a, b);
            let lt_ab = self.mk_app2(self.base.nat_lt, a, b);
            let (fhab, hab) = self.fresh_fvar();
            let (fhba, hba) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, le_ab, fhab,
                        self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, le_ba, fhba, eq_ab))));
            let disj = self.mk_app3(self.base.nat_eq_or_lt_of_le, a, b, hab);
            let (feq, heq) = self.fresh_fvar();
            let left_br = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, eq_ab, feq, heq);
            let (flt, hlt) = self.fresh_fvar();
            let lt_aa = self.mk_app5(self.base.nat_lt_of_lt_of_le, a, b, a, hlt, hba);
            let fals = self.mk_app2(self.base.nat_lt_irrefl, a, lt_aa);
            let right_br = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_ab, flt,
                self.mk_app2(self.base.false_elim_0, eq_ab, fals));
            let body = self.mk_app6(self.base.or_elim, eq_ab, lt_ab, eq_ab, disj, left_br, right_br);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ab, fhab,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ba, fhba, body))));
            self.record_thm(nm_le_anti, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_le_antisymm = self.arena.const_term(nm_le_anti, &[]);

        // 5. nat_add_zero : forall n : Nat, Eq Nat (Nat.add n 0) n
        let nm_add_zero = self.unit_child_name("_nat_add_zero");
        {
            let (fa, a) = self.fresh_fvar();
            let a_z = self.mk_app2(self.base.nat_add, a, zero);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa, self.mk_eq(nat, a_z, a));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa, self.mk_eq_refl(nat, a));
            self.record_thm(nm_add_zero, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_add_zero = self.arena.const_term(nm_add_zero, &[]);

        // 6. nat_le_add_left : forall n k : Nat, Nat.le n (Nat.add k n)
        let nm_le_add_l = self.unit_child_name("_nat_le_add_left");
        {
            let (fn_, n) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let nk = self.mk_app2(self.base.nat_add, n, k);
            let kn = self.mk_app2(self.base.nat_add, k, n);
            let goal = self.mk_app2(self.base.nat_le, n, kn);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fk, goal));
            let (fx, x) = self.fresh_fvar();
            let motive = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, n, x));
            let base_pf = self.mk_app2(self.base.nat_le_add_right, n, k);
            let comm = self.mk_app2(self.base.nat_add_comm, n, k);
            let body = self.mk_eq_ndrec(nat, nk, motive, base_pf, kn, comm);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fk, body));
            self.record_thm(nm_le_add_l, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_le_add_left = self.arena.const_term(nm_le_add_l, &[]);

        // 7. nat_add_le_add_right : forall n m, Nat.le n m -> forall k, Nat.le (Nat.add n k) (Nat.add m k)
        let nm_add_le_r = self.unit_child_name("_nat_add_le_add_right");
        {
            let (fn_, n) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar();
            let (fh, h) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let le_nm = self.mk_app2(self.base.nat_le, n, m);
            let nk = self.mk_app2(self.base.nat_add, n, k);
            let mk = self.mk_app2(self.base.nat_add, m, k);
            let kn = self.mk_app2(self.base.nat_add, k, n);
            let km = self.mk_app2(self.base.nat_add, k, m);
            let goal = self.mk_app2(self.base.nat_le, nk, mk);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, le_nm, fh,
                        self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fk, goal))));
            // Step 1: kn <= km
            let p0 = self.mk_app4(self.base.nat_add_le_add_left, n, m, h, k);
            // Step 2: rewrite kn -> nk via Nat.add_comm k n
            let (fx, x) = self.fresh_fvar();
            let mot1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, x, km));
            let p1 = self.mk_eq_ndrec(nat, kn, mot1, p0, nk, self.mk_app2(self.base.nat_add_comm, k, n));
            // Step 3: rewrite km -> mk via Nat.add_comm k m
            let (fy, y) = self.fresh_fvar();
            let mot2 = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, self.mk_app2(self.base.nat_le, nk, y));
            let body = self.mk_eq_ndrec(nat, km, mot2, p1, mk, self.mk_app2(self.base.nat_add_comm, k, m));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_nm, fh,
                        self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, body))));
            self.record_thm(nm_add_le_r, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_add_le_add_right = self.arena.const_term(nm_add_le_r, &[]);

        // 8. nat_mul_zero : forall n : Nat, Eq Nat (Nat.mul n 0) 0
        let nm_mul_zero = self.unit_child_name("_nat_mul_zero");
        {
            let (fn_, n) = self.fresh_fvar();
            let nz = self.mk_app2(self.base.nat_mul, n, zero);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_, self.mk_eq(nat, nz, zero));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_, self.mk_eq_refl(nat, zero));
            self.record_thm(nm_mul_zero, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_zero = self.arena.const_term(nm_mul_zero, &[]);

        // 9. nat_zero_mul : forall n : Nat, Eq Nat (Nat.mul 0 n) 0
        let nm_zero_mul = self.unit_child_name("_nat_zero_mul");
        {
            let (fn_, n) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let zn = self.mk_app2(self.base.nat_mul, zero, n);
            let zk = self.mk_app2(self.base.nat_mul, zero, k);
            let eq_zk = self.mk_eq(nat, zk, zero);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_, self.mk_eq(nat, zn, zero));
            let motive = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fk, eq_zk);
            let base_br = self.mk_eq_refl(nat, zero);
            let (fih, ih) = self.fresh_fvar();
            let step_br = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_zk, fih, ih));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, n);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_, body);
            self.record_thm(nm_zero_mul, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_zero_mul = self.arena.const_term(nm_zero_mul, &[]);

        // 10. nat_succ_mul : forall n m, Eq Nat (Nat.mul (Nat.succ n) m) (Nat.add (Nat.mul n m) m)
        let nm_succ_mul = self.unit_child_name("_nat_succ_mul");
        {
            let (fn_, n) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar();
            let sn = self.arena.app(self.base.nat_succ, n);
            let (fk, k) = self.fresh_fvar();
            let sn_k = self.mk_app2(self.base.nat_mul, sn, k);
            let nk = self.mk_app2(self.base.nat_mul, n, k);
            let nk_k = self.mk_app2(self.base.nat_add, nk, k);
            let eq_k = self.mk_eq(nat, sn_k, nk_k);

            let sn_m = self.mk_app2(self.base.nat_mul, sn, m);
            let nm_m = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_mul, n, m), m);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm, self.mk_eq(nat, sn_m, nm_m)));

            let motive = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, eq_k);
            let base_br = self.mk_eq_refl(nat, zero);
            let (fih, ih) = self.fresh_fvar();
            // In succ k:
            //   (sn * k) + n = ((n * k) + k) + n  [congrArg (fun x => x + n) ih]
            //                = (n * k) + (k + n)  [Nat.add_assoc]
            //                = (n * k) + (n + k)  [congrArg (fun x => (n*k) + x) (Nat.add_comm k n)]
            //                = ((n * k) + n) + k  [Eq.symm (Nat.add_assoc (n*k) n k)]
            // then congrArg Nat.succ!
            let (fx, x) = self.fresh_fvar();
            let f_add_n = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, n));
            let s1 = self.mk_congr_arg(nat, nat, sn_k, nk_k, f_add_n, ih);
            let t0 = self.mk_app2(self.base.nat_add, sn_k, n);
            let t1 = self.mk_app2(self.base.nat_add, nk_k, n);
            let kn = self.mk_app2(self.base.nat_add, k, n);
            let nk_plus_kn = self.mk_app2(self.base.nat_add, nk, kn);
            let s2 = self.mk_app3(self.base.nat_add_assoc, nk, k, n);
            let p12 = self.mk_eq_trans(nat, t0, t1, nk_plus_kn, s1, s2);

            let (fy, y) = self.fresh_fvar();
            let f_nk_add = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, self.mk_app2(self.base.nat_add, nk, y));
            let n_plus_k = self.mk_app2(self.base.nat_add, n, k);
            let nk_plus_nk = self.mk_app2(self.base.nat_add, nk, n_plus_k);
            let s3 = self.mk_congr_arg(nat, nat, kn, n_plus_k, f_nk_add, self.mk_app2(self.base.nat_add_comm, k, n));
            let p123 = self.mk_eq_trans(nat, t0, nk_plus_kn, nk_plus_nk, p12, s3);

            let nk_n = self.mk_app2(self.base.nat_add, nk, n);
            let t4 = self.mk_app2(self.base.nat_add, nk_n, k);
            let s4 = self.mk_eq_symm(nat, t4, nk_plus_nk, self.mk_app3(self.base.nat_add_assoc, nk, n, k));
            let p1234 = self.mk_eq_trans(nat, t0, nk_plus_nk, t4, p123, s4);
            let step_body = self.mk_congr_arg(nat, nat, t0, t4, self.base.nat_succ, p1234);

            let step_br = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_k, fih, step_body));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, m);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm, body));
            self.record_thm(nm_succ_mul, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_succ_mul = self.arena.const_term(nm_succ_mul, &[]);

        // 11. nat_mul_comm : forall n m, Eq Nat (Nat.mul n m) (Nat.mul m n)
        let nm_mul_comm = self.unit_child_name("_nat_mul_comm");
        {
            let (fn_, n) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let nk = self.mk_app2(self.base.nat_mul, n, k);
            let kn = self.mk_app2(self.base.nat_mul, k, n);
            let eq_k = self.mk_eq(nat, nk, kn);

            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_eq(nat, self.mk_app2(self.base.nat_mul, n, m), self.mk_app2(self.base.nat_mul, m, n))));
            let motive = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, eq_k);
            let base_br = self.mk_eq_symm(nat, self.mk_app2(self.base.nat_mul, zero, n), zero,
                self.arena.app(self.helpers.nat_zero_mul, n));
            let (fih, ih) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let f_add_n = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, n));
            let nk_n = self.mk_app2(self.base.nat_add, nk, n);
            let kn_n = self.mk_app2(self.base.nat_add, kn, n);
            let sk_n = self.mk_app2(self.base.nat_mul, self.arena.app(self.base.nat_succ, k), n);
            let s1 = self.mk_congr_arg(nat, nat, nk, kn, f_add_n, ih);
            let s2 = self.mk_eq_symm(nat, sk_n, kn_n, self.mk_app2(self.helpers.nat_succ_mul, k, n));
            let step_body = self.mk_eq_trans(nat, nk_n, kn_n, sk_n, s1, s2);
            let step_br = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_k, fih, step_body));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, m);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fn_,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm, body));
            self.record_thm(nm_mul_comm, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_comm = self.arena.const_term(nm_mul_comm, &[]);

        // 12. nat_left_distrib : forall a b c, Eq Nat (a * (b + c)) (a * b + a * c)
        let nm_ldist = self.unit_child_name("_nat_left_distrib");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let ab = self.mk_app2(self.base.nat_mul, a, b);
            let ak = self.mk_app2(self.base.nat_mul, a, k);
            let lhs_k = self.mk_app2(self.base.nat_mul, a, self.mk_app2(self.base.nat_add, b, k));
            let rhs_k = self.mk_app2(self.base.nat_add, ab, ak);
            let eq_k = self.mk_eq(nat, lhs_k, rhs_k);

            let lhs_c = self.mk_app2(self.base.nat_mul, a, self.mk_app2(self.base.nat_add, b, c));
            let rhs_c = self.mk_app2(self.base.nat_add, ab, self.mk_app2(self.base.nat_mul, a, c));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, self.mk_eq(nat, lhs_c, rhs_c))));

            let motive = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, eq_k);
            let base_br = self.mk_eq_refl(nat, ab);
            let (fih, ih) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let f_add_a = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, a));
            let s1 = self.mk_congr_arg(nat, nat, lhs_k, rhs_k, f_add_a, ih);
            let t0 = self.mk_app2(self.base.nat_add, lhs_k, a);
            let t1 = self.mk_app2(self.base.nat_add, rhs_k, a);
            let t2 = self.mk_app2(self.base.nat_add, ab, self.mk_app2(self.base.nat_add, ak, a));
            let s2 = self.mk_app3(self.base.nat_add_assoc, ab, ak, a);
            let step_body = self.mk_eq_trans(nat, t0, t1, t2, s1, s2);
            let step_br = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_k, fih, step_body));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, c);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_ldist, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_left_distrib = self.arena.const_term(nm_ldist, &[]);

        // 13. nat_right_distrib : forall a b c, Eq Nat ((a + b) * c) (a * c + b * c)
        let nm_rdist = self.unit_child_name("_nat_right_distrib");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let ab = self.mk_app2(self.base.nat_add, a, b);
            let t0 = self.mk_app2(self.base.nat_mul, ab, c);
            let t1 = self.mk_app2(self.base.nat_mul, c, ab);
            let ca = self.mk_app2(self.base.nat_mul, c, a);
            let cb = self.mk_app2(self.base.nat_mul, c, b);
            let ac = self.mk_app2(self.base.nat_mul, a, c);
            let bc = self.mk_app2(self.base.nat_mul, b, c);
            let t2 = self.mk_app2(self.base.nat_add, ca, cb);
            let t3 = self.mk_app2(self.base.nat_add, ac, cb);
            let t4 = self.mk_app2(self.base.nat_add, ac, bc);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, self.mk_eq(nat, t0, t4))));
            let s1 = self.mk_app2(self.helpers.nat_mul_comm, ab, c);
            let s2 = self.mk_app3(self.helpers.nat_left_distrib, c, a, b);
            let p12 = self.mk_eq_trans(nat, t0, t1, t2, s1, s2);
            let (fx, x) = self.fresh_fvar();
            let f1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, cb));
            let s3 = self.mk_congr_arg(nat, nat, ca, ac, f1, self.mk_app2(self.helpers.nat_mul_comm, c, a));
            let p123 = self.mk_eq_trans(nat, t0, t2, t3, p12, s3);
            let (fy, y) = self.fresh_fvar();
            let f2 = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, self.mk_app2(self.base.nat_add, ac, y));
            let s4 = self.mk_congr_arg(nat, nat, cb, bc, f2, self.mk_app2(self.helpers.nat_mul_comm, c, b));
            let body = self.mk_eq_trans(nat, t0, t3, t4, p123, s4);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_rdist, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_right_distrib = self.arena.const_term(nm_rdist, &[]);

        // 14. nat_mul_assoc : forall a b c, Eq Nat ((a * b) * c) (a * (b * c))
        let nm_massoc = self.unit_child_name("_nat_mul_assoc");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let ab = self.mk_app2(self.base.nat_mul, a, b);
            let bk = self.mk_app2(self.base.nat_mul, b, k);
            let lhs_k = self.mk_app2(self.base.nat_mul, ab, k);
            let rhs_k = self.mk_app2(self.base.nat_mul, a, bk);
            let eq_k = self.mk_eq(nat, lhs_k, rhs_k);
            let lhs_c = self.mk_app2(self.base.nat_mul, ab, c);
            let rhs_c = self.mk_app2(self.base.nat_mul, a, self.mk_app2(self.base.nat_mul, b, c));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, self.mk_eq(nat, lhs_c, rhs_c))));
            let motive = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, eq_k);
            let base_br = self.mk_eq_refl(nat, zero);
            let (fih, ih) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let f_add_ab = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, ab));
            let t0 = self.mk_app2(self.base.nat_add, lhs_k, ab);
            let t1 = self.mk_app2(self.base.nat_add, rhs_k, ab);
            let t2 = self.mk_app2(self.base.nat_mul, a, self.mk_app2(self.base.nat_add, bk, b));
            let s1 = self.mk_congr_arg(nat, nat, lhs_k, rhs_k, f_add_ab, ih);
            let s2 = self.mk_eq_symm(nat, t2, t1, self.mk_app3(self.helpers.nat_left_distrib, a, bk, b));
            let step_body = self.mk_eq_trans(nat, t0, t1, t2, s1, s2);
            let step_br = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_k, fih, step_body));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, c);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_massoc, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_assoc = self.arena.const_term(nm_massoc, &[]);

        // 14b. nat_mul_left_comm : forall a b c, Eq Nat (Nat.mul a (Nat.mul b c)) (Nat.mul b (Nat.mul a c))
        let nm_mlc = self.unit_child_name("_nat_mul_left_comm");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let ab = self.mk_app2(self.base.nat_mul, a, b);
            let ba = self.mk_app2(self.base.nat_mul, b, a);
            let bc = self.mk_app2(self.base.nat_mul, b, c);
            let ac = self.mk_app2(self.base.nat_mul, a, c);
            let lhs = self.mk_app2(self.base.nat_mul, a, bc);
            let t1 = self.mk_app2(self.base.nat_mul, ab, c);
            let t2 = self.mk_app2(self.base.nat_mul, ba, c);
            let rhs = self.mk_app2(self.base.nat_mul, b, ac);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, self.mk_eq(nat, lhs, rhs))));
            let p1 = self.mk_eq_symm(nat, t1, lhs, self.mk_app3(self.helpers.nat_mul_assoc, a, b, c));
            let (fx, x) = self.fresh_fvar();
            let f1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_mul, x, c));
            let p2 = self.mk_congr_arg(nat, nat, ab, ba, f1, self.mk_app2(self.helpers.nat_mul_comm, a, b));
            let p3 = self.mk_app3(self.helpers.nat_mul_assoc, b, a, c);
            let body = self.mk_eq_trans(nat, lhs, t1, rhs, p1, self.mk_eq_trans(nat, t1, t2, rhs, p2, p3));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_mlc, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_left_comm = self.arena.const_term(nm_mlc, &[]);

        // 15. nat_pow_add : forall a m n, Eq Nat (Nat.pow a (Nat.add m n)) (Nat.mul (Nat.pow a m) (Nat.pow a n))
        let nm_pow_add = self.unit_child_name("_nat_pow_add");
        {
            let (fa, a) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar();
            let (fn_, n) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar();
            let am = self.mk_app2(self.base.nat_pow, a, m);
            let ak = self.mk_app2(self.base.nat_pow, a, k);
            let lhs_k = self.mk_app2(self.base.nat_pow, a, self.mk_app2(self.base.nat_add, m, k));
            let rhs_k = self.mk_app2(self.base.nat_mul, am, ak);
            let eq_k = self.mk_eq(nat, lhs_k, rhs_k);
            let lhs_n = self.mk_app2(self.base.nat_pow, a, self.mk_app2(self.base.nat_add, m, n));
            let rhs_n = self.mk_app2(self.base.nat_mul, am, self.mk_app2(self.base.nat_pow, a, n));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fn_, self.mk_eq(nat, lhs_n, rhs_n))));
            let motive = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk, eq_k);
            // base: a^(m+0) = a^m, a^m * 1 = 0 + a^m -> Eq.symm (Nat.zero_add am)
            let zero_am = self.mk_app2(self.base.nat_add, zero, am);
            let base_br = self.mk_eq_symm(nat, zero_am, am, self.arena.app(self.base.nat_zero_add, am));
            let (fih, ih) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let f_mul_a = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_mul, x, a));
            let t0 = self.mk_app2(self.base.nat_mul, lhs_k, a);
            let t1 = self.mk_app2(self.base.nat_mul, rhs_k, a);
            let t2 = self.mk_app2(self.base.nat_mul, am, self.mk_app2(self.base.nat_mul, ak, a));
            let s1 = self.mk_congr_arg(nat, nat, lhs_k, rhs_k, f_mul_a, ih);
            let s2 = self.mk_app3(self.helpers.nat_mul_assoc, am, ak, a);
            let step_body = self.mk_eq_trans(nat, t0, t1, t2, s1, s2);
            let step_br = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, eq_k, fih, step_body));
            let body = self.mk_app4(self.base.nat_rec_0, motive, base_br, step_br, n);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fn_, body)));
            self.record_thm(nm_pow_add, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_pow_add = self.arena.const_term(nm_pow_add, &[]);

        // 16. nat_max : Nat -> Nat -> Nat := fun a b => ite Nat (Nat.le a b) (Nat.decLe a b) b a
        let nm_max = self.unit_child_name("_nat_max");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let ty = self.mk_arrow(nat, self.mk_arrow(nat, nat));
            let cond = self.mk_app2(self.base.nat_le, a, b);
            let dec = self.mk_app2(self.base.nat_dec_le, a, b);
            let body = self.mk_app5(self.base.ite_1, nat, cond, dec, b, a);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, body));
            self.record_def(nm_max, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.nat_max_name = nm_max;
        self.helpers.nat_max_def = self.arena.const_term(nm_max, &[]);

        // 17. nat_le_max_left : forall a b, Nat.le a (_nat_max a b)
        let nm_le_max_l = self.unit_child_name("_nat_le_max_left");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let c_ab = self.mk_app2(self.base.nat_le, a, b);
            let d_ab = self.mk_app2(self.base.nat_dec_le, a, b);
            let ite_ab = self.mk_app5(self.base.ite_1, nat, c_ab, d_ab, b, a);
            let max_ab = self.mk_app2(self.helpers.nat_max_def, a, b);
            let goal = self.mk_app2(self.base.nat_le, a, max_ab);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb, goal));
            let (fx, x) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, a, x));
            let (fh, h) = self.fresh_fvar();
            let eq_l = self.mk_eq_symm(nat, ite_ab, b, self.mk_app6(self.base.ite_eq_left_1, c_ab, d_ab, h, nat, b, a));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_ab, fh,
                self.mk_eq_ndrec(nat, b, mot, h, ite_ab, eq_l));
            let not_c = self.arena.app(self.base.not_c, c_ab);
            let (fnh, nh) = self.fresh_fvar();
            let eq_r = self.mk_eq_symm(nat, ite_ab, a, self.mk_app6(self.base.ite_eq_right_1, c_ab, d_ab, nh, nat, b, a));
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fnh,
                self.mk_eq_ndrec(nat, a, mot, self.arena.app(self.base.nat_le_refl, a), ite_ab, eq_r));
            let body = self.mk_app5(self.base.decidable_by_cases_0, c_ab, goal, d_ab, br_t, br_f);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, body));
            self.record_thm(nm_le_max_l, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_le_max_left = self.arena.const_term(nm_le_max_l, &[]);

        // 18. nat_le_max_right : forall a b, Nat.le b (_nat_max a b)
        let nm_le_max_r = self.unit_child_name("_nat_le_max_right");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let c_ab = self.mk_app2(self.base.nat_le, a, b);
            let d_ab = self.mk_app2(self.base.nat_dec_le, a, b);
            let ite_ab = self.mk_app5(self.base.ite_1, nat, c_ab, d_ab, b, a);
            let max_ab = self.mk_app2(self.helpers.nat_max_def, a, b);
            let goal = self.mk_app2(self.base.nat_le, b, max_ab);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb, goal));
            let (fx, x) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, b, x));
            let (fh, h) = self.fresh_fvar();
            let eq_l = self.mk_eq_symm(nat, ite_ab, b, self.mk_app6(self.base.ite_eq_left_1, c_ab, d_ab, h, nat, b, a));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_ab, fh,
                self.mk_eq_ndrec(nat, b, mot, self.arena.app(self.base.nat_le_refl, b), ite_ab, eq_l));
            let not_c = self.arena.app(self.base.not_c, c_ab);
            let (fnh, nh) = self.fresh_fvar();
            let lt_ba = self.mk_app3(self.base.nat_lt_of_not_le, a, b, nh);
            let le_ba = self.mk_app3(self.base.nat_le_of_succ_le, b, a, lt_ba);
            let eq_r = self.mk_eq_symm(nat, ite_ab, a, self.mk_app6(self.base.ite_eq_right_1, c_ab, d_ab, nh, nat, b, a));
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fnh,
                self.mk_eq_ndrec(nat, a, mot, le_ba, ite_ab, eq_r));
            let body = self.mk_app5(self.base.decidable_by_cases_0, c_ab, goal, d_ab, br_t, br_f);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, body));
            self.record_thm(nm_le_max_r, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_le_max_right = self.arena.const_term(nm_le_max_r, &[]);

        // 19. nat_max_comm : forall a b, Eq Nat (_nat_max a b) (_nat_max b a)
        let nm_max_comm = self.unit_child_name("_nat_max_comm");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let c_ab = self.mk_app2(self.base.nat_le, a, b);
            let d_ab = self.mk_app2(self.base.nat_dec_le, a, b);
            let c_ba = self.mk_app2(self.base.nat_le, b, a);
            let d_ba = self.mk_app2(self.base.nat_dec_le, b, a);
            let ite_ab = self.mk_app5(self.base.ite_1, nat, c_ab, d_ab, b, a);
            let ite_ba = self.mk_app5(self.base.ite_1, nat, c_ba, d_ba, a, b);
            let max_ab = self.mk_app2(self.helpers.nat_max_def, a, b);
            let max_ba = self.mk_app2(self.helpers.nat_max_def, b, a);
            let goal = self.mk_eq(nat, max_ab, max_ba);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb, goal));

            let (fhab, hab) = self.fresh_fvar();
            let (fhba, hba) = self.fresh_fvar();
            let (fnhab, nhab) = self.fresh_fvar();
            let (fnhba, nhba) = self.fresh_fvar();
            let not_ab = self.arena.app(self.base.not_c, c_ab);
            let not_ba = self.arena.app(self.base.not_c, c_ba);

            // (hab, hba): ite_ab = b = a = ite_ba
            let e_ab_b = self.mk_app6(self.base.ite_eq_left_1, c_ab, d_ab, hab, nat, b, a);
            let e_ba_a = self.mk_app6(self.base.ite_eq_left_1, c_ba, d_ba, hba, nat, a, b);
            let e_b_a = self.mk_app4(self.helpers.nat_le_antisymm, b, a, hba, hab);
            let p_tt = self.mk_eq_trans(nat, ite_ab, b, ite_ba, e_ab_b,
                self.mk_eq_trans(nat, b, a, ite_ba, e_b_a, self.mk_eq_symm(nat, ite_ba, a, e_ba_a)));
            // (hab, nhba): ite_ab = b = ite_ba
            let e_ba_b = self.mk_app6(self.base.ite_eq_right_1, c_ba, d_ba, nhba, nat, a, b);
            let p_tf = self.mk_eq_trans(nat, ite_ab, b, ite_ba, e_ab_b, self.mk_eq_symm(nat, ite_ba, b, e_ba_b));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_ab, fhab,
                self.mk_app5(self.base.decidable_by_cases_0, c_ba, goal, d_ba,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_ba, fhba, p_tt),
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_ba, fnhba, p_tf)));

            // (nhab, hba): ite_ab = a = ite_ba
            let e_ab_a = self.mk_app6(self.base.ite_eq_right_1, c_ab, d_ab, nhab, nat, b, a);
            let p_ft = self.mk_eq_trans(nat, ite_ab, a, ite_ba, e_ab_a, self.mk_eq_symm(nat, ite_ba, a, e_ba_a));
            // (nhab, nhba): impossible since ~a<=b => b < a => b <= a
            let lt_ba = self.mk_app3(self.base.nat_lt_of_not_le, a, b, nhab);
            let le_ba = self.mk_app3(self.base.nat_le_of_succ_le, b, a, lt_ba);
            let p_ff = self.mk_app4(self.base.absurd_0, c_ba, goal, le_ba, nhba);
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_ab, fnhab,
                self.mk_app5(self.base.decidable_by_cases_0, c_ba, goal, d_ba,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_ba, fhba, p_ft),
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_ba, fnhba, p_ff)));

            let body = self.mk_app5(self.base.decidable_by_cases_0, c_ab, goal, d_ab, br_t, br_f);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, body));
            self.record_thm(nm_max_comm, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_max_comm = self.arena.const_term(nm_max_comm, &[]);

        // 20. nat_max_assoc : forall a b c, Eq Nat (_nat_max (_nat_max a b) c) (_nat_max a (_nat_max b c))
        let nm_max_assoc = self.unit_child_name("_nat_max_assoc");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let mab = self.mk_app2(self.helpers.nat_max_def, a, b);
            let mbc = self.mk_app2(self.helpers.nat_max_def, b, c);
            let lhs = self.mk_app2(self.helpers.nat_max_def, mab, c);
            let rhs = self.mk_app2(self.helpers.nat_max_def, a, mbc);
            let goal = self.mk_eq(nat, lhs, rhs);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, goal)));
            // Prove via nat_le_antisymm (lhs <= rhs) (rhs <= lhs):
            // Helper closure inline: max x y <= z from x <= z and y <= z via byCases!
            let le_a_rhs = self.mk_app2(self.helpers.nat_le_max_left, a, mbc);
            let le_mbc_rhs = self.mk_app2(self.helpers.nat_le_max_right, a, mbc);
            let le_b_rhs = self.mk_app5(self.base.nat_le_trans, b, mbc, rhs, self.mk_app2(self.helpers.nat_le_max_left, b, c), le_mbc_rhs);
            let le_c_rhs = self.mk_app5(self.base.nat_le_trans, c, mbc, rhs, self.mk_app2(self.helpers.nat_le_max_right, b, c), le_mbc_rhs);
            let le_mab_rhs = self.prove_max_le_bound(a, b, rhs, le_a_rhs, le_b_rhs);
            let le_lhs_rhs = self.prove_max_le_bound(mab, c, rhs, le_mab_rhs, le_c_rhs);

            let le_mab_lhs = self.mk_app2(self.helpers.nat_le_max_left, mab, c);
            let le_c_lhs = self.mk_app2(self.helpers.nat_le_max_right, mab, c);
            let le_a_lhs = self.mk_app5(self.base.nat_le_trans, a, mab, lhs, self.mk_app2(self.helpers.nat_le_max_left, a, b), le_mab_lhs);
            let le_b_lhs = self.mk_app5(self.base.nat_le_trans, b, mab, lhs, self.mk_app2(self.helpers.nat_le_max_right, a, b), le_mab_lhs);
            let le_mbc_lhs = self.prove_max_le_bound(b, c, lhs, le_b_lhs, le_c_lhs);
            let le_rhs_lhs = self.prove_max_le_bound(a, mbc, lhs, le_a_lhs, le_mbc_lhs);

            let body = self.mk_app4(self.helpers.nat_le_antisymm, lhs, rhs, le_lhs_rhs, le_rhs_lhs);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_max_assoc, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_max_assoc = self.arena.const_term(nm_max_assoc, &[]);

        // 21. _inst_dec_not : forall p, Decidable p -> Decidable (Not p)
        let nm_dec_not = self.unit_child_name("_inst_dec_not");
        {
            let (fp, p) = self.fresh_fvar();
            let dec_p = self.arena.app(self.base.decidable_c, p);
            let not_p = self.arena.app(self.base.not_c, p);
            let dec_not_p = self.arena.app(self.base.decidable_c, not_p);
            let (fdp, dp) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, self.base.prop_ty, fp,
                self.mk_forall_fv(self.base.nm_h, BinderInfo::Default, dec_p, fdp, dec_not_p));
            let (fhp, hp) = self.fresh_fvar();
            let (fhnp1, hnp1) = self.fresh_fvar();
            let not_not_p = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_p, fhnp1, self.arena.app(hnp1, hp));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, p, fhp,
                self.mk_app2(self.base.decidable_is_false, not_p, not_not_p));
            let (fhnp2, hnp2) = self.fresh_fvar();
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_p, fhnp2,
                self.mk_app2(self.base.decidable_is_true, not_p, hnp2));
            let body = self.mk_app5(self.base.decidable_by_cases_1, p, dec_not_p, dp, br_t, br_f);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, self.base.prop_ty, fp,
                self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, dec_p, fdp, body));
            self.record_def(nm_dec_not, Vec::new(), ty, val, DefHints::Abbrev);
        }
        self.helpers.inst_dec_not = self.arena.const_term(nm_dec_not, &[]);

        // 22. _nat_succ_inj : forall a b, Eq Nat (Nat.succ a) (Nat.succ b) -> Eq Nat a b
        let nm_succ_inj = self.unit_child_name("_nat_succ_inj");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let sa = self.arena.app(self.base.nat_succ, a);
            let sb = self.arena.app(self.base.nat_succ, b);
            let eq_s = self.mk_eq(nat, sa, sb);
            let eq_ab = self.mk_eq(nat, a, b);
            let (fh, h) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_arrow(eq_s, eq_ab)));
            let body = self.mk_congr_arg(nat, nat, sa, sb, self.base.nat_pred, h);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, eq_s, fh, body)));
            self.record_thm(nm_succ_inj, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_succ_inj = self.arena.const_term(nm_succ_inj, &[]);

        // 23. _nat_not_lt_of_le : forall a b, Nat.le b a -> Not (Nat.lt a b)
        let nm_not_lt = self.unit_child_name("_nat_not_lt_of_le");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let le_ba = self.mk_app2(self.base.nat_le, b, a);
            let lt_ab = self.mk_app2(self.base.nat_lt, a, b);
            let not_lt = self.arena.app(self.base.not_c, lt_ab);
            let (fhle, hle) = self.fresh_fvar();
            let (fhlt, hlt) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_arrow(le_ba, not_lt)));
            let lt_bb = self.mk_app5(self.base.nat_lt_of_le_of_lt, b, a, b, hle, hlt);
            let fals = self.mk_app2(self.base.nat_lt_irrefl, b, lt_bb);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ba, fhle,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_ab, fhlt, fals))));
            self.record_thm(nm_not_lt, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_not_lt_of_le = self.arena.const_term(nm_not_lt, &[]);

        // 24. _nat_le_of_not_lt : forall a b, Not (Nat.lt a b) -> Nat.le b a
        let nm_le_not_lt = self.unit_child_name("_nat_le_of_not_lt");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let lt_ab = self.mk_app2(self.base.nat_lt, a, b);
            let not_lt = self.arena.app(self.base.not_c, lt_ab);
            let le_ba = self.mk_app2(self.base.nat_le, b, a);
            let (fhn, hn) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_arrow(not_lt, le_ba)));
            let disj = self.mk_app2(self.base.nat_lt_or_ge, a, b);
            let (fh1, h1) = self.fresh_fvar();
            let br1 = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_ab, fh1,
                self.mk_app2(self.base.false_elim_0, le_ba, self.arena.app(hn, h1)));
            let (fh2, h2) = self.fresh_fvar();
            let br2 = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ba, fh2, h2);
            let body = self.mk_app6(self.base.or_elim, lt_ab, le_ba, le_ba, disj, br1, br2);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_lt, fhn, body)));
            self.record_thm(nm_le_not_lt, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_le_of_not_lt = self.arena.const_term(nm_le_not_lt, &[]);

        // 26. _nat_max_zero_left : forall a, Eq Nat (_nat_max 0 a) a
        let nm_max_zl = self.unit_child_name("_nat_max_zero_left");
        {
            let (fa, a) = self.fresh_fvar();
            let z = self.arena.nat_lit(0u64);
            let m0a = self.mk_app2(self.helpers.nat_max_def, z, a);
            let c0a = self.mk_app2(self.base.nat_le, z, a);
            let d0a = self.mk_app2(self.base.nat_dec_le, z, a);
            let goal = self.mk_eq(nat, m0a, a);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa, goal);
            let body = self.mk_app6(self.base.ite_eq_left_1, c0a, d0a, self.arena.app(self.base.nat_zero_le, a), nat, a, z);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa, body);
            self.record_thm(nm_max_zl, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_max_zero_left = self.arena.const_term(nm_max_zl, &[]);

        // 27. _nat_max_zero_right : forall a, Eq Nat (_nat_max a 0) a
        let nm_max_zr = self.unit_child_name("_nat_max_zero_right");
        {
            let (fa, a) = self.fresh_fvar();
            let z = self.arena.nat_lit(0u64);
            let ma0 = self.mk_app2(self.helpers.nat_max_def, a, z);
            let m0a = self.mk_app2(self.helpers.nat_max_def, z, a);
            let goal = self.mk_eq(nat, ma0, a);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa, goal);
            let p1 = self.mk_app2(self.helpers.nat_max_comm, a, z);
            let p2 = self.arena.app(self.helpers.nat_max_zero_left, a);
            let body = self.mk_eq_trans(nat, ma0, m0a, a, p1, p2);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa, body);
            self.record_thm(nm_max_zr, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_max_zero_right = self.arena.const_term(nm_max_zr, &[]);
        self.ensure_nat_arith_helpers();
    }

    fn prove_nat_div_zero_eq(&mut self, n_t: TermId) -> TermId with Alloc {
        let nat = self.base.nat_ty;
        let z = self.arena.nat_lit(0u64);
        let one = self.arena.nat_lit(1u64);
        let p0 = self.mk_app2(self.base.nat_lt, z, z);
        let p1 = self.mk_app2(self.base.nat_le, z, n_t);
        let cnd = self.mk_app2(self.base.and_c, p0, p1);
        let dc = self.mk_app4(self.base.inst_dec_and, p0, p1, self.mk_app2(self.base.nat_dec_lt, z, z), self.mk_app2(self.base.nat_dec_le, z, n_t));
        let tv = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_sub, n_t, z), z), one);
        let it = self.mk_app5(self.base.ite_1, nat, cnd, dc, tv, z);
        let (fh_c, hc) = self.fresh_fvar();
        let nc = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cnd, fh_c,
            self.mk_app2(self.base.nat_lt_irrefl, z, self.mk_app3(self.base.and_left, p0, p1, hc)));
        self.mk_eq_trans(nat, self.mk_app2(self.base.nat_div, n_t, z), it, z,
            self.mk_app2(self.base.nat_div_eq_ite, n_t, z),
            self.mk_app6(self.base.ite_eq_right_1, cnd, dc, nc, nat, tv, z))
    }

    fn ensure_nat_arith_helpers(&mut self) with Alloc {
        let nat = self.base.nat_ty;

        // 28. _nat_add_sub_cancel : forall a b, Eq Nat (Nat.sub (Nat.add a b) b) a
        let nm_add_sub_c = self.unit_child_name("_nat_add_sub_cancel");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let goal = self.mk_eq(nat, self.mk_app2(self.base.nat_sub, self.mk_app2(self.base.nat_add, a, b), b), a);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb, goal));
            let mot = self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, goal);
            let z_pf = self.mk_eq_refl(nat, a);
            let (fk, k) = self.fresh_fvar();
            let ak = self.mk_app2(self.base.nat_add, a, k);
            let ak_sub_k = self.mk_app2(self.base.nat_sub, ak, k);
            let ih_ty = self.mk_eq(nat, ak_sub_k, a);
            let (fih, ih) = self.fresh_fvar();
            let s_lhs = self.mk_app2(self.base.nat_sub, self.arena.app(self.base.nat_succ, ak), self.arena.app(self.base.nat_succ, k));
            let s1 = self.mk_app2(self.base.nat_succ_sub_succ_eq_sub, ak, k);
            let s_body = self.mk_eq_trans(nat, s_lhs, ak_sub_k, a, s1, ih);
            let s_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih, s_body));
            let body = self.mk_app4(self.base.nat_rec_0, mot, z_pf, s_pf, b);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb, body));
            self.record_thm(nm_add_sub_c, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_add_sub_cancel = self.arena.const_term(nm_add_sub_c, &[]);

        // 29. _nat_lt_of_add_lt_add_right : forall a b c, Nat.lt (Nat.add a c) (Nat.add b c) -> Nat.lt a b
        let nm_lt_add_r = self.unit_child_name("_nat_lt_of_add_lt_add_right");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let h_ty = self.mk_app2(self.base.nat_lt, self.mk_app2(self.base.nat_add, a, c), self.mk_app2(self.base.nat_add, b, c));
            let lt_ab = self.mk_app2(self.base.nat_lt, a, b);
            let inner = self.mk_arrow(h_ty, lt_ab);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, inner)));
            let mot = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, inner);
            let (fh0, h0) = self.fresh_fvar();
            let z_pf = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_ab, fh0, h0);
            let (fk, k) = self.fresh_fvar();
            let ak = self.mk_app2(self.base.nat_add, a, k);
            let bk = self.mk_app2(self.base.nat_add, b, k);
            let lt_ak_bk = self.mk_app2(self.base.nat_lt, ak, bk);
            let ih_ty = self.mk_arrow(lt_ak_bk, lt_ab);
            let (fih, ih) = self.fresh_fvar();
            let lt_s = self.mk_app2(self.base.nat_lt, self.arena.app(self.base.nat_succ, ak), self.arena.app(self.base.nat_succ, bk));
            let (fhs, hs) = self.fresh_fvar();
            let step = self.arena.app(ih, self.mk_app3(self.base.nat_lt_of_succ_lt_succ, ak, bk, hs));
            let s_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_s, fhs, step)));
            let body = self.mk_app4(self.base.nat_rec_0, mot, z_pf, s_pf, c);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_lt_add_r, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_lt_of_add_lt_add_right = self.arena.const_term(nm_lt_add_r, &[]);

        // 30. _nat_mul_le_mul_right : forall a b c, Nat.le a b -> Nat.le (Nat.mul a c) (Nat.mul b c)
        let nm_mul_le_r = self.unit_child_name("_nat_mul_le_mul_right");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let le_ab = self.mk_app2(self.base.nat_le, a, b);
            let (fh, hle) = self.fresh_fvar();
            let goal = self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_mul, a, c), self.mk_app2(self.base.nat_mul, b, c));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc,
                        self.mk_arrow(le_ab, goal))));
            let mot = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, goal);
            let z_pf = self.arena.app(self.base.nat_le_refl, self.arena.nat_lit(0u64));
            let (fk, k) = self.fresh_fvar();
            let ak = self.mk_app2(self.base.nat_mul, a, k);
            let bk = self.mk_app2(self.base.nat_mul, b, k);
            let ih_ty = self.mk_app2(self.base.nat_le, ak, bk);
            let (fih, ih) = self.fresh_fvar();
            let aka = self.mk_app2(self.base.nat_add, ak, a);
            let bka = self.mk_app2(self.base.nat_add, bk, a);
            let bkb = self.mk_app2(self.base.nat_add, bk, b);
            let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, ak, bk, ih, a);
            let s2 = self.mk_app4(self.base.nat_add_le_add_left, a, b, hle, bk);
            let s_body = self.mk_app5(self.base.nat_le_trans, aka, bka, bkb, s1, s2);
            let s_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih, s_body));
            let body = self.mk_app4(self.base.nat_rec_0, mot, z_pf, s_pf, c);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ab, fh, body))));
            self.record_thm(nm_mul_le_r, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_le_mul_right = self.arena.const_term(nm_mul_le_r, &[]);

        // 31. _nat_mul_le_mul_left : forall a b c, Nat.le a b -> Nat.le (Nat.mul c a) (Nat.mul c b)
        let nm_mul_le_l = self.unit_child_name("_nat_mul_le_mul_left");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let le_ab = self.mk_app2(self.base.nat_le, a, b);
            let (fh, hle) = self.fresh_fvar();
            let ac = self.mk_app2(self.base.nat_mul, a, c);
            let bc = self.mk_app2(self.base.nat_mul, b, c);
            let ca = self.mk_app2(self.base.nat_mul, c, a);
            let cb = self.mk_app2(self.base.nat_mul, c, b);
            let goal = self.mk_app2(self.base.nat_le, ca, cb);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc,
                        self.mk_arrow(le_ab, goal))));
            let base_le = self.mk_app4(self.helpers.nat_mul_le_mul_right, a, b, c, hle);
            let (fx, x) = self.fresh_fvar();
            let m1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, x, bc));
            let s1 = self.mk_eq_ndrec(nat, ac, m1, base_le, ca, self.mk_app2(self.helpers.nat_mul_comm, a, c));
            let (fy, y) = self.fresh_fvar();
            let m2 = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, self.mk_app2(self.base.nat_le, ca, y));
            let body = self.mk_eq_ndrec(nat, bc, m2, s1, cb, self.mk_app2(self.helpers.nat_mul_comm, b, c));
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ab, fh, body))));
            self.record_thm(nm_mul_le_l, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_le_mul_left = self.arena.const_term(nm_mul_le_l, &[]);

        // 32. _nat_pow_mono : forall a m n, Nat.lt 0 a -> Nat.le m n -> Nat.le (Nat.pow a m) (Nat.pow a n)
        let nm_pow_mono = self.unit_child_name("_nat_pow_mono");
        {
            let z = self.arena.nat_lit(0u64);
            let one = self.arena.nat_lit(1u64);
            let (fa, a) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar();
            let (fn_, n) = self.fresh_fvar();
            let pos_a = self.mk_app2(self.base.nat_lt, z, a);
            let le_mn = self.mk_app2(self.base.nat_le, m, n);
            let goal_mn = self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_pow, a, m), self.mk_app2(self.base.nat_pow, a, n));
            let inner = self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm, self.mk_arrow(le_mn, goal_mn));
            let (fhpos, hpos) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fn_,
                        self.mk_arrow(pos_a, self.mk_arrow(le_mn, goal_mn)))));
            let mot = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fn_, inner);
            // n = 0 case: m <= 0 -> m = 0 -> a^m <= a^0
            let (fm0, m0) = self.fresh_fvar();
            let le_m0 = self.mk_app2(self.base.nat_le, m0, z);
            let (fh0, h0) = self.fresh_fvar();
            let eq_m0 = self.mk_app4(self.helpers.nat_le_antisymm, m0, z, h0, self.arena.app(self.base.nat_zero_le, m0));
            let sym_m0 = self.mk_eq_symm(nat, m0, z, eq_m0);
            let (fx0, x0) = self.fresh_fvar();
            let m_eq0 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx0,
                self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_pow, a, x0), one));
            let z_body = self.mk_eq_ndrec(nat, z, m_eq0, self.arena.app(self.base.nat_le_refl, one), m0, sym_m0);
            let z_pf = self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm0,
                self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_m0, fh0, z_body));
            // n = succ k case
            let (fk, k) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let ih_ty = self.subst_fvar(inner, fn_, k);
            let (fih, ih) = self.fresh_fvar();
            let (fm1, m1) = self.fresh_fvar();
            let le_m1_sk = self.mk_app2(self.base.nat_le, m1, sk);
            let (fh1, h1) = self.fresh_fvar();
            let pam1 = self.mk_app2(self.base.nat_pow, a, m1);
            let pak = self.mk_app2(self.base.nat_pow, a, k);
            let pask = self.mk_app2(self.base.nat_pow, a, sk);
            let goal_s = self.mk_app2(self.base.nat_le, pam1, pask);
            let eq_or_lt = self.mk_app3(self.base.nat_eq_or_lt_of_le, m1, sk, h1);
            let p_eq = self.mk_eq(nat, m1, sk);
            let p_lt = self.mk_app2(self.base.nat_lt, m1, sk);
            // Left: m1 = succ k
            let (fheq, heq) = self.fresh_fvar();
            let sym_eq = self.mk_eq_symm(nat, m1, sk, heq);
            let (fx1, x1) = self.fresh_fvar();
            let m_eq1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx1,
                self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_pow, a, x1), pask));
            let br_eq = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, p_eq, fheq,
                self.mk_eq_ndrec(nat, sk, m_eq1, self.arena.app(self.base.nat_le_refl, pask), m1, sym_eq));
            // Right: m1 < succ k -> m1 <= k -> a^m1 <= a^k <= a^k * a
            let (fhlt, hlt) = self.fresh_fvar();
            let le_m1_k = self.mk_app3(self.base.nat_le_of_succ_le_succ, m1, k, hlt);
            let le_am1_ak = self.mk_app2(ih, m1, le_m1_k);
            // 1 <= a is def-eq to 0 < a (`hpos`)! So a^k * 1 <= a^k * a
            let ak_mul_1 = self.mk_app2(self.base.nat_mul, pak, one);
            let le_ak1_aka = self.mk_app4(self.helpers.nat_mul_le_mul_left, one, a, pak, hpos);
            let (fx2, x2) = self.fresh_fvar();
            let m_zadd = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx2,
                self.mk_app2(self.base.nat_le, x2, pask));
            let le_ak_ask = self.mk_eq_ndrec(nat, ak_mul_1, m_zadd, le_ak1_aka, pak, self.arena.app(self.base.nat_zero_add, pak));
            let br_lt = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, p_lt, fhlt,
                self.mk_app5(self.base.nat_le_trans, pam1, pak, pask, le_am1_ak, le_ak_ask));
            let s_body = self.mk_app6(self.base.or_elim, p_eq, p_lt, goal_s, eq_or_lt, br_eq, br_lt);
            let s_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                    self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm1,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_m1_sk, fh1, s_body))));
            let (fhmn, hmn) = self.fresh_fvar();
            let rec_call = self.mk_app4(self.base.nat_rec_0, mot, z_pf, s_pf, n);
            let body = self.mk_app2(rec_call, m, hmn);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fm,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fn_,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_a, fhpos,
                            self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_mn, fhmn, body)))));
            self.record_thm(nm_pow_mono, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_pow_mono = self.arena.const_term(nm_pow_mono, &[]);

        // 33. _nat_div_eq_zero_of_lt : forall x y, Nat.lt x y -> Eq Nat (Nat.div x y) 0
        let nm_div_z = self.unit_child_name("_nat_div_eq_zero_of_lt");
        {
            let z = self.arena.nat_lit(0u64);
            let one = self.arena.nat_lit(1u64);
            let (fx, x) = self.fresh_fvar();
            let (fy, y) = self.fresh_fvar();
            let lt_xy = self.mk_app2(self.base.nat_lt, x, y);
            let (fh, hlt) = self.fresh_fvar();
            let div_xy = self.mk_app2(self.base.nat_div, x, y);
            let goal = self.mk_eq(nat, div_xy, z);
            let ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, nat, fy,
                    self.mk_arrow(lt_xy, goal)));
            let p0 = self.mk_app2(self.base.nat_lt, z, y);
            let p1 = self.mk_app2(self.base.nat_le, y, x);
            let cond = self.mk_app2(self.base.and_c, p0, p1);
            let dec = self.mk_app4(self.base.inst_dec_and, p0, p1, self.mk_app2(self.base.nat_dec_lt, z, y), self.mk_app2(self.base.nat_dec_le, y, x));
            let then_v = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_sub, x, y), y), one);
            let ite_t = self.mk_app5(self.base.ite_1, nat, cond, dec, then_v, z);
            let (fhc, hc) = self.fresh_fvar();
            let hyx = self.mk_app3(self.base.and_right, p0, p1, hc);
            let lt_xx = self.mk_app5(self.base.nat_lt_of_lt_of_le, x, y, x, hlt, hyx);
            let not_c = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cond, fhc, self.mk_app2(self.base.nat_lt_irrefl, x, lt_xx));
            let s1 = self.mk_app2(self.base.nat_div_eq_ite, x, y);
            let s2 = self.mk_app6(self.base.ite_eq_right_1, cond, dec, not_c, nat, then_v, z);
            let body = self.mk_eq_trans(nat, div_xy, ite_t, z, s1, s2);
            let pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_xy, fh, body)));
            self.record_thm(nm_div_z, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_div_eq_zero_of_lt = self.arena.const_term(nm_div_z, &[]);

        // 34. _nat_mul_div_le : forall x y, Nat.le (Nat.mul y (Nat.div x y)) x
        let nm_mul_div_le = self.unit_child_name("_nat_mul_div_le");
        {
            let z = self.arena.nat_lit(0u64);
            let one = self.arena.nat_lit(1u64);
            let (fx, x) = self.fresh_fvar();
            let (fy, y) = self.fresh_fvar();
            let goal_x = self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_mul, y, self.mk_app2(self.base.nat_div, x, y)), x);
            let ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, nat, fy, goal_x));
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, goal_x);
            let (fn1, n1, fih, ih, ih_ty, goal_n, div_ny, sub_ny, q_sub, then_v, p0, p1, cond, not_cond, dec, ite_t) =
                self.mk_nat_div_rec_parts(fx, goal_x, y, z, one);
            let (fhc, hc) = self.fresh_fvar();
            let hy = self.mk_app3(self.base.and_left, p0, p1, hc);
            let hyn = self.mk_app3(self.base.and_right, p0, p1, hc);
            let hn = self.mk_app5(self.base.nat_lt_of_lt_of_le, z, y, n1, hy, hyn);
            let hsub_lt = self.mk_app4(self.base.nat_sub_lt, n1, y, hn, hy);
            let hih = self.mk_app2(ih, sub_ny, hsub_lt);
            let hdiv = self.mk_eq_trans(nat, div_ny, ite_t, then_v,
                self.mk_app2(self.base.nat_div_eq_ite, n1, y),
                self.mk_app6(self.base.ite_eq_left_1, cond, dec, hc, nat, then_v, z));
            let yq = self.mk_app2(self.base.nat_mul, y, q_sub);
            let yq_y = self.mk_app2(self.base.nat_add, yq, y);
            let sub_y = self.mk_app2(self.base.nat_add, sub_ny, y);
            let le1 = self.mk_app4(self.helpers.nat_add_le_add_right, yq, sub_ny, hih, y);
            let (fz1, z1) = self.fresh_fvar();
            let m_sub = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz1, self.mk_app2(self.base.nat_le, yq_y, z1));
            let le2 = self.mk_eq_ndrec(nat, sub_y, m_sub, le1, n1, self.mk_app3(self.base.nat_sub_add_cancel, n1, y, hyn));
            let (fz2, z2) = self.fresh_fvar();
            let m_div = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz2,
                self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_mul, y, z2), n1));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cond, fhc,
                self.mk_eq_ndrec(nat, then_v, m_div, le2, div_ny, self.mk_eq_symm(nat, div_ny, then_v, hdiv)));
            let (fhnc, hnc) = self.fresh_fvar();
            let hdiv0 = self.mk_eq_trans(nat, div_ny, ite_t, z,
                self.mk_app2(self.base.nat_div_eq_ite, n1, y),
                self.mk_app6(self.base.ite_eq_right_1, cond, dec, hnc, nat, then_v, z));
            let (fz3, z3) = self.fresh_fvar();
            let m_div0 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz3,
                self.mk_app2(self.base.nat_le, self.mk_app2(self.base.nat_mul, y, z3), n1));
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_cond, fhnc,
                self.mk_eq_ndrec(nat, z, m_div0, self.arena.app(self.base.nat_zero_le, n1), div_ny, self.mk_eq_symm(nat, div_ny, z, hdiv0)));
            let step = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fn1,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                    self.mk_app5(self.base.decidable_by_cases_0, cond, goal_n, dec, br_t, br_f)));
            let body = self.mk_app3(self.base.nat_strong_rec_on_0, mot, x, step);
            let pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, body));
            self.record_thm(nm_mul_div_le, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mul_div_le = self.arena.const_term(nm_mul_div_le, &[]);

        // 35. _nat_lt_mul_div_succ : forall x y, Nat.lt 0 y -> Nat.lt x (Nat.mul y (Nat.succ (Nat.div x y)))
        let nm_lt_mds = self.unit_child_name("_nat_lt_mul_div_succ");
        {
            let z = self.arena.nat_lit(0u64);
            let one = self.arena.nat_lit(1u64);
            let (fx, x) = self.fresh_fvar();
            let (fy, y) = self.fresh_fvar();
            let pos_y = self.mk_app2(self.base.nat_lt, z, y);
            let (fhy, hy) = self.fresh_fvar();
            let goal_x = self.mk_app2(self.base.nat_lt, x, self.mk_app2(self.base.nat_mul, y, self.arena.app(self.base.nat_succ, self.mk_app2(self.base.nat_div, x, y))));
            let ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, nat, fy,
                    self.mk_arrow(pos_y, goal_x)));
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, goal_x);
            let (fn1, n1, fih, ih, ih_ty, goal_n, div_ny, sub_ny, q_sub, then_v, _p0, p1, cond, not_cond, dec, ite_t) =
                self.mk_nat_div_rec_parts(fx, goal_x, y, z, one);
            let (fhc, hc) = self.fresh_fvar();
            let hyn = self.mk_app3(self.base.and_right, pos_y, p1, hc);
            let hn = self.mk_app5(self.base.nat_lt_of_lt_of_le, z, y, n1, hy, hyn);
            let hsub_lt = self.mk_app4(self.base.nat_sub_lt, n1, y, hn, hy);
            let hih = self.mk_app2(ih, sub_ny, hsub_lt);
            let hdiv = self.mk_eq_trans(nat, div_ny, ite_t, then_v,
                self.mk_app2(self.base.nat_div_eq_ite, n1, y),
                self.mk_app6(self.base.ite_eq_left_1, cond, dec, hc, nat, then_v, z));
            let rhs_ih = self.mk_app2(self.base.nat_mul, y, self.arena.app(self.base.nat_succ, q_sub));
            let lt_l = self.mk_app4(self.base.nat_add_lt_add_left, sub_ny, rhs_ih, hih, y);
            let y_sub = self.mk_app2(self.base.nat_add, y, sub_ny);
            let sub_y = self.mk_app2(self.base.nat_add, sub_ny, y);
            let y_rhs = self.mk_app2(self.base.nat_add, y, rhs_ih);
            let rhs_y = self.mk_app2(self.base.nat_add, rhs_ih, y);
            let (fz1, z1) = self.fresh_fvar();
            let m_c1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz1, self.mk_app2(self.base.nat_lt, z1, y_rhs));
            let lt_c1 = self.mk_eq_ndrec(nat, y_sub, m_c1, lt_l, sub_y, self.mk_app2(self.base.nat_add_comm, y, sub_ny));
            let (fz2, z2) = self.fresh_fvar();
            let m_c2 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz2, self.mk_app2(self.base.nat_lt, sub_y, z2));
            let lt_c2 = self.mk_eq_ndrec(nat, y_rhs, m_c2, lt_c1, rhs_y, self.mk_app2(self.base.nat_add_comm, y, rhs_ih));
            let (fz3, z3) = self.fresh_fvar();
            let m_sub = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz3, self.mk_app2(self.base.nat_lt, z3, rhs_y));
            let lt_n = self.mk_eq_ndrec(nat, sub_y, m_sub, lt_c2, n1, self.mk_app3(self.base.nat_sub_add_cancel, n1, y, hyn));
            let (fz4, z4) = self.fresh_fvar();
            let m_div = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz4,
                self.mk_app2(self.base.nat_lt, n1, self.mk_app2(self.base.nat_mul, y, self.arena.app(self.base.nat_succ, z4))));
            let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cond, fhc,
                self.mk_eq_ndrec(nat, then_v, m_div, lt_n, div_ny, self.mk_eq_symm(nat, div_ny, then_v, hdiv)));
            // Case not cond:
            let (fhnc, hnc) = self.fresh_fvar();
            let hdiv0 = self.mk_eq_trans(nat, div_ny, ite_t, z,
                self.mk_app2(self.base.nat_div_eq_ite, n1, y),
                self.mk_app6(self.base.ite_eq_right_1, cond, dec, hnc, nat, then_v, z));
            let (fhle_yn, hle_yn) = self.fresh_fvar();
            let not_le_yn = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, p1, fhle_yn,
                self.arena.app(hnc, self.mk_app4(self.base.and_intro, pos_y, p1, hy, hle_yn)));
            let lt_ny = self.mk_app3(self.base.nat_lt_of_not_le, y, n1, not_le_yn);
            let y1 = self.mk_app2(self.base.nat_mul, y, one);
            let (fz5, z5) = self.fresh_fvar();
            let m_zadd = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz5, self.mk_app2(self.base.nat_lt, n1, z5));
            let lt_ny1 = self.mk_eq_ndrec(nat, y, m_zadd, lt_ny, y1, self.mk_eq_symm(nat, y1, y, self.arena.app(self.base.nat_zero_add, y)));
            let (fz6, z6) = self.fresh_fvar();
            let m_div0 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz6,
                self.mk_app2(self.base.nat_lt, n1, self.mk_app2(self.base.nat_mul, y, self.arena.app(self.base.nat_succ, z6))));
            let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_cond, fhnc,
                self.mk_eq_ndrec(nat, z, m_div0, lt_ny1, div_ny, self.mk_eq_symm(nat, div_ny, z, hdiv0)));
            let step = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fn1,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                    self.mk_app5(self.base.decidable_by_cases_0, cond, goal_n, dec, br_t, br_f)));
            let body = self.mk_app3(self.base.nat_strong_rec_on_0, mot, x, step);
            let pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_y, fhy, body)));
            self.record_thm(nm_lt_mds, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_lt_mul_div_succ = self.arena.const_term(nm_lt_mds, &[]);

        // 36. _nat_div_add_mul : forall a b q, Nat.lt 0 b -> Nat.lt a b -> Eq Nat (Nat.div (Nat.add a (Nat.mul b q)) b) q
        let nm_div_am = self.unit_child_name("_nat_div_add_mul");
        {
            let z = self.arena.nat_lit(0u64);
            let one = self.arena.nat_lit(1u64);
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fq, q) = self.fresh_fvar();
            let pos_b = self.mk_app2(self.base.nat_lt, z, b);
            let lt_ab = self.mk_app2(self.base.nat_lt, a, b);
            let (fhb, hb) = self.fresh_fvar();
            let (fhab, hab) = self.fresh_fvar();
            let goal_q = self.mk_eq(nat, self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, b, q)), b), q);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fq,
                        self.mk_arrow(pos_b, self.mk_arrow(lt_ab, goal_q)))));
            let mot = self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fq, goal_q);
            let z_pf = self.mk_app3(self.helpers.nat_div_eq_zero_of_lt, a, b, hab);
            // Step q = succ k:
            let (fk, k) = self.fresh_fvar();
            let bk = self.mk_app2(self.base.nat_mul, b, k);
            let abk = self.mk_app2(self.base.nat_add, a, bk);
            let ih_ty = self.mk_eq(nat, self.mk_app2(self.base.nat_div, abk, b), k);
            let (fih, ih) = self.fresh_fvar();
            let x_orig = self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_add, bk, b));
            let x_re = self.mk_app2(self.base.nat_add, abk, b);
            let p_assoc = self.mk_eq_symm(nat, x_re, x_orig, self.mk_app3(self.base.nat_add_assoc, a, bk, b));
            let (fx1, x1) = self.fresh_fvar();
            let f_div = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx1, self.mk_app2(self.base.nat_div, x1, b));
            let s1 = self.mk_congr_arg(nat, nat, x_orig, x_re, f_div, p_assoc);
            let p1 = self.mk_app2(self.base.nat_le, b, x_re);
            let cond = self.mk_app2(self.base.and_c, pos_b, p1);
            let dec = self.mk_app4(self.base.inst_dec_and, pos_b, p1, self.mk_app2(self.base.nat_dec_lt, z, b), self.mk_app2(self.base.nat_dec_le, b, x_re));
            let sub_x = self.mk_app2(self.base.nat_sub, x_re, b);
            let then_v = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_div, sub_x, b), one);
            let ite_t = self.mk_app5(self.base.ite_1, nat, cond, dec, then_v, z);
            let hc = self.mk_app4(self.base.and_intro, pos_b, p1, hb, self.mk_app2(self.helpers.nat_le_add_left, b, abk));
            let s2 = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_div, x_re, b), ite_t, then_v,
                self.mk_app2(self.base.nat_div_eq_ite, x_re, b),
                self.mk_app6(self.base.ite_eq_left_1, cond, dec, hc, nat, then_v, z));
            let (fx2, x2) = self.fresh_fvar();
            let f_d1 = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx2,
                self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_div, x2, b), one));
            let mid3 = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_div, abk, b), one);
            let s3 = self.mk_congr_arg(nat, nat, sub_x, abk, f_d1, self.mk_app2(self.helpers.nat_add_sub_cancel, abk, b));
            let s4 = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_div, abk, b), k, self.base.nat_succ, ih);
            let sk = self.arena.app(self.base.nat_succ, k);
            let p12 = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_div, x_orig, b), self.mk_app2(self.base.nat_div, x_re, b), then_v, s1, s2);
            let p34 = self.mk_eq_trans(nat, then_v, mid3, sk, s3, s4);
            let s_body = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_div, x_orig, b), then_v, sk, p12, p34);
            let s_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih, s_body));
            let body = self.mk_app4(self.base.nat_rec_0, mot, z_pf, s_pf, q);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, nat, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fq,
                        self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_b, fhb,
                            self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_ab, fhab, body)))));
            self.record_thm(nm_div_am, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_div_add_mul = self.arena.const_term(nm_div_am, &[]);

        // 37. _nat_div_div : forall x b c, Eq Nat (Nat.div (Nat.div x b) c) (Nat.div x (Nat.mul b c))
        let nm_div_div = self.unit_child_name("_nat_div_div");
        {
            let z = self.arena.nat_lit(0u64);
            let (fx, x) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let (fc, c) = self.fresh_fvar();
            let bc = self.mk_app2(self.base.nat_mul, b, c);
            let lhs = self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, b), c);
            let rhs = self.mk_app2(self.base.nat_div, x, bc);
            let goal = self.mk_eq(nat, lhs, rhs);
            let ty = self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_forall_fv(self.base.nm_c, BinderInfo::Default, nat, fc, goal)));
            let pos_b = self.mk_app2(self.base.nat_lt, z, b);
            let not_pos_b = self.arena.app(self.base.not_c, pos_b);
            let dec_b = self.mk_app2(self.base.nat_dec_lt, z, b);
            // Branch `Not (0 < b)` => `b = 0`
            let (fhnb, hnb) = self.fresh_fvar();
            let hb0 = self.mk_app4(self.helpers.nat_le_antisymm, b, z,
                self.mk_app3(self.helpers.nat_le_of_not_lt, z, b, hnb), self.arena.app(self.base.nat_zero_le, b));
            let d_x0 = self.prove_nat_div_zero_eq(x);
            let d_0c = {
                // `(x / 0) / c = 0 / c = 0` via `c = 0` or `0 < c`!
                let pos_c0 = self.mk_app2(self.base.nat_lt, z, c);
                let not_pos_c0 = self.arena.app(self.base.not_c, pos_c0);
                let dec_c0 = self.mk_app2(self.base.nat_dec_lt, z, c);
                let g0c = self.mk_eq(nat, self.mk_app2(self.base.nat_div, z, c), z);
                let (fhc1, hc1) = self.fresh_fvar();
                let b_ct = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_c0, fhc1,
                    self.mk_app3(self.helpers.nat_div_eq_zero_of_lt, z, c, hc1));
                let (fhc2, hc2) = self.fresh_fvar();
                let hc0 = self.mk_app4(self.helpers.nat_le_antisymm, c, z,
                    self.mk_app3(self.helpers.nat_le_of_not_lt, z, c, hc2), self.arena.app(self.base.nat_zero_le, c));
                let (fz_c, z_c) = self.fresh_fvar();
                let m_c0 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz_c,
                    self.mk_eq(nat, self.mk_app2(self.base.nat_div, z, z_c), z));
                let d_00 = self.prove_nat_div_zero_eq(z);
                let b_cf = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_pos_c0, fhc2,
                    self.mk_eq_ndrec(nat, z, m_c0, d_00, c, self.mk_eq_symm(nat, c, z, hc0)));
                self.mk_app5(self.base.decidable_by_cases_0, pos_c0, g0c, dec_c0, b_ct, b_cf)
            };
            let (fz_d, z_d) = self.fresh_fvar();
            let f_dc = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz_d, self.mk_app2(self.base.nat_div, z_d, c));
            let lhs0 = self.mk_eq_trans(nat,
                self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, z), c),
                self.mk_app2(self.base.nat_div, z, c),
                z,
                self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_div, x, z), z, f_dc, d_x0),
                d_0c);
            let (fz_m, z_m) = self.fresh_fvar();
            let f_dx = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz_m, self.mk_app2(self.base.nat_div, x, z_m));
            let rhs0 = self.mk_eq_trans(nat,
                self.mk_app2(self.base.nat_div, x, self.mk_app2(self.base.nat_mul, z, c)),
                self.mk_app2(self.base.nat_div, x, z),
                z,
                self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_mul, z, c), z, f_dx, self.arena.app(self.helpers.nat_zero_mul, c)),
                d_x0);
            let g_b0 = self.mk_eq_trans(nat,
                self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, z), c),
                z,
                self.mk_app2(self.base.nat_div, x, self.mk_app2(self.base.nat_mul, z, c)),
                lhs0,
                self.mk_eq_symm(nat, self.mk_app2(self.base.nat_div, x, self.mk_app2(self.base.nat_mul, z, c)), z, rhs0));
            let (fz_b, z_b) = self.fresh_fvar();
            let m_b0 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz_b,
                self.mk_eq(nat, self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, z_b), c),
                    self.mk_app2(self.base.nat_div, x, self.mk_app2(self.base.nat_mul, z_b, c))));
            let br_nb = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_pos_b, fhnb,
                self.mk_eq_ndrec(nat, z, m_b0, g_b0, b, self.mk_eq_symm(nat, b, z, hb0)));
            // Branch `hb : 0 < b`
            let (fhb, hb) = self.fresh_fvar();
            let pos_c = self.mk_app2(self.base.nat_lt, z, c);
            let not_pos_c = self.arena.app(self.base.not_c, pos_c);
            let dec_c = self.mk_app2(self.base.nat_dec_lt, z, c);
            // Sub-branch `Not (0 < c)` => `c = 0`
            let (fhnc, hnc) = self.fresh_fvar();
            let hc0 = self.mk_app4(self.helpers.nat_le_antisymm, c, z,
                self.mk_app3(self.helpers.nat_le_of_not_lt, z, c, hnc), self.arena.app(self.base.nat_zero_le, c));
            let d_q1_0 = self.prove_nat_div_zero_eq(self.mk_app2(self.base.nat_div, x, b));
            let g_c0 = self.mk_eq_trans(nat,
                self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, b), z),
                z,
                self.mk_app2(self.base.nat_div, x, z),
                d_q1_0,
                self.mk_eq_symm(nat, self.mk_app2(self.base.nat_div, x, z), z, d_x0));
            let (fz_c2, z_c2) = self.fresh_fvar();
            let m_c02 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz_c2,
                self.mk_eq(nat, self.mk_app2(self.base.nat_div, self.mk_app2(self.base.nat_div, x, b), z_c2),
                    self.mk_app2(self.base.nat_div, x, self.mk_app2(self.base.nat_mul, b, z_c2))));
            let br_nc = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_pos_c, fhnc,
                self.mk_eq_ndrec(nat, z, m_c02, g_c0, c, self.mk_eq_symm(nat, c, z, hc0)));
            // Sub-branch `hc : 0 < c`: Euclidean division uniqueness!
            let (fhc, hc) = self.fresh_fvar();
            let q1 = self.mk_app2(self.base.nat_div, x, b);
            let bq1 = self.mk_app2(self.base.nat_mul, b, q1);
            let r1 = self.mk_app2(self.base.nat_sub, x, bq1);
            let q2 = self.mk_app2(self.base.nat_div, q1, c);
            let cq2 = self.mk_app2(self.base.nat_mul, c, q2);
            let r2 = self.mk_app2(self.base.nat_sub, q1, cq2);
            let h_x = self.mk_app3(self.base.nat_sub_add_cancel, x, bq1, self.mk_app2(self.helpers.nat_mul_div_le, x, b));
            let h_q1 = self.mk_app3(self.base.nat_sub_add_cancel, q1, cq2, self.mk_app2(self.helpers.nat_mul_div_le, q1, c));
            // Prove r1 < b: r1 + b*q1 = x < b*q1 + b = b + b*q1 -> r1 < b
            let lt_x_b = self.mk_app3(self.helpers.nat_lt_mul_div_succ, x, b, hb);
            let bq1_b = self.mk_app2(self.base.nat_add, bq1, b);
            let b_bq1 = self.mk_app2(self.base.nat_add, b, bq1);
            let r1_bq1 = self.mk_app2(self.base.nat_add, r1, bq1);
            let (fza, za) = self.fresh_fvar();
            let ma1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fza, self.mk_app2(self.base.nat_lt, za, bq1_b));
            let lt_r1_1 = self.mk_eq_ndrec(nat, x, ma1, lt_x_b, r1_bq1, self.mk_eq_symm(nat, r1_bq1, x, h_x));
            let (fzb, zb) = self.fresh_fvar();
            let mb1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzb, self.mk_app2(self.base.nat_lt, r1_bq1, zb));
            let lt_r1_2 = self.mk_eq_ndrec(nat, bq1_b, mb1, lt_r1_1, b_bq1, self.mk_app2(self.base.nat_add_comm, bq1, b));
            let h_r1_lt = self.mk_app4(self.helpers.nat_lt_of_add_lt_add_right, r1, b, bq1, lt_r1_2);
            // Prove r2 < c:
            let lt_q1_c = self.mk_app3(self.helpers.nat_lt_mul_div_succ, q1, c, hc);
            let cq2_c = self.mk_app2(self.base.nat_add, cq2, c);
            let c_cq2 = self.mk_app2(self.base.nat_add, c, cq2);
            let r2_cq2 = self.mk_app2(self.base.nat_add, r2, cq2);
            let (fzc, zc) = self.fresh_fvar();
            let mc1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzc, self.mk_app2(self.base.nat_lt, zc, cq2_c));
            let lt_r2_1 = self.mk_eq_ndrec(nat, q1, mc1, lt_q1_c, r2_cq2, self.mk_eq_symm(nat, r2_cq2, q1, h_q1));
            let (fzd, zd) = self.fresh_fvar();
            let md1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzd, self.mk_app2(self.base.nat_lt, r2_cq2, zd));
            let lt_r2_2 = self.mk_eq_ndrec(nat, cq2_c, md1, lt_r2_1, c_cq2, self.mk_app2(self.base.nat_add_comm, cq2, c));
            let h_r2_lt = self.mk_app4(self.helpers.nat_lt_of_add_lt_add_right, r2, c, cq2, lt_r2_2);
            // Prove r1 + b*r2 < b*c:
            let br2 = self.mk_app2(self.base.nat_mul, b, r2);
            let rem = self.mk_app2(self.base.nat_add, r1, br2);
            let br2_r1 = self.mk_app2(self.base.nat_add, br2, r1);
            let br2_b = self.mk_app2(self.base.nat_add, br2, b);
            let lt_br2 = self.mk_app4(self.base.nat_add_lt_add_left, r1, b, h_r1_lt, br2);
            let (fze, ze) = self.fresh_fvar();
            let me1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fze, self.mk_app2(self.base.nat_lt, ze, br2_b));
            let lt_rem_1 = self.mk_eq_ndrec(nat, br2_r1, me1, lt_br2, rem, self.mk_app2(self.base.nat_add_comm, br2, r1));
            let le_br2b_bc = self.mk_app4(self.helpers.nat_mul_le_mul_left, self.arena.app(self.base.nat_succ, r2), c, b, h_r2_lt);
            let h_rem_lt = self.mk_app5(self.base.nat_lt_of_lt_of_le, rem, br2_b, bc, lt_rem_1, le_br2b_bc);
            // Prove (r1 + b*r2) + (b*c)*q2 = x:
            let bc_q2 = self.mk_app2(self.base.nat_mul, bc, q2);
            let b_cq2 = self.mk_app2(self.base.nat_mul, b, cq2);
            let e_all = self.mk_app2(self.base.nat_add, rem, bc_q2);
            let e1 = self.mk_app2(self.base.nat_add, r1, self.mk_app2(self.base.nat_add, br2, bc_q2));
            let e2 = self.mk_app2(self.base.nat_add, r1, self.mk_app2(self.base.nat_add, br2, b_cq2));
            let e3 = self.mk_app2(self.base.nat_add, r1, self.mk_app2(self.base.nat_mul, b, r2_cq2));
            let p_e01 = self.mk_app3(self.base.nat_add_assoc, r1, br2, bc_q2);
            let (fzf, zf) = self.fresh_fvar();
            let ff1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzf,
                self.mk_app2(self.base.nat_add, r1, self.mk_app2(self.base.nat_add, br2, zf)));
            let p_e12 = self.mk_congr_arg(nat, nat, bc_q2, b_cq2, ff1, self.mk_app3(self.helpers.nat_mul_assoc, b, c, q2));
            let (fzg, zg) = self.fresh_fvar();
            let fg1 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzg, self.mk_app2(self.base.nat_add, r1, zg));
            let p_e23 = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_add, br2, b_cq2), self.mk_app2(self.base.nat_mul, b, r2_cq2), fg1,
                self.mk_eq_symm(nat, self.mk_app2(self.base.nat_mul, b, r2_cq2), self.mk_app2(self.base.nat_add, br2, b_cq2),
                    self.mk_app3(self.helpers.nat_left_distrib, b, r2, cq2)));
            let (fzh, zh) = self.fresh_fvar();
            let fh_r = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzh,
                self.mk_app2(self.base.nat_add, r1, self.mk_app2(self.base.nat_mul, b, zh)));
            let p_e34 = self.mk_congr_arg(nat, nat, r2_cq2, q1, fh_r, h_q1);
            let p_all_x = self.mk_eq_trans(nat, e_all, e1, x, p_e01,
                self.mk_eq_trans(nat, e1, e2, x, p_e12,
                    self.mk_eq_trans(nat, e2, e3, x, p_e23,
                        self.mk_eq_trans(nat, e3, r1_bq1, x, p_e34, h_x))));
            let h_pos_bc = self.mk_app4(self.base.nat_mul_pos, b, c, hb, hc);
            let h_div_am = self.mk_app5(self.helpers.nat_div_add_mul, rem, bc, q2, h_pos_bc, h_rem_lt);
            let (fzi, zi) = self.fresh_fvar();
            let f_dbc = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fzi, self.mk_app2(self.base.nat_div, zi, bc));
            let h_x_div = self.mk_eq_trans(nat, rhs, self.mk_app2(self.base.nat_div, e_all, bc), q2,
                self.mk_congr_arg(nat, nat, x, e_all, f_dbc, self.mk_eq_symm(nat, e_all, x, p_all_x)),
                h_div_am);
            let br_c = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_c, fhc,
                self.mk_eq_symm(nat, rhs, q2, h_x_div));
            let br_b = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, pos_b, fhb,
                self.mk_app5(self.base.decidable_by_cases_0, pos_c, goal, dec_c, br_c, br_nc));
            let body = self.mk_app5(self.base.decidable_by_cases_0, pos_b, goal, dec_b, br_b, br_nb);
            let pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, BinderInfo::Default, nat, fc, body)));
            self.record_thm(nm_div_div, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_div_div = self.arena.const_term(nm_div_div, &[]);
    }

    /// Emits reusable zero-axiom `List` operations (`_list_len`, `_list_getD`, `_list_tail`,
    /// `_list_snoc`, `_list_drop`, `_list_take`, `_list_map`) and foundational `List` lemmas.
    pub(crate) fn ensure_list_helpers(&mut self) with Alloc {
        if self.helpers.list_helpers_emitted {
            return;
        }
        self.ensure_foundational_helpers();
        self.helpers.list_helpers_emitted = true;

        let type0 = self.base.type0_ty;
        let nat = self.base.nat_ty;
        let zero = self.arena.nat_lit(0u64);

        // 1. _list_len : forall (a : Type 0), List a -> Nat
        let nm_len = self.unit_child_name("_list_len");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let (fl, l) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa, self.mk_arrow(list_a, nat));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fm, nat);
            let (fh, _) = self.fresh_fvar();
            let (ft, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, nat, fih, self.arena.app(self.base.nat_succ, ih))));
            let body = self.mk_app5(self.base.list_rec_1_0, a, mot, zero, cons_br, l);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body));
            self.record_def(nm_len, Vec::new(), ty, val, DefHints::Regular(1u32));
            let _ = self.def_ret_by_cic.insert(nm_len.index(), nat);
        }
        self.helpers.list_len_name = nm_len;
        self.helpers.list_len_def = self.arena.const_term(nm_len, &[]);

        // 2. _list_getD : forall (a : Type 0), List a -> Nat -> a -> a
        let nm_get = self.unit_child_name("_list_getD");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let fn_ty = self.mk_arrow(nat, self.mk_arrow(a, a));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_arrow(list_a, fn_ty));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fm, fn_ty);
            let (fi0, _) = self.fresh_fvar();
            let (fd0, d0) = self.fresh_fvar();
            let nil_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fi0,
                self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, a, fd0, d0));
            let (fh, h) = self.fresh_fvar();
            let (ft, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let (fi, idx) = self.fresh_fvar();
            let (fd, d) = self.fresh_fvar();
            let (fnm, _) = self.fresh_fvar();
            let nmot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fnm, a);
            let (fk, k) = self.fresh_fvar();
            let (fnih, _) = self.fresh_fvar();
            let succ_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, a, fnih, self.mk_app2(ih, k, d)));
            let inner = self.mk_app4(self.base.nat_rec_1, nmot, h, succ_br, idx);
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, fn_ty, fih,
                        self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fi,
                            self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, a, fd, inner)))));
            let (fl, l) = self.fresh_fvar();
            let body = self.mk_app5(self.base.list_rec_1_0, a, mot, nil_br, cons_br, l);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body));
            self.record_def(nm_get, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.list_get_name = nm_get;
        self.helpers.list_get_def = self.arena.const_term(nm_get, &[]);

        // 3. _list_tail : forall (a : Type 0), List a -> List a
        let nm_tail = self.unit_child_name("_list_tail");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa, self.mk_arrow(list_a, list_a));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fm, list_a);
            let (fh, _) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let (fih, _) = self.fresh_fvar();
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, list_a, fih, tl)));
            let (fl, l) = self.fresh_fvar();
            let body = self.mk_app5(self.base.list_rec_1_0, a, mot, nil_a, cons_br, l);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body));
            self.record_def(nm_tail, Vec::new(), ty, val, DefHints::Abbrev);
        }
        self.helpers.list_tail_name = nm_tail;
        self.helpers.list_tail_def = self.arena.const_term(nm_tail, &[]);

        // 4. _list_snoc : forall (a : Type 0), List a -> a -> List a
        let nm_snoc = self.unit_child_name("_list_snoc");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let (fl, l) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_arrow(list_a, self.mk_arrow(a, list_a)));
            let sing = self.mk_app3(self.base.list_cons_0, a, x, nil_a);
            let body = self.mk_app3(self.base.list_append_0, a, l, sing);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl,
                    self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fx, body)));
            self.record_def(nm_snoc, Vec::new(), ty, val, DefHints::Abbrev);
        }
        self.helpers.list_snoc_name = nm_snoc;
        self.helpers.list_snoc_def = self.arena.const_term(nm_snoc, &[]);

        // 5. _list_drop : forall (a : Type 0), Nat -> List a -> List a
        let nm_drop = self.unit_child_name("_list_drop");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let (fn_, n) = self.fresh_fvar();
            let (fl, l) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_arrow(nat, self.mk_arrow(list_a, list_a)));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fm, list_a);
            let (fk, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let step = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, list_a, fih,
                    self.mk_app2(self.helpers.list_tail_def, a, ih)));
            let body = self.mk_app4(self.base.nat_rec_1, mot, l, step, n);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fn_,
                    self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body)));
            self.record_def(nm_drop, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.list_drop_name = nm_drop;
        self.helpers.list_drop_def = self.arena.const_term(nm_drop, &[]);

        // 6. _list_take : forall (a : Type 0), Nat -> List a -> List a
        let nm_take = self.unit_child_name("_list_take");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let fn_ty = self.mk_arrow(list_a, list_a);
            let (fn_, n) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_arrow(nat, fn_ty));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fm, fn_ty);
            let (fl0, _) = self.fresh_fvar();
            let zero_br = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl0, nil_a);
            let (fk, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let (fl, l) = self.fresh_fvar();
            let (flm, _) = self.fresh_fvar();
            let lmot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, flm, list_a);
            let (fh, h) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let (flih, _) = self.fresh_fvar();
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, list_a, flih,
                        self.mk_app3(self.base.list_cons_0, a, h, self.arena.app(ih, tl)))));
            let succ_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, fn_ty, fih,
                    self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl,
                        self.mk_app5(self.base.list_rec_1_0, a, lmot, nil_a, cons_br, l))));
            let body = self.mk_app4(self.base.nat_rec_1, mot, zero_br, succ_br, n);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fn_, body));
            self.record_def(nm_take, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.list_take_name = nm_take;
        self.helpers.list_take_def = self.arena.const_term(nm_take, &[]);

        // 7. _list_map : forall (a b : Type 0), (a -> b) -> List a -> List b
        let nm_map = self.unit_child_name("_list_map");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let list_b = self.arena.app(self.base.list_0, b);
            let nil_b = self.arena.app(self.base.list_nil_0, b);
            let ab = self.mk_arrow(a, b);
            let (ff, f) = self.fresh_fvar();
            let (fl, l) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, type0, fb,
                    self.mk_arrow(ab, self.mk_arrow(list_a, list_b))));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fm, list_b);
            let (fh, h) = self.fresh_fvar();
            let (ft, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, list_b, fih,
                        self.mk_app3(self.base.list_cons_0, b, self.arena.app(f, h), ih))));
            let body = self.mk_app5(self.base.list_rec_1_0, a, mot, nil_b, cons_br, l);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, type0, fb,
                    self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, ab, ff,
                        self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body))));
            self.record_def(nm_map, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.list_map_name = nm_map;
        self.helpers.list_map_def = self.arena.const_term(nm_map, &[]);

        // 7b. _list_foldl : forall (a b : Type 0), (b -> a -> b) -> b -> List a -> b
        let nm_foldl = self.unit_child_name("_list_foldl");
        {
            let (fa, a) = self.fresh_fvar();
            let (fb, b) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let fn_ty = self.mk_arrow(b, self.mk_arrow(a, b));
            let acc_fn_ty = self.mk_arrow(b, b);
            let (ff, f) = self.fresh_fvar();
            let (finit, init) = self.fresh_fvar();
            let (fl, l) = self.fresh_fvar();
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_b, BinderInfo::Default, type0, fb,
                    self.mk_arrow(fn_ty, self.mk_arrow(b, self.mk_arrow(list_a, b)))));
            let (fm, _) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fm, acc_fn_ty);
            let (facc0, acc0) = self.fresh_fvar();
            let nil_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, b, facc0, acc0);
            let (fh, h) = self.fresh_fvar();
            let (ft, _) = self.fresh_fvar();
            let (fih, ih) = self.fresh_fvar();
            let (facc, acc) = self.fresh_fvar();
            let cons_br = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, acc_fn_ty, fih,
                        self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, b, facc,
                            self.arena.app(ih, self.mk_app2(f, acc, h))))));
            let body = self.arena.app(self.mk_app5(self.base.list_rec_1_0, a, mot, nil_br, cons_br, l), init);
            let val = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_b, BinderInfo::Default, type0, fb,
                    self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, fn_ty, ff,
                        self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, b, finit,
                            self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl, body)))));
            self.record_def(nm_foldl, Vec::new(), ty, val, DefHints::Regular(1u32));
        }
        self.helpers.list_foldl_name = nm_foldl;
        self.helpers.list_foldl_def = self.arena.const_term(nm_foldl, &[]);

        // 10. _list_len_append : forall a xs ys, _list_len a (List.append a xs ys) = Nat.add (_list_len a xs) (_list_len a ys)
        let nm_len_app = self.unit_child_name("_list_len_append");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let (fxs, xs) = self.fresh_fvar();
            let (fys, ys) = self.fresh_fvar();
            let lhs = self.mk_app2(self.helpers.list_len_def, a, self.mk_app3(self.base.list_append_0, a, xs, ys));
            let rhs = self.mk_app2(self.base.nat_add, self.mk_app2(self.helpers.list_len_def, a, xs), self.mk_app2(self.helpers.list_len_def, a, ys));
            let goal = self.mk_eq(nat, lhs, rhs);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs,
                    self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, list_a, fys, goal)));
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, goal);
            let len_ys = self.mk_app2(self.helpers.list_len_def, a, ys);
            let nil_pf = self.mk_eq_symm(nat, self.mk_app2(self.base.nat_add, zero, len_ys), len_ys,
                self.arena.app(self.base.nat_zero_add, len_ys));
            let (fh, _) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let len_tl = self.mk_app2(self.helpers.list_len_def, a, tl);
            let tl_lhs = self.mk_app2(self.helpers.list_len_def, a, self.mk_app3(self.base.list_append_0, a, tl, ys));
            let tl_rhs = self.mk_app2(self.base.nat_add, len_tl, len_ys);
            let ih_ty = self.mk_eq(nat, tl_lhs, tl_rhs);
            let (fih, ih) = self.fresh_fvar();
            let s_lhs = self.arena.app(self.base.nat_succ, tl_lhs);
            let s_rhs = self.arena.app(self.base.nat_succ, tl_rhs);
            let final_rhs = self.mk_app2(self.base.nat_add, self.arena.app(self.base.nat_succ, len_tl), len_ys);
            let step1 = self.mk_congr_arg(nat, nat, tl_lhs, tl_rhs, self.base.nat_succ, ih);
            let step2 = self.mk_eq_symm(nat, final_rhs, s_rhs, self.mk_app2(self.base.nat_succ_add, len_tl, len_ys));
            let cons_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                        self.mk_eq_trans(nat, s_lhs, s_rhs, final_rhs, step1, step2))));
            let body = self.mk_app5(self.base.list_rec_0_0, a, mot, nil_pf, cons_pf, xs);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs,
                    self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, list_a, fys, body)));
            self.record_thm(nm_len_app, Vec::new(), ty, pf, true);
        }
        self.helpers.list_len_append = self.arena.const_term(nm_len_app, &[]);

        // 11. _list_len_snoc : forall a xs x, _list_len a (_list_snoc a xs x) = Nat.succ (_list_len a xs)
        let nm_len_snoc = self.unit_child_name("_list_len_snoc");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let (fxs, xs) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let goal = self.mk_eq(nat,
                self.mk_app2(self.helpers.list_len_def, a, self.mk_app3(self.helpers.list_snoc_def, a, xs, x)),
                self.arena.app(self.base.nat_succ, self.mk_app2(self.helpers.list_len_def, a, xs)));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs,
                    self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a, fx, goal)));
            let sing = self.mk_app3(self.base.list_cons_0, a, x, nil_a);
            let body = self.mk_app3(self.helpers.list_len_append, a, xs, sing);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs,
                    self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fx, body)));
            self.record_thm(nm_len_snoc, Vec::new(), ty, pf, true);
        }
        self.helpers.list_len_snoc = self.arena.const_term(nm_len_snoc, &[]);

        // 12. _list_get_snoc_lt : forall a xs x d i, i < _list_len a xs -> _list_getD a (_list_snoc a xs x) i d = _list_getD a xs i d
        let nm_get_snoc_lt = self.unit_child_name("_list_get_snoc_lt");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let (fxs, xs) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let (fd, d) = self.fresh_fvar();
            let (fi, i) = self.fresh_fvar();
            let lt_i = self.mk_app2(self.base.nat_lt, i, self.mk_app2(self.helpers.list_len_def, a, xs));
            let eq_i = self.mk_eq(a,
                self.mk_app4(self.helpers.list_get_def, a, self.mk_app3(self.helpers.list_snoc_def, a, xs, x), i, d),
                self.mk_app4(self.helpers.list_get_def, a, xs, i, d));
            let inner_for = self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, nat, fi, self.mk_arrow(lt_i, eq_i));
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a, fx,
                    self.mk_forall_fv(self.base.nm_z, BinderInfo::Default, a, fd,
                        self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, inner_for))));
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, inner_for);
            let (fi0, i0) = self.fresh_fvar();
            let lt_i0 = self.mk_app2(self.base.nat_lt, i0, zero);
            let nil_eq = self.mk_eq(a,
                self.mk_app4(self.helpers.list_get_def, a, self.mk_app3(self.helpers.list_snoc_def, a, nil_a, x), i0, d),
                self.mk_app4(self.helpers.list_get_def, a, nil_a, i0, d));
            let (fh0, h0) = self.fresh_fvar();
            let nil_pf = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fi0,
                self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_i0, fh0,
                    self.mk_app2(self.base.false_elim_0, nil_eq, self.mk_app2(self.base.nat_not_lt_zero, i0, h0))));
            let (fh, h) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let ih_ty = self.subst_fvar(inner_for, fxs, tl);
            let (fih, ih) = self.fresh_fvar();
            let cons_ht = self.mk_app3(self.base.list_cons_0, a, h, tl);
            let (fi2, i2) = self.fresh_fvar();
            let lt_i2 = self.mk_app2(self.base.nat_lt, i2, self.mk_app2(self.helpers.list_len_def, a, cons_ht));
            let eq_i2 = self.mk_eq(a,
                self.mk_app4(self.helpers.list_get_def, a, self.mk_app3(self.helpers.list_snoc_def, a, cons_ht, x), i2, d),
                self.mk_app4(self.helpers.list_get_def, a, cons_ht, i2, d));
            let nmot = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fi2, self.mk_arrow(lt_i2, eq_i2));
            let lt_0_c = self.mk_app2(self.base.nat_lt, zero, self.mk_app2(self.helpers.list_len_def, a, cons_ht));
            let (fh_z, _) = self.fresh_fvar();
            let br_z = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_0_c, fh_z, self.mk_eq_refl(a, h));
            let (fk, k) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let lt_sk = self.mk_app2(self.base.nat_lt, sk, self.mk_app2(self.helpers.list_len_def, a, cons_ht));
            let nih_ty = self.subst_fvar(self.mk_arrow(lt_i2, eq_i2), fi2, k);
            let (fnih, _) = self.fresh_fvar();
            let (fh_s, h_s) = self.fresh_fvar();
            let len_tl = self.mk_app2(self.helpers.list_len_def, a, tl);
            let lt_k_tl = self.mk_app3(self.base.nat_lt_of_succ_lt_succ, k, len_tl, h_s);
            let br_s = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, nih_ty, fnih,
                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_sk, fh_s,
                        self.mk_app2(ih, k, lt_k_tl))));
            let cons_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                        self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fi2,
                            self.mk_app4(self.base.nat_rec_0, nmot, br_z, br_s, i2)))));
            let body = self.mk_app5(self.base.list_rec_0_0, a, mot, nil_pf, cons_pf, xs);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fx,
                    self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, a, fd,
                        self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, body))));
            self.record_thm(nm_get_snoc_lt, Vec::new(), ty, pf, true);
        }
        self.helpers.list_get_snoc_lt = self.arena.const_term(nm_get_snoc_lt, &[]);

        // 13. _list_get_snoc_eq : forall a x d xs, _list_getD a (_list_snoc a xs x) (_list_len a xs) d = x
        let nm_get_snoc_eq = self.unit_child_name("_list_get_snoc_eq");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let (fx, x) = self.fresh_fvar();
            let (fd, d) = self.fresh_fvar();
            let (fxs, xs) = self.fresh_fvar();
            let goal = self.mk_eq(a,
                self.mk_app4(self.helpers.list_get_def, a, self.mk_app3(self.helpers.list_snoc_def, a, xs, x),
                    self.mk_app2(self.helpers.list_len_def, a, xs), d),
                x);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a, fx,
                    self.mk_forall_fv(self.base.nm_z, BinderInfo::Default, a, fd,
                        self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, goal))));
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, goal);
            let nil_pf = self.mk_eq_refl(a, x);
            let (fh, _) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let ih_ty = self.subst_fvar(goal, fxs, tl);
            let (fih, ih) = self.fresh_fvar();
            let cons_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih, ih)));
            let body = self.mk_app5(self.base.list_rec_0_0, a, mot, nil_pf, cons_pf, xs);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fx,
                    self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, a, fd,
                        self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, body))));
            self.record_thm(nm_get_snoc_eq, Vec::new(), ty, pf, true);
        }
        self.helpers.list_get_snoc_eq = self.arena.const_term(nm_get_snoc_eq, &[]);

        // 14 & 15. _list_cons_inj_head / _list_cons_inj_tail
        self.helpers.list_cons_inj_head = self.record_list_cons_inj("_list_cons_inj_head", zero, true);
        self.helpers.list_cons_inj_tail = self.record_list_cons_inj("_list_cons_inj_tail", zero, false);

        // 16. _list_take_len : forall a xs, Eq (List a) (_list_take a (_list_len a xs) xs) xs
        let nm_take_len = self.unit_child_name("_list_take_len");
        {
            let (fa, a) = self.fresh_fvar();
            let list_a = self.arena.app(self.base.list_0, a);
            let nil_a = self.arena.app(self.base.list_nil_0, a);
            let (fxs, xs) = self.fresh_fvar();
            let goal = self.mk_eq(list_a,
                self.mk_app3(self.helpers.list_take_def, a, self.mk_app2(self.helpers.list_len_def, a, xs), xs),
                xs);
            let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, goal));
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, goal);
            let nil_pf = self.mk_eq_refl(list_a, nil_a);
            let (fh, h) = self.fresh_fvar();
            let (ft, tl) = self.fresh_fvar();
            let tl_lhs = self.mk_app3(self.helpers.list_take_def, a, self.mk_app2(self.helpers.list_len_def, a, tl), tl);
            let ih_ty = self.mk_eq(list_a, tl_lhs, tl);
            let (fih, ih) = self.fresh_fvar();
            let (fl, l) = self.fresh_fvar();
            let f_cons = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl,
                self.mk_app3(self.base.list_cons_0, a, h, l));
            let cons_pf = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft,
                    self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, ih_ty, fih,
                        self.mk_congr_arg(list_a, list_a, tl_lhs, tl, f_cons, ih))));
            let body = self.mk_app5(self.base.list_rec_0_0, a, mot, nil_pf, cons_pf, xs);
            let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
                self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fxs, body));
            self.record_thm(nm_take_len, Vec::new(), ty, pf, true);
        }
        self.helpers.list_take_len = self.arena.const_term(nm_take_len, &[]);
    }

    /// Emits `_list_len_take` and `_list_get_take` on demand (zero-axiom, proved by `Nat.rec` + `List.rec`).
    pub(crate) fn ensure_list_take_helpers(&mut self) with Alloc {
        if self.helpers.list_take_helpers_emitted { return; }
        self.ensure_list_helpers(); self.helpers.list_take_helpers_emitted = true;
        let (t0, nat, z, d) = (self.base.type0_ty, self.base.nat_ty, self.arena.nat_lit(0u64), BinderInfo::Default);
        let nm_lt = self.unit_child_name("_list_len_take");
        {
            let (fa, a) = self.fresh_fvar(); let (fn_, n) = self.fresh_fvar(); let (fxs, xs) = self.fresh_fvar();
            let (la, nil, len_of, take_of) = (self.arena.app(self.base.list_0, a), self.arena.app(self.base.list_nil_0, a), self.arena.app(self.helpers.list_len_def, a), self.arena.app(self.helpers.list_take_def, a));
            let inner = self.mk_forall_fv(self.base.nm_t, d, la, fxs, self.mk_arrow(self.mk_app2(self.base.nat_le, n, self.arena.app(len_of, xs)), self.mk_eq(nat, self.arena.app(len_of, self.mk_app2(take_of, n, xs)), n)));
            let ty = self.mk_forall_fv(self.base.nm_a, d, t0, fa, self.mk_forall_fv(self.base.nm_x, d, nat, fn_, inner));
            let (fx0, x0) = self.fresh_fvar(); let (fh0, _) = self.fresh_fvar(); let (fk, k) = self.fresh_fvar(); let (fih, ih) = self.fresh_fvar(); let (fxs2, xs2) = self.fresh_fvar(); let (fhn, hn) = self.fresh_fvar(); let (fhe, he) = self.fresh_fvar(); let (ft, tl) = self.fresh_fvar(); let (flih, _) = self.fresh_fvar(); let (fhc, hc) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let br_z = self.mk_lam_fv(self.base.nm_t, d, la, fx0, self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_le, z, self.arena.app(len_of, x0)), fh0, self.mk_eq_refl(nat, z)));
            let step_sk = self.mk_arrow(self.mk_app2(self.base.nat_le, sk, self.arena.app(len_of, xs2)), self.mk_eq(nat, self.arena.app(len_of, self.mk_app2(take_of, sk, xs2)), sk));
            let nil_br = self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_le, sk, z), fhn, self.mk_app2(self.base.false_elim_0, self.mk_eq(nat, self.arena.app(len_of, self.mk_app2(take_of, sk, nil)), sk), self.mk_app2(self.base.nat_not_succ_le_zero, k, hn)));
            let cons_br = self.mk_lam_fv(self.base.nm_x, d, a, fhe, self.mk_lam_fv(self.base.nm_t, d, la, ft, self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(step_sk, fxs2, tl), flih, self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_le, sk, self.arena.app(len_of, self.mk_app3(self.base.list_cons_0, a, he, tl))), fhc, self.mk_congr_arg(nat, nat, self.arena.app(len_of, self.mk_app2(take_of, k, tl)), k, self.base.nat_succ, self.mk_app2(ih, tl, self.mk_app3(self.base.nat_le_of_succ_le_succ, k, self.arena.app(len_of, tl), hc)))))));
            let br_s = self.mk_lam_fv(self.base.nm_x, d, nat, fk, self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(inner, fn_, k), fih, self.mk_lam_fv(self.base.nm_t, d, la, fxs2, self.mk_app5(self.base.list_rec_0_0, a, self.mk_lam_fv(self.base.nm_t, d, la, fxs2, step_sk), nil_br, cons_br, xs2))));
            self.record_thm(nm_lt, Vec::new(), ty, self.mk_lam_fv(self.base.nm_a, d, t0, fa, self.mk_lam_fv(self.base.nm_x, d, nat, fn_, self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_x, d, nat, fn_, inner), br_z, br_s, n))), true);
        }
        self.helpers.list_len_take = self.arena.const_term(nm_lt, &[]);
        let nm_gt = self.unit_child_name("_list_get_take");
        {
            let (fa, a) = self.fresh_fvar(); let (fd, dv) = self.fresh_fvar(); let (fn_, n) = self.fresh_fvar(); let (fxs, xs) = self.fresh_fvar(); let (fi, i) = self.fresh_fvar();
            let (la, get_of, take_of) = (self.arena.app(self.base.list_0, a), self.arena.app(self.helpers.list_get_def, a), self.arena.app(self.helpers.list_take_def, a));
            let inner_i = self.mk_forall_fv(self.base.nm_y, d, nat, fi, self.mk_arrow(self.mk_app2(self.base.nat_lt, i, n), self.mk_eq(a, self.mk_app3(get_of, self.mk_app2(take_of, n, xs), i, dv), self.mk_app3(get_of, xs, i, dv))));
            let inner = self.mk_forall_fv(self.base.nm_t, d, la, fxs, inner_i);
            let ty = self.mk_forall_fv(self.base.nm_a, d, t0, fa, self.mk_forall_fv(self.base.nm_z, d, a, fd, self.mk_forall_fv(self.base.nm_x, d, nat, fn_, inner)));
            let (fx0, x0) = self.fresh_fvar(); let (fi0, i0) = self.fresh_fvar(); let (fh0, h0) = self.fresh_fvar(); let (fk, k) = self.fresh_fvar(); let (fih, ih) = self.fresh_fvar(); let (fxs2, xs2) = self.fresh_fvar(); let (fin, in_) = self.fresh_fvar(); let (fhn, _) = self.fresh_fvar(); let (fhe, he) = self.fresh_fvar(); let (ft, tl) = self.fresh_fvar(); let (flih, _) = self.fresh_fvar(); let (fi2, i2) = self.fresh_fvar(); let (fhz, _) = self.fresh_fvar(); let (fj, j) = self.fresh_fvar(); let (fiih, _) = self.fresh_fvar(); let (fhs, hs) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let br_z = self.mk_lam_fv(self.base.nm_t, d, la, fx0, self.mk_lam_fv(self.base.nm_y, d, nat, fi0, self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, i0, z), fh0, self.mk_app2(self.base.false_elim_0, self.mk_eq(a, self.mk_app3(get_of, self.mk_app2(take_of, z, x0), i0, dv), self.mk_app3(get_of, x0, i0, dv)), self.mk_app2(self.base.nat_not_lt_zero, i0, h0)))));
            let inner_sk2 = self.subst_fvar(self.subst_fvar(inner_i, fn_, sk), fxs, xs2);
            let nil_br = self.mk_lam_fv(self.base.nm_y, d, nat, fin, self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, in_, sk), fhn, self.mk_eq_refl(a, dv)));
            let cons_ht = self.mk_app3(self.base.list_cons_0, a, he, tl);
            let imot_b = self.mk_arrow(self.mk_app2(self.base.nat_lt, i2, sk), self.mk_eq(a, self.mk_app3(get_of, self.mk_app2(take_of, sk, cons_ht), i2, dv), self.mk_app3(get_of, cons_ht, i2, dv)));
            let is_br = self.mk_lam_fv(self.base.nm_x, d, nat, fj, self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(imot_b, fi2, j), fiih, self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, self.arena.app(self.base.nat_succ, j), sk), fhs, self.mk_app3(ih, tl, j, self.mk_app3(self.base.nat_lt_of_succ_lt_succ, j, k, hs)))));
            let cons_br = self.mk_lam_fv(self.base.nm_x, d, a, fhe, self.mk_lam_fv(self.base.nm_t, d, la, ft, self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(inner_sk2, fxs2, tl), flih, self.mk_lam_fv(self.base.nm_y, d, nat, fi2, self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_y, d, nat, fi2, imot_b), self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, z, sk), fhz, self.mk_eq_refl(a, he)), is_br, i2)))));
            let br_s = self.mk_lam_fv(self.base.nm_x, d, nat, fk, self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(inner, fn_, k), fih, self.mk_lam_fv(self.base.nm_t, d, la, fxs2, self.mk_app5(self.base.list_rec_0_0, a, self.mk_lam_fv(self.base.nm_t, d, la, fxs2, inner_sk2), nil_br, cons_br, xs2))));
            self.record_thm(nm_gt, Vec::new(), ty, self.mk_lam_fv(self.base.nm_a, d, t0, fa, self.mk_lam_fv(self.base.nm_z, d, a, fd, self.mk_lam_fv(self.base.nm_x, d, nat, fn_, self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_x, d, nat, fn_, inner), br_z, br_s, n)))), true);
        }
        self.helpers.list_get_take = self.arena.const_term(nm_gt, &[]);
    }

    pub(crate) fn ensure_string_bytes_helper(&mut self) with Alloc {
        if self.helpers.string_bytes_emitted { return; }
        let (nm, nm_str, nm_ba, nm_arr, nm_u8, nm_bv, nm_fin) = (
            self.unit_child_name("_string_bytes"), self.arena.intern_name(&Name::str1("String")),
            self.arena.intern_name(&Name::str1("ByteArray")), self.arena.intern_name(&Name::str1("Array")),
            self.arena.intern_name(&Name::str1("UInt8")), self.arena.intern_name(&Name::str1("BitVec")),
            self.arena.intern_name(&Name::str1("Fin")),
        );
        let u8_ty = self.arena.const_term(nm_u8, &[]);
        let (list_u8, list_nat, d) = (self.arena.app(self.base.list_0, u8_ty), self.arena.app(self.base.list_0, self.base.nat_ty), BinderInfo::Default);
        let ((fs, s), (fl, _), (fb, b), (ftl, _), (fih, ih)) = (self.fresh_fvar(), self.fresh_fvar(), self.fresh_fvar(), self.fresh_fvar(), self.fresh_fvar());
        let b_nat = self.arena.proj(nm_fin, 0u32, self.arena.proj(nm_bv, 0u32, self.arena.proj(nm_u8, 0u32, b)));
        let cons_br = self.mk_lam_fv(self.base.nm_b, d, u8_ty, fb, self.mk_lam_fv(self.base.nm_t, d, list_u8, ftl, self.mk_lam_fv(self.base.nm_ih, d, list_nat, fih, self.mk_app3(self.base.list_cons_0, self.base.nat_ty, b_nat, ih))));
        let bytes_list = self.arena.proj(nm_arr, 0u32, self.arena.proj(nm_ba, 0u32, self.arena.proj(nm_str, 0u32, s)));
        let body = self.mk_app5(self.base.list_rec_1_0, u8_ty, self.mk_lam_fv(self.base.nm_t, d, list_u8, fl, list_nat), self.arena.app(self.base.list_nil_0, self.base.nat_ty), cons_br, bytes_list);
        self.record_def(nm, Vec::new(), self.mk_arrow(self.base.string_ty, list_nat), self.mk_lam_fv(self.base.nm_x, d, self.base.string_ty, fs, body), DefHints::Regular(1u32));
        let _ = self.def_ret_by_cic.insert(nm.index(), list_nat);
        self.helpers.string_bytes_emitted = true;
        self.helpers.string_bytes_def = self.arena.const_term(nm, &[]);
        let _ = self.whnf_reducible_names.insert(nm.index(), 4u8);
        self.clear_red_caches();
    }

    /// Eliminates `dec : Decidable c` over dependent `mot : Decidable c -> Prop` via 1-ctor `Decidable.rec.{0}` + `Bool.rec.{0}`.
    fn mk_dec_rec_cases(&mut self, c: TermId, mot: TermId, br_f: TermId, br_t: TermId, dec: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let (fb, b) = self.fresh_fvar();
        let (fr, r) = self.fresh_fvar();
        let b_mot = self.mk_lam_fv(self.base.nm_b, d, self.base.bool_ty, fb,
            self.mk_forall_fv(self.base.nm_h, d, self.mk_app2(self.base.bool_reflects, b, c), fr,
                self.arena.app(mot, self.mk_app3(self.base.decidable_intro, c, b, r))));
        let (fb2, b2) = self.fresh_fvar();
        let intro_minor = self.mk_lam_fv(self.base.nm_b, d, self.base.bool_ty, fb2,
            self.mk_app4(self.base.bool_rec_0, b_mot, br_f, br_t, b2));
        self.mk_app4(self.base.decidable_rec_0, c, mot, intro_minor, dec)
    }

    /// Emits `dite_pos` / `dite_neg` inline proofs via `Decidable.rec.{0}` + `Bool.rec.{0}` (zero axioms, zero extra decls).
    fn mk_dite_pos(&mut self, ty: TermId, c: TermId, dec: TermId, t_fn: TermId, e_fn: TermId, hc: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let (fd, dec_v) = self.fresh_fvar();
        let (fhf, hnf) = self.fresh_fvar();
        let (fht, ht) = self.fresh_fvar();
        let rhs = self.arena.app(t_fn, hc);
        let mot = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.decidable_c, c), fd,
            self.mk_eq(ty, self.mk_app5(self.base.dite_1, ty, c, dec_v, t_fn, e_fn), rhs));
        let br_f = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c), fhf,
            self.mk_app2(self.base.false_elim_0, self.mk_eq(ty, self.arena.app(e_fn, hnf), rhs), self.arena.app(hnf, hc)));
        let br_t = self.mk_lam_fv(self.base.nm_h, d, c, fht, self.mk_eq_refl(ty, self.arena.app(t_fn, ht)));
        self.mk_dec_rec_cases(c, mot, br_f, br_t, dec)
    }

    fn mk_dite_neg(&mut self, ty: TermId, c: TermId, dec: TermId, t_fn: TermId, e_fn: TermId, hnc: TermId) -> TermId with Alloc {
        let d = BinderInfo::Default;
        let (fd, dec_v) = self.fresh_fvar();
        let (fhf, hnf) = self.fresh_fvar();
        let (fht, ht) = self.fresh_fvar();
        let rhs = self.arena.app(e_fn, hnc);
        let mot = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.decidable_c, c), fd,
            self.mk_eq(ty, self.mk_app5(self.base.dite_1, ty, c, dec_v, t_fn, e_fn), rhs));
        let br_f = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c), fhf, self.mk_eq_refl(ty, self.arena.app(e_fn, hnf)));
        let br_t = self.mk_lam_fv(self.base.nm_h, d, c, fht,
            self.mk_app2(self.base.false_elim_0, self.mk_eq(ty, self.arena.app(t_fn, ht), rhs), self.arena.app(hnc, ht)));
        self.mk_dec_rec_cases(c, mot, br_f, br_t, dec)
    }

    /// Emits `_nat_mod_add_self` and `_nat_mod_add_mul_right` on demand (zero-axiom, proved from `Nat.modCore.go`).
    pub(crate) fn ensure_nat_mod_helpers(&mut self) with Alloc {
        if self.helpers.nat_mod_helpers_emitted { return; }
        self.ensure_foundational_helpers();
        self.helpers.nat_mod_helpers_emitted = true;
        let (nat, d, z) = (self.base.nat_ty, BinderInfo::Default, self.arena.nat_lit(0u64));

        // 1. `_nat_mod_core_go_fuel_indep : ∀ y (hy : 0 < y) f1 f2 x (h1 : x < f1) (h2 : x < f2), modCore.go y hy f1 x h1 = modCore.go y hy f2 x h2`
        let nm_indep = self.unit_child_name("_nat_mod_core_go_fuel_indep");
        {
            let (fy, y) = self.fresh_fvar();
            let hy_ty = self.mk_app2(self.base.nat_lt, z, y);
            let (fhy, hy) = self.fresh_fvar();
            let (ff1, f1) = self.fresh_fvar();
            let (ff2, f2) = self.fresh_fvar();
            let (fx, x) = self.fresh_fvar();
            let h1_ty = self.mk_app2(self.base.nat_lt, x, f1);
            let h2_ty = self.mk_app2(self.base.nat_lt, x, f2);
            let (fh1, h1) = self.fresh_fvar();
            let (fh2, h2) = self.fresh_fvar();
            let lhs = self.mk_app5(self.base.nat_mod_core_go, y, hy, f1, x, h1);
            let rhs = self.mk_app5(self.base.nat_mod_core_go, y, hy, f2, x, h2);
            let inner = self.mk_forall_fv(self.base.nm_y, d, nat, ff2,
                self.mk_forall_fv(self.base.nm_x, d, nat, fx,
                    self.mk_forall_fv(self.base.nm_h, d, h1_ty, fh1,
                        self.mk_forall_fv(self.base.nm_h, d, h2_ty, fh2, self.mk_eq(nat, lhs, rhs)))));
            let ty = self.mk_forall_fv(self.base.nm_y, d, nat, fy,
                self.mk_forall_fv(self.base.nm_h, d, hy_ty, fhy,
                    self.mk_forall_fv(self.base.nm_x, d, nat, ff1, inner)));
            // Base f1 = 0: h1 : x < 0 -> False.elim
            let (ff2_0, f2_0) = self.fresh_fvar(); let (fx_0, x_0) = self.fresh_fvar();
            let (fh1_0, h1_0) = self.fresh_fvar(); let (fh2_0, h2_0) = self.fresh_fvar();
            let g_z = self.mk_eq(nat, self.mk_app5(self.base.nat_mod_core_go, y, hy, z, x_0, h1_0), self.mk_app5(self.base.nat_mod_core_go, y, hy, f2_0, x_0, h2_0));
            let br_z = self.mk_lam_fv(self.base.nm_y, d, nat, ff2_0,
                self.mk_lam_fv(self.base.nm_x, d, nat, fx_0,
                    self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_0, z), fh1_0,
                        self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_0, f2_0), fh2_0,
                            self.mk_app2(self.base.false_elim_0, g_z, self.mk_app2(self.base.nat_not_lt_zero, x_0, h1_0))))));
            // Step f1 = succ k1: case split f2 by Nat.rec
            let (fk1, k1) = self.fresh_fvar(); let sk1 = self.arena.app(self.base.nat_succ, k1);
            let (fih, ih) = self.fresh_fvar(); let ih_ty = self.subst_fvar(inner, ff1, k1);
            let (ff2_m, f2_m) = self.fresh_fvar();
            let inner_sk1 = self.subst_fvar(inner, ff1, sk1);
            let inner_m = match self.arena.term_node(inner_sk1) { TermNode::ForallE { body, .. } => match open_binder(&mut self.arena, body, ff2_m) { Result::Ok(b) => b, Result::Err(_) => inner_sk1 }, _ => inner_sk1 };
            // f2 = 0: h2 : x < 0 -> False.elim
            let (fx_s0, x_s0) = self.fresh_fvar(); let (fh1_s0, h1_s0) = self.fresh_fvar(); let (fh2_s0, h2_s0) = self.fresh_fvar();
            let g_s0 = self.mk_eq(nat, self.mk_app5(self.base.nat_mod_core_go, y, hy, sk1, x_s0, h1_s0), self.mk_app5(self.base.nat_mod_core_go, y, hy, z, x_s0, h2_s0));
            let br_f2_z = self.mk_lam_fv(self.base.nm_x, d, nat, fx_s0,
                self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_s0, sk1), fh1_s0,
                    self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_s0, z), fh2_s0,
                        self.mk_app2(self.base.false_elim_0, g_s0, self.mk_app2(self.base.nat_not_lt_zero, x_s0, h2_s0)))));
            // f2 = succ k2: Decidable.byCases (y <= x)
            let (fk2, k2) = self.fresh_fvar(); let sk2 = self.arena.app(self.base.nat_succ, k2);
            let (fih2, _) = self.fresh_fvar(); let ih2_ty = self.subst_fvar(inner_m, ff2_m, k2);
            let (fx_ss, x_ss) = self.fresh_fvar();
            let (fh1_ss, h1_ss) = self.fresh_fvar(); let (fh2_ss, h2_ss) = self.fresh_fvar();
            let c_le = self.mk_app2(self.base.nat_le, y, x_ss);
            let dec_le = self.mk_app2(self.base.nat_dec_le, y, x_ss);
            let x_sub_y = self.mk_app2(self.base.nat_sub, x_ss, y);
            let (fht1, ht1) = self.fresh_fvar(); let (fhf1, _) = self.fresh_fvar();
            let t_fn1 = self.mk_lam_fv(self.base.nm_h, d, c_le, fht1,
                self.mk_app5(self.base.nat_mod_core_go, y, hy, k1, x_sub_y,
                    self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k1, hy, ht1, h1_ss)));
            let e_fn1 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhf1, x_ss);
            let (fht2, ht2) = self.fresh_fvar(); let (fhf2, _) = self.fresh_fvar();
            let t_fn2 = self.mk_lam_fv(self.base.nm_h, d, c_le, fht2,
                self.mk_app5(self.base.nat_mod_core_go, y, hy, k2, x_sub_y,
                    self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k2, hy, ht2, h2_ss)));
            let e_fn2 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhf2, x_ss);
            let l_ss = self.mk_app5(self.base.nat_mod_core_go, y, hy, sk1, x_ss, h1_ss);
            let r_ss = self.mk_app5(self.base.nat_mod_core_go, y, hy, sk2, x_ss, h2_ss);
            let (fhc, hc) = self.fresh_fvar(); let (fhnc, hnc) = self.fresh_fvar();
            let l_red_t = self.mk_app5(self.base.nat_mod_core_go, y, hy, k1, x_sub_y,
                self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k1, hy, hc, h1_ss));
            let r_red_t = self.mk_app5(self.base.nat_mod_core_go, y, hy, k2, x_sub_y,
                self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k2, hy, hc, h2_ss));
            let p_l_t = self.mk_dite_pos(nat, c_le, dec_le, t_fn1, e_fn1, hc);
            let p_r_t = self.mk_dite_pos(nat, c_le, dec_le, t_fn2, e_fn2, hc);
            let p_ih = self.mk_app4(ih, k2, x_sub_y,
                self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k1, hy, hc, h1_ss),
                self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_ss, y, k2, hy, hc, h2_ss));
            let br_pos = self.mk_lam_fv(self.base.nm_h, d, c_le, fhc,
                self.mk_eq_trans(nat, l_ss, r_red_t, r_ss,
                    self.mk_eq_trans(nat, l_ss, l_red_t, r_red_t, p_l_t, p_ih),
                    self.mk_eq_symm(nat, r_ss, r_red_t, p_r_t)));
            let p_l_f = self.mk_dite_neg(nat, c_le, dec_le, t_fn1, e_fn1, hnc);
            let p_r_f = self.mk_dite_neg(nat, c_le, dec_le, t_fn2, e_fn2, hnc);
            let br_neg = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhnc,
                self.mk_eq_trans(nat, l_ss, x_ss, r_ss, p_l_f, self.mk_eq_symm(nat, r_ss, x_ss, p_r_f)));
            let br_f2_s = self.mk_lam_fv(self.base.nm_y, d, nat, fk2,
                self.mk_lam_fv(self.base.nm_ih, d, ih2_ty, fih2,
                    self.mk_lam_fv(self.base.nm_x, d, nat, fx_ss,
                        self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_ss, sk1), fh1_ss,
                            self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x_ss, sk2), fh2_ss,
                                self.mk_app5(self.base.decidable_by_cases_0, c_le, self.mk_eq(nat, l_ss, r_ss), dec_le, br_pos, br_neg))))));
            let br_s = self.mk_lam_fv(self.base.nm_x, d, nat, fk1,
                self.mk_lam_fv(self.base.nm_ih, d, ih_ty, fih,
                    self.mk_lam_fv(self.base.nm_y, d, nat, ff2_m,
                        self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_y, d, nat, ff2_m, inner_m), br_f2_z, br_f2_s, f2_m))));
            let pf = self.mk_lam_fv(self.base.nm_y, d, nat, fy,
                self.mk_lam_fv(self.base.nm_h, d, hy_ty, fhy,
                    self.mk_lam_fv(self.base.nm_x, d, nat, ff1,
                        self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_x, d, nat, ff1, inner), br_z, br_s, f1))));
            self.record_thm(nm_indep, Vec::new(), ty, pf, true);
        }
        let go_indep = self.arena.const_term(nm_indep, &[]);

        // 2. `_nat_mod_core_eq_mod : ∀ x k, Nat.modCore x (Nat.succ k) = Nat.mod x (Nat.succ k)`
        let nm_ceq = self.unit_child_name("_nat_mod_core_eq_mod");
        {
            let (fx, x) = self.fresh_fvar(); let (fk, k) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let hy = self.arena.app(self.base.nat_zero_lt_succ, k);
            let c_pos = self.mk_app2(self.base.nat_lt, z, sk);
            let dec_pos = self.mk_app2(self.base.nat_dec_lt, z, sk);
            let goal_x = self.mk_eq(nat, self.mk_app2(self.base.nat_mod_core, x, sk), self.mk_app2(self.base.nat_mod, x, sk));
            let ty = self.mk_forall_fv(self.base.nm_x, d, nat, fx, self.mk_forall_fv(self.base.nm_y, d, nat, fk, goal_x));
            // x = 0:
            let (fhp0, hp0) = self.fresh_fvar(); let (fhnp0, _) = self.fresh_fvar();
            let mc_t0 = self.mk_lam_fv(self.base.nm_h, d, c_pos, fhp0, self.mk_app5(self.base.nat_mod_core_go, sk, hp0, self.arena.app(self.base.nat_succ, z), z, self.arena.app(self.base.nat_lt_succ_self, z)));
            let mc_e0 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_pos), fhnp0, z);
            let p0_1 = self.mk_dite_pos(nat, c_pos, dec_pos, mc_t0, mc_e0, hy);
            let c_le0 = self.mk_app2(self.base.nat_le, sk, z);
            let dec_le0 = self.mk_app2(self.base.nat_dec_le, sk, z);
            let (fhl0, hl0) = self.fresh_fvar(); let (fhnl0, _) = self.fresh_fvar();
            let go_t0 = self.mk_lam_fv(self.base.nm_h, d, c_le0, fhl0, self.mk_app5(self.base.nat_mod_core_go, sk, hy, z, self.mk_app2(self.base.nat_sub, z, sk), self.mk_app6(self.base.nat_div_rec_fuel_lemma, z, sk, z, hy, hl0, self.arena.app(self.base.nat_lt_succ_self, z))));
            let go_e0 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le0), fhnl0, z);
            let p0_2 = self.mk_dite_neg(nat, c_le0, dec_le0, go_t0, go_e0, self.arena.app(self.base.nat_not_succ_le_zero, k));
            let br_z = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_mod_core, z, sk), self.mk_app5(self.base.nat_mod_core_go, sk, hy, self.arena.app(self.base.nat_succ, z), z, self.arena.app(self.base.nat_lt_succ_self, z)), z, p0_1, p0_2);
            // x = succ xp:
            let (fxp, xp) = self.fresh_fvar(); let sxp = self.arena.app(self.base.nat_succ, xp);
            let (fih_x, _) = self.fresh_fvar();
            let c_le = self.mk_app2(self.base.nat_le, sk, sxp);
            let dec_le = self.mk_app2(self.base.nat_dec_le, sk, sxp);
            let mc_sxp = self.mk_app2(self.base.nat_mod_core, sxp, sk);
            let mod_sxp = self.mk_app2(self.base.nat_mod, sxp, sk);
            let (fhc, hc) = self.fresh_fvar(); let (fhnc, hnc) = self.fresh_fvar();
            let br_t = self.mk_lam_fv(self.base.nm_h, d, c_le, fhc,
                self.mk_eq_symm(nat, mod_sxp, mc_sxp, self.mk_app6(self.base.ite_eq_left_1, c_le, dec_le, hc, nat, mc_sxp, sxp)));
            let (fhp1, hp1) = self.fresh_fvar(); let (fhnp1, _) = self.fresh_fvar();
            let mc_t1 = self.mk_lam_fv(self.base.nm_h, d, c_pos, fhp1, self.mk_app5(self.base.nat_mod_core_go, sk, hp1, self.arena.app(self.base.nat_succ, sxp), sxp, self.arena.app(self.base.nat_lt_succ_self, sxp)));
            let mc_e1 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_pos), fhnp1, sxp);
            let p1_1 = self.mk_dite_pos(nat, c_pos, dec_pos, mc_t1, mc_e1, hy);
            let (fhl1, hl1) = self.fresh_fvar(); let (fhnl1, _) = self.fresh_fvar();
            let go_t1 = self.mk_lam_fv(self.base.nm_h, d, c_le, fhl1, self.mk_app5(self.base.nat_mod_core_go, sk, hy, sxp, self.mk_app2(self.base.nat_sub, sxp, sk), self.mk_app6(self.base.nat_div_rec_fuel_lemma, sxp, sk, sxp, hy, hl1, self.arena.app(self.base.nat_lt_succ_self, sxp))));
            let go_e1 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhnl1, sxp);
            let p1_2 = self.mk_dite_neg(nat, c_le, dec_le, go_t1, go_e1, hnc);
            let p1_mc = self.mk_eq_trans(nat, mc_sxp, self.mk_app5(self.base.nat_mod_core_go, sk, hy, self.arena.app(self.base.nat_succ, sxp), sxp, self.arena.app(self.base.nat_lt_succ_self, sxp)), sxp, p1_1, p1_2);
            let p1_mod = self.mk_app6(self.base.ite_eq_right_1, c_le, dec_le, hnc, nat, mc_sxp, sxp);
            let br_f = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhnc,
                self.mk_eq_trans(nat, mc_sxp, sxp, mod_sxp, p1_mc, self.mk_eq_symm(nat, mod_sxp, sxp, p1_mod)));
            let br_s = self.mk_lam_fv(self.base.nm_x, d, nat, fxp,
                self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(goal_x, fx, xp), fih_x,
                    self.mk_app5(self.base.decidable_by_cases_0, c_le, self.mk_eq(nat, mc_sxp, mod_sxp), dec_le, br_t, br_f)));
            let pf = self.mk_lam_fv(self.base.nm_x, d, nat, fx,
                self.mk_lam_fv(self.base.nm_y, d, nat, fk,
                    self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_x, d, nat, fx, goal_x), br_z, br_s, x)));
            self.record_thm(nm_ceq, Vec::new(), ty, pf, true);
        }
        let mod_core_eq_mod = self.arena.const_term(nm_ceq, &[]);

        // 3. `_nat_mod_add_self : ∀ x y, Nat.mod (Nat.add x y) y = Nat.mod x y`
        let nm_add_self = self.unit_child_name("_nat_mod_add_self");
        {
            let (fx, x) = self.fresh_fvar(); let (fy, y) = self.fresh_fvar();
            let goal_y = self.mk_eq(nat, self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, x, y), y), self.mk_app2(self.base.nat_mod, x, y));
            let ty = self.mk_forall_fv(self.base.nm_x, d, nat, fx, self.mk_forall_fv(self.base.nm_y, d, nat, fy, goal_y));
            // y = 0: congrArg (fun t => Nat.mod t 0) (nat_add_zero x)
            let (ft0, t0) = self.fresh_fvar();
            let br_z = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_add, x, z), x,
                self.mk_lam_fv(self.base.nm_t, d, nat, ft0, self.mk_app2(self.base.nat_mod, t0, z)),
                self.arena.app(self.helpers.nat_add_zero, x));
            // y = succ k:
            let (fk, k) = self.fresh_fvar(); let (fih_y, _) = self.fresh_fvar();
            let sk = self.arena.app(self.base.nat_succ, k);
            let x_sk = self.mk_app2(self.base.nat_add, x, sk);
            let hy = self.arena.app(self.base.nat_zero_lt_succ, k);
            let hle = self.mk_app2(self.helpers.nat_le_add_left, sk, x);
            let c_le = self.mk_app2(self.base.nat_le, sk, x_sk);
            let dec_le = self.mk_app2(self.base.nat_dec_le, sk, x_sk);
            let c_pos = self.mk_app2(self.base.nat_lt, z, sk);
            let dec_pos = self.mk_app2(self.base.nat_dec_lt, z, sk);
            let mc_xsk = self.mk_app2(self.base.nat_mod_core, x_sk, sk);
            let mod_xsk = self.mk_app2(self.base.nat_mod, x_sk, sk);
            let p1 = self.mk_app6(self.base.ite_eq_left_1, c_le, dec_le, hle, nat, mc_xsk, x_sk);
            let (fhp1, hp1) = self.fresh_fvar(); let (fhnp1, _) = self.fresh_fvar();
            let mc_t1 = self.mk_lam_fv(self.base.nm_h, d, c_pos, fhp1, self.mk_app5(self.base.nat_mod_core_go, sk, hp1, self.arena.app(self.base.nat_succ, x_sk), x_sk, self.arena.app(self.base.nat_lt_succ_self, x_sk)));
            let mc_e1 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_pos), fhnp1, x_sk);
            let go1 = self.mk_app5(self.base.nat_mod_core_go, sk, hy, self.arena.app(self.base.nat_succ, x_sk), x_sk, self.arena.app(self.base.nat_lt_succ_self, x_sk));
            let p2 = self.mk_dite_pos(nat, c_pos, dec_pos, mc_t1, mc_e1, hy);
            let sub_xsk = self.mk_app2(self.base.nat_sub, x_sk, sk);
            let hfuel1 = self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_sk, sk, x_sk, hy, hle, self.arena.app(self.base.nat_lt_succ_self, x_sk));
            let go2 = self.mk_app5(self.base.nat_mod_core_go, sk, hy, x_sk, sub_xsk, hfuel1);
            let (fhl1, hl1) = self.fresh_fvar(); let (fhnl1, _) = self.fresh_fvar();
            let go_t1 = self.mk_lam_fv(self.base.nm_h, d, c_le, fhl1, self.mk_app5(self.base.nat_mod_core_go, sk, hy, x_sk, sub_xsk, self.mk_app6(self.base.nat_div_rec_fuel_lemma, x_sk, sk, x_sk, hy, hl1, self.arena.app(self.base.nat_lt_succ_self, x_sk))));
            let go_e1 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_le), fhnl1, x_sk);
            let p3 = self.mk_dite_pos(nat, c_le, dec_le, go_t1, go_e1, hle);
            let go3 = self.mk_app5(self.base.nat_mod_core_go, sk, hy, self.arena.app(self.base.nat_succ, sub_xsk), sub_xsk, self.arena.app(self.base.nat_lt_succ_self, sub_xsk));
            let p4 = self.arena.app(self.mk_app6(go_indep, sk, hy, x_sk, self.arena.app(self.base.nat_succ, sub_xsk), sub_xsk, hfuel1), self.arena.app(self.base.nat_lt_succ_self, sub_xsk));
            let mc_sub = self.mk_app2(self.base.nat_mod_core, sub_xsk, sk);
            let (fhp2, hp2) = self.fresh_fvar(); let (fhnp2, _) = self.fresh_fvar();
            let mc_t2 = self.mk_lam_fv(self.base.nm_h, d, c_pos, fhp2, self.mk_app5(self.base.nat_mod_core_go, sk, hp2, self.arena.app(self.base.nat_succ, sub_xsk), sub_xsk, self.arena.app(self.base.nat_lt_succ_self, sub_xsk)));
            let mc_e2 = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, c_pos), fhnp2, sub_xsk);
            let p5 = self.mk_eq_symm(nat, mc_sub, go3, self.mk_dite_pos(nat, c_pos, dec_pos, mc_t2, mc_e2, hy));
            let mc_x = self.mk_app2(self.base.nat_mod_core, x, sk);
            let (ftc, tc) = self.fresh_fvar();
            let p6 = self.mk_congr_arg(nat, nat, sub_xsk, x,
                self.mk_lam_fv(self.base.nm_t, d, nat, ftc, self.mk_app2(self.base.nat_mod_core, tc, sk)),
                self.mk_app2(self.helpers.nat_add_sub_cancel, x, sk));
            let p7 = self.mk_app2(mod_core_eq_mod, x, k);
            let s12 = self.mk_eq_trans(nat, mod_xsk, mc_xsk, go1, p1, p2);
            let s13 = self.mk_eq_trans(nat, mod_xsk, go1, go2, s12, p3);
            let s14 = self.mk_eq_trans(nat, mod_xsk, go2, go3, s13, p4);
            let s15 = self.mk_eq_trans(nat, mod_xsk, go3, mc_sub, s14, p5);
            let s16 = self.mk_eq_trans(nat, mod_xsk, mc_sub, mc_x, s15, p6);
            let s17 = self.mk_eq_trans(nat, mod_xsk, mc_x, self.mk_app2(self.base.nat_mod, x, sk), s16, p7);
            let br_s = self.mk_lam_fv(self.base.nm_y, d, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(goal_y, fy, k), fih_y, s17));
            let pf = self.mk_lam_fv(self.base.nm_x, d, nat, fx,
                self.mk_lam_fv(self.base.nm_y, d, nat, fy,
                    self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_y, d, nat, fy, goal_y), br_z, br_s, y)));
            self.record_thm(nm_add_self, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mod_add_self = self.arena.const_term(nm_add_self, &[]);

        // 4. `_nat_mod_add_mul_right : ∀ a b k, Nat.mod (Nat.add a (Nat.mul b k)) k = Nat.mod a k`
        let nm_amr = self.unit_child_name("_nat_mod_add_mul_right");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar(); let (fk, k) = self.fresh_fvar();
            let goal_b = self.mk_eq(nat, self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, b, k)), k), self.mk_app2(self.base.nat_mod, a, k));
            let ty = self.mk_forall_fv(self.base.nm_a, d, nat, fa, self.mk_forall_fv(self.base.nm_b, d, nat, fb, self.mk_forall_fv(self.base.nm_c, d, nat, fk, goal_b)));
            // b = 0: a + 0 * k = a + 0 = a
            let (ft0, t0) = self.fresh_fvar();
            let (ft1, t1) = self.fresh_fvar();
            let p_zm = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_mul, z, k), z,
                self.mk_lam_fv(self.base.nm_t, d, nat, ft0, self.mk_app2(self.base.nat_add, a, t0)),
                self.arena.app(self.helpers.nat_zero_mul, k));
            let p_a0 = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, z, k)), self.mk_app2(self.base.nat_add, a, z), a, p_zm, self.arena.app(self.helpers.nat_add_zero, a));
            let br_z = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, z, k)), a,
                self.mk_lam_fv(self.base.nm_t, d, nat, ft1, self.mk_app2(self.base.nat_mod, t1, k)), p_a0);
            // b = succ bp: a + (succ bp * k) = a + (bp * k + k) = (a + bp * k) + k
            let (fbp, bp) = self.fresh_fvar(); let sbp = self.arena.app(self.base.nat_succ, bp);
            let (fih_b, ih_b) = self.fresh_fvar();
            let bpk = self.mk_app2(self.base.nat_mul, bp, k);
            let t_orig = self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, sbp, k));
            let t_mid1 = self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_add, bpk, k));
            let t_mid2 = self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_add, a, bpk), k);
            let (ft2, t2) = self.fresh_fvar(); let (ft3, t3) = self.fresh_fvar();
            let q1 = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_mul, sbp, k), self.mk_app2(self.base.nat_add, bpk, k),
                self.mk_lam_fv(self.base.nm_t, d, nat, ft2, self.mk_app2(self.base.nat_add, a, t2)),
                self.mk_app2(self.helpers.nat_succ_mul, bp, k));
            let q2 = self.mk_eq_symm(nat, t_mid2, t_mid1, self.mk_app3(self.base.nat_add_assoc, a, bpk, k));
            let q12 = self.mk_eq_trans(nat, t_orig, t_mid1, t_mid2, q1, q2);
            let m1 = self.mk_congr_arg(nat, nat, t_orig, t_mid2,
                self.mk_lam_fv(self.base.nm_t, d, nat, ft3, self.mk_app2(self.base.nat_mod, t3, k)), q12);
            let m2 = self.mk_app2(self.helpers.nat_mod_add_self, self.mk_app2(self.base.nat_add, a, bpk), k);
            let m12 = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_mod, t_orig, k), self.mk_app2(self.base.nat_mod, t_mid2, k), self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, a, bpk), k), m1, m2);
            let m123 = self.mk_eq_trans(nat, self.mk_app2(self.base.nat_mod, t_orig, k), self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, a, bpk), k), self.mk_app2(self.base.nat_mod, a, k), m12, ih_b);
            let br_s = self.mk_lam_fv(self.base.nm_b, d, nat, fbp,
                self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(goal_b, fb, bp), fih_b, m123));
            let pf = self.mk_lam_fv(self.base.nm_a, d, nat, fa,
                self.mk_lam_fv(self.base.nm_b, d, nat, fb,
                    self.mk_lam_fv(self.base.nm_c, d, nat, fk,
                        self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_b, d, nat, fb, goal_b), br_z, br_s, b))));
            self.record_thm(nm_amr, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mod_add_mul_right = self.arena.const_term(nm_amr, &[]);

        // 5. `_nat_mod_eq_of_lt : ∀ x y, x < y → Nat.mod x y = x`
        let nm_mlt = self.unit_child_name("_nat_mod_eq_of_lt");
        {
            let (fx, x) = self.fresh_fvar(); let (fy, y) = self.fresh_fvar(); let (fh, _) = self.fresh_fvar();
            let goal_xy = self.mk_forall_fv(self.base.nm_y, d, nat, fy,
                self.mk_forall_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, x, y), fh,
                    self.mk_eq(nat, self.mk_app2(self.base.nat_mod, x, y), x)));
            let ty = self.mk_forall_fv(self.base.nm_x, d, nat, fx, goal_xy);
            let (fy0, y0) = self.fresh_fvar(); let (fh0, _) = self.fresh_fvar();
            let br_x0 = self.mk_lam_fv(self.base.nm_y, d, nat, fy0,
                self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, z, y0), fh0, self.mk_eq_refl(nat, z)));
            let (fxp, xp) = self.fresh_fvar(); let sxp = self.arena.app(self.base.nat_succ, xp);
            let (fih_x, _) = self.fresh_fvar();
            let (fy1, y1) = self.fresh_fvar(); let (fh1, _) = self.fresh_fvar();
            let inner_y = self.mk_forall_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, sxp, y1), fh1,
                self.mk_eq(nat, self.mk_app2(self.base.nat_mod, sxp, y1), sxp));
            let (fh_y0, h_y0) = self.fresh_fvar();
            let br_y0 = self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, sxp, z), fh_y0,
                self.mk_app2(self.base.false_elim_0, self.mk_eq(nat, self.mk_app2(self.base.nat_mod, sxp, z), sxp),
                    self.mk_app2(self.base.nat_not_lt_zero, sxp, h_y0)));
            let (fk, k) = self.fresh_fvar(); let sk = self.arena.app(self.base.nat_succ, k);
            let (fih_y, _) = self.fresh_fvar();
            let (fh_ss, h_ss) = self.fresh_fvar();
            let c_le = self.mk_app2(self.base.nat_le, sk, sxp);
            let dec_le = self.mk_app2(self.base.nat_dec_le, sk, sxp);
            let (fhle, hle) = self.fresh_fvar();
            let hnot = self.mk_lam_fv(self.base.nm_h, d, c_le, fhle, self.mk_app4(self.helpers.nat_not_lt_of_le, sxp, sk, hle, h_ss));
            let br_ys = self.mk_lam_fv(self.base.nm_y, d, nat, fk,
                self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(inner_y, fy1, k), fih_y,
                    self.mk_lam_fv(self.base.nm_h, d, self.mk_app2(self.base.nat_lt, sxp, sk), fh_ss,
                        self.mk_app6(self.base.ite_eq_right_1, c_le, dec_le, hnot, nat, self.mk_app2(self.base.nat_mod_core, sxp, sk), sxp))));
            let br_xs = self.mk_lam_fv(self.base.nm_x, d, nat, fxp,
                self.mk_lam_fv(self.base.nm_ih, d, self.subst_fvar(goal_xy, fx, xp), fih_x,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fy1,
                        self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_y, d, nat, fy1, inner_y), br_y0, br_ys, y1))));
            let pf = self.mk_lam_fv(self.base.nm_x, d, nat, fx,
                self.mk_app4(self.base.nat_rec_0, self.mk_lam_fv(self.base.nm_x, d, nat, fx, goal_xy), br_x0, br_xs, x));
            self.record_thm(nm_mlt, Vec::new(), ty, pf, true);
        }
        self.helpers.nat_mod_eq_of_lt = self.arena.const_term(nm_mlt, &[]);
    }

    fn mk_nat_div_rec_parts(
        &mut self,
        fx: FVarId,
        goal_x: TermId,
        y: TermId,
        z: TermId,
        one: TermId,
    ) -> (FVarId, TermId, FVarId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId, TermId) with Alloc {
        let nat = self.base.nat_ty;
        let (fn1, n1) = self.fresh_fvar();
        let (fm, m) = self.fresh_fvar();
        let ih_ty = self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, nat, fm,
            self.mk_arrow(self.mk_app2(self.base.nat_lt, m, n1), self.subst_fvar(goal_x, fx, m)));
        let (fih, ih) = self.fresh_fvar();
        let goal_n = self.subst_fvar(goal_x, fx, n1);
        let div_ny = self.mk_app2(self.base.nat_div, n1, y);
        let sub_ny = self.mk_app2(self.base.nat_sub, n1, y);
        let q_sub = self.mk_app2(self.base.nat_div, sub_ny, y);
        let then_v = self.mk_app2(self.base.nat_add, q_sub, one);
        let p0 = self.mk_app2(self.base.nat_lt, z, y);
        let p1 = self.mk_app2(self.base.nat_le, y, n1);
        let cond = self.mk_app2(self.base.and_c, p0, p1);
        let not_cond = self.arena.app(self.base.not_c, cond);
        let dec = self.mk_app4(self.base.inst_dec_and, p0, p1, self.mk_app2(self.base.nat_dec_lt, z, y), self.mk_app2(self.base.nat_dec_le, y, n1));
        let ite_t = self.mk_app5(self.base.ite_1, nat, cond, dec, then_v, z);
        (fn1, n1, fih, ih, ih_ty, goal_n, div_ny, sub_ny, q_sub, then_v, p0, p1, cond, not_cond, dec, ite_t)
    }

    fn record_list_cons_inj(&mut self, name_str: &str, zero: TermId, is_head: bool) -> TermId with Alloc {
        let nm = self.unit_child_name(name_str);
        let type0 = self.base.type0_ty;
        let (fa, a) = self.fresh_fvar();
        let list_a = self.arena.app(self.base.list_0, a);
        let (fh1, h1) = self.fresh_fvar();
        let (fh2, h2) = self.fresh_fvar();
        let (ft1, t1) = self.fresh_fvar();
        let (ft2, t2) = self.fresh_fvar();
        let c1 = self.mk_app3(self.base.list_cons_0, a, h1, t1);
        let c2 = self.mk_app3(self.base.list_cons_0, a, h2, t2);
        let eq_c = self.mk_eq(list_a, c1, c2);
        let eq_res = if is_head { self.mk_eq(a, h1, h2) } else { self.mk_eq(list_a, t1, t2) };
        let (fh, heq) = self.fresh_fvar();
        let ty = self.mk_forall_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
            self.mk_forall_fv(self.base.nm_x, BinderInfo::Default, a, fh1,
                self.mk_forall_fv(self.base.nm_y, BinderInfo::Default, a, fh2,
                    self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, list_a, ft1,
                        self.mk_forall_fv(self.base.nm_z, BinderInfo::Default, list_a, ft2,
                            self.mk_arrow(eq_c, eq_res))))));
        let body = if is_head {
            let (fl, l) = self.fresh_fvar();
            let proj = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, fl,
                self.mk_app4(self.helpers.list_get_def, a, l, zero, h1));
            self.mk_congr_arg(list_a, a, c1, c2, proj, heq)
        } else {
            let proj = self.arena.app(self.helpers.list_tail_def, a);
            self.mk_congr_arg(list_a, list_a, c1, c2, proj, heq)
        };
        let pf = self.mk_lam_fv(self.base.nm_a, BinderInfo::Default, type0, fa,
            self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, a, fh1,
                self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, a, fh2,
                    self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, list_a, ft1,
                        self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, list_a, ft2,
                            self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, eq_c, fh, body))))));
        self.record_thm(nm, Vec::new(), ty, pf, true);
        self.arena.const_term(nm, &[])
    }

    fn try_prove_nat_max_eq_arg(
        &mut self,
        st: &mut ProofState,
        max_term: TermId,
        a0: TermId,
        a1: TermId,
        target: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        let nat = self.base.nat_ty;
        if self.is_def_eq(a1, target) {
            if let Option::Some(hle) = self.try_prove_nat_le(st, a0, a1, depth) {
                let cond = self.mk_app2(self.base.nat_le, a0, a1);
                let dec = self.mk_app2(self.base.nat_dec_le, a0, a1);
                return Option::Some(self.mk_app6(self.base.ite_eq_left_1, cond, dec, hle, nat, a1, a0));
            }
        }
        if self.is_def_eq(a0, target) {
            if let Option::Some(hle) = self.try_prove_nat_le(st, a1, a0, depth) {
                let cond = self.mk_app2(self.base.nat_le, a1, a0);
                let dec = self.mk_app2(self.base.nat_dec_le, a1, a0);
                let p_comm = self.mk_app2(self.helpers.nat_max_comm, a0, a1);
                let p_ite = self.mk_app6(self.base.ite_eq_left_1, cond, dec, hle, nat, a0, a1);
                return Option::Some(self.mk_eq_trans(nat, max_term, self.mk_app2(self.helpers.nat_max_def, a1, a0), a0, p_comm, p_ite));
            }
        }
        Option::None
    }

    /// Emits `_int_add`, `_int_sub`, `_int_mul`, `_int_le`, `_int_lt`, and `_int_sub_nat_nat_of_le` on demand (zero-axiom).
    pub(crate) fn ensure_int_arith_helpers(&mut self) with Alloc {
        if self.helpers.int_arith_emitted { return; }
        self.ensure_foundational_helpers();
        self.helpers.int_arith_emitted = true;
        let (nat, ity, prop, d, z) = (self.base.nat_ty, self.base.int_ty, self.base.prop_ty, BinderInfo::Default, self.arena.nat_lit(0u64));
        let int2_ty = self.mk_arrow(ity, self.mk_arrow(ity, ity));
        let int2_prop = self.mk_arrow(ity, self.mk_arrow(ity, prop));
        let (fm1, _) = self.fresh_fvar(); let mot_i = self.mk_lam_fv(self.base.nm_t, d, ity, fm1, ity);
        let (fm2, _) = self.fresh_fvar(); let mot_p = self.mk_lam_fv(self.base.nm_t, d, ity, fm2, prop);

        // `_int_add`
        let nm_add = self.unit_child_name("_int_add");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar(); let (fn1, n1) = self.fresh_fvar(); let (fn2, n2) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar(); let (fn3, n3) = self.fresh_fvar(); let (fn4, n4) = self.fresh_fvar();
            let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fm,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn1, self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_add, m, n1))),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn2, self.mk_app2(self.base.int_sub_nat_nat, m, self.arena.app(self.base.nat_succ, n2))),
                    b));
            let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn3, self.mk_app2(self.base.int_sub_nat_nat, n3, self.arena.app(self.base.nat_succ, k))),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn4, self.arena.app(self.base.int_neg_succ, self.arena.app(self.base.nat_succ, self.mk_app2(self.base.nat_add, k, n4)))),
                    b));
            let val = self.mk_lam_fv(self.base.nm_a, d, ity, fa, self.mk_lam_fv(self.base.nm_b, d, ity, fb,
                self.mk_app4(self.base.int_rec_1, mot_i, br_pos, br_neg, a)));
            self.record_def(nm_add, Vec::new(), int2_ty, val, DefHints::Abbrev);
            let _ = self.def_ret_by_cic.insert(nm_add.index(), ity);
        }
        self.helpers.int_add_name = nm_add;
        self.helpers.int_add_def = self.arena.const_term(nm_add, &[]);

        // `_int_sub`: direct `Int.rec` + `ite` on `Nat.le` (reduces immediately under `n <= m`!)
        let nm_sub = self.unit_child_name("_int_sub");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar(); let (fn1, n1) = self.fresh_fvar(); let (fn2, n2) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar(); let (fn3, n3) = self.fresh_fvar(); let (fn4, n4) = self.fresh_fvar();
            let pos_pos = self.mk_app5(self.base.ite_1, ity,
                self.mk_app2(self.base.nat_le, n1, m), self.mk_app2(self.base.nat_dec_le, n1, m),
                self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_sub, m, n1)),
                self.arena.app(self.base.int_neg_succ, self.mk_app2(self.base.nat_sub, n1, self.arena.app(self.base.nat_succ, m))));
            let neg_neg = self.mk_app5(self.base.ite_1, ity,
                self.mk_app2(self.base.nat_le, k, n4), self.mk_app2(self.base.nat_dec_le, k, n4),
                self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_sub, n4, k)),
                self.arena.app(self.base.int_neg_succ, self.mk_app2(self.base.nat_sub, k, self.arena.app(self.base.nat_succ, n4))));
            let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fm,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn1, pos_pos),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn2, self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_add, m, self.arena.app(self.base.nat_succ, n2)))),
                    b));
            let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn3, self.arena.app(self.base.int_neg_succ, self.mk_app2(self.base.nat_add, k, n3))),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn4, neg_neg),
                    b));
            let val = self.mk_lam_fv(self.base.nm_a, d, ity, fa, self.mk_lam_fv(self.base.nm_b, d, ity, fb,
                self.mk_app4(self.base.int_rec_1, mot_i, br_pos, br_neg, a)));
            self.record_def(nm_sub, Vec::new(), int2_ty, val, DefHints::Abbrev);
            let _ = self.def_ret_by_cic.insert(nm_sub.index(), ity);
        }
        self.helpers.int_sub_name = nm_sub;
        self.helpers.int_sub_def = self.arena.const_term(nm_sub, &[]);

        // `_int_mul`
        let nm_mul = self.unit_child_name("_int_mul");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar(); let (fn1, n1) = self.fresh_fvar(); let (fn2, n2) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar(); let (fn3, n3) = self.fresh_fvar(); let (fn4, n4) = self.fresh_fvar();
            let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fm,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn1, self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_mul, m, n1))),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn2, self.arena.app(self.base.int_neg_of_nat, self.mk_app2(self.base.nat_mul, m, self.arena.app(self.base.nat_succ, n2)))),
                    b));
            let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk,
                self.mk_app4(self.base.int_rec_1, mot_i,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn3, self.arena.app(self.base.int_neg_of_nat, self.mk_app2(self.base.nat_mul, self.arena.app(self.base.nat_succ, k), n3))),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn4, self.arena.app(self.base.int_of_nat, self.mk_app2(self.base.nat_mul, self.arena.app(self.base.nat_succ, k), self.arena.app(self.base.nat_succ, n4)))),
                    b));
            let val = self.mk_lam_fv(self.base.nm_a, d, ity, fa, self.mk_lam_fv(self.base.nm_b, d, ity, fb,
                self.mk_app4(self.base.int_rec_1, mot_i, br_pos, br_neg, a)));
            self.record_def(nm_mul, Vec::new(), int2_ty, val, DefHints::Abbrev);
            let _ = self.def_ret_by_cic.insert(nm_mul.index(), ity);
        }
        self.helpers.int_mul_name = nm_mul;
        self.helpers.int_mul_def = self.arena.const_term(nm_mul, &[]);

        // `_int_le`
        let nm_le = self.unit_child_name("_int_le");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar(); let (fn1, n1) = self.fresh_fvar(); let (fn2, _) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar(); let (fn3, _) = self.fresh_fvar(); let (fn4, n4) = self.fresh_fvar();
            let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fm,
                self.mk_app4(self.base.int_rec_1, mot_p,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn1, self.mk_app2(self.base.nat_le, m, n1)),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn2, self.base.false_ty),
                    b));
            let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk,
                self.mk_app4(self.base.int_rec_1, mot_p,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn3, self.base.true_ty),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn4, self.mk_app2(self.base.nat_le, n4, k)),
                    b));
            let val = self.mk_lam_fv(self.base.nm_a, d, ity, fa, self.mk_lam_fv(self.base.nm_b, d, ity, fb,
                self.mk_app4(self.base.int_rec_1, mot_p, br_pos, br_neg, a)));
            self.record_def(nm_le, Vec::new(), int2_prop, val, DefHints::Abbrev);
            let _ = self.def_ret_by_cic.insert(nm_le.index(), prop);
        }
        self.helpers.int_le_name = nm_le;
        self.helpers.int_le_def = self.arena.const_term(nm_le, &[]);

        // `_int_lt`
        let nm_lt = self.unit_child_name("_int_lt");
        {
            let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
            let (fm, m) = self.fresh_fvar(); let (fn1, n1) = self.fresh_fvar(); let (fn2, _) = self.fresh_fvar();
            let (fk, k) = self.fresh_fvar(); let (fn3, _) = self.fresh_fvar(); let (fn4, n4) = self.fresh_fvar();
            let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fm,
                self.mk_app4(self.base.int_rec_1, mot_p,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn1, self.mk_app2(self.base.nat_lt, m, n1)),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn2, self.base.false_ty),
                    b));
            let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk,
                self.mk_app4(self.base.int_rec_1, mot_p,
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn3, self.base.true_ty),
                    self.mk_lam_fv(self.base.nm_y, d, nat, fn4, self.mk_app2(self.base.nat_lt, n4, k)),
                    b));
            let val = self.mk_lam_fv(self.base.nm_a, d, ity, fa, self.mk_lam_fv(self.base.nm_b, d, ity, fb,
                self.mk_app4(self.base.int_rec_1, mot_p, br_pos, br_neg, a)));
            self.record_def(nm_lt, Vec::new(), int2_prop, val, DefHints::Abbrev);
            let _ = self.def_ret_by_cic.insert(nm_lt.index(), prop);
        }
        self.helpers.int_lt_name = nm_lt;
        self.helpers.int_lt_def = self.arena.const_term(nm_lt, &[]);

        let _ = z;
        self.clear_red_caches();
    }

    fn match_ite_nat_max_args(&self, a1: TermId, a2: TermId, a3: TermId, a4: TermId) -> Option<(TermId, TermId)> {
        if let Option::Some((ch, ca0, ca1)) = self.unfold_app2(a1) {
            if ch == self.base.nat_le && ca0 == a4 && ca1 == a3 {
                if let Option::Some((dh, da0, da1)) = self.unfold_app2(a2) {
                    if dh == self.base.nat_dec_le && da0 == a4 && da1 == a3 {
                        return Option::Some((a4, a3));
                    }
                }
            }
        }
        Option::None
    }

    fn match_ite_nat_max(&self, t: TermId) -> Option<(TermId, TermId)> {
        if let Option::Some((ih, a0, a1, a2, a3, a4)) = self.unfold_app5(t) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ih) {
                if name == self.base.nm_ite && a0 == self.base.nat_ty {
                    return self.match_ite_nat_max_args(a1, a2, a3, a4);
                }
            }
        }
        Option::None
    }

    fn is_nat_max_body(&mut self, val: TermId) -> bool with Alloc {
        if let TermNode::Lam { dom: d0, body: b0, .. } = self.arena.term_node(val) {
            if d0 == self.base.nat_ty {
                if let TermNode::Lam { dom: d1, body: b1, .. } = self.arena.term_node(b0) {
                    if d1 == self.base.nat_ty {
                        if let Option::Some((a, b)) = self.match_ite_nat_max(b1) {
                            return a == self.arena.bvar(1u32) && b == self.arena.bvar(0u32);
                        }
                    }
                }
            }
        }
        false
    }

    fn is_nat_max_const(&self, name: NameId) -> bool {
        (self.helpers.helpers_emitted && name == self.helpers.nat_max_name)
            || self.nat_max_names.contains_key(&name.index())
    }

    fn match_nat_max(&self, t: TermId) -> Option<(TermId, TermId)> {
        if let Option::Some((h, a0, a1)) = self.unfold_app2(t) {
            if let TermNode::Const { name, .. } = self.arena.term_node(h) {
                if self.is_nat_max_const(name) {
                    return Option::Some((a0, a1));
                }
            }
        }
        self.match_ite_nat_max(t)
    }

    /// Emits a non-mutual `Type 0` inductive block (`Struct` or `Enum`) with exact Lean 4
    /// `RecursorVal` type and reduction rules, and registers it under `key_id`.
    pub(crate) fn emit_inductive_from_metas(
        &mut self,
        key_id: u32,
        ind_name: NameId,
        rec_name: NameId,
        param_binds: &[(NameId, FVarId, TermId)],
        ind_applied: TermId,
        is_struct: bool,
        any_rec: bool,
        ctor_metas: Vec<CtorMeta>,
    ) with Alloc {
        let num_params = u32::truncate(param_binds.len());
        let type0 = self.base.type0_ty;
        let mut ind_ty = type0;
        let mut pi = param_binds.len();
        while pi > 0usize decreases pi {
            pi -= 1usize;
            ind_ty = self.mk_forall_fv(param_binds[pi].0, BinderInfo::Default, type0, param_binds[pi].1, ind_ty);
        }

        let mut spec_ctors = Vec::<SpecCtor>::with_capacity(ctor_metas.len());
        let mut ctor_names = Vec::<NameId>::with_capacity(ctor_metas.len());
        for ci in 0usize..ctor_metas.len() {
            let cm = &ctor_metas[ci];
            let mut cty = ind_applied;
            let mut fi = cm.fields.len();
            while fi > 0usize decreases fi {
                fi -= 1usize;
                let (fv_f, _) = self.fresh_fvar();
                cty = self.mk_forall_fv(cm.fields[fi].name, BinderInfo::Default, cm.fields[fi].ty, fv_f, cty);
            }
            let mut pj = param_binds.len();
            while pj > 0usize decreases pj {
                pj -= 1usize;
                cty = self.mk_forall_fv(param_binds[pj].0, BinderInfo::Default, type0, param_binds[pj].1, cty);
            }
            ctor_names.push(cm.cic_name);
            spec_ctors.push(SpecCtor {
                name: cm.cic_name,
                level_params: Vec::new(),
                ty: cty,
                induct: ind_name,
                cidx: cm.cidx,
                num_params,
                num_fields: u32::truncate(cm.fields.len()),
            });
        }

        let u_nm = self.base.nm_u;
        let u_lvl = self.arena.level_param(u_nm);
        let sort_u = self.arena.sort(u_lvl);
        let rec_const_u = self.arena.const_term(rec_name, &[u_lvl]);

        let (fv_m, m_t) = self.fresh_fvar();
        let (fv_t, t_t) = self.fresh_fvar();
        let motive_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, ind_applied, fv_t, sort_u);

        let mut minor_binds = Vec::<(FVarId, TermId, TermId)>::with_capacity(ctor_metas.len());
        for ci in 0usize..ctor_metas.len() {
            let cm = &ctor_metas[ci];
            let nfields = cm.fields.len();
            let mut f_fvs = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(nfields);
            let mut f_terms = Vec::<TermId>::with_capacity(nfields);
            let mut ih_fvs = Vec::<(FVarId, TermId)>::new();
            for fi in 0usize..nfields {
                let (fv, ft) = self.fresh_fvar();
                f_fvs.push((cm.fields[fi].name, fv, ft, cm.fields[fi].ty));
                f_terms.push(ft);
            }
            for fi in 0usize..nfields {
                if cm.fields[fi].is_rec {
                    let (fv_ih, _) = self.fresh_fvar();
                    let ih_ty = self.arena.app(m_t, f_terms[fi]);
                    ih_fvs.push((fv_ih, ih_ty));
                }
            }
            let mut ctor_val = self.arena.const_term(cm.cic_name, &[]);
            for pk in 0usize..param_binds.len() {
                ctor_val = self.arena.app(ctor_val, param_binds[pk].2);
            }
            ctor_val = self.mk_app_n(ctor_val, f_terms.as_slice());
            let mut mty = self.arena.app(m_t, ctor_val);
            let mut ih_i = ih_fvs.len();
            while ih_i > 0usize decreases ih_i {
                ih_i -= 1usize;
                mty = self.mk_forall_fv(self.base.nm_ih, BinderInfo::Default, ih_fvs[ih_i].1, ih_fvs[ih_i].0, mty);
            }
            let mut f_i = f_fvs.len();
            while f_i > 0usize decreases f_i {
                f_i -= 1usize;
                mty = self.mk_forall_fv(f_fvs[f_i].0, BinderInfo::Default, f_fvs[f_i].3, f_fvs[f_i].1, mty);
            }
            let (fv_mn, mn_t) = self.fresh_fvar();
            minor_binds.push((fv_mn, mn_t, mty));
        }

        let mut rec_ty = self.arena.app(m_t, t_t);
        rec_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, ind_applied, fv_t, rec_ty);
        let mut mi = minor_binds.len();
        while mi > 0usize decreases mi {
            mi -= 1usize;
            rec_ty = self.mk_forall_fv(self.base.nm_minor, BinderInfo::Default, minor_binds[mi].2, minor_binds[mi].0, rec_ty);
        }
        rec_ty = self.mk_forall_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, rec_ty);
        let mut pk = param_binds.len();
        while pk > 0usize decreases pk {
            pk -= 1usize;
            rec_ty = self.mk_forall_fv(param_binds[pk].0, BinderInfo::Default, type0, param_binds[pk].1, rec_ty);
        }

        let mut rec_prefix = rec_const_u;
        for pk2 in 0usize..param_binds.len() {
            rec_prefix = self.arena.app(rec_prefix, param_binds[pk2].2);
        }
        rec_prefix = self.arena.app(rec_prefix, m_t);
        for mi2 in 0usize..minor_binds.len() {
            rec_prefix = self.arena.app(rec_prefix, minor_binds[mi2].1);
        }

        let mut spec_rules = Vec::<SpecRecRule>::with_capacity(ctor_metas.len());
        for ci in 0usize..ctor_metas.len() {
            let cm = &ctor_metas[ci];
            let nfields = cm.fields.len();
            let mut f_fvs = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(nfields);
            let mut rhs_body = minor_binds[ci].1;
            for fi in 0usize..nfields {
                let (fv, ft) = self.fresh_fvar();
                f_fvs.push((cm.fields[fi].name, fv, ft, cm.fields[fi].ty));
                rhs_body = self.arena.app(rhs_body, ft);
            }
            for fi in 0usize..nfields {
                if cm.fields[fi].is_rec {
                    let rec_call = self.arena.app(rec_prefix, f_fvs[fi].2);
                    rhs_body = self.arena.app(rhs_body, rec_call);
                }
            }
            let mut rhs = rhs_body;
            let mut f_i = f_fvs.len();
            while f_i > 0usize decreases f_i {
                f_i -= 1usize;
                rhs = self.mk_lam_fv(f_fvs[f_i].0, BinderInfo::Default, f_fvs[f_i].3, f_fvs[f_i].1, rhs);
            }
            let mut mj = minor_binds.len();
            while mj > 0usize decreases mj {
                mj -= 1usize;
                rhs = self.mk_lam_fv(self.base.nm_minor, BinderInfo::Default, minor_binds[mj].2, minor_binds[mj].0, rhs);
            }
            rhs = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, motive_ty, fv_m, rhs);
            let mut pj = param_binds.len();
            while pj > 0usize decreases pj {
                pj -= 1usize;
                rhs = self.mk_lam_fv(param_binds[pj].0, BinderInfo::Default, type0, param_binds[pj].1, rhs);
            }
            spec_rules.push(SpecRecRule {
                ctor: cm.cic_name,
                nfields: u32::truncate(nfields),
                rhs,
            });
            self.push_rec_rule(RecRuleEval {
                rec_name,
                ctor_name: cm.cic_name,
                num_params,
                num_minors: u32::truncate(ctor_metas.len()),
                nfields: u32::truncate(nfields),
                rhs,
            });
        }

        let mut all_t = Vec::<NameId>::with_capacity(1usize);
        all_t.push(ind_name);
        let mut all_r = Vec::<NameId>::with_capacity(1usize);
        all_r.push(ind_name);
        let mut rec_lps = Vec::<NameId>::with_capacity(1usize);
        rec_lps.push(u_nm);

        let mut types_v = Vec::<SpecInductType>::with_capacity(1usize);
        types_v.push(SpecInductType {
            name: ind_name,
            level_params: Vec::new(),
            ty: ind_ty,
            num_params,
            num_indices: 0u32,
            all: all_t,
            ctors: ctor_names,
            num_nested: 0u32,
            is_rec: any_rec,
            is_reflexive: false,
        });
        let mut recs_v = Vec::<SpecRec>::with_capacity(1usize);
        recs_v.push(SpecRec {
            name: rec_name,
            level_params: rec_lps,
            ty: rec_ty,
            all: all_r,
            num_params,
            num_indices: 0u32,
            num_motives: 1u32,
            num_minors: u32::truncate(ctor_metas.len()),
            rules: spec_rules,
            k: false,
        });

        self.decls.push(SpecDecl::InductiveBlock {
            primary_name: ind_name,
            types: types_v,
            ctors: spec_ctors,
            recs: recs_v,
        });
        let _ = self.emitted_names.insert(ind_name.index(), true);
        self.report.inductives_emitted += 1usize;
        let mat = self.arena.names().materialize(ind_name);
        self.report.decl_names.push(mat);

        for ci in 0usize..ctor_metas.len() {
            let _ = self.ctor_to_induct.insert(ctor_metas[ci].cic_name.index(), key_id);
        }
        let _ = self.inducts.insert(key_id, InductMeta {
            cic_name: ind_name,
            rec_name,
            num_params,
            is_struct,
            is_rec: any_rec,
            ctors: ctor_metas,
        });
        let _ = self.induct_by_cic_name.insert(ind_name.index(), key_id);
    }

    // ---- Nested and mutual inductive blocks ---------------------------------------------------------

    /// Whether `t` names one of `names`. Past `limit` the answer is yes, the stricter one.
    fn mentions_consts(&self, t: TermId, names: &[NameId], limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 { return true; }
        let next = limit - 1u32;
        match self.arena.term_node(t) {
            TermNode::Const { name, .. } => {
                for i in 0usize..names.len() { if names[i] == name { return true; } }
                false
            }
            TermNode::App { fun, arg } => self.mentions_consts(fun, names, next) || self.mentions_consts(arg, names, next),
            TermNode::ForallE { dom, body, .. } => self.mentions_consts(dom, names, next) || self.mentions_consts(body, names, next),
            TermNode::Lam { dom, body, .. } => self.mentions_consts(dom, names, next) || self.mentions_consts(body, names, next),
            _ => false,
        }
    }

    /// Whether a field mentions `ind_name` without being that type: a nested or reflexive occurrence.
    pub(crate) fn has_nested_field(&self, ind_name: NameId, ctors: &[CtorMeta]) -> bool with Alloc {
        let mut own = Vec::<NameId>::with_capacity(1usize);
        own.push(ind_name);
        for ci in 0usize..ctors.len() {
            for fi in 0usize..ctors[ci].fields.len() {
                if !ctors[ci].fields[fi].is_rec && self.mentions_consts(ctors[ci].fields[fi].ty, own.as_slice(), 64u32) { return true; }
            }
        }
        false
    }

    /// The constructors of `applied = J ds`, for an inductive `J` this unit can nest through.
    fn nest_ctors(&mut self, applied: TermId, out: &mut Vec<NestCtor>) -> bool with Alloc + div {
        let (head, args) = self.unfold_app_head(applied);
        let (j, levels) = match self.arena.term_node(head) {
            TermNode::Const { name, levels } => (name, levels),
            _ => return false,
        };
        let mut lv = Vec::<LevelId>::new();
        {
            let sl = self.arena.level_slice(levels);
            for i in 0usize..sl.len() { lv.push(sl[i]); }
        }
        if head == self.base.list_0 {
            if args.len() != 1usize { return false; }
            let nil = self.arena.const_term(self.base.nm_list_nil, lv.as_slice());
            let cons = self.arena.const_term(self.base.nm_list_cons, lv.as_slice());
            out.push(NestCtor { name: self.base.nm_list_nil, head: self.arena.app(nil, args[0usize]), owner: 0usize, fields: Vec::new() });
            let mut fs = Vec::<NestField>::with_capacity(2usize);
            fs.push(NestField { ty: args[0usize], target: NOT_REC, depth: 0usize });
            fs.push(NestField { ty: applied, target: NOT_REC, depth: 0usize });
            out.push(NestCtor { name: self.base.nm_list_cons, head: self.arena.app(cons, args[0usize]), owner: 0usize, fields: fs });
            return true;
        }
        let mut found = Vec::<(NameId, TermId, u32)>::new();
        let mut known = false;
        for d in 0usize..self.decls.len() {
            if let SpecDecl::InductiveBlock { primary_name: _, types, ctors, recs: _ } = &self.decls[d] {
                for t in 0usize..types.len() { if types[t].name == j { known = true; } }
                for c in 0usize..ctors.len() {
                    if ctors[c].induct == j { found.push((ctors[c].name, ctors[c].ty, ctors[c].num_fields)); }
                }
            }
        }
        if !known { return false; }
        for c in 0usize..found.len() {
            let mut cur = found[c].1;
            for p in 0usize..args.len() {
                match self.arena.term_node(cur) {
                    TermNode::ForallE { body, .. } => {
                        cur = match instantiate1(&mut self.arena, body, args[p]) { Result::Ok(x) => x, Result::Err(_) => return false };
                    }
                    _ => return false,
                }
            }
            let nf = found[c].2 as usize;
            let mut fs = Vec::<NestField>::with_capacity(nf);
            for _ in 0usize..nf {
                match self.arena.term_node(cur) {
                    TermNode::ForallE { dom, body, .. } => {
                        fs.push(NestField { ty: dom, target: NOT_REC, depth: 0usize });
                        let (_, x) = self.fresh_fvar();
                        cur = match instantiate1(&mut self.arena, body, x) { Result::Ok(y) => y, Result::Err(_) => return false };
                    }
                    _ => return false,
                }
            }
            let chead = self.arena.const_term(found[c].0, lv.as_slice());
            let applied_head = self.mk_app_n(chead, args.as_slice());
            out.push(NestCtor { name: found[c].0, head: applied_head, owner: 0usize, fields: fs });
        }
        true
    }

    /// The type of the expanded block that the field type `ty` ends in, and the binders before it,
    /// adding the auxiliary type of a new nested occurrence `J ds` to `types`. `Err` is an
    /// occurrence Lean refuses.
    fn nest_field(&mut self, ty: TermId, names: &[NameId], types: &mut Vec<TermId>, limit: u32) -> Result<(usize, usize), SpecElabErr> with Alloc
        decreases limit
    {
        if !self.mentions_consts(ty, names, 64u32) { return Result::Ok((NOT_REC, 0usize)); }
        if limit == 0u32 { return Result::Err(SpecElabErr::UnsupportedType(String::from_str("type recursion limit"))); }
        if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(ty) {
            if self.mentions_consts(dom, names, 64u32) {
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("non-positive occurrence of a recursive type")));
            }
            let (target, depth) = self.nest_field(body, names, types, limit - 1u32)?;
            return Result::Ok((target, depth + 1usize));
        }
        for i in 0usize..types.len() { if types[i] == ty { return Result::Ok((i, 0usize)); } }
        let (head, args) = self.unfold_app_head(ty);
        let of_block = match self.arena.term_node(head) {
            TermNode::Const { name, .. } => {
                let mut r = false;
                for i in 0usize..names.len() { if names[i] == name { r = true; } }
                r
            }
            _ => true,
        };
        let mut nested = false;
        for i in 0usize..args.len() { if self.mentions_consts(args[i], names, 64u32) { nested = true; } }
        if of_block || !nested {
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("non-uniform or non-positive occurrence of a recursive type")));
        }
        if types.len() >= 256usize {
            return Result::Err(SpecElabErr::UnsupportedType(String::from_str("nested type expansion limit")));
        }
        types.push(ty);
        Result::Ok((types.len() - 1usize, 0usize))
    }

    /// `forall xs, head (f xs)`, or `fun xs => ..`, over the first `depth` binders `xs` of `ty`.
    fn nest_under(&mut self, ty: TermId, depth: usize, head: TermId, f: TermId, lambda: bool) -> TermId with Alloc {
        let mut binds = Vec::<(FVarId, TermId, TermId)>::with_capacity(depth);
        let mut cur = ty;
        let mut arg = f;
        for _ in 0usize..depth {
            if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(cur) {
                let (fv, x) = self.fresh_fvar();
                binds.push((fv, x, dom));
                arg = self.arena.app(arg, x);
                cur = match instantiate1(&mut self.arena, body, x) { Result::Ok(t) => t, Result::Err(_) => body };
            }
        }
        let body = self.arena.app(head, arg);
        self.close_binds(binds.as_slice(), self.base.nm_x, BinderInfo::Default, body, lambda)
    }

    /// Closes `body` over `binds` (`(fvar, _, type)`, outermost first) with `fun` or `forall`.
    fn close_binds(&mut self, binds: &[(FVarId, TermId, TermId)], nm: NameId, bi: BinderInfo, body: TermId, lambda: bool) -> TermId with Alloc {
        let mut r = body;
        let mut i = binds.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            r = if lambda {
                self.mk_lam_fv(nm, bi, binds[i].2, binds[i].0, r)
            } else {
                self.mk_forall_fv(nm, bi, binds[i].2, binds[i].0, r)
            };
        }
        r
    }

    /// Emits `members` (several when the types are mutual) with the recursors Lean derives once
    /// nested occurrences are eliminated: one motive per type of the expanded block, `I.rec` per
    /// member and `I_0.rec_1 ..` per auxiliary type. Each member also gets `I.rec'`, shaped like the
    /// recursor of a plainly recursive type, which is what matches and projections apply.
    pub(crate) fn emit_nested_block(
        &mut self,
        param_binds: &[(NameId, FVarId, TermId)],
        mut members: Vec<BlockMember>,
    ) -> Result<(), SpecElabErr> with Alloc + div {
        let nmem = members.len();
        let num_params = u32::truncate(param_binds.len());
        let type0 = self.base.type0_ty;
        let mut names = Vec::<NameId>::with_capacity(nmem);
        let mut types = Vec::<TermId>::with_capacity(nmem);
        for i in 0usize..nmem {
            names.push(members[i].ind_name);
            types.push(members[i].applied);
        }

        // Expand the block: types queue up in the order their occurrences are met.
        let mut ctors = Vec::<NestCtor>::new();
        let mut done: usize = 0usize;
        while done < types.len()
            decreases 256usize - done
        {
            if done >= 256usize { break; }
            let mut raw = Vec::<NestCtor>::new();
            if done < nmem {
                for ci in 0usize..members[done].ctors.len() {
                    let cname = members[done].ctors[ci].cic_name;
                    let mut head = self.arena.const_term(cname, &[]);
                    for p in 0usize..param_binds.len() { head = self.arena.app(head, param_binds[p].2); }
                    let mut fs = Vec::<NestField>::new();
                    for fi in 0usize..members[done].ctors[ci].fields.len() {
                        fs.push(NestField { ty: members[done].ctors[ci].fields[fi].ty, target: NOT_REC, depth: 0usize });
                    }
                    raw.push(NestCtor { name: cname, head, owner: done, fields: fs });
                }
            } else if !self.nest_ctors(types[done], &mut raw) {
                return Result::Err(SpecElabErr::UnsupportedType(String::from_str("recursive type nested in a type that cannot carry it")));
            }
            for ci in 0usize..raw.len() {
                let mut fs = Vec::<NestField>::with_capacity(raw[ci].fields.len());
                for fi in 0usize..raw[ci].fields.len() {
                    let fty = raw[ci].fields[fi].ty;
                    let (target, depth) = self.nest_field(fty, names.as_slice(), &mut types, 32u32)?;
                    fs.push(NestField { ty: fty, target, depth });
                }
                ctors.push(NestCtor { name: raw[ci].name, head: raw[ci].head, owner: done, fields: fs });
            }
            done += 1usize;
        }
        let ntypes = types.len();
        let mut any_rec = false;
        let mut any_refl = false;
        for c in 0usize..ctors.len() {
            for fi in 0usize..ctors[c].fields.len() {
                if ctors[c].fields[fi].target != NOT_REC {
                    any_rec = true;
                    if ctors[c].fields[fi].depth > 0usize { any_refl = true; }
                }
            }
        }

        let u_nm = self.base.nm_u;
        let u_lvl = self.arena.level_param(u_nm);
        let sort_u = self.arena.sort(u_lvl);

        let mut params = Vec::<(FVarId, TermId, TermId)>::with_capacity(param_binds.len());
        for p in 0usize..param_binds.len() { params.push((param_binds[p].1, param_binds[p].2, type0)); }
        let mut motives = Vec::<(FVarId, TermId, TermId)>::with_capacity(ntypes);
        for e in 0usize..ntypes {
            let (fv_t, t_t) = self.fresh_fvar();
            let mty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, types[e], fv_t, sort_u);
            let (fv_m, m_t) = self.fresh_fvar();
            motives.push((fv_m, m_t, mty));
        }
        let mut minors = Vec::<(FVarId, TermId, TermId)>::with_capacity(ctors.len());
        for c in 0usize..ctors.len() {
            let mut fields = Vec::<(FVarId, TermId, TermId)>::new();
            let mut ctor_val = ctors[c].head;
            for fi in 0usize..ctors[c].fields.len() {
                let (fv, ft) = self.fresh_fvar();
                fields.push((fv, ft, ctors[c].fields[fi].ty));
                ctor_val = self.arena.app(ctor_val, ft);
            }
            let mut ihs = Vec::<(FVarId, TermId, TermId)>::new();
            for fi in 0usize..ctors[c].fields.len() {
                let target = ctors[c].fields[fi].target;
                if target != NOT_REC {
                    let ih = self.nest_under(ctors[c].fields[fi].ty, ctors[c].fields[fi].depth, motives[target].1, fields[fi].1, false);
                    let (fv, ft) = self.fresh_fvar();
                    ihs.push((fv, ft, ih));
                }
            }
            let mut mty = self.arena.app(motives[ctors[c].owner].1, ctor_val);
            mty = self.close_binds(ihs.as_slice(), self.base.nm_ih, BinderInfo::Default, mty, false);
            mty = self.close_binds(fields.as_slice(), self.base.nm_x, BinderInfo::Default, mty, false);
            let (fv_mn, mn_t) = self.fresh_fvar();
            minors.push((fv_mn, mn_t, mty));
        }

        let mut rec_names = Vec::<NameId>::with_capacity(ntypes);
        for e in 0usize..ntypes {
            if e < nmem {
                rec_names.push(self.arena.name_str(names[e], "rec"));
            } else {
                let mut seg = String::from_str("rec_");
                push_dec(&mut seg, (e - nmem + 1usize) as u64);
                rec_names.push(self.arena.name_str(names[0usize], seg.as_str()));
            }
        }
        let mut rec_apps = Vec::<TermId>::with_capacity(ntypes);
        for e in 0usize..ntypes {
            let mut app = self.arena.const_term(rec_names[e], &[u_lvl]);
            for p in 0usize..params.len() { app = self.arena.app(app, params[p].1); }
            for m in 0usize..motives.len() { app = self.arena.app(app, motives[m].1); }
            for m in 0usize..minors.len() { app = self.arena.app(app, minors[m].1); }
            rec_apps.push(app);
        }

        let mut recs = Vec::<SpecRec>::with_capacity(ntypes);
        for e in 0usize..ntypes {
            let (fv_t, t_t) = self.fresh_fvar();
            let mut rec_ty = self.arena.app(motives[e].1, t_t);
            rec_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, types[e], fv_t, rec_ty);
            rec_ty = self.close_binds(minors.as_slice(), self.base.nm_minor, BinderInfo::Default, rec_ty, false);
            rec_ty = self.close_binds(motives.as_slice(), self.base.nm_motive, BinderInfo::Implicit, rec_ty, false);
            rec_ty = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, rec_ty, false);
            let mut rules = Vec::<SpecRecRule>::new();
            for c in 0usize..ctors.len() {
                if ctors[c].owner != e { continue; }
                let mut fields = Vec::<(FVarId, TermId, TermId)>::new();
                let mut rhs = minors[c].1;
                for fi in 0usize..ctors[c].fields.len() {
                    let (fv, ft) = self.fresh_fvar();
                    fields.push((fv, ft, ctors[c].fields[fi].ty));
                    rhs = self.arena.app(rhs, ft);
                }
                for fi in 0usize..ctors[c].fields.len() {
                    let target = ctors[c].fields[fi].target;
                    if target != NOT_REC {
                        let ih = self.nest_under(ctors[c].fields[fi].ty, ctors[c].fields[fi].depth, rec_apps[target], fields[fi].1, true);
                        rhs = self.arena.app(rhs, ih);
                    }
                }
                rhs = self.close_binds(fields.as_slice(), self.base.nm_x, BinderInfo::Default, rhs, true);
                rhs = self.close_binds(minors.as_slice(), self.base.nm_minor, BinderInfo::Default, rhs, true);
                rhs = self.close_binds(motives.as_slice(), self.base.nm_motive, BinderInfo::Implicit, rhs, true);
                rhs = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, rhs, true);
                rules.push(SpecRecRule { ctor: ctors[c].name, nfields: u32::truncate(ctors[c].fields.len()), rhs });
            }
            let mut lps = Vec::<NameId>::with_capacity(1usize);
            lps.push(u_nm);
            recs.push(SpecRec {
                name: rec_names[e], level_params: lps, ty: rec_ty, all: copy_names(names.as_slice()),
                num_params, num_indices: 0u32, num_motives: u32::truncate(ntypes),
                num_minors: u32::truncate(ctors.len()), rules, k: false,
            });
        }

        let mut spec_types = Vec::<SpecInductType>::with_capacity(nmem);
        let mut spec_ctors = Vec::<SpecCtor>::new();
        for i in 0usize..nmem {
            let ind_ty = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, type0, false);
            let mut ctor_names = Vec::<NameId>::new();
            for ci in 0usize..members[i].ctors.len() {
                let mut cty = members[i].applied;
                let mut fi = members[i].ctors[ci].fields.len();
                while fi > 0usize
                    decreases fi
                {
                    fi -= 1usize;
                    let (fv_f, _) = self.fresh_fvar();
                    cty = self.mk_forall_fv(members[i].ctors[ci].fields[fi].name, BinderInfo::Default, members[i].ctors[ci].fields[fi].ty, fv_f, cty);
                }
                cty = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, cty, false);
                ctor_names.push(members[i].ctors[ci].cic_name);
                spec_ctors.push(SpecCtor {
                    name: members[i].ctors[ci].cic_name, level_params: Vec::new(), ty: cty, induct: names[i],
                    cidx: members[i].ctors[ci].cidx, num_params, num_fields: u32::truncate(members[i].ctors[ci].fields.len()),
                });
            }
            spec_types.push(SpecInductType {
                name: names[i], level_params: Vec::new(), ty: ind_ty, num_params, num_indices: 0u32,
                all: copy_names(names.as_slice()), ctors: ctor_names, num_nested: u32::truncate(ntypes - nmem),
                is_rec: any_rec, is_reflexive: any_refl,
            });
        }
        self.decls.push(SpecDecl::InductiveBlock { primary_name: names[0usize], types: spec_types, ctors: spec_ctors, recs });
        for i in 0usize..nmem {
            let _ = self.emitted_names.insert(names[i].index(), true);
            self.report.inductives_emitted += 1usize;
            let mat = self.arena.names().materialize(names[i]);
            self.report.decl_names.push(mat);
        }

        // `I.rec'`: the other motives are `PUnit`, the other minors return `PUnit.unit`.
        let nm_punit = self.arena.intern_name(&Name::str1("PUnit"));
        let nm_punit_unit = self.arena.intern_name(&Name::str2("PUnit", "unit"));
        let punit = self.arena.const_term(nm_punit, &[u_lvl]);
        let punit_unit = self.arena.const_term(nm_punit_unit, &[u_lvl]);
        while let Option::Some(m) = members.pop() {
            let i = members.len();
            let BlockMember { key_id, ind_name, applied, is_struct, ctors: metas } = m;
            let wrap_nm = self.arena.name_str(ind_name, "rec'");
            let (fv_t, t_t) = self.fresh_fvar();
            let w_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, applied, fv_t, sort_u);
            let (fv_w, w) = self.fresh_fvar();
            let mut motive_args = Vec::<TermId>::with_capacity(ntypes);
            for e in 0usize..ntypes {
                if e == i {
                    motive_args.push(w);
                } else {
                    let (fv_x, _) = self.fresh_fvar();
                    motive_args.push(self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, types[e], fv_x, punit));
                }
            }
            let mut own = Vec::<(FVarId, TermId, TermId)>::new();
            let mut minor_args = Vec::<TermId>::with_capacity(ctors.len());
            for c in 0usize..ctors.len() {
                let mine = ctors[c].owner == i;
                let mut fields = Vec::<(FVarId, TermId, TermId)>::new();
                let mut ctor_val = ctors[c].head;
                for fi in 0usize..ctors[c].fields.len() {
                    let (fv, ft) = self.fresh_fvar();
                    fields.push((fv, ft, ctors[c].fields[fi].ty));
                    ctor_val = self.arena.app(ctor_val, ft);
                }
                let mut ihs = Vec::<(FVarId, TermId, TermId)>::new();
                let mut kept = Vec::<(FVarId, TermId, TermId)>::new();
                for fi in 0usize..ctors[c].fields.len() {
                    let target = ctors[c].fields[fi].target;
                    if target == NOT_REC { continue; }
                    let ih = self.nest_under(ctors[c].fields[fi].ty, ctors[c].fields[fi].depth, motive_args[target], fields[fi].1, false);
                    let (fv, ft) = self.fresh_fvar();
                    ihs.push((fv, ft, ih));
                    if mine && target == i && ctors[c].fields[fi].depth == 0usize { kept.push((fv, ft, ih)); }
                }
                let mut body = punit_unit;
                if mine {
                    let mut mty = self.arena.app(w, ctor_val);
                    mty = self.close_binds(kept.as_slice(), self.base.nm_ih, BinderInfo::Default, mty, false);
                    mty = self.close_binds(fields.as_slice(), self.base.nm_x, BinderInfo::Default, mty, false);
                    let (fv_mn, mn_t) = self.fresh_fvar();
                    own.push((fv_mn, mn_t, mty));
                    body = mn_t;
                    for fi in 0usize..fields.len() { body = self.arena.app(body, fields[fi].1); }
                    for k in 0usize..kept.len() { body = self.arena.app(body, kept[k].1); }
                }
                body = self.close_binds(ihs.as_slice(), self.base.nm_ih, BinderInfo::Default, body, true);
                body = self.close_binds(fields.as_slice(), self.base.nm_x, BinderInfo::Default, body, true);
                minor_args.push(body);
            }

            let mut wrap_ty = self.arena.app(w, t_t);
            wrap_ty = self.mk_forall_fv(self.base.nm_t, BinderInfo::Default, applied, fv_t, wrap_ty);
            wrap_ty = self.close_binds(own.as_slice(), self.base.nm_minor, BinderInfo::Default, wrap_ty, false);
            wrap_ty = self.mk_forall_fv(self.base.nm_motive, BinderInfo::Implicit, w_ty, fv_w, wrap_ty);
            wrap_ty = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, wrap_ty, false);

            let mut val = self.arena.const_term(rec_names[i], &[u_lvl]);
            for p in 0usize..params.len() { val = self.arena.app(val, params[p].1); }
            val = self.mk_app_n(val, motive_args.as_slice());
            val = self.mk_app_n(val, minor_args.as_slice());
            val = self.arena.app(val, t_t);
            val = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, applied, fv_t, val);
            val = self.close_binds(own.as_slice(), self.base.nm_minor, BinderInfo::Default, val, true);
            val = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, w_ty, fv_w, val);
            val = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, val, true);
            let mut wlps = Vec::<NameId>::with_capacity(1usize);
            wlps.push(u_nm);
            self.record_def(wrap_nm, wlps, wrap_ty, val, DefHints::Regular(1u32));

            // The elaborator reduces `I.rec'` by these rules, as it does a recursor.
            let mut wrap_app = self.arena.const_term(wrap_nm, &[u_lvl]);
            for p in 0usize..params.len() { wrap_app = self.arena.app(wrap_app, params[p].1); }
            wrap_app = self.arena.app(wrap_app, w);
            for k in 0usize..own.len() { wrap_app = self.arena.app(wrap_app, own[k].1); }
            let mut k: usize = 0usize;
            for c in 0usize..ctors.len() {
                if ctors[c].owner != i { continue; }
                let mut fields = Vec::<(FVarId, TermId, TermId)>::new();
                let mut rhs = own[k].1;
                for fi in 0usize..ctors[c].fields.len() {
                    let (fv, ft) = self.fresh_fvar();
                    fields.push((fv, ft, ctors[c].fields[fi].ty));
                    rhs = self.arena.app(rhs, ft);
                }
                for fi in 0usize..ctors[c].fields.len() {
                    if ctors[c].fields[fi].target == i && ctors[c].fields[fi].depth == 0usize {
                        let call = self.arena.app(wrap_app, fields[fi].1);
                        rhs = self.arena.app(rhs, call);
                    }
                }
                rhs = self.close_binds(fields.as_slice(), self.base.nm_x, BinderInfo::Default, rhs, true);
                rhs = self.close_binds(own.as_slice(), self.base.nm_minor, BinderInfo::Default, rhs, true);
                rhs = self.mk_lam_fv(self.base.nm_motive, BinderInfo::Implicit, w_ty, fv_w, rhs);
                rhs = self.close_binds(params.as_slice(), self.base.nm_a, BinderInfo::Default, rhs, true);
                self.push_rec_rule(RecRuleEval {
                    rec_name: wrap_nm, ctor_name: ctors[c].name, num_params,
                    num_minors: u32::truncate(own.len()), nfields: u32::truncate(ctors[c].fields.len()), rhs,
                });
                k += 1usize;
            }

            for ci in 0usize..metas.len() {
                let _ = self.ctor_to_induct.insert(metas[ci].cic_name.index(), key_id);
            }
            let _ = self.inducts.insert(key_id, InductMeta {
                cic_name: ind_name, rec_name: wrap_nm, num_params, is_struct, is_rec: true, ctors: metas,
            });
            let _ = self.induct_by_cic_name.insert(ind_name.index(), key_id);
        }
        Result::Ok(())
    }

    /// Builds a genuine proof of `Nat.le (_nat_max x y) z` from `hx : Nat.le x z` and `hy : Nat.le y z`.
    fn prove_max_le_bound(&mut self, x: TermId, y: TermId, z: TermId, hx: TermId, hy: TermId) -> TermId with Alloc {
        let nat = self.base.nat_ty;
        let c_xy = self.mk_app2(self.base.nat_le, x, y);
        let d_xy = self.mk_app2(self.base.nat_dec_le, x, y);
        let ite_xy = self.mk_app5(self.base.ite_1, nat, c_xy, d_xy, y, x);
        let max_xy = self.mk_app2(self.helpers.nat_max_def, x, y);
        let goal = self.mk_app2(self.base.nat_le, max_xy, z);
        let (ft, t) = self.fresh_fvar();
        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft, self.mk_app2(self.base.nat_le, t, z));
        let (fh, h) = self.fresh_fvar();
        let eq_l = self.mk_eq_symm(nat, ite_xy, y, self.mk_app6(self.base.ite_eq_left_1, c_xy, d_xy, h, nat, y, x));
        let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, c_xy, fh,
            self.mk_eq_ndrec(nat, y, mot, hy, ite_xy, eq_l));
        let not_c = self.arena.app(self.base.not_c, c_xy);
        let (fnh, nh) = self.fresh_fvar();
        let eq_r = self.mk_eq_symm(nat, ite_xy, x, self.mk_app6(self.base.ite_eq_right_1, c_xy, d_xy, nh, nat, y, x));
        let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fnh,
            self.mk_eq_ndrec(nat, x, mot, hx, ite_xy, eq_r));
        self.mk_app5(self.base.decidable_by_cases_0, c_xy, goal, d_xy, br_t, br_f)
    }

    /// Attempts to infer the CIC type of an already-lowered term given variable bindings.
    pub(crate) fn infer_cic_ty(&mut self, t: TermId, vars: &[VarBind]) -> TermId with Alloc {
        match self.arena.term_node(t) {
            TermNode::NatLit(_) => self.base.nat_ty,
            TermNode::StrLit(_) => self.base.string_ty,
            TermNode::Sort(_) => self.base.type0_ty,
            TermNode::FVar(fv) => {
                for i in 0usize..vars.len() {
                    if vars[i].fvar == fv {
                        return vars[i].ty;
                    }
                }
                self.base.nat_ty
            }
            TermNode::Const { name, .. } => {
                if name == self.base.nm_bool_true || name == self.base.nm_bool_false {
                    self.base.bool_ty
                } else if name == self.base.nm_nat_zero {
                    self.base.nat_ty
                } else if name == self.base.nm_true || name == self.base.nm_false {
                    self.base.prop_ty
                } else if let Option::Some(rt) = self.def_ret_by_cic.get(&name.index()) {
                    *rt
                } else if let Option::Some(ik) = self.find_induct_item_by_ctor_name(name) {
                    match self.inducts.get(&ik) {
                        Option::Some(im) => self.arena.const_term(im.cic_name, &[]),
                        Option::None => self.base.nat_ty,
                    }
                } else {
                    self.base.nat_ty
                }
            }
            TermNode::App { .. } => {
                let (head, args) = self.unfold_app_head(t);
                match self.arena.term_node(head) {
                    TermNode::Const { name, .. } => {
                        if name == self.base.nm_nat_add
                            || name == self.base.nm_nat_sub
                            || name == self.base.nm_nat_mul
                            || name == self.base.nm_nat_div
                            || name == self.base.nm_nat_mod
                            || name == self.base.nm_nat_pow
                            || name == self.base.nm_nat_succ
                            || name == self.helpers.nat_max_name
                        {
                            self.base.nat_ty
                        } else if name == self.base.nm_bool_and
                            || name == self.base.nm_bool_or
                            || name == self.base.nm_bool_not
                            || name == self.base.nm_nat_ble
                            || name == self.base.nm_nat_beq
                        {
                            self.base.bool_ty
                        } else if name == self.base.nm_eq
                            || name == self.base.nm_and
                            || name == self.base.nm_or
                            || name == self.base.nm_iff
                            || name == self.base.nm_not
                            || name == self.base.nm_nat_le
                            || name == self.base.nm_nat_lt
                            || name == self.base.nm_exists
                        {
                            self.base.prop_ty
                        } else if name == self.base.nm_ite && args.len() >= 1usize {
                            args[0usize]
                        } else if name == self.base.nm_list_nil || name == self.base.nm_list_cons {
                            if args.len() >= 1usize {
                                self.arena.app(self.base.list_0, args[0usize])
                            } else {
                                self.base.nat_ty
                            }
                        } else if self.helpers.opt_emitted
                            && (name == self.helpers.opt_none_name || name == self.helpers.opt_some_name)
                        {
                            if args.len() >= 1usize {
                                self.arena.app(self.helpers.opt_0, args[0usize])
                            } else {
                                self.base.nat_ty
                            }
                        } else if self.helpers.prod_emitted && name == self.helpers.prod_mk_name {
                            if args.len() >= 2usize {
                                self.mk_app2(self.helpers.prod_0_0, args[0usize], args[1usize])
                            } else {
                                self.base.nat_ty
                            }
                        } else {
                            // Check emitted defs and constructors.
                            if let Option::Some(ind_item) = self.find_induct_item_by_ctor_name(name) {
                                if let Option::Some(im) = self.inducts.get(&ind_item) {
                                    let mut ty = self.arena.const_term(im.cic_name, &[]);
                                    let np = im.num_params as usize;
                                    for pi in 0usize..np {
                                        if pi < args.len() {
                                            ty = self.arena.app(ty, args[pi]);
                                        }
                                    }
                                    return ty;
                                }
                            }
                            if let Option::Some(rty) = self.find_def_ret_ty_by_name(name) {
                                return rty;
                            }
                            self.base.nat_ty
                        }
                    }
                    _ => self.base.nat_ty,
                }
            }
            _ => self.base.nat_ty,
        }
    }

    fn find_induct_item_by_ctor_name(&self, cname: NameId) -> Option<u32> {
        match self.ctor_to_induct.get(&cname.index()) {
            Option::Some(v) => Option::Some(*v),
            Option::None => Option::None,
        }
    }

    fn find_def_ret_ty_by_name(&self, dname: NameId) -> Option<TermId> {
        match self.def_ret_by_cic.get(&dname.index()) {
            Option::Some(v) => Option::Some(*v),
            Option::None => Option::None,
        }
    }

    /// Constructs a `Decidable` witness term for a propositional condition `cond_prop`.
    pub(crate) fn build_decidable(&mut self, cond_prop: TermId, depth: u32) -> Option<TermId> with Alloc
        decreases depth
    {
        if depth == 0u32 {
            return Option::None;
        }
        let next = depth - 1u32;
        if cond_prop == self.base.true_ty {
            return Option::Some(self.base.inst_dec_true);
        }
        if cond_prop == self.base.false_ty {
            return Option::Some(self.base.inst_dec_false);
        }
        let (head, args) = self.unfold_app_head(cond_prop);
        match self.arena.term_node(head) {
            TermNode::Const { name, .. } => {
                if name == self.base.nm_nat_le && args.len() == 2usize {
                    Option::Some(self.mk_app2(self.base.nat_dec_le, args[0usize], args[1usize]))
                } else if name == self.base.nm_nat_lt && args.len() == 2usize {
                    Option::Some(self.mk_app2(self.base.nat_dec_lt, args[0usize], args[1usize]))
                } else if name == self.base.nm_eq && args.len() == 3usize {
                    if args[0usize] == self.base.nat_ty {
                        Option::Some(self.mk_app2(self.base.nat_dec_eq, args[1usize], args[2usize]))
                    } else if args[0usize] == self.base.bool_ty {
                        Option::Some(self.mk_app2(self.base.bool_dec_eq, args[1usize], args[2usize]))
                    } else if args[0usize] == self.base.string_ty {
                        Option::Some(self.string_dec_eq(args[1usize], args[2usize]))
                    } else if let TermNode::Const { name: ind_nm, .. } = self.arena.term_node(args[0usize]) {
                        if let Option::Some(ik_ref) = self.induct_by_cic_name.get(&ind_nm.index()) {
                            let (ik, ety, d) = (*ik_ref, args[0usize], BinderInfo::Default); let mut rec_nm = NameId::ANONYMOUS; let mut ctors = Vec::<NameId>::new(); let mut ok = false;
                            if let Option::Some(im) = self.inducts.get(&ik) { if im.num_params == 0u32 && im.ctors.len() >= 2usize { ok = true; rec_nm = im.rec_name; for ci in 0usize..im.ctors.len() { if !im.ctors[ci].fields.is_empty() { ok = false; break; } ctors.push(im.ctors[ci].cic_name); } } }
                            if ok {
                                let nat = self.base.nat_ty;
                                let (ft, t_v) = self.fresh_fvar();
                                let rec1_c = self.arena.const_term(rec_nm, &[self.base.lvl_one]);
                                let tag_mot = self.mk_lam_fv(self.base.nm_t, d, ety, ft, nat);
                                let mut tag_app = self.arena.app(rec1_c, tag_mot);
                                for ck in 0usize..ctors.len() {
                                    let lit_k = self.arena.nat_lit(ck as u64);
                                    tag_app = self.arena.app(tag_app, lit_k);
                                }
                                let tag_body = self.arena.app(tag_app, t_v);
                                let tag_fn = self.mk_lam_fv(self.base.nm_t, d, ety, ft, tag_body);
                                let (fx, x) = self.fresh_fvar();
                                let (fy, y) = self.fresh_fvar();
                                let eq_xy = self.mk_eq(ety, x, y);
                                let dec_xy = self.arena.app(self.base.decidable_c, eq_xy);
                                let fa_xy = self.mk_forall_fv(self.base.nm_y, d, ety, fy, dec_xy);
                                let outer_mot = self.mk_lam_fv(self.base.nm_x, d, ety, fx, fa_xy);
                                let mut outer = self.arena.app(rec1_c, outer_mot);
                                for ci in 0usize..ctors.len() {
                                    let ci_t = self.arena.const_term(ctors[ci], &[]);
                                    let (fy2, y2) = self.fresh_fvar();
                                    let (fy3, y3) = self.fresh_fvar();
                                    let eq_cy = self.mk_eq(ety, ci_t, y2);
                                    let dec_cy = self.arena.app(self.base.decidable_c, eq_cy);
                                    let inner_mot = self.mk_lam_fv(self.base.nm_y, d, ety, fy2, dec_cy);
                                    let mut inner = self.arena.app(rec1_c, inner_mot);
                                    for cj in 0usize..ctors.len() {
                                        let cj_t = self.arena.const_term(ctors[cj], &[]);
                                        let eq_ij = self.mk_eq(ety, ci_t, cj_t);
                                        let br = if ci == cj {
                                            let rfl_i = self.mk_eq_refl(ety, ci_t);
                                            self.mk_app2(self.base.decidable_is_true, eq_ij, rfl_i)
                                        } else {
                                            let (fh, h) = self.fresh_fvar();
                                            let eq_nat = self.mk_congr_arg(ety, nat, ci_t, cj_t, tag_fn, h);
                                            let lit_i = self.arena.nat_lit(ci as u64);
                                            let lit_j = self.arena.nat_lit(cj as u64);
                                            let rfl_f = self.mk_eq_refl(self.base.bool_ty, self.base.bool_false);
                                            let ne_lr = self.mk_app3(self.base.nat_ne_of_beq_eq_false, lit_i, lit_j, rfl_f);
                                            let fals = self.arena.app(ne_lr, eq_nat);
                                            let lam_f = self.mk_lam_fv(self.base.nm_h, d, eq_ij, fh, fals);
                                            self.mk_app2(self.base.decidable_is_false, eq_ij, lam_f)
                                        };
                                        inner = self.arena.app(inner, br);
                                    }
                                    let inner_y = self.arena.app(inner, y3);
                                    let outer_br = self.mk_lam_fv(self.base.nm_y, d, ety, fy3, inner_y);
                                    outer = self.arena.app(outer, outer_br);
                                }
                                return Option::Some(self.mk_app2(outer, args[1usize], args[2usize]));
                            }
                            // Single-constructor 0-param struct with 0 or 1 decidable field (e.g. `Origin`, `Distance(u32)`).
                            let mut s_ok = false;
                            let mut s_ctor = NameId::ANONYMOUS;
                            let mut s_fty: Option<TermId> = Option::None;
                            if let Option::Some(im) = self.inducts.get(&ik) {
                                if im.is_struct && im.num_params == 0u32 && !im.is_rec && im.ctors.len() == 1usize && im.ctors[0usize].fields.len() <= 1usize {
                                    s_ok = true;
                                    rec_nm = im.rec_name;
                                    s_ctor = im.ctors[0usize].cic_name;
                                    if im.ctors[0usize].fields.len() == 1usize {
                                        s_fty = Option::Some(im.ctors[0usize].fields[0usize].ty);
                                    }
                                }
                            }
                            if s_ok {
                                match s_fty {
                                    Option::None => {
                                        let c_t = self.arena.const_term(s_ctor, &[]);
                                        let (fx, x) = self.fresh_fvar(); let (fy, y) = self.fresh_fvar(); let (fy2, y2) = self.fresh_fvar(); let (fy3, y3) = self.fresh_fvar();
                                        let inner = self.mk_app2(self.arena.const_term(rec_nm, &[self.base.lvl_one]), self.mk_lam_fv(self.base.nm_y, d, ety, fy2, self.arena.app(self.base.decidable_c, self.mk_eq(ety, c_t, y2))), self.mk_app2(self.base.decidable_is_true, self.mk_eq(ety, c_t, c_t), self.mk_eq_refl(ety, c_t)));
                                        let outer = self.mk_app2(self.arena.const_term(rec_nm, &[self.base.lvl_one]), self.mk_lam_fv(self.base.nm_x, d, ety, fx, self.mk_forall_fv(self.base.nm_y, d, ety, fy, self.arena.app(self.base.decidable_c, self.mk_eq(ety, x, y)))), self.mk_lam_fv(self.base.nm_y, d, ety, fy3, self.arena.app(inner, y3)));
                                        return Option::Some(self.mk_app2(outer, args[1usize], args[2usize]));
                                    }
                                    Option::Some(fty) => {
                                        let (fa, a) = self.fresh_fvar(); let (fb, b) = self.fresh_fvar();
                                        let f_eq = self.mk_eq(fty, a, b);
                                        if let Option::Some(f_dec) = self.build_decidable(f_eq, next) {
                                            let c_t = self.arena.const_term(s_ctor, &[]);
                                            let ca = self.arena.app(c_t, a);
                                            let cb = self.arena.app(c_t, b);
                                            let s_eq = self.mk_eq(ety, ca, cb);
                                            let (fht, ht) = self.fresh_fvar();
                                            let (fhf, hf) = self.fresh_fvar();
                                            let (fhs, hs) = self.fresh_fvar();
                                            let (fp, p) = self.fresh_fvar();
                                            let br_true = self.mk_app2(self.base.decidable_is_true, s_eq, self.mk_congr_arg(fty, ety, a, b, c_t, ht));
                                            let proj_lam = self.mk_lam_fv(self.base.nm_x, d, ety, fp, self.arena.proj(ind_nm, 0u32, p));
                                            let br_false = self.mk_app2(self.base.decidable_is_false, s_eq, self.mk_lam_fv(self.base.nm_h, d, s_eq, fhs, self.arena.app(hf, self.mk_congr_arg(ety, fty, ca, cb, proj_lam, hs))));
                                            let dec_ab = self.mk_app5(self.base.dite_1, self.arena.app(self.base.decidable_c, s_eq), f_eq, f_dec, self.mk_lam_fv(self.base.nm_h, d, f_eq, fht, br_true), self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, f_eq), fhf, br_false));
                                            let (fx, x) = self.fresh_fvar(); let (fy, y) = self.fresh_fvar(); let (fy2, y2) = self.fresh_fvar(); let (fy3, y3) = self.fresh_fvar();
                                            let inner = self.mk_app2(self.arena.const_term(rec_nm, &[self.base.lvl_one]), self.mk_lam_fv(self.base.nm_y, d, ety, fy2, self.arena.app(self.base.decidable_c, self.mk_eq(ety, ca, y2))), self.mk_lam_fv(self.base.nm_y, d, fty, fb, dec_ab));
                                            let outer = self.mk_app2(self.arena.const_term(rec_nm, &[self.base.lvl_one]), self.mk_lam_fv(self.base.nm_x, d, ety, fx, self.mk_forall_fv(self.base.nm_y, d, ety, fy, self.arena.app(self.base.decidable_c, self.mk_eq(ety, x, y)))), self.mk_lam_fv(self.base.nm_x, d, fty, fa, self.mk_lam_fv(self.base.nm_y, d, ety, fy3, self.arena.app(inner, y3))));
                                            return Option::Some(self.mk_app2(outer, args[1usize], args[2usize]));
                                        }
                                    }
                                }
                            }
                        }
                        Option::None
                    } else {
                        Option::None
                    }
                } else if name == self.base.nm_and && args.len() == 2usize {
                    let da = self.build_decidable(args[0usize], next)?;
                    let db = self.build_decidable(args[1usize], next)?;
                    Option::Some(self.mk_app4(self.base.inst_dec_and, args[0usize], args[1usize], da, db))
                } else if name == self.base.nm_or && args.len() == 2usize {
                    let da = self.build_decidable(args[0usize], next)?;
                    let db = self.build_decidable(args[1usize], next)?;
                    Option::Some(self.mk_app4(self.base.inst_dec_or, args[0usize], args[1usize], da, db))
                } else if name == self.base.nm_not && args.len() == 1usize {
                    self.ensure_foundational_helpers();
                    let da = self.build_decidable(args[0usize], next)?;
                    Option::Some(self.mk_app2(self.helpers.inst_dec_not, args[0usize], da))
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        }
    }

    // ---- Definitional Beta / Iota / Delta Reducer (for `Eq.refl` & Goal Normalization) --------------

    /// `_inst_dec_not p d` unfolds to a `byCases` whose lambda binders repeat `p`, and
    /// normalization does not go under binders. Unfolded while `d` is undecided, the copies of
    /// `p` drift apart, and abstracting one of them gives an ill-typed motive. So it unfolds only
    /// once `d` is a constructor.
    fn keeps_folded(&mut self, t: TermId, limit: u32) -> bool with Alloc + div
        decreases limit
    {
        if !self.helpers.helpers_emitted || self.app_head(t) != self.helpers.inst_dec_not {
            return false;
        }
        let Option::Some((_, _, d)) = self.unfold_app2(t) else { return true; };
        if limit == 0u32 {
            return true;
        }
        let d = self.reduce_whnf(d, limit - 1u32);
        let h = self.app_head(d);
        h != self.base.decidable_is_true && h != self.base.decidable_is_false
    }

    pub(crate) fn reduce_whnf(&mut self, t: TermId, limit: u32) -> TermId with Alloc + div
        decreases limit
    {
        if self.keeps_folded(t, limit) {
            return t;
        }
        // Zero-alloc fast exit for irreducible nodes & non-reducible heads.
        match self.arena.term_node(t) {
            TermNode::BVar(_)
            | TermNode::FVar(_)
            | TermNode::Sort(_)
            | TermNode::NatLit(_)
            | TermNode::StrLit(_)
            | TermNode::Lam { .. }
            | TermNode::ForallE { .. } => return t,
            TermNode::Const { name, .. } => {
                match self.whnf_reducible_names.get(&name.index()) {
                    Option::Some(tg) => {
                        if *tg != 2u8 {
                            return t;
                        }
                    }
                    Option::None => return t,
                }
            }
            TermNode::App { .. } => {
                let h = self.app_head(t);
                match self.arena.term_node(h) {
                    TermNode::Lam { .. } => {}
                    TermNode::Const { name, .. } => {
                        if !self.whnf_reducible_names.contains_key(&name.index()) {
                            return t;
                        }
                    }
                    _ => return t,
                }
            }
            TermNode::LetE { .. } | TermNode::Proj { .. } => {}
        }
        if let Option::Some(cached) = self.whnf_cache.get(&t.index()) {
            return *cached;
        }
        if limit == 0u32 {
            self.whnf_hit_limit = true;
            return t;
        }
        let next = limit - 1u32;
        let prev_lim = self.whnf_hit_limit;
        self.whnf_hit_limit = false;
        let res = self.reduce_whnf_step(t, next);
        let hit = self.whnf_hit_limit;
        self.whnf_hit_limit = prev_lim || hit;
        if !hit {
            if self.whnf_cache.len() >= 65536usize {
                self.whnf_cache.clear();
            }
            let _ = self.whnf_cache.insert(t.index(), res);
        }
        res
    }

    fn reduce_whnf_step(&mut self, t: TermId, next: u32) -> TermId with Alloc + div
        decreases next
    {
        match self.arena.term_node(t) {
            TermNode::LetE { val, body, .. } => {
                let inst = match instantiate1(&mut self.arena, body, val) {
                    Result::Ok(r) => r,
                    Result::Err(_) => return t,
                };
                self.reduce_whnf(inst, next)
            }
            TermNode::Proj { field_idx, expr, .. } => {
                let e_w = self.reduce_whnf(expr, next);
                let head = self.app_head(e_w);
                if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                    if self.helpers.prod_emitted && name == self.helpers.prod_mk_name {
                        if let Option::Some((_, _, _, a2, a3)) = self.unfold_app4(e_w) {
                            if field_idx == 0u32 {
                                return self.reduce_whnf(a2, next);
                            } else if field_idx == 1u32 {
                                return self.reduce_whnf(a3, next);
                            }
                        }
                    }
                    if let Option::Some(ind_idx) = self.find_induct_item_by_ctor_name(name) {
                        let (_, args) = self.unfold_app_head(e_w);
                        if let Option::Some(im) = self.inducts.get(&ind_idx) {
                            let idx = (im.num_params as usize) + (field_idx as usize);
                            if idx < args.len() {
                                return self.reduce_whnf(args[idx], next);
                            }
                        }
                    }
                }
                t
            }
            TermNode::Const { name, .. } => {
                if let Option::Some(def_val) = self.def_by_cic_name.get(&name.index()) {
                    let dv = *def_val;
                    return self.reduce_whnf(dv, next);
                }
                t
            }
            TermNode::App { .. } => {
                let (head, arity) = self.app_head_and_arity(t);
                // Multi-arg beta reduction in one step (critical for multi-ctor recursor rules!).
                if let TermNode::Lam { .. } = self.arena.term_node(head) {
                    let (_, args) = self.unfold_app_head(t);
                    if args.len() > 0usize {
                        let mut cur_lam = head;
                        let mut idx: usize = 0usize;
                        while idx < args.len() decreases args.len() - idx {
                            match self.arena.term_node(cur_lam) {
                                TermNode::Lam { body, .. } => {
                                    cur_lam = match instantiate1(&mut self.arena, body, args[idx]) {
                                        Result::Ok(r) => r,
                                        Result::Err(_) => return t,
                                    };
                                    idx += 1usize;
                                }
                                _ => break,
                            }
                        }
                        let mut rem = cur_lam;
                        for i in idx..args.len() {
                            rem = self.arena.app(rem, args[i]);
                        }
                        return self.reduce_whnf(rem, next);
                    }
                }
                if let TermNode::Const { name, levels } = self.arena.term_node(head) {
                    let tag = match self.whnf_reducible_names.get(&name.index()) {
                        Option::Some(tg) => *tg,
                        Option::None => return t,
                    };
                    if tag == 4u8 {
                        if let Option::Some((_, a0)) = self.unfold_app1(t) {
                            let a = self.reduce_whnf(a0, next);
                            if let TermNode::StrLit(range) = self.arena.term_node(a) {
                                let mut bs = Vec::<u8>::new();
                                {
                                    let raw = self.arena.str_lit_bytes(range);
                                    for bi in 0usize..raw.len() {
                                        bs.push(raw[bi]);
                                    }
                                }
                                let mut acc = self.arena.app(self.base.list_nil_0, self.base.nat_ty);
                                let mut bi = bs.len();
                                while bi > 0usize decreases bi {
                                    bi -= 1usize;
                                    let b_nat = self.arena.nat_lit(bs[bi] as u64);
                                    acc = self.mk_app3(self.base.list_cons_0, self.base.nat_ty, b_nat, acc);
                                }
                                return acc;
                            }
                        }
                        return t;
                    }
                    if tag == 3u8 {
                        if let Option::Some((_, ma, mb)) = self.unfold_app2(t) {
                            let a = self.reduce_whnf(ma, next);
                            let b = self.reduce_whnf(mb, next);
                            if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                                return self.arena.nat_lit(if va <= vb { vb } else { va });
                            }
                            return if self.helpers.helpers_emitted { self.mk_app2(self.helpers.nat_max_def, ma, mb) } else { t };
                        }
                        return t;
                    }
                    if tag == 2u8 {
                        if let Option::Some(def_val) = self.def_by_cic_name.get(&name.index()) {
                            let dv = *def_val;
                            let (_, args) = self.unfold_app_head(t);
                            let applied = self.mk_app_n(dv, args.as_slice());
                            return self.reduce_whnf(applied, next);
                        }
                        return t;
                    }
                    if tag == 1u8 {
                        if name == self.base.nm_ite && arity == 5usize {
                            if let Option::Some((_, a0, a1, a2, a3, a4)) = self.unfold_app5(t) {
                                if a0 == self.base.nat_ty {
                                    if let Option::Some((ma, mb)) = self.match_ite_nat_max_args(a1, a2, a3, a4) {
                                        let a = self.reduce_whnf(ma, next);
                                        let b = self.reduce_whnf(mb, next);
                                        if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                                            return self.arena.nat_lit(if va <= vb { vb } else { va });
                                        }
                                        return if self.helpers.helpers_emitted { self.mk_app2(self.helpers.nat_max_def, ma, mb) } else { t };
                                    }
                                }
                                if !self.arena.has_fvar(t) {
                                    if let Option::Some(cond) = self.try_eval_prop(a1, next) {
                                        let chosen = if cond { a3 } else { a4 };
                                        return self.reduce_whnf(chosen, next);
                                    }
                                } else if let Option::Some((dh, da0, da1)) = self.unfold_app2(a2) {
                                    if dh == self.base.nat_dec_le || dh == self.base.nat_dec_lt {
                                        let lim = if next < 12u32 { next } else { 12u32 };
                                        let a = self.normalize_term(da0, lim);
                                        let b = self.normalize_term(da1, lim);
                                        if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                                            let cond = if dh == self.base.nat_dec_le { va <= vb } else { va < vb };
                                            let chosen = if cond { a3 } else { a4 };
                                            return self.reduce_whnf(chosen, next);
                                        }
                                    }
                                }
                            }
                            return t;
                        }
                        if let Option::Some(eval_t) = self.try_eval_builtin_app_fast(name, t, arity, next) {
                            return self.reduce_whnf(eval_t, next);
                        }
                        return t;
                    }
                    if tag == 6u8 {
                        return self.eval_string_decide(t, next);
                    }
                    if tag == 5u8 {
                        if let Option::Some(red_t) = self.try_iota_reduce(name, levels, t, arity, next) {
                            return self.reduce_whnf(red_t, next);
                        }
                    }
                }
                t
            }
            _ => t,
        }
    }

    fn try_eval_prop(&mut self, prop: TermId, limit: u32) -> Option<bool> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        let next = limit - 1u32;
        if prop == self.base.true_ty {
            return Option::Some(true);
        }
        if prop == self.base.false_ty {
            return Option::Some(false);
        }
        if let Option::Some((ph, pa0)) = self.unfold_app1(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ph) {
                if name == self.base.nm_not {
                    if let Option::Some(v) = self.try_eval_prop(pa0, next) {
                        return Option::Some(!v);
                    }
                    return Option::None;
                }
            }
        }
        if let Option::Some((ph, pa0, pa1)) = self.unfold_app2(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ph) {
                if name == self.base.nm_and {
                    if let Option::Some(v0) = self.try_eval_prop(pa0, next) {
                        if !v0 { return Option::Some(false); }
                        return self.try_eval_prop(pa1, next);
                    }
                    return Option::None;
                }
                if name == self.base.nm_or {
                    if let Option::Some(v0) = self.try_eval_prop(pa0, next) {
                        if v0 { return Option::Some(true); }
                        return self.try_eval_prop(pa1, next);
                    }
                    return Option::None;
                }
                if name == self.base.nm_nat_le || name == self.base.nm_nat_lt {
                    let a = self.normalize_term(pa0, next);
                    let b = self.normalize_term(pa1, next);
                    if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                        return Option::Some(if name == self.base.nm_nat_le { va <= vb } else { va < vb });
                    }
                    // A `u64` literal is below `2^64`.
                    if self.try_nat_lit(a).is_some() && self.is_two_pow64(b) {
                        return Option::Some(true);
                    }
                    if self.is_two_pow64(a) && self.try_nat_lit(b).is_some() {
                        return Option::Some(false);
                    }
                    return Option::None;
                }
            }
        }
        if let Option::Some((ph, ty, pa0, pa1)) = self.unfold_app3(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ph) {
                if name == self.base.nm_eq {
                    if ty == self.base.nat_ty {
                        let a = self.normalize_term(pa0, next);
                        let b = self.normalize_term(pa1, next);
                        if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                            return Option::Some(va == vb);
                        }
                        return Option::None;
                    } else if ty == self.base.bool_ty {
                        let a = self.reduce_whnf(pa0, next);
                        let b = self.reduce_whnf(pa1, next);
                        let a_is_b = a == self.base.bool_true || a == self.base.bool_false;
                        let b_is_b = b == self.base.bool_true || b == self.base.bool_false;
                        if a_is_b && b_is_b {
                            return Option::Some(a == b);
                        }
                        return Option::None;
                    } else {
                        if self.is_def_eq(pa0, pa1) {
                            return Option::Some(true);
                        }
                    }
                }
            }
        }
        Option::None
    }

    pub(crate) fn try_nat_lit(&self, t: TermId) -> Option<u64> {
        let mut cur = t;
        let mut acc: u64 = 0u64;
        for _ in 0usize..128usize {
            match self.arena.term_node(cur) {
                TermNode::NatLit(NatLitData::Small(v)) => {
                    if v <= 0xffff_ffff_ffff_ffffu64 - acc {
                        return Option::Some(acc + v);
                    }
                    return Option::None;
                }
                TermNode::Const { name, .. } => {
                    if name == self.base.nm_nat_zero {
                        return Option::Some(acc);
                    }
                    return Option::None;
                }
                TermNode::App { fun, arg } => {
                    if let TermNode::Const { name, .. } = self.arena.term_node(fun) {
                        if name == self.base.nm_nat_succ {
                            acc = acc.saturating_add(1u64);
                            cur = arg;
                            continue;
                        }
                    }
                    return Option::None;
                }
                _ => return Option::None,
            }
        }
        Option::None
    }

    /// `Nat.pow 2 64`, the one machine modulus that is not a `u64` literal.
    fn is_two_pow64(&self, t: TermId) -> bool {
        match self.unfold_app2(t) {
            Option::Some((h, b, e)) => h == self.base.nat_pow && self.try_nat_lit(b) == Option::Some(2u64) && self.try_nat_lit(e) == Option::Some(64u64),
            Option::None => false,
        }
    }

    /// `(negative, magnitude)` of a closed `Int.ofNat` / `Int.negSucc` literal in whnf.
    fn ground_int(&mut self, t: TermId, limit: u32) -> Option<(bool, u64)> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        let (h, a) = match self.unfold_app1(t) {
            Option::Some(v) => v,
            Option::None => return Option::None,
        };
        if h != self.base.int_of_nat && h != self.base.int_neg_succ {
            return Option::None;
        }
        let w = self.reduce_whnf(a, limit - 1u32);
        match self.try_nat_lit(w) {
            Option::Some(v) => {
                if h == self.base.int_of_nat {
                    Option::Some((false, v))
                } else if v < 0xffff_ffff_ffff_ffffu64 {
                    Option::Some((true, v + 1u64))
                } else {
                    Option::None
                }
            }
            Option::None => Option::None,
        }
    }

    /// `a - b` modulo `m = 2^w`: `(m + a - b) % m`. The modulus comes first in the sum: kernels
    /// (Lean, nanoda and ours) evaluate `Nat.add x n` over an open `x` by walking `n` successors.
    pub(crate) fn mk_wrap_sub(&mut self, a: TermId, b: TermId, m: TermId) -> TermId with Alloc {
        let sum = self.mk_app2(self.base.nat_add, m, a);
        let diff = self.mk_app2(self.base.nat_sub, sum, b);
        self.mk_app2(self.base.nat_mod, diff, m)
    }

    fn try_eval_builtin_app_fast(&mut self, name: NameId, t: TermId, arity: usize, limit: u32) -> Option<TermId> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            self.whnf_hit_limit = true;
            return Option::None;
        }
        let next = limit - 1u32;
        if arity == 2usize {
            let (_, a0, a1) = match self.unfold_app2(t) {
                Option::Some(v) => v,
                Option::None => return Option::None,
            };
            if name == self.base.nm_nat_add {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    if va <= 0xffff_ffff_ffff_ffffu64 - vb {
                        return Option::Some(self.arena.nat_lit(va + vb));
                    }
                }
                if let Option::Some(0u64) = self.try_nat_lit(b) {
                    return Option::Some(a);
                }
                if let Option::Some(vb) = self.try_nat_lit(b) {
                    if vb >= 1u64 && vb <= 8u64 {
                        let inner = if vb == 1u64 {
                            a
                        } else {
                            self.mk_app2(self.base.nat_add, a, self.arena.nat_lit(vb - 1u64))
                        };
                        return Option::Some(self.arena.app(self.base.nat_succ, inner));
                    }
                }
                if let TermNode::App { fun, arg } = self.arena.term_node(b) {
                    if fun == self.base.nat_succ {
                        let inner = self.mk_app2(self.base.nat_add, a, arg);
                        return Option::Some(self.arena.app(self.base.nat_succ, inner));
                    }
                }
            } else if name == self.base.nm_nat_sub {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    return Option::Some(self.arena.nat_lit(va.saturating_sub(vb)));
                }
                if self.is_two_pow64(a) {
                    if let Option::Some(vb) = self.try_nat_lit(b) {
                        if vb >= 1u64 {
                            return Option::Some(self.arena.nat_lit(0xffff_ffff_ffff_ffffu64 - (vb - 1u64)));
                        }
                    }
                    // `2^64 - succ u64::MAX` has no `u64` form of its subtrahend.
                    if let TermNode::App { fun, arg } = self.arena.term_node(b) {
                        if fun == self.base.nat_succ {
                            if let Option::Some(x) = self.try_nat_lit(arg) {
                                return Option::Some(self.arena.nat_lit(0xffff_ffff_ffff_ffffu64 - x));
                            }
                        }
                    }
                }
                if let Option::Some(0u64) = self.try_nat_lit(b) {
                    return Option::Some(a);
                }
                if let TermNode::App { fun: af, arg: ap } = self.arena.term_node(a) {
                    if af == self.base.nat_succ {
                        if let Option::Some(1u64) = self.try_nat_lit(b) {
                            return Option::Some(ap);
                        }
                    }
                }
            } else if name == self.base.nm_nat_mul {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    if vb == 0u64 || va <= 0xffff_ffff_ffff_ffffu64 / vb {
                        return Option::Some(self.arena.nat_lit(va * vb));
                    }
                }
                if let Option::Some(0u64) = self.try_nat_lit(b) {
                    return Option::Some(self.arena.nat_lit(0u64));
                }
                if let TermNode::App { fun: bf, arg: bp } = self.arena.term_node(b) {
                    if bf == self.base.nat_succ {
                        return Option::Some(self.mk_app2(self.base.nat_add, self.mk_app2(self.base.nat_mul, a, bp), a));
                    }
                }
            } else if name == self.base.nm_nat_div {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    let q = if vb == 0u64 { 0u64 } else { va / vb };
                    return Option::Some(self.arena.nat_lit(q));
                }
            } else if name == self.base.nm_nat_mod {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    let r = if vb == 0u64 { va } else { va % vb };
                    return Option::Some(self.arena.nat_lit(r));
                }
                if self.try_nat_lit(a).is_some() {
                    if let Option::Some((ph, pb, pe)) = self.unfold_app2(b) {
                        if ph == self.base.nat_pow && self.try_nat_lit(pb) == Option::Some(2u64) && self.try_nat_lit(pe) == Option::Some(64u64) {
                            return Option::Some(a);
                        }
                    }
                }
            } else if name == self.base.nm_nat_pow {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let Option::Some(0u64) = self.try_nat_lit(b) {
                    return Option::Some(self.arena.nat_lit(1u64));
                }
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    if va == 2u64 && vb <= 63u64 {
                        return Option::Some(self.arena.nat_lit(1u64 << u32::truncate(vb)));
                    }
                }
                if let TermNode::App { fun, arg } = self.arena.term_node(b) {
                    if fun == self.base.nat_succ {
                        let prev = self.mk_app2(self.base.nat_pow, a, arg);
                        return Option::Some(self.mk_app2(self.base.nat_mul, prev, a));
                    }
                }
            } else if name == self.base.nm_nat_ble {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    return Option::Some(if va <= vb { self.base.bool_true } else { self.base.bool_false });
                }
            } else if name == self.base.nm_nat_beq {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(a), self.try_nat_lit(b)) {
                    return Option::Some(if va == vb { self.base.bool_true } else { self.base.bool_false });
                }
            } else if name == self.base.nm_bool_and {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if a == self.base.bool_false {
                    return Option::Some(self.base.bool_false);
                } else if a == self.base.bool_true {
                    return Option::Some(b);
                }
            } else if name == self.base.nm_bool_or {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if a == self.base.bool_true {
                    return Option::Some(self.base.bool_true);
                } else if a == self.base.bool_false {
                    return Option::Some(b);
                }
            } else if name == self.base.nm_int_sub_nat_nat {
                let m = self.reduce_whnf(a0, next);
                let n = self.reduce_whnf(a1, next);
                if let (Option::Some(vm), Option::Some(vn)) = (self.try_nat_lit(m), self.try_nat_lit(n)) {
                    if vm >= vn {
                        return Option::Some(self.arena.app(self.base.int_of_nat, self.arena.nat_lit(vm - vn)));
                    } else {
                        return Option::Some(self.arena.app(self.base.int_neg_succ, self.arena.nat_lit(vn - vm - 1u64)));
                    }
                }
                // `m - 2^64` for a literal `m < 2^64` (two's complement at 64 bits).
                if let Option::Some(vm) = self.try_nat_lit(m) {
                    if self.is_two_pow64(n) {
                        return Option::Some(self.arena.app(self.base.int_neg_succ, self.arena.nat_lit(0xffff_ffff_ffff_ffffu64 - vm)));
                    }
                }
            } else if name == self.base.nm_int_tdiv || name == self.base.nm_int_tmod || name == self.base.nm_int_ediv || name == self.base.nm_int_emod {
                let a = self.reduce_whnf(a0, next);
                let b = self.reduce_whnf(a1, next);
                if name == self.base.nm_int_emod {
                    if let Option::Some((h, m)) = self.unfold_app1(b) {
                        if h == self.base.int_of_nat && self.is_two_pow64(m) {
                            if let Option::Some((an, am)) = self.ground_int(a, next) {
                                let r = if !an || am == 0u64 { am } else { 0xffff_ffff_ffff_ffffu64 - (am - 1u64) };
                                return Option::Some(self.arena.app(self.base.int_of_nat, self.arena.nat_lit(r)));
                            }
                        }
                    }
                }
                if let (Option::Some((an, am)), Option::Some((bn, bm))) = (self.ground_int(a, next), self.ground_int(b, next)) {
                    if let Option::Some((neg, mag)) = ground_int_div(name == self.base.nm_int_tdiv, name == self.base.nm_int_tmod, name == self.base.nm_int_ediv, an, am, bn, bm) {
                        let t = if neg && mag != 0u64 {
                            self.arena.app(self.base.int_neg_succ, self.arena.nat_lit(mag - 1u64))
                        } else {
                            self.arena.app(self.base.int_of_nat, self.arena.nat_lit(mag))
                        };
                        return Option::Some(t);
                    }
                }
            }
            return Option::None;
        }
        if arity == 1usize {
            if let Option::Some((_, a0)) = self.unfold_app1(t) {
                if name == self.base.nm_bool_not {
                    let a = self.reduce_whnf(a0, next);
                    if a == self.base.bool_true {
                        return Option::Some(self.base.bool_false);
                    } else if a == self.base.bool_false {
                        return Option::Some(self.base.bool_true);
                    }
                } else if name == self.base.nm_int_nat_abs {
                    let a = self.reduce_whnf(a0, next);
                    if let Option::Some((ah, aa0)) = self.unfold_app1(a) {
                        if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                            if an == self.base.nm_int_of_nat { return Option::Some(aa0); }
                            if an == self.base.nm_int_neg_succ { return Option::Some(self.arena.app(self.base.nat_succ, aa0)); }
                        }
                    }
                } else if name == self.base.nm_int_neg {
                    let a = self.reduce_whnf(a0, next);
                    if let Option::Some((ah, aa0)) = self.unfold_app1(a) {
                        if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                            if an == self.base.nm_int_of_nat {
                                let w = self.reduce_whnf(aa0, next);
                                if let Option::Some(0u64) = self.try_nat_lit(w) { return Option::Some(a); }
                                if let Option::Some(v) = self.try_nat_lit(w) { return Option::Some(self.arena.app(self.base.int_neg_succ, self.arena.nat_lit(v - 1u64))); }
                                if let TermNode::App { fun, arg } = self.arena.term_node(w) { if fun == self.base.nat_succ { return Option::Some(self.arena.app(self.base.int_neg_succ, arg)); } }
                            } else if an == self.base.nm_int_neg_succ {
                                return Option::Some(self.arena.app(self.base.int_of_nat, self.arena.app(self.base.nat_succ, aa0)));
                            }
                        }
                    }
                } else if name == self.base.nm_int_neg_of_nat {
                    let a = self.reduce_whnf(a0, next);
                    if let Option::Some(0u64) = self.try_nat_lit(a) { return Option::Some(self.arena.app(self.base.int_of_nat, self.arena.nat_lit(0u64))); }
                    if let Option::Some(v) = self.try_nat_lit(a) { return Option::Some(self.arena.app(self.base.int_neg_succ, self.arena.nat_lit(v - 1u64))); }
                    if let TermNode::App { fun, arg } = self.arena.term_node(a) { if fun == self.base.nat_succ { return Option::Some(self.arena.app(self.base.int_neg_succ, arg)); } }
                }
            }
            return Option::None;
        }
        if arity == 3usize && name == self.base.nm_list_append {
            if let Option::Some((_, a0, a1, a2)) = self.unfold_app3(t) {
                let lhs = self.reduce_whnf(a1, next);
                if let Option::Some((lh, _)) = self.unfold_app1(lhs) {
                    if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
                        if ln == self.base.nm_list_nil {
                            return Option::Some(a2);
                        }
                    }
                } else if let Option::Some((lh, _, la1, la2)) = self.unfold_app3(lhs) {
                    if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
                        if ln == self.base.nm_list_cons {
                            let rest = self.mk_app3(self.base.list_append_0, a0, la2, a2);
                            return Option::Some(self.mk_app3(self.base.list_cons_0, a0, la1, rest));
                        }
                    }
                }
            }
            return Option::None;
        }
        if name == self.base.nm_bool_rec && arity >= 4usize {
            let (_, args) = self.unfold_app_head(t);
            let major = self.reduce_whnf(args[3usize], next);
            if major == self.base.bool_false {
                let mut r = args[1usize];
                for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                return Option::Some(r);
            } else if major == self.base.bool_true {
                let mut r = args[2usize];
                for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                return Option::Some(r);
            }
        } else if name == self.base.nm_nat_rec && arity >= 4usize {
            let (_, args) = self.unfold_app_head(t);
            let major = self.reduce_whnf(args[3usize], next);
            if let Option::Some(0u64) = self.try_nat_lit(major) {
                let mut r = args[1usize];
                for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                return Option::Some(r);
            }
            if let Option::Some(v) = self.try_nat_lit(major) {
                if v > 0u64 {
                    let pred_t = self.arena.nat_lit(v - 1u64);
                    let rec_ih = self.mk_app4(self.base.nat_rec_1, args[0usize], args[1usize], args[2usize], pred_t);
                    let mut r = self.mk_app2(args[2usize], pred_t, rec_ih);
                    for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                    return Option::Some(r);
                }
            }
            if let TermNode::App { fun, arg } = self.arena.term_node(major) {
                if fun == self.base.nat_succ {
                    let rec_ih = self.mk_app4(self.base.nat_rec_1, args[0usize], args[1usize], args[2usize], arg);
                    let mut r = self.mk_app2(args[2usize], arg, rec_ih);
                    for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                    return Option::Some(r);
                }
            }
        } else if name == self.base.nm_list_rec && arity >= 5usize {
            let (_, args) = self.unfold_app_head(t);
            let major = self.reduce_whnf(args[4usize], next);
            if let Option::Some((mh, _)) = self.unfold_app1(major) {
                if let TermNode::Const { name: mn, .. } = self.arena.term_node(mh) {
                    if mn == self.base.nm_list_nil {
                        let mut r = args[2usize];
                        for i in 5usize..args.len() { r = self.arena.app(r, args[i]); }
                        return Option::Some(r);
                    }
                }
            } else if let Option::Some((mh, _, ma1, ma2)) = self.unfold_app3(major) {
                if let TermNode::Const { name: mn, .. } = self.arena.term_node(mh) {
                    if mn == self.base.nm_list_cons {
                        let rec_ih = self.mk_app5(self.base.list_rec_1_0, args[0usize], args[1usize], args[2usize], args[3usize], ma2);
                        let mut r = self.mk_app3(args[3usize], ma1, ma2, rec_ih);
                        for i in 5usize..args.len() { r = self.arena.app(r, args[i]); }
                        return Option::Some(r);
                    }
                }
            }
        } else if name == self.base.nm_int_rec && arity >= 4usize {
            let (_, args) = self.unfold_app_head(t);
            let major = self.reduce_whnf(args[3usize], next);
            if let Option::Some((mh, ma0)) = self.unfold_app1(major) {
                if let TermNode::Const { name: mn, .. } = self.arena.term_node(mh) {
                    if mn == self.base.nm_int_of_nat {
                        let mut r = self.arena.app(args[1usize], ma0);
                        for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                        return Option::Some(r);
                    } else if mn == self.base.nm_int_neg_succ {
                        let mut r = self.arena.app(args[2usize], ma0);
                        for i in 4usize..args.len() { r = self.arena.app(r, args[i]); }
                        return Option::Some(r);
                    }
                }
            }
        }
        Option::None
    }

    fn try_iota_reduce(&mut self, rec_name: NameId, rec_levels: LevelRange, t: TermId, arity: usize, limit: u32) -> Option<TermId> with Alloc + div
        decreases limit
    {
        let (r_start, r_end) = match self.rec_rule_spans.get(&rec_name.index()) {
            Option::Some(packed) => ((*packed >> 32u32) as usize, (*packed & 4294967295u64) as usize),
            Option::None => return Option::None,
        };
        if r_start >= r_end {
            return Option::None;
        }
        let major_pos = (self.rec_rules[r_start].num_params as usize)
            + 1usize
            + (self.rec_rules[r_start].num_minors as usize);
        if arity <= major_pos {
            return Option::None;
        }
        if limit == 0u32 {
            self.whnf_hit_limit = true;
            return Option::None;
        }
        let next = limit - 1u32;
        // Extract `args[major_pos]` with ZERO heap allocations!
        let mut cur_t = t;
        let skip = arity - 1usize - major_pos;
        for _ in 0usize..skip {
            match self.arena.term_node(cur_t) {
                TermNode::App { fun, .. } => cur_t = fun,
                _ => return Option::None,
            }
        }
        let major_arg = match self.arena.term_node(cur_t) {
            TermNode::App { arg, .. } => arg,
            _ => return Option::None,
        };
        let major_w = self.reduce_whnf(major_arg, next);
        let (mhead, marity) = self.app_head_and_arity(major_w);
        let m_ctor = match self.arena.term_node(mhead) {
            TermNode::Const { name, .. } => name,
            _ => return Option::None,
        };
        for i in r_start..r_end {
            if self.rec_rules[i].ctor_name == m_ctor {
                let need = (self.rec_rules[i].num_params as usize) + (self.rec_rules[i].nfields as usize);
                if marity == need {
                    let (_, args) = self.unfold_app_head(t);
                    let (_, margs) = self.unfold_app_head(major_w);
                    let mut cur = self.rec_rules[i].rhs;
                    let mut lvl_args = Vec::<LevelId>::new();
                    {
                        let sl = self.arena.level_slice(rec_levels);
                        for li in 0usize..sl.len() {
                            lvl_args.push(sl[li]);
                        }
                    }
                    if lvl_args.len() == 1usize {
                        if let Result::Ok(inst) = instantiate_levels(&mut self.arena, cur, &[self.base.nm_u], lvl_args.as_slice()) {
                            cur = inst;
                        }
                    } else if lvl_args.len() == 2usize {
                        if let Result::Ok(inst) = instantiate_levels(&mut self.arena, cur, &[self.base.nm_u1, self.base.nm_u], lvl_args.as_slice()) {
                            cur = inst;
                        }
                    } else if lvl_args.len() == 3usize {
                        if let Result::Ok(inst) = instantiate_levels(&mut self.arena, cur, &[self.base.nm_u1, self.base.nm_u, self.base.nm_v], lvl_args.as_slice()) {
                            cur = inst;
                        }
                    }
                    for pi in 0usize..major_pos {
                        cur = self.arena.app(cur, args[pi]);
                    }
                    let p_skip = self.rec_rules[i].num_params as usize;
                    for fi in p_skip..margs.len() {
                        cur = self.arena.app(cur, margs[fi]);
                    }
                    for ti in (major_pos + 1usize)..args.len() {
                        cur = self.arena.app(cur, args[ti]);
                    }
                    return Option::Some(cur);
                }
                return Option::None;
            }
        }
        Option::None
    }

    /// Deep structural normalization for definitional equality checks (`Eq.refl`).
    pub(crate) fn normalize_term(&mut self, t: TermId, limit: u32) -> TermId with Alloc + div
        decreases limit
    {
        match self.arena.term_node(t) {
            TermNode::BVar(_)
            | TermNode::FVar(_)
            | TermNode::Sort(_)
            | TermNode::NatLit(_)
            | TermNode::StrLit(_)
            | TermNode::Lam { .. }
            | TermNode::ForallE { .. } => return t,
            TermNode::Const { name, .. } => {
                if name == self.base.nm_nat_zero {
                    return self.arena.nat_lit(0u64);
                }
                match self.whnf_reducible_names.get(&name.index()) {
                    Option::Some(tg) => {
                        if *tg != 2u8 {
                            return t;
                        }
                    }
                    Option::None => return t,
                }
            }
            TermNode::App { .. } | TermNode::Proj { .. } | TermNode::LetE { .. } => {}
        }
        if let Option::Some(cached) = self.norm_cache.get(&t.index()) {
            return *cached;
        }
        if limit == 0u32 {
            self.norm_hit_limit = true;
            return t;
        }
        let next = limit - 1u32;
        let prev_n = self.norm_hit_limit;
        let prev_w = self.whnf_hit_limit;
        self.norm_hit_limit = false;
        self.whnf_hit_limit = false;
        let w = self.reduce_whnf(t, next);
        let res = match self.arena.term_node(w) {
            TermNode::App { fun, arg } => {
                let f2 = self.normalize_term(fun, next);
                let a2 = self.normalize_term(arg, next);
                if f2 == fun && a2 == arg {
                    w
                } else {
                    let app2 = self.arena.app(f2, a2);
                    self.reduce_whnf(app2, next)
                }
            }
            TermNode::Proj { struct_name, field_idx, expr } => {
                let e2 = self.normalize_term(expr, next);
                if e2 == expr {
                    w
                } else {
                    let p2 = self.arena.proj(struct_name, field_idx, e2);
                    self.reduce_whnf(p2, next)
                }
            }
            TermNode::NatLit(NatLitData::Small(0u64)) => self.arena.nat_lit(0u64),
            TermNode::Const { name, .. } => {
                if name == self.base.nm_nat_zero {
                    self.arena.nat_lit(0u64)
                } else {
                    w
                }
            }
            _ => w,
        };
        let hit = self.norm_hit_limit || self.whnf_hit_limit;
        self.norm_hit_limit = prev_n || hit;
        self.whnf_hit_limit = prev_w || hit;
        if !hit {
            if self.norm_cache.len() >= 65536usize {
                self.norm_cache.clear();
            }
            let _ = self.norm_cache.insert(t.index(), res);
        }
        res
    }

    pub(crate) fn unfold_abbrevs(&mut self, t: TermId, limit: u32) -> TermId with Alloc + div
        decreases limit
    {
        match self.arena.term_node(t) {
            TermNode::BVar(_)
            | TermNode::FVar(_)
            | TermNode::Sort(_)
            | TermNode::NatLit(_)
            | TermNode::StrLit(_)
            | TermNode::Lam { .. }
            | TermNode::ForallE { .. } => return t,
            TermNode::Const { name, .. } => {
                if !self.abbrev_by_cic_name.contains_key(&name.index()) {
                    return t;
                }
            }
            TermNode::App { .. } | TermNode::Proj { .. } | TermNode::LetE { .. } => {}
        }
        if let Option::Some(cached) = self.abbrev_cache.get(&t.index()) {
            return *cached;
        }
        if limit == 0u32 {
            self.abbrev_hit_limit = true;
            return t;
        }
        let next = limit - 1u32;
        let prev_a = self.abbrev_hit_limit;
        self.abbrev_hit_limit = false;
        let res = self.unfold_abbrevs_step(t, next);
        let hit = self.abbrev_hit_limit;
        self.abbrev_hit_limit = prev_a || hit;
        if !hit {
            if self.abbrev_cache.len() >= 65536usize {
                self.abbrev_cache.clear();
            }
            let _ = self.abbrev_cache.insert(t.index(), res);
        }
        res
    }

    fn unfold_abbrevs_step(&mut self, t: TermId, next: u32) -> TermId with Alloc + div
        decreases next
    {
        let head = self.app_head(t);
        // A `keeps_folded` head stays; its arguments are still unfolded below.
        if !self.keeps_folded(t, next) {
            if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                if let Option::Some(def_val) = self.abbrev_by_cic_name.get(&name.index()) {
                    let mut cur = *def_val;
                    if head != t {
                        let (_, args) = self.unfold_app_head(t);
                        for ai in 0usize..args.len() {
                            match self.arena.term_node(cur) {
                                TermNode::Lam { body, .. } => {
                                    cur = match instantiate1(&mut self.arena, body, args[ai]) {
                                        Result::Ok(r) => r,
                                        Result::Err(_) => self.arena.app(cur, args[ai]),
                                    };
                                }
                                _ => cur = self.arena.app(cur, args[ai]),
                            }
                        }
                    }
                    return self.unfold_abbrevs(cur, next);
                }
            }
        }
        match self.arena.term_node(t) {
            TermNode::App { fun, arg } => {
                let f2 = self.unfold_abbrevs(fun, next);
                let a2 = self.unfold_abbrevs(arg, next);
                if f2 == fun && a2 == arg {
                    t
                } else {
                    match self.arena.term_node(f2) {
                        TermNode::Lam { body, .. } => match instantiate1(&mut self.arena, body, a2) {
                            Result::Ok(r) => self.unfold_abbrevs(r, next),
                            Result::Err(_) => self.arena.app(f2, a2),
                        },
                        _ => self.arena.app(f2, a2),
                    }
                }
            }
            TermNode::Proj { struct_name, field_idx, expr } => {
                let e2 = self.unfold_abbrevs(expr, next);
                if self.helpers.prod_emitted {
                    if let Option::Some((eh, _, _, a2, a3)) = self.unfold_app4(e2) {
                        if let TermNode::Const { name, .. } = self.arena.term_node(eh) {
                            if name == self.helpers.prod_mk_name {
                                if field_idx == 0u32 {
                                    return a2;
                                } else if field_idx == 1u32 {
                                    return a3;
                                }
                            }
                        }
                    }
                }
                if e2 == expr { t } else { self.arena.proj(struct_name, field_idx, e2) }
            }
            _ => t,
        }
    }

    pub(crate) fn is_def_eq(&mut self, a: TermId, b: TermId) -> bool with Alloc + div {
        if a == b {
            return true;
        }
        if !self.prop_head_compatible(a, b) {
            return false;
        }
        let ai = a.index();
        let bi = b.index();
        let key: u64 = if ai <= bi {
            ((ai as u64) << 32u32) | (bi as u64)
        } else {
            ((bi as u64) << 32u32) | (ai as u64)
        };
        if let Option::Some(cached) = self.def_eq_cache.get(&key) {
            return *cached;
        }
        let res = self.is_def_eq_uncached(a, b);
        if self.def_eq_cache.len() >= 131072usize {
            self.def_eq_cache.clear();
        }
        let _ = self.def_eq_cache.insert(key, res);
        res
    }

    fn is_def_eq_uncached(&mut self, a: TermId, b: TermId) -> bool with Alloc + div {
        let aa = self.unfold_abbrevs(a, 16u32);
        let bb = self.unfold_abbrevs(b, 16u32);
        if aa == bb {
            return true;
        }
        if !self.prop_head_compatible(aa, bb) {
            return false;
        }
        // Fast reject: two distinct non-abbrev logical heads (e.g. `Eq` vs `And` vs `ForallE`) or
        // distinct `ForallE` vs `Const` cannot be definitionally equal.
        let (ah, aarity) = self.app_head_and_arity(aa);
        let (bh, barity) = self.app_head_and_arity(bb);
        match (self.arena.term_node(ah), self.arena.term_node(bh)) {
            (TermNode::ForallE { .. }, TermNode::Const { name, .. }) => {
                if !self.def_by_cic_name.contains_key(&name.index()) {
                    return false;
                }
            }
            (TermNode::Const { name, .. }, TermNode::ForallE { .. }) => {
                if !self.def_by_cic_name.contains_key(&name.index()) {
                    return false;
                }
            }
            (TermNode::Const { name: na, .. }, TermNode::Const { name: nb, .. }) => {
                if na != nb && !self.def_by_cic_name.contains_key(&na.index()) && !self.def_by_cic_name.contains_key(&nb.index()) {
                    let a_prim = na == self.base.nm_eq || na == self.base.nm_and || na == self.base.nm_or
                        || na == self.base.nm_not || na == self.base.nm_iff || na == self.base.nm_exists
                        || na == self.base.nm_true || na == self.base.nm_false;
                    let b_prim = nb == self.base.nm_eq || nb == self.base.nm_and || nb == self.base.nm_or
                        || nb == self.base.nm_not || nb == self.base.nm_iff || nb == self.base.nm_exists
                        || nb == self.base.nm_true || nb == self.base.nm_false;
                    if a_prim && b_prim {
                        return false;
                    }
                }
                if na == nb && aarity == barity && aarity > 0usize
                    && self.def_by_cic_name.contains_key(&na.index())
                    && !self.abbrev_by_cic_name.contains_key(&na.index())
                {
                    let (_, aargs) = self.unfold_app_head(aa);
                    let (_, bargs) = self.unfold_app_head(bb);
                    if let (TermNode::FVar(_), TermNode::FVar(_)) = (self.arena.term_node(aargs[0usize]), self.arena.term_node(bargs[0usize])) {
                        for ai in 0usize..aargs.len() {
                            if let (TermNode::FVar(fa), TermNode::FVar(fb)) = (self.arena.term_node(aargs[ai]), self.arena.term_node(bargs[ai])) {
                                if fa != fb {
                                    return false;
                                }
                            }
                        }
                    }
                }
            }
            _ => {}
        }
        // Fast WHNF head check: if WHNF reduces to distinct rigid heads (e.g. stuck `Ind.rec` vs `Eq`/`And`/`ForallE`),
        // they cannot be definitionally equal — avoid normalizing all 13 arms of a stuck recursor!
        let whnf_lim = if !self.arena.has_fvar(aa) && !self.arena.has_fvar(bb) { 128u32 } else { 16u32 };
        let wa = self.reduce_whnf(aa, whnf_lim);
        let wb = self.reduce_whnf(bb, whnf_lim);
        if wa == wb {
            return true;
        }
        let wah = self.app_head(wa);
        let wbh = self.app_head(wb);
        match (self.arena.term_node(wah), self.arena.term_node(wbh)) {
            (TermNode::Const { name: wna, .. }, TermNode::Const { name: wnb, .. }) => {
                if wna != wnb {
                    let a_nat = wna == self.base.nm_nat_zero || wna == self.base.nm_nat_succ
                        || wna == self.base.nm_nat_add || wna == self.base.nm_nat_sub
                        || wna == self.base.nm_nat_mul || wna == self.base.nm_nat_div
                        || wna == self.base.nm_nat_mod || wna == self.base.nm_nat_pow;
                    let b_nat = wnb == self.base.nm_nat_zero || wnb == self.base.nm_nat_succ
                        || wnb == self.base.nm_nat_add || wnb == self.base.nm_nat_sub
                        || wnb == self.base.nm_nat_mul || wnb == self.base.nm_nat_div
                        || wnb == self.base.nm_nat_mod || wnb == self.base.nm_nat_pow;
                    if !a_nat && !b_nat && !self.def_by_cic_name.contains_key(&wna.index()) && !self.def_by_cic_name.contains_key(&wnb.index()) {
                        return false;
                    }
                }
            }
            (TermNode::ForallE { .. }, TermNode::Const { name: wnb, .. }) => {
                if !self.def_by_cic_name.contains_key(&wnb.index()) {
                    return false;
                }
            }
            (TermNode::Const { name: wna, .. }, TermNode::ForallE { .. }) => {
                if !self.def_by_cic_name.contains_key(&wna.index()) {
                    return false;
                }
            }
            _ => {}
        }
        let na = self.normalize_term(wa, 48u32);
        let nb = self.normalize_term(wb, 48u32);
        na == nb
    }

    // ---- General HIR `law` -> Exact CIC Proposition + Genuine Proof-Term Builder --------------------

    // ---- Hypothesis Context Management & Destructuring ----------------------------------------------

    pub(crate) fn assume_hyp(&mut self, st: &mut ProofState, pf: TermId, prop: TermId, depth: u32) with Alloc + div
        decreases depth
    {
        for i in 0usize..st.hyps.len() {
            if st.hyps[i].prop_term == prop {
                return;
            }
        }
        st.hyps.push(HypBind { proof_term: pf, prop_term: prop });
        if depth == 0u32 {
            return;
        }
        let next = depth - 1u32;
        // Forward-chaining modus ponens for non-dependent implications `A -> B`:
        // (1) If `prop` itself is `A -> B` and `A` is already in `st.hyps`, derive `B`.
        if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(prop) {
            if self.arena.loose_bvar_bound(body) == 0u32 {
                let hlen = st.hyps.len();
                for j in 0usize..hlen {
                    if st.hyps[j].prop_term == dom || self.is_def_eq(st.hyps[j].prop_term, dom) {
                        let mp_pf = self.arena.app(pf, st.hyps[j].proof_term);
                        self.assume_hyp(st, mp_pf, body, next);
                        break;
                    }
                }
            } else if dom == self.base.nat_ty && next >= 1u32 {
                for vi in 0usize..st.vars.len() {
                    if st.vars[vi].ty != self.base.nat_ty { continue; }
                    let vt = st.vars[vi].term;
                    if let Result::Ok(ip) = instantiate1(&mut self.arena, body, vt) { if let TermNode::ForallE { dom: adom, body: abody, .. } = self.arena.term_node(ip) { if self.arena.loose_bvar_bound(abody) == 0u32 { for hj in 0usize..st.hyps.len() { if st.hyps[hj].prop_term == adom || self.is_def_eq(st.hyps[hj].prop_term, adom) { self.assume_hyp(st, self.mk_app2(pf, vt, st.hyps[hj].proof_term), abody, next); break; } } } } }
                }
            }
        }
        // (2) If any existing hyp is `A -> B` and `A == prop`, derive `B`.
        let hlen2 = st.hyps.len();
        for j in 0usize..hlen2 {
            let jp = st.hyps[j].prop_term;
            let jpf = st.hyps[j].proof_term;
            if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(jp) {
                if self.arena.loose_bvar_bound(body) == 0u32 && (dom == prop || self.is_def_eq(dom, prop)) {
                    let mp_pf = self.arena.app(jpf, pf);
                    self.assume_hyp(st, mp_pf, body, next);
                }
            }
        }
        // Delta-unfold transparent unit predicate defs (e.g. `equiv`, `le`, `is_never_zero`, `levels_wf`) so
        // their logical structure (`ForallE`, `And`, `Eq`, `Not`, `Iff`) is immediately visible to `prove_goal`!
        // Skip pushing stuck recursor expansions (e.g. `Ind.rec ... fvar`) from recursive defs!
        let head0 = self.app_head(prop);
        if let TermNode::Const { name: hnm0, .. } = self.arena.term_node(head0) {
            if self.def_by_cic_name.contains_key(&hnm0.index()) {
                let unf = self.reduce_whnf(prop, 8u32);
                if unf != prop {
                    let mut is_stuck_rec = false;
                    let uh = self.app_head(unf);
                    if let TermNode::Const { name: unm, .. } = self.arena.term_node(uh) {
                        if self.rec_rule_spans.contains_key(&unm.index())
                            || unm == self.base.nm_nat_rec
                            || unm == self.base.nm_list_rec
                            || unm == self.base.nm_bool_rec
                        {
                            is_stuck_rec = true;
                        }
                    }
                    if !is_stuck_rec {
                        self.assume_hyp(st, pf, unf, next);
                    }
                }
            }
        }
        if let Option::Some((head, a0, a1)) = self.unfold_app2(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                if name == self.base.nm_and {
                    let left_pf = self.mk_app3(self.base.and_left, a0, a1, pf);
                    let right_pf = self.mk_app3(self.base.and_right, a0, a1, pf);
                    self.assume_hyp(st, left_pf, a0, next);
                    self.assume_hyp(st, right_pf, a1, next);
                } else if name == self.base.nm_iff {
                    let mp_pf = self.mk_app3(self.helpers.iff_mp, a0, a1, pf);
                    let mpr_pf = self.mk_app3(self.helpers.iff_mpr, a0, a1, pf);
                    let ab = self.mk_arrow(a0, a1);
                    let ba = self.mk_arrow(a1, a0);
                    self.assume_hyp(st, mp_pf, ab, next);
                    self.assume_hyp(st, mpr_pf, ba, next);
                }
            }
        } else if let Option::Some((head, a0)) = self.unfold_app1(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                if name == self.base.nm_not {
                    if let Option::Some((ih, ia0, ia1)) = self.unfold_app2(a0) {
                        if let TermNode::Const { name: iname, .. } = self.arena.term_node(ih) {
                            if iname == self.base.nm_nat_le {
                                let lt_pf = self.mk_app3(self.base.nat_lt_of_not_le, ia0, ia1, pf);
                                let lt_p = self.mk_app2(self.base.nat_lt, ia1, ia0);
                                self.assume_hyp(st, lt_pf, lt_p, next);
                            } else if iname == self.base.nm_nat_lt {
                                self.ensure_foundational_helpers();
                                let le_pf = self.mk_app3(self.helpers.nat_le_of_not_lt, ia0, ia1, pf);
                                let le_p = self.mk_app2(self.base.nat_le, ia1, ia0);
                                self.assume_hyp(st, le_pf, le_p, next);
                            } else if iname == self.base.nm_and {
                                let (fa, ha) = self.fresh_fvar(); let (fb, hb) = self.fresh_fvar();
                                self.assume_hyp(st, self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ia0, fa, self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ia1, fb, self.arena.app(pf, self.mk_app4(self.base.and_intro, ia0, ia1, ha, hb)))), self.mk_arrow(ia0, self.arena.app(self.base.not_c, ia1)), next);
                            } else if iname == self.base.nm_or {
                                let (fa, ha) = self.fresh_fvar(); let (fb, hb) = self.fresh_fvar();
                                self.assume_hyp(st, self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ia0, fa, self.arena.app(pf, self.mk_app3(self.base.or_inl, ia0, ia1, ha))), self.arena.app(self.base.not_c, ia0), next);
                                self.assume_hyp(st, self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ia1, fb, self.arena.app(pf, self.mk_app3(self.base.or_inr, ia0, ia1, hb))), self.arena.app(self.base.not_c, ia1), next);
                            }
                        }
                    } else if let Option::Some((ih, ia0)) = self.unfold_app1(a0) {
                        if let TermNode::Const { name: iname, .. } = self.arena.term_node(ih) {
                            if iname == self.base.nm_not {
                                if let Option::Some(dec) = self.build_decidable(ia0, 8u32) {
                                    let ip = ia0; let not_in = self.arena.app(self.base.not_c, ip); let (fh1, h1) = self.fresh_fvar(); let (fh2, h2) = self.fresh_fvar();
                                    self.assume_hyp(st, self.mk_app5(self.base.decidable_by_cases_0, ip, ip, dec, self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ip, fh1, h1), self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_in, fh2, self.mk_app2(self.base.false_elim_0, ip, self.arena.app(pf, h2)))), ip, next);
                                }
                            }
                        }
                    } else if let Option::Some((ih, it0, ia0, ia1)) = self.unfold_app3(a0) {
                        if let TermNode::Const { name: iname, .. } = self.arena.term_node(ih) {
                            if iname == self.base.nm_eq && it0 == self.base.nat_ty {
                                let z = self.arena.nat_lit(0u64);
                                if self.try_nat_lit(ia1) == Option::Some(0u64) {
                                    let lt_pf = self.mk_app2(self.base.nat_zero_lt_of_ne_zero, ia0, pf);
                                    let lt_p = self.mk_app2(self.base.nat_lt, z, ia0);
                                    self.assume_hyp(st, lt_pf, lt_p, next);
                                } else if self.try_nat_lit(ia0) == Option::Some(0u64) {
                                    let (fhe, he) = self.fresh_fvar();
                                    let ne_r = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, self.mk_eq(self.base.nat_ty, ia1, z), fhe,
                                        self.arena.app(pf, self.mk_eq_symm(self.base.nat_ty, ia1, z, he)));
                                    let lt_pf = self.mk_app2(self.base.nat_zero_lt_of_ne_zero, ia1, ne_r);
                                    let lt_p = self.mk_app2(self.base.nat_lt, z, ia1);
                                    self.assume_hyp(st, lt_pf, lt_p, next);
                                }
                            }
                        }
                    }
                }
            }
        } else if let Option::Some((head, eq_ty, eq_lhs, eq_rhs)) = self.unfold_app3(prop) {
            if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                if name == self.base.nm_eq {
                    // Transitivity on shared LHS when LHS is an FVar or RHS is a constant/ctor/literal: `e = a` and `e = b` -> `a = b`!
                    let lhs_is_fvar = match self.arena.term_node(eq_lhs) { TermNode::FVar(_) => true, _ => false };
                    let rhs_is_fvar = match self.arena.term_node(eq_rhs) { TermNode::FVar(_) => true, _ => false };
                    let do_shared_lhs = lhs_is_fvar
                        || match self.arena.term_node(eq_rhs) {
                            TermNode::Const { .. } | TermNode::NatLit(_) => true,
                            _ => false,
                        };
                    if do_shared_lhs {
                        let hlen_eq = st.hyps.len();
                        for j in 0usize..hlen_eq {
                            if let Option::Some((jh, ja0, ja1, ja2)) = self.unfold_app3(st.hyps[j].prop_term) {
                                if let TermNode::Const { name: jn, .. } = self.arena.term_node(jh) {
                                    if jn == self.base.nm_eq && ja0 == eq_ty && ja1 == eq_lhs && ja2 != eq_rhs {
                                        let sym_pf = self.mk_eq_symm(eq_ty, eq_lhs, eq_rhs, pf);
                                        let tr_pf = self.mk_eq_trans(eq_ty, eq_rhs, eq_lhs, ja2, sym_pf, st.hyps[j].proof_term);
                                        let tr_p = self.mk_eq(eq_ty, eq_rhs, ja2);
                                        self.assume_hyp(st, tr_pf, tr_p, next);
                                    }
                                }
                            }
                        }
                    }
                    if eq_ty == self.base.bool_ty && eq_rhs == self.base.bool_true {
                        let lhs_w = self.reduce_whnf(eq_lhs, 8u32);
                        self.assume_decided_string_eq(st, lhs_w, pf, next);
                        let (bt, btr, bfa, d) = (self.base.bool_ty, self.base.bool_true, self.base.bool_false, BinderInfo::Default);
                        if let Option::Some((lhead, la0, la1)) = self.unfold_app2(lhs_w) {
                            if let TermNode::Const { name: lname, .. } = self.arena.term_node(lhead) {
                                if lname == self.base.nm_nat_ble {
                                    let le_pf = self.mk_app3(self.base.nat_le_of_ble_eq_true, la0, la1, pf);
                                    let le_p = self.mk_app2(self.base.nat_le, la0, la1);
                                    self.assume_hyp(st, le_pf, le_p, next);
                                } else if lname == self.base.nm_nat_beq {
                                    let eq_pf = self.mk_app3(self.base.nat_eq_of_beq_eq_true, la0, la1, pf);
                                    let eq_p = self.mk_eq(self.base.nat_ty, la0, la1);
                                    self.assume_hyp(st, eq_pf, eq_p, next);
                                } else if lname == self.base.nm_bool_and {
                                    let (fx, x) = self.fresh_fvar();
                                    let p_and = self.mk_app2(self.base.and_c, self.mk_eq(bt, x, btr), self.mk_eq(bt, la1, btr));
                                    let mot = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_arrow(self.mk_eq(bt, self.mk_app2(self.base.bool_and, x, la1), btr), p_and));
                                    let (fhf, hf) = self.fresh_fvar();
                                    let g_f = self.mk_app2(self.base.and_c, self.mk_eq(bt, bfa, btr), self.mk_eq(bt, la1, btr));
                                    let fals_f = self.arena.app(self.mk_app2(self.base.bool_ne_true_of_eq_false, btr, self.mk_eq_symm(bt, bfa, btr, hf)), self.mk_eq_refl(bt, btr));
                                    let br_f = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, bfa, btr), fhf, self.mk_app2(self.base.false_elim_0, g_f, fals_f));
                                    let (fht, ht) = self.fresh_fvar();
                                    let br_t = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, la1, btr), fht, self.mk_app4(self.base.and_intro, self.mk_eq(bt, btr, btr), self.mk_eq(bt, la1, btr), self.mk_eq_refl(bt, btr), ht));
                                    let and_pf = self.arena.app(self.mk_app4(self.base.bool_rec_0, mot, br_f, br_t, la0), pf);
                                    let p0 = self.mk_eq(bt, la0, btr);
                                    let p1 = self.mk_eq(bt, la1, btr);
                                    self.assume_hyp(st, self.mk_app3(self.base.and_left, p0, p1, and_pf), p0, next);
                                    self.assume_hyp(st, self.mk_app3(self.base.and_right, p0, p1, and_pf), p1, next);
                                } else if lname == self.base.nm_bool_or {
                                    let (fx, x) = self.fresh_fvar();
                                    let p_or = self.mk_app2(self.base.or_c, self.mk_eq(bt, x, btr), self.mk_eq(bt, la1, btr));
                                    let mot = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_arrow(self.mk_eq(bt, self.mk_app2(self.base.bool_or, x, la1), btr), p_or));
                                    let (fhf, hf) = self.fresh_fvar();
                                    let br_f = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, la1, btr), fhf, self.mk_app3(self.base.or_inr, self.mk_eq(bt, bfa, btr), self.mk_eq(bt, la1, btr), hf));
                                    let (fht, _) = self.fresh_fvar();
                                    let br_t = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, btr, btr), fht, self.mk_app3(self.base.or_inl, self.mk_eq(bt, btr, btr), self.mk_eq(bt, la1, btr), self.mk_eq_refl(bt, btr)));
                                    let or_pf = self.arena.app(self.mk_app4(self.base.bool_rec_0, mot, br_f, br_t, la0), pf);
                                    let or_p = self.mk_app2(self.base.or_c, self.mk_eq(bt, la0, btr), self.mk_eq(bt, la1, btr));
                                    self.assume_hyp(st, or_pf, or_p, next);
                                }
                            }
                        } else if let Option::Some((lhead, la0)) = self.unfold_app1(lhs_w) {
                            if let TermNode::Const { name: lname, .. } = self.arena.term_node(lhead) {
                                if lname == self.base.nm_bool_not {
                                    let (fx, x) = self.fresh_fvar();
                                    let mot = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_arrow(self.mk_eq(bt, self.arena.app(self.base.bool_not, x), btr), self.arena.app(self.base.not_c, self.mk_eq(bt, x, btr))));
                                    let (fhf, _) = self.fresh_fvar(); let (fhf2, hf2) = self.fresh_fvar();
                                    let br_f = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, btr, btr), fhf,
                                        self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, bfa, btr), fhf2,
                                            self.arena.app(self.mk_app2(self.base.bool_ne_true_of_eq_false, btr, self.mk_eq_symm(bt, bfa, btr, hf2)), self.mk_eq_refl(bt, btr))));
                                    let (fht, ht) = self.fresh_fvar(); let (fht2, _) = self.fresh_fvar();
                                    let br_t = self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, bfa, btr), fht,
                                        self.mk_lam_fv(self.base.nm_h, d, self.mk_eq(bt, btr, btr), fht2,
                                            self.arena.app(self.mk_app2(self.base.bool_ne_true_of_eq_false, btr, self.mk_eq_symm(bt, bfa, btr, ht)), self.mk_eq_refl(bt, btr))));
                                    let not_pf = self.arena.app(self.mk_app4(self.base.bool_rec_0, mot, br_f, br_t, la0), pf);
                                    let not_p = self.arena.app(self.base.not_c, self.mk_eq(bt, la0, btr));
                                    self.assume_hyp(st, not_pf, not_p, next);
                                }
                            }
                        }
                    } else if eq_ty == self.base.nat_ty {
                        if !lhs_is_fvar && !rhs_is_fvar {
                            let na = self.normalize_term(eq_lhs, 8u32);
                            let nb = self.normalize_term(eq_rhs, 8u32);
                            if let (TermNode::App { fun: f1, arg: a1 }, TermNode::App { fun: f2, arg: a2 }) =
                                (self.arena.term_node(na), self.arena.term_node(nb))
                            {
                                if f1 == self.base.nat_succ && f2 == self.base.nat_succ {
                                    self.ensure_foundational_helpers();
                                    let eq_pf = self.mk_app3(self.helpers.nat_succ_inj, a1, a2, pf);
                                    let eq_p = self.mk_eq(self.base.nat_ty, a1, a2);
                                    self.assume_hyp(st, eq_pf, eq_p, next);
                                }
                            }
                        }
                    } else if eq_ty == self.base.string_ty {
                        self.assume_distinct_string_lits(st, eq_lhs, eq_rhs, pf, next);
                    } else if !lhs_is_fvar && !rhs_is_fvar {
                        // Constructor injectivity for `List.cons` and arbitrary unit inductives (lazy: skip if LHS is not a ctor!).
                        let nl = self.reduce_whnf(self.unfold_abbrevs(eq_lhs, 8u32), 64u32);
                        let lh = self.app_head(nl);
                        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
                            let is_ctor_l = ln == self.base.nm_list_cons || self.find_induct_item_by_ctor_name(ln).is_some();
                            if is_ctor_l {
                                let nr = self.reduce_whnf(self.unfold_abbrevs(eq_rhs, 8u32), 64u32);
                                let rh = self.app_head(nr);
                                if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
                                    if ln == rn {
                                        if ln == self.base.nm_list_cons {
                                            if let (Option::Some((_, a, l1, l2)), Option::Some((_, _, r1, r2))) =
                                                (self.unfold_app3(nl), self.unfold_app3(nr))
                                            {
                                                self.ensure_list_helpers();
                                                let list_a = self.arena.app(self.base.list_0, a);
                                                if l1 != r1 {
                                                    let h_pf = self.mk_app6(self.helpers.list_cons_inj_head, a, l1, r1, l2, r2, pf);
                                                    let h_p = self.mk_eq(a, l1, r1);
                                                    self.assume_hyp(st, h_pf, h_p, next);
                                                }
                                                if l2 != r2 {
                                                    let t_pf = self.mk_app6(self.helpers.list_cons_inj_tail, a, l1, r1, l2, r2, pf);
                                                    let t_p = self.mk_eq(list_a, l2, r2);
                                                    self.assume_hyp(st, t_pf, t_p, next);
                                                }
                                            }
                                        } else if let Option::Some(ind_key) = self.find_induct_item_by_ctor_name(ln) {
                                            let (_, la) = self.unfold_app_head(nl);
                                            let (_, ra) = self.unfold_app_head(nr);
                                            self.assume_ctor_injectivity(st, ind_key, eq_ty, nl, nr, ln, la.as_slice(), ra.as_slice(), pf, next);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    fn assume_ctor_injectivity(
        &mut self,
        st: &mut ProofState,
        ind_key: u32,
        ind_ty: TermId,
        lhs: TermId,
        rhs: TermId,
        ctor_name: NameId,
        largs: &[TermId],
        rargs: &[TermId],
        heq: TermId,
        depth: u32,
    ) with Alloc + div {
        if largs.len() != rargs.len() {
            return;
        }
        let mut rec_name = NameId::ANONYMOUS;
        let mut num_params: usize = 0usize;
        let mut num_ctors: usize = 0usize;
        let mut target_cidx: usize = 0usize;
        let mut found_ctor = false;
        let mut ctor_field_lists = Vec::<Vec<(NameId, TermId, bool)>>::new();
        if let Option::Some(im) = self.inducts.get(&ind_key) {
            rec_name = im.rec_name;
            num_params = im.num_params as usize;
            num_ctors = im.ctors.len();
            for ci in 0usize..im.ctors.len() {
                if im.ctors[ci].cic_name == ctor_name {
                    target_cidx = ci;
                    found_ctor = true;
                }
                let mut fl = Vec::<(NameId, TermId, bool)>::with_capacity(im.ctors[ci].fields.len());
                for fi in 0usize..im.ctors[ci].fields.len() {
                    fl.push((im.ctors[ci].fields[fi].name, im.ctors[ci].fields[fi].ty, im.ctors[ci].fields[fi].is_rec));
                }
                ctor_field_lists.push(fl);
            }
        }
        if !found_ctor || largs.len() != num_params + ctor_field_lists[target_cidx].len() {
            return;
        }
        let (_, targs) = self.unfold_app_head(ind_ty);
        let nfields = ctor_field_lists[target_cidx].len();
        for fj in 0usize..nfields {
            let aj = largs[num_params + fj];
            let bj = rargs[num_params + fj];
            if aj == bj {
                continue;
            }
            let fty = ctor_field_lists[target_cidx][fj].1;
            let (ft, t) = self.fresh_fvar();
            let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, ind_ty, ft, fty);
            let mut proj_app = self.arena.const_term(rec_name, &[self.base.lvl_one]);
            for pi in 0usize..num_params {
                if pi < targs.len() {
                    proj_app = self.arena.app(proj_app, targs[pi]);
                }
            }
            proj_app = self.arena.app(proj_app, mot);
            for ci in 0usize..num_ctors {
                let fl = &ctor_field_lists[ci];
                let mut f_fvs = Vec::<(NameId, FVarId, TermId, TermId)>::with_capacity(fl.len());
                let mut rec_count: usize = 0usize;
                for fi in 0usize..fl.len() {
                    let (fv, fv_t) = self.fresh_fvar();
                    f_fvs.push((fl[fi].0, fv, fv_t, fl[fi].1));
                    if fl[fi].2 { rec_count += 1usize; }
                }
                let mut body = if ci == target_cidx { f_fvs[fj].2 } else { aj };
                for _ in 0usize..rec_count {
                    let (fih, _) = self.fresh_fvar();
                    body = self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, fty, fih, body);
                }
                let mut fi2 = f_fvs.len();
                while fi2 > 0usize decreases fi2 {
                    fi2 -= 1usize;
                    body = self.mk_lam_fv(f_fvs[fi2].0, BinderInfo::Default, f_fvs[fi2].3, f_fvs[fi2].1, body);
                }
                proj_app = self.arena.app(proj_app, body);
            }
            let proj_fn = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, ind_ty, ft, self.arena.app(proj_app, t));
            let eq_j_pf = self.mk_congr_arg(ind_ty, fty, lhs, rhs, proj_fn, heq);
            let eq_j_p = self.mk_eq(fty, aj, bj);
            self.assume_hyp(st, eq_j_pf, eq_j_p, depth);
        }
    }

    // ---- General Automated CIC Proof-Term Synthesizer (`prove_goal`) --------------------------------

    /// Constructs a genuine CIC proof term for `goal` under `st`, or returns `Result::Err(reason)`.
    /// NEVER produces a placeholder term!
    pub fn prove_goal(
        &mut self,
        st: &mut ProofState,
        goal: TermId,
        depth: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        if depth == 0u32 {
            return Result::Err(String::from_str("proof search depth limit reached"));
        }
        let next = depth - 1u32;

        // 0. Trivial `True` and direct hypothesis match (fast exact pass, then definitional equality).
        if goal == self.base.true_ty {
            return Result::Ok(self.base.true_intro);
        }
        for i in 0usize..st.hyps.len() {
            if st.hyps[i].prop_term == goal {
                return Result::Ok(st.hyps[i].proof_term);
            }
        }
        let (fg_key, fg_tag) = st.state_goal_fingerprint(goal);
        if let Option::Some(packed) = self.failed_goals.get(&fg_key) {
            let tag = u32::truncate(*packed >> 32u32);
            let max_d = u32::truncate(*packed & 4294967295u64);
            if tag == fg_tag && max_d >= depth {
                return Result::Err(String::from_str("cached failed proof goal"));
            }
        }
        let res = self.prove_goal_uncached(st, goal, depth, next);
        if let Result::Err(_) = &res {
            if self.failed_goals.len() >= 32768usize {
                self.failed_goals.clear();
            }
            let packed = ((fg_tag as u64) << 32u32) | (depth as u64);
            let _ = self.failed_goals.insert(fg_key, packed);
        }
        res
    }

    fn prove_goal_uncached(
        &mut self,
        st: &mut ProofState,
        goal: TermId,
        depth: u32,
        next: u32,
    ) -> Result<TermId, String> with Alloc + div
        decreases depth
    {
        for i in 0usize..st.hyps.len() {
            if self.is_def_eq(st.hyps[i].prop_term, goal) {
                return Result::Ok(st.hyps[i].proof_term);
            }
        }

        // 1. Ex falso / contradiction in hypotheses (cached per hypothesis set when `goal != False`).
        let need_contra = goal == self.base.false_ty || st.contra_checked_len != st.hyps.len() + 1usize;
        if need_contra {
            if let Option::Some(pf) = self.try_prove_by_contradiction(st, goal) {
                return Result::Ok(pf);
            }
            if goal != self.base.false_ty {
                st.contra_checked_len = st.hyps.len() + 1usize;
            }
        }

        // 1b. If `goal` is a unit predicate applied to a constructor (e.g. `is_def_eq_deriv_valid (AppDF ...)`)
        //     whose WHNF immediately reduces to a logical connective (`And`/`ForallE`/`Iff`/`True`/`False`),
        //     unfold it before searching rewrites or splitting `ite`.
        let ghead0 = self.app_head(goal);
        if let TermNode::Const { name: gnm0, .. } = self.arena.term_node(ghead0) {
            if self.def_by_cic_name.contains_key(&gnm0.index()) {
                let whnf_g = self.reduce_whnf(goal, 8u32);
                if whnf_g != goal {
                    let is_conn = match self.arena.term_node(whnf_g) {
                        TermNode::ForallE { .. } => true,
                        _ => {
                            let wh = self.app_head(whnf_g);
                            match self.arena.term_node(wh) {
                                TermNode::Const { name: wn, .. } => {
                                    wn == self.base.nm_and || wn == self.base.nm_iff
                                        || wn == self.base.nm_true || wn == self.base.nm_false
                                        || wn == self.base.nm_not
                                }
                                _ => false,
                            }
                        }
                    };
                    if is_conn {
                        return self.prove_goal(st, whnf_g, next);
                    }
                }
            }
        }

        // 2. Introduction rules (`ForallE`, `And`, `Iff`, `Not`, `Exists`).
        match self.arena.term_node(goal) {
            TermNode::ForallE { bi, dom, body } => {
                let bnm = self.arena.binder_display_name(goal);
                let (fv, ft) = self.fresh_fvar();
                let opened = match open_binder(&mut self.arena, body, fv) {
                    Result::Ok(t) => t,
                    Result::Err(_) => return Result::Err(String::from_str("failed to open forall binder")),
                };
                let mut st2 = st.clone_state();
                if self.is_prop_type_term(dom) || self.arena.loose_bvar_bound(body) == 0u32 {
                    self.assume_hyp(&mut st2, ft, dom, 6u32);
                } else {
                    st2.vars.push(VarBind { fvar: fv, term: ft, ty: dom });
                    // Automatically instantiate any universal hypotheses `h : forall (x : dom), P x` with `ft` (and `Nat.succ ft` for `Nat`!).
                    let hlen = st2.hyps.len();
                    for hi in 0usize..hlen {
                        let hp = st2.hyps[hi].prop_term;
                        let hpf = st2.hyps[hi].proof_term;
                        if let TermNode::ForallE { dom: hdom, body: hbody, .. } = self.arena.term_node(hp) {
                            if hdom == dom && self.arena.loose_bvar_bound(hbody) > 0u32 {
                                if let Result::Ok(inst_p) = instantiate1(&mut self.arena, hbody, ft) {
                                    let inst_pf = self.arena.app(hpf, ft);
                                    self.assume_hyp(&mut st2, inst_pf, inst_p, 3u32);
                                }
                                if dom == self.base.nat_ty {
                                    let sft = self.arena.app(self.base.nat_succ, ft);
                                    if let Result::Ok(inst_p2) = instantiate1(&mut self.arena, hbody, sft) {
                                        let inst_pf2 = self.arena.app(hpf, sft);
                                        self.assume_hyp(&mut st2, inst_pf2, inst_p2, 3u32);
                                    }
                                }
                            }
                        }
                    }
                }
                let pf_body = self.prove_goal(&mut st2, opened, next)?;
                return Result::Ok(self.mk_lam_fv(bnm, bi, dom, fv, pf_body));
            }
            _ => {}
        }

        if let Option::Some((ghead, ga0, ga1)) = self.unfold_app2(goal) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ghead) {
                if name == self.base.nm_and {
                    let p1 = self.prove_goal(st, ga0, next)?;
                    let p2 = self.prove_goal(st, ga1, next)?;
                    return Result::Ok(self.mk_app4(self.base.and_intro, ga0, ga1, p1, p2));
                }
                if name == self.base.nm_iff {
                    if self.is_def_eq(ga0, ga1) {
                        return Result::Ok(self.arena.app(self.helpers.iff_refl, ga0));
                    }
                    let mp_ty = self.mk_arrow(ga0, ga1);
                    let mpr_ty = self.mk_arrow(ga1, ga0);
                    let mp = self.prove_goal(st, mp_ty, next)?;
                    let mpr = self.prove_goal(st, mpr_ty, next)?;
                    return Result::Ok(self.mk_app4(self.base.iff_intro, ga0, ga1, mp, mpr));
                }
                if name == self.base.nm_or {
                    if let Result::Ok(pl) = self.prove_goal(st, ga0, next) {
                        return Result::Ok(self.mk_app3(self.base.or_inl, ga0, ga1, pl));
                    }
                    if let Result::Ok(pr) = self.prove_goal(st, ga1, next) {
                        return Result::Ok(self.mk_app3(self.base.or_inr, ga0, ga1, pr));
                    }
                    if depth >= 2u32 {
                        if let Option::Some(dec) = self.build_decidable(ga0, 8u32) {
                            let not_a = self.arena.app(self.base.not_c, ga0);
                            let (fh_t, ht) = self.fresh_fvar();
                            let (fh_f, hf) = self.fresh_fvar();
                            let mut st_f = st.clone_state();
                            self.assume_hyp(&mut st_f, hf, not_a, 4u32);
                            if let Result::Ok(pf_r) = self.prove_goal(&mut st_f, ga1, next) {
                                let d = BinderInfo::Default;
                                let br_t = self.mk_lam_fv(self.base.nm_h, d, ga0, fh_t, self.mk_app3(self.base.or_inl, ga0, ga1, ht));
                                let br_f = self.mk_lam_fv(self.base.nm_h, d, not_a, fh_f, self.mk_app3(self.base.or_inr, ga0, ga1, pf_r));
                                return Result::Ok(self.mk_app5(self.base.decidable_by_cases_0, ga0, goal, dec, br_t, br_f));
                            }
                        }
                    }
                }
                if name == self.base.nm_exists {
                    if let Option::Some(pf) = self.try_prove_exists(st, ga0, ga1, next) {
                        return Result::Ok(pf);
                    }
                }
            }
        } else if let Option::Some((ghead, ga0)) = self.unfold_app1(goal) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ghead) {
                if name == self.base.nm_not {
                    if let Option::Some((ih, ia0, ia1)) = self.unfold_app2(ga0) {
                        if let TermNode::Const { name: iname, .. } = self.arena.term_node(ih) {
                            if iname == self.base.nm_nat_lt {
                                if let Option::Some(hle) = self.try_prove_nat_le(st, ia1, ia0, next) {
                                    return Result::Ok(self.mk_app3(self.helpers.nat_not_lt_of_le, ia0, ia1, hle));
                                }
                            }
                        }
                    }
                    let (fh, ht) = self.fresh_fvar();
                    let mut st2 = st.clone_state();
                    self.assume_hyp(&mut st2, ht, ga0, 4u32);
                    let pf_f = self.prove_goal(&mut st2, self.base.false_ty, next)?;
                    return Result::Ok(self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, ga0, fh, pf_f));
                }
            }
        }

        // 3. Modus ponens / universal instantiation from hypotheses (e.g. IH or `h : A -> goal`).
        if let Option::Some(pf) = self.try_prove_from_hyps(st, goal, next) {
            return Result::Ok(pf);
        }

        // 4. Case split on `Or` / `Exists` / `ite Prop` hypotheses in context.
        if depth >= 2u32 {
            let mut i = st.hyps.len();
            while i > 0usize decreases i {
                i -= 1usize;
                let hp_i = st.hyps[i].prop_term;
                if let Option::Some((hh, ha0, ha1)) = self.unfold_app2(hp_i) {
                    if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                        if name == self.base.nm_or {
                            let hpf = st.hyps[i].proof_term;
                            let a_p = ha0;
                            let b_p = ha1;
                            let (fa, ha) = self.fresh_fvar();
                            let mut st_a = st.clone_state();
                            st_a.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                            self.assume_hyp(&mut st_a, ha, a_p, 6u32);
                            if let Result::Ok(pf_a) = self.prove_goal(&mut st_a, goal, next) {
                                let (fb, hb) = self.fresh_fvar();
                                let mut st_b = st.clone_state();
                                st_b.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                self.assume_hyp(&mut st_b, hb, b_p, 6u32);
                                if let Result::Ok(pf_b) = self.prove_goal(&mut st_b, goal, next) {
                                    let la = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, a_p, fa, pf_a);
                                    let lb = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, b_p, fb, pf_b);
                                    return Result::Ok(self.mk_app6(self.base.or_elim, a_p, b_p, goal, hpf, la, lb));
                                }
                            }
                        } else if name == self.base.nm_exists {
                            let hpf = st.hyps[i].proof_term;
                            let ex_ty = hp_i;
                            let w_ty = ha0;
                            let pred = ha1;
                            let (fw, wt) = self.fresh_fvar();
                            let body_p = match self.arena.term_node(pred) {
                                TermNode::Lam { body, .. } => match instantiate1(&mut self.arena, body, wt) {
                                    Result::Ok(r) => r,
                                    Result::Err(_) => self.reduce_whnf(self.arena.app(pred, wt), 8u32),
                                },
                                _ => self.reduce_whnf(self.arena.app(pred, wt), 8u32),
                            };
                            let (fh, ht) = self.fresh_fvar();
                            let mut st2 = st.clone_state();
                            st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                            st2.vars.push(VarBind { fvar: fw, term: wt, ty: w_ty });
                            self.assume_hyp(&mut st2, ht, body_p, 4u32);
                            let hlen_ex = st2.hyps.len();
                            for hi in 0usize..hlen_ex {
                                let hp = st2.hyps[hi].prop_term;
                                let hpf_u = st2.hyps[hi].proof_term;
                                if let TermNode::ForallE { dom: hdom, body: hbody, .. } = self.arena.term_node(hp) {
                                    if hdom == w_ty && self.arena.loose_bvar_bound(hbody) > 0u32 {
                                        if let Result::Ok(inst_p) = instantiate1(&mut self.arena, hbody, wt) {
                                            let inst_pf = self.arena.app(hpf_u, wt);
                                            self.assume_hyp(&mut st2, inst_pf, inst_p, 3u32);
                                        }
                                    }
                                }
                            }
                            if let Result::Ok(pf_inner) = self.prove_goal(&mut st2, goal, next) {
                                let (fm, _) = self.fresh_fvar();
                                let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, ex_ty, fm, goal);
                                let minor = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, w_ty, fw,
                                    self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, body_p, fh, pf_inner));
                                return Result::Ok(self.mk_app5(self.base.exists_rec_1, w_ty, pred, mot, minor, hpf));
                            }
                        }
                    }
                } else if let Option::Some((hh, ha0, ha1, ha2, ha3, ha4)) = self.unfold_app5(hp_i) {
                    if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                        if name == self.base.nm_ite && ha0 == self.base.prop_ty {
                            let hpf = st.hyps[i].proof_term;
                            let ite_t = hp_i;
                            let cond = ha1;
                            let dec = ha2;
                            let a_p = ha3;
                            let b_p = ha4;
                            let (fx_id, x_id) = self.fresh_fvar();
                            let id_mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, self.base.prop_ty, fx_id, x_id);
                            if let Result::Ok(hc) = self.prove_goal(st, cond, 3u32) {
                                let eq_t = self.mk_app6(self.base.ite_eq_left_1, cond, dec, hc, self.base.prop_ty, a_p, b_p);
                                let pf_a = self.mk_eq_ndrec(self.base.prop_ty, ite_t, id_mot, hpf, a_p, eq_t);
                                let mut st2 = st.clone_state();
                                st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                self.assume_hyp(&mut st2, pf_a, a_p, 4u32);
                                if let Result::Ok(pf_res) = self.prove_goal(&mut st2, goal, next) {
                                    return Result::Ok(pf_res);
                                }
                            } else {
                                let not_c = self.arena.app(self.base.not_c, cond);
                                if let Result::Ok(hnc) = self.prove_goal(st, not_c, 3u32) {
                                    let eq_f = self.mk_app6(self.base.ite_eq_right_1, cond, dec, hnc, self.base.prop_ty, a_p, b_p);
                                    let pf_b = self.mk_eq_ndrec(self.base.prop_ty, ite_t, id_mot, hpf, b_p, eq_f);
                                    let mut st2 = st.clone_state();
                                    st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                    self.assume_hyp(&mut st2, pf_b, b_p, 4u32);
                                    if let Result::Ok(pf_res) = self.prove_goal(&mut st2, goal, next) {
                                        return Result::Ok(pf_res);
                                    }
                                } else {
                                    let (fh_t, ht) = self.fresh_fvar();
                                    let eq_t = self.mk_app6(self.base.ite_eq_left_1, cond, dec, ht, self.base.prop_ty, a_p, b_p);
                                    let pf_a = self.mk_eq_ndrec(self.base.prop_ty, ite_t, id_mot, hpf, a_p, eq_t);
                                    let mut st_t = st.clone_state();
                                    st_t.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                    self.assume_hyp(&mut st_t, ht, cond, 3u32);
                                    self.assume_hyp(&mut st_t, pf_a, a_p, 4u32);
                                    if let Result::Ok(res_t) = self.prove_goal(&mut st_t, goal, next) {
                                        let (fh_f, hf) = self.fresh_fvar();
                                        let eq_f = self.mk_app6(self.base.ite_eq_right_1, cond, dec, hf, self.base.prop_ty, a_p, b_p);
                                        let pf_b = self.mk_eq_ndrec(self.base.prop_ty, ite_t, id_mot, hpf, b_p, eq_f);
                                        let mut st_f = st.clone_state();
                                        st_f.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                        self.assume_hyp(&mut st_f, hf, not_c, 3u32);
                                        self.assume_hyp(&mut st_f, pf_b, b_p, 4u32);
                                        if let Result::Ok(res_f) = self.prove_goal(&mut st_f, goal, next) {
                                            let lt = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cond, fh_t, res_t);
                                            let lf = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fh_f, res_f);
                                            return Result::Ok(self.mk_app5(self.base.decidable_by_cases_0, cond, goal, dec, lt, lf));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 4b. Equality rewriting from hypotheses (`h : Eq ty x y` where `x` or `norm(x)` occurs in `goal`)
        //     before `ite` case splitting, so induction hypotheses close congruence goals in one step!
        if let Option::Some(pf) = self.try_rewrite_with_eq_hyps(st, goal, next) {
            return Result::Ok(pf);
        }

        // 5. Equality and Nat order goals (`Eq`, `Nat.le`, `Nat.lt`) BEFORE splitting `ite`s inside subterms!
        if let Option::Some((ghead, ga0, ga1, ga2)) = self.unfold_app3(goal) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ghead) {
                if name == self.base.nm_eq {
                    if let Option::Some(pf) = self.try_prove_eq(st, ga0, ga1, ga2, next) {
                        return Result::Ok(pf);
                    }
                }
            }
        } else if let Option::Some((ghead, ga0, ga1)) = self.unfold_app2(goal) {
            if let TermNode::Const { name, .. } = self.arena.term_node(ghead) {
                if name == self.base.nm_nat_le {
                    if let Option::Some(pf) = self.try_prove_nat_le(st, ga0, ga1, next) {
                        return Result::Ok(pf);
                    }
                }
                if name == self.base.nm_nat_lt {
                    if let Option::Some(pf) = self.try_prove_nat_lt(st, ga0, ga1, next) {
                        return Result::Ok(pf);
                    }
                }
            }
        }

        // 6. Split on `ite` occurring inside `goal` via `Decidable.byCases`.
        if let Option::Some(pf) = self.try_split_ite_in_goal(st, goal, next) {
            return Result::Ok(pf);
        }

        // 7. `Int` variable case split (`Int.rec.{0}`) when `_int_*` helpers are active!
        if self.helpers.int_arith_emitted && depth >= 2u32 {
            let mut int_vi: Option<usize> = Option::None;
            for vi in 0usize..st.vars.len() {
                if st.vars[vi].ty == self.base.int_ty {
                    int_vi = Option::Some(vi);
                    break;
                }
            }
            if let Option::Some(vi) = int_vi {
                let v_fv = st.vars[vi].fvar;
                let v_t = st.vars[vi].term;
                let (nat, ity, d) = (self.base.nat_ty, self.base.int_ty, BinderInfo::Default);
                // Collect hyps that mention `v_fv` to abstract into the `Int.rec.{0}` motive.
                let mut dep_hyps = Vec::<(TermId, TermId)>::new();
                for hi in 0usize..st.hyps.len() {
                    if self.term_contains_fvar(st.hyps[hi].prop_term, v_fv) {
                        dep_hyps.push((st.hyps[hi].prop_term, st.hyps[hi].proof_term));
                    }
                }
                let mut mot_body = goal;
                let mut hi = dep_hyps.len();
                while hi > 0usize decreases hi {
                    hi -= 1usize;
                    mot_body = self.mk_arrow(dep_hyps[hi].0, mot_body);
                }
                let mot = self.mk_lam_fv(self.base.nm_x, d, ity, v_fv, mot_body);
                // Positive branch: `v := Int.ofNat n`
                let (fn_, n_t) = self.fresh_fvar();
                let pos_v = self.arena.app(self.base.int_of_nat, n_t);
                let mut st_pos = ProofState::new(st.law_item);
                for wi in 0usize..st.vars.len() {
                    if wi != vi { st_pos.vars.push(st.vars[wi]); }
                }
                st_pos.vars.push(VarBind { fvar: fn_, term: n_t, ty: nat });
                for hi0 in 0usize..st.hyps.len() {
                    if !self.term_contains_fvar(st.hyps[hi0].prop_term, v_fv) {
                        st_pos.hyps.push(st.hyps[hi0]);
                    }
                }
                let mut pos_h_binds = Vec::<(FVarId, TermId)>::with_capacity(dep_hyps.len());
                for di in 0usize..dep_hyps.len() {
                    let (fh, ht) = self.fresh_fvar();
                    let hp_pos = self.subst_fvar(dep_hyps[di].0, v_fv, pos_v);
                    pos_h_binds.push((fh, hp_pos));
                    let hp_pos_w = self.normalize_term(hp_pos, 16u32);
                    self.assume_hyp(&mut st_pos, ht, hp_pos_w, 4u32);
                }
                let goal_pos = self.subst_fvar(goal, v_fv, pos_v);
                if let Result::Ok(mut pf_pos) = self.prove_goal(&mut st_pos, goal_pos, next) {
                    let mut di = pos_h_binds.len();
                    while di > 0usize decreases di {
                        di -= 1usize;
                        pf_pos = self.mk_lam_fv(self.base.nm_h, d, pos_h_binds[di].1, pos_h_binds[di].0, pf_pos);
                    }
                    // Negative branch: `v := Int.negSucc k`
                    let (fk, k_t) = self.fresh_fvar();
                    let neg_v = self.arena.app(self.base.int_neg_succ, k_t);
                    let mut st_neg = ProofState::new(st.law_item);
                    for wi in 0usize..st.vars.len() {
                        if wi != vi { st_neg.vars.push(st.vars[wi]); }
                    }
                    st_neg.vars.push(VarBind { fvar: fk, term: k_t, ty: nat });
                    for hi0 in 0usize..st.hyps.len() {
                        if !self.term_contains_fvar(st.hyps[hi0].prop_term, v_fv) {
                            st_neg.hyps.push(st.hyps[hi0]);
                        }
                    }
                    let mut neg_h_binds = Vec::<(FVarId, TermId)>::with_capacity(dep_hyps.len());
                    for di0 in 0usize..dep_hyps.len() {
                        let (fh, ht) = self.fresh_fvar();
                        let hp_neg = self.subst_fvar(dep_hyps[di0].0, v_fv, neg_v);
                        neg_h_binds.push((fh, hp_neg));
                        let hp_neg_w = self.normalize_term(hp_neg, 16u32);
                        self.assume_hyp(&mut st_neg, ht, hp_neg_w, 4u32);
                    }
                    let goal_neg = self.subst_fvar(goal, v_fv, neg_v);
                    if let Result::Ok(mut pf_neg) = self.prove_goal(&mut st_neg, goal_neg, next) {
                        let mut di2 = neg_h_binds.len();
                        while di2 > 0usize decreases di2 {
                            di2 -= 1usize;
                            pf_neg = self.mk_lam_fv(self.base.nm_h, d, neg_h_binds[di2].1, neg_h_binds[di2].0, pf_neg);
                        }
                        let br_pos = self.mk_lam_fv(self.base.nm_x, d, nat, fn_, pf_pos);
                        let br_neg = self.mk_lam_fv(self.base.nm_x, d, nat, fk, pf_neg);
                        let mut res = self.mk_app4(self.base.int_rec_0, mot, br_pos, br_neg, v_t);
                        for di3 in 0usize..dep_hyps.len() {
                            res = self.arena.app(res, dep_hyps[di3].1);
                        }
                        return Result::Ok(res);
                    }
                }
            }
        }

        // 8. Try unfolding transparent `Abbrev` defs first (preserving recursive def heads), then full normalization!
        let abbrev_g = self.unfold_abbrevs(goal, 16u32);
        if abbrev_g != goal {
            if let Result::Ok(pf) = self.prove_goal(st, abbrev_g, next) {
                return Result::Ok(pf);
            }
        }
        let norm_g = self.normalize_term(goal, 48u32);
        if norm_g != goal && norm_g != abbrev_g {
            if let Result::Ok(pf) = self.prove_goal(st, norm_g, next) {
                return Result::Ok(pf);
            }
        }

        Result::Err(String::from_str("unable to synthesize genuine CIC proof term for goal"))
    }

    fn try_prove_concrete_prop(&mut self, p: TermId, limit: u32) -> Option<TermId> with Alloc + div
        decreases limit
    {
        if limit == 0u32 { return Option::None; }
        let next = limit - 1u32;
        if p == self.base.true_ty { return Option::Some(self.base.true_intro); }
        if let Option::Some((h, a0, a1)) = self.unfold_app2(p) {
            if let TermNode::Const { name, .. } = self.arena.term_node(h) {
                if name == self.base.nm_and {
                    if let Option::Some(p0) = self.try_prove_concrete_prop(a0, next) {
                        if let Option::Some(p1) = self.try_prove_concrete_prop(a1, next) {
                            return Option::Some(self.mk_app4(self.base.and_intro, a0, a1, p0, p1));
                        }
                    }
                }
            }
        } else if let Option::Some((h, ty, a1, a2)) = self.unfold_app3(p) {
            if let TermNode::Const { name, .. } = self.arena.term_node(h) {
                if name == self.base.nm_eq && self.is_def_eq(a1, a2) {
                    return Option::Some(self.mk_eq_refl(ty, a1));
                }
            }
        }
        Option::None
    }

    /// `true` or `false` when `t` computes to it, else `t`.
    fn bool_value(&mut self, t: TermId) -> TermId with Alloc + div {
        if t == self.base.bool_true || t == self.base.bool_false { return t; }
        if self.is_def_eq(t, self.base.bool_false) { return self.base.bool_false; }
        if self.is_def_eq(t, self.base.bool_true) { return self.base.bool_true; }
        t
    }

    fn try_prove_by_contradiction(&mut self, st: &mut ProofState, goal: TermId) -> Option<TermId> with Alloc + div {
        let hlen = st.hyps.len();
        for i in 0usize..hlen {
            let hp = st.hyps[i].prop_term;
            let hpf = st.hyps[i].proof_term;
            if hp == self.base.false_ty {
                return Option::Some(self.mk_app2(self.base.false_elim_0, goal, hpf));
            }
            if let Option::Some((hh, ha0)) = self.unfold_app1(hp) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_not {
                        for j in 0usize..hlen {
                            if st.hyps[j].prop_term == ha0 || self.is_def_eq(st.hyps[j].prop_term, ha0) {
                                return Option::Some(self.mk_app4(self.base.absurd_0, ha0, goal, st.hyps[j].proof_term, hpf));
                            }
                        }
                        if let Option::Some(pc) = self.try_prove_concrete_prop(ha0, 8u32) {
                            return Option::Some(self.mk_app4(self.base.absurd_0, ha0, goal, pc, hpf));
                        }
                        if goal == self.base.false_ty {
                            if let Option::Some((nh, na0, na1, na2)) = self.unfold_app3(ha0) {
                                if let TermNode::Const { name: nn, .. } = self.arena.term_node(nh) {
                                    if nn == self.base.nm_eq {
                                        if let Option::Some(peq) = self.try_prove_eq(st, na0, na1, na2, 3u32) {
                                            return Option::Some(self.arena.app(hpf, peq));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else if let Option::Some((hh, ha0, ha1)) = self.unfold_app2(hp) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_nat_lt {
                        let na = self.normalize_term(ha0, 8u32);
                        let nb = self.normalize_term(ha1, 8u32);
                        if na == nb {
                            let fals = self.mk_app2(self.base.nat_lt_irrefl, na, hpf);
                            return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                        }
                        if let Option::Some(0u64) = self.try_nat_lit(nb) {
                            let fals = self.mk_app2(self.base.nat_not_lt_zero, na, hpf);
                            return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                        }
                        if let Option::Some(hle) = self.try_prove_nat_le(st, nb, na, 2u32) {
                            let fals = self.mk_app4(self.helpers.nat_not_lt_of_le, na, nb, hle, hpf);
                            return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                        }
                    } else if name == self.base.nm_nat_le {
                        let na = self.normalize_term(ha0, 8u32);
                        let nb = self.normalize_term(ha1, 8u32);
                        if let Option::Some(0u64) = self.try_nat_lit(nb) {
                            if let TermNode::App { fun, arg } = self.arena.term_node(na) {
                                if fun == self.base.nat_succ {
                                    let fals = self.mk_app2(self.base.nat_not_succ_le_zero, arg, hpf);
                                    return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                                }
                            }
                        }
                    }
                }
            } else if let Option::Some((hh, eq_ty, eq_lhs, eq_rhs)) = self.unfold_app3(hp) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_eq {
                        if eq_ty == self.base.bool_ty {
                            // A side that computes to a literal counts as one: the kernel computes it too.
                            let lv = self.bool_value(eq_lhs);
                            let rv = self.bool_value(eq_rhs);
                            if lv == self.base.bool_true && rv == self.base.bool_false {
                                let not_tt = self.mk_app2(self.base.bool_ne_true_of_eq_false, self.base.bool_true, hpf);
                                let fals = self.arena.app(not_tt, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true));
                                return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                            } else if lv == self.base.bool_false && rv == self.base.bool_true {
                                let sym = self.mk_eq_symm(self.base.bool_ty, self.base.bool_false, self.base.bool_true, hpf);
                                let not_tt = self.mk_app2(self.base.bool_ne_true_of_eq_false, self.base.bool_true, sym);
                                let fals = self.arena.app(not_tt, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true));
                                return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                            }
                        } else if eq_ty == self.base.nat_ty {
                            let lhs_is_fv = match self.arena.term_node(eq_lhs) { TermNode::FVar(_) => true, _ => false };
                            let rhs_is_fv = match self.arena.term_node(eq_rhs) { TermNode::FVar(_) => true, _ => false };
                            if !lhs_is_fv && !rhs_is_fv {
                                let na = self.normalize_term(eq_lhs, 8u32);
                                let nb = self.normalize_term(eq_rhs, 8u32);
                                if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(na), self.try_nat_lit(nb)) {
                                    if va != vb {
                                        let beq_f = self.mk_eq_refl(self.base.bool_ty, self.base.bool_false);
                                        let ne_ab = self.mk_app3(self.base.nat_ne_of_beq_eq_false, na, nb, beq_f);
                                        let fals = self.arena.app(ne_ab, hpf);
                                        return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                                    }
                                }
                                let nat = self.base.nat_ty;
                                let z = self.arena.nat_lit(0u64);
                                let mut cur_a = na;
                                let mut cur_b = nb;
                                let mut cur_pf = hpf;
                                for _ in 0usize..8usize {
                                    let pa_opt = match self.arena.term_node(cur_a) {
                                        TermNode::App { fun, arg } => if fun == self.base.nat_succ { Option::Some(arg) } else { Option::None },
                                        _ => match self.try_nat_lit(cur_a) {
                                            Option::Some(v) => if v > 0u64 { Option::Some(self.arena.nat_lit(v - 1u64)) } else { Option::None },
                                            Option::None => Option::None,
                                        },
                                    };
                                    let pb_opt = match self.arena.term_node(cur_b) {
                                        TermNode::App { fun, arg } => if fun == self.base.nat_succ { Option::Some(arg) } else { Option::None },
                                        _ => match self.try_nat_lit(cur_b) {
                                            Option::Some(v) => if v > 0u64 { Option::Some(self.arena.nat_lit(v - 1u64)) } else { Option::None },
                                            Option::None => Option::None,
                                        },
                                    };
                                    if let (Option::Some(pa), Option::Some(pb)) = (pa_opt, pb_opt) {
                                        cur_pf = self.mk_congr_arg(nat, nat, cur_a, cur_b, self.base.nat_pred, cur_pf);
                                        cur_a = pa;
                                        cur_b = pb;
                                    } else {
                                        break;
                                    }
                                }
                                if let Option::Some(0u64) = self.try_nat_lit(cur_b) {
                                    if let TermNode::App { fun, arg: k } = self.arena.term_node(cur_a) {
                                        if fun == self.base.nat_succ {
                                            let (fx, x) = self.fresh_fvar();
                                            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, cur_a, x));
                                            let le_s0 = self.mk_eq_ndrec(nat, cur_a, mot, self.arena.app(self.base.nat_le_refl, cur_a), z, cur_pf);
                                            let fals = self.mk_app2(self.base.nat_not_succ_le_zero, k, le_s0);
                                            return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                                        }
                                    }
                                }
                                if let Option::Some(0u64) = self.try_nat_lit(cur_a) {
                                    if let TermNode::App { fun, arg: k } = self.arena.term_node(cur_b) {
                                        if fun == self.base.nat_succ {
                                            let sym = self.mk_eq_symm(nat, z, cur_b, cur_pf);
                                            let (fx, x) = self.fresh_fvar();
                                            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, cur_b, x));
                                            let le_s0 = self.mk_eq_ndrec(nat, cur_b, mot, self.arena.app(self.base.nat_le_refl, cur_b), z, sym);
                                            let fals = self.mk_app2(self.base.nat_not_succ_le_zero, k, le_s0);
                                            return Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals));
                                        }
                                    }
                                }
                            }
                        } else {
                            // General constructor disjointness for any unit inductive: lazy (skip if either side is FVar or LHS is not a ctor!).
                            let lhs_is_fv = match self.arena.term_node(eq_lhs) { TermNode::FVar(_) => true, _ => false };
                            let rhs_is_fv = match self.arena.term_node(eq_rhs) { TermNode::FVar(_) => true, _ => false };
                            if !lhs_is_fv && !rhs_is_fv {
                                let nl = self.reduce_whnf(self.unfold_abbrevs(eq_lhs, 8u32), 64u32);
                                let lh = self.app_head(nl);
                                if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
                                    if let Option::Some(ind_idx) = self.find_induct_item_by_ctor_name(ln) {
                                        let nr = self.reduce_whnf(self.unfold_abbrevs(eq_rhs, 8u32), 64u32);
                                        let rh = self.app_head(nr);
                                        if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
                                            if ln != rn {
                                                if let Option::Some(ind_idx2) = self.find_induct_item_by_ctor_name(rn) {
                                                    if ind_idx == ind_idx2 {
                                                        if let Option::Some(pf) = self.try_disjoint_ctors(ind_idx, eq_ty, nl, nr, ln, rn, hpf, goal) {
                                                            return Option::Some(pf);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Option::None
    }

    fn try_prove_exists(&mut self, st: &mut ProofState, ty: TermId, pred: TermId, depth: u32) -> Option<TermId> with Alloc + div {
        let mut cands = Vec::<TermId>::new();
        for i in 0usize..st.vars.len() {
            if st.vars[i].ty == ty {
                cands.push(st.vars[i].term);
            }
        }
        if ty == self.base.nat_ty {
            cands.push(self.arena.nat_lit(0u64));
            cands.push(self.arena.nat_lit(1u64));
        } else if ty == self.base.bool_ty {
            cands.push(self.base.bool_false);
            cands.push(self.base.bool_true);
        }
        for ci in 0usize..cands.len() {
            let w = cands[ci];
            let body_p = match self.arena.term_node(pred) {
                TermNode::Lam { body, .. } => match instantiate1(&mut self.arena, body, w) {
                    Result::Ok(r) => r,
                    Result::Err(_) => self.reduce_whnf(self.arena.app(pred, w), 8u32),
                },
                _ => self.reduce_whnf(self.arena.app(pred, w), 8u32),
            };
            if let Result::Ok(pf) = self.prove_goal(st, body_p, depth) {
                return Option::Some(self.mk_app4(self.base.exists_intro_1, ty, pred, w, pf));
            }
        }
        Option::None
    }

    fn try_prove_from_hyps(&mut self, st: &mut ProofState, goal: TermId, depth: u32) -> Option<TermId> with Alloc + div {
        let abbrev_goal = self.unfold_abbrevs(goal, 16u32);
        let hlen = st.hyps.len();
        for i in 0usize..hlen {
            let hp = st.hyps[i].prop_term;
            match self.arena.term_node(hp) {
                TermNode::ForallE { .. } => {}
                _ => continue,
            }
            if !self.hyp_can_specialize_to_goal(hp, goal, 16u32)
                && (abbrev_goal == goal || !self.hyp_can_specialize_to_goal(hp, abbrev_goal, 16u32))
            {
                continue;
            }
            let hpf = st.hyps[i].proof_term;
            if let Option::Some(res) = self.try_match_and_apply_hyp(st, hpf, hp, goal, abbrev_goal, depth) {
                return Option::Some(res);
            }
        }
        for i in 0usize..hlen {
            let hp = st.hyps[i].prop_term;
            match self.arena.term_node(hp) {
                TermNode::ForallE { .. } => {}
                _ => continue,
            }
            if !self.hyp_can_specialize_to_goal(hp, goal, 2u32) {
                continue;
            }
            let hpf = st.hyps[i].proof_term;
            if let Option::Some(res) = self.try_specialize_hyp_to_goal(st, hpf, hp, goal, depth, 2u32) {
                return Option::Some(res);
            }
        }
        Option::None
    }

    fn unify_meta_term(
        &mut self,
        pat: TermId,
        tgt: TermId,
        m_fvs: &[FVarId],
        m_vals: &mut Vec<Option<TermId>>,
        limit: u32,
    ) -> bool with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        if let TermNode::FVar(fv) = self.arena.term_node(pat) {
            for mi in 0usize..m_fvs.len() {
                if m_fvs[mi] == fv {
                    match m_vals[mi] {
                        Option::None => {
                            m_vals[mi] = Option::Some(tgt);
                            return true;
                        }
                        Option::Some(prev) => {
                            return prev == tgt || self.is_def_eq(prev, tgt);
                        }
                    }
                }
            }
        }
        if pat == tgt {
            return true;
        }
        let next = limit - 1u32;
        match (self.arena.term_node(pat), self.arena.term_node(tgt)) {
            (TermNode::App { fun: f1, arg: a1 }, TermNode::App { fun: f2, arg: a2 }) => {
                self.unify_meta_term(f1, f2, m_fvs, m_vals, next)
                    && self.unify_meta_term(a1, a2, m_fvs, m_vals, next)
            }
            (TermNode::ForallE { dom: d1, body: b1, .. }, TermNode::ForallE { dom: d2, body: b2, .. }) => {
                if !self.unify_meta_term(d1, d2, m_fvs, m_vals, next) {
                    return false;
                }
                let (fv, _) = self.fresh_fvar();
                match (open_binder(&mut self.arena, b1, fv), open_binder(&mut self.arena, b2, fv)) {
                    (Result::Ok(o1), Result::Ok(o2)) => self.unify_meta_term(o1, o2, m_fvs, m_vals, next),
                    _ => false,
                }
            }
            (TermNode::Lam { dom: d1, body: b1, .. }, TermNode::Lam { dom: d2, body: b2, .. }) => {
                if !self.unify_meta_term(d1, d2, m_fvs, m_vals, next) {
                    return false;
                }
                let (fv, _) = self.fresh_fvar();
                match (open_binder(&mut self.arena, b1, fv), open_binder(&mut self.arena, b2, fv)) {
                    (Result::Ok(o1), Result::Ok(o2)) => self.unify_meta_term(o1, o2, m_fvs, m_vals, next),
                    _ => false,
                }
            }
            (TermNode::Proj { struct_name: tn1, field_idx: i1, expr: s1 }, TermNode::Proj { struct_name: tn2, field_idx: i2, expr: s2 }) => {
                tn1 == tn2 && i1 == i2 && self.unify_meta_term(s1, s2, m_fvs, m_vals, next)
            }
            _ => {
                let mut has_meta = false;
                for mi in 0usize..m_fvs.len() {
                    if self.term_contains_fvar(pat, m_fvs[mi]) {
                        has_meta = true;
                        break;
                    }
                }
                if !has_meta {
                    self.is_def_eq(pat, tgt)
                } else {
                    false
                }
            }
        }
    }

    fn collect_and_conjuncts(&self, t: TermId, out: &mut Vec<TermId>, limit: u32) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            out.push(t);
            return;
        }
        if let Option::Some((h, a0, a1)) = self.unfold_app2(t) {
            if let TermNode::Const { name, .. } = self.arena.term_node(h) {
                if name == self.base.nm_and {
                    self.collect_and_conjuncts(a0, out, limit - 1u32);
                    self.collect_and_conjuncts(a1, out, limit - 1u32);
                    return;
                }
            }
        }
        out.push(t);
    }

    fn try_match_and_apply_hyp(
        &mut self,
        st: &mut ProofState,
        hpf: TermId,
        hp: TermId,
        goal: TermId,
        norm_goal: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        let mut cur = hp;
        let mut m_fvs = Vec::<FVarId>::new();
        let mut m_tys = Vec::<TermId>::new();
        let mut prems = Vec::<TermId>::new();
        let mut binder_kinds = Vec::<bool>::new(); // true = universal meta, false = premise arrow
        for _ in 0usize..16usize {
            match self.arena.term_node(cur) {
                TermNode::ForallE { dom, body, .. } => {
                    if self.arena.loose_bvar_bound(body) == 0u32 && self.is_prop_type_term(dom) {
                        prems.push(dom);
                        binder_kinds.push(false);
                        cur = body;
                    } else if self.arena.loose_bvar_bound(body) > 0u32 && !self.is_prop_type_term(dom) {
                        let (fv, _) = self.fresh_fvar();
                        match open_binder(&mut self.arena, body, fv) {
                            Result::Ok(o) => {
                                m_fvs.push(fv);
                                m_tys.push(dom);
                                binder_kinds.push(true);
                                cur = o;
                            }
                            Result::Err(_) => break,
                        }
                    } else if self.arena.loose_bvar_bound(body) == 0u32 {
                        prems.push(dom);
                        binder_kinds.push(false);
                        cur = body;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        if binder_kinds.is_empty() {
            return Option::None;
        }
        let concl = cur;
        let mut m_vals = Vec::<Option<TermId>>::with_capacity(m_fvs.len());
        for _ in 0usize..m_fvs.len() {
            m_vals.push(Option::None);
        }
        let mut matched = self.unify_meta_term(concl, goal, m_fvs.as_slice(), &mut m_vals, 24u32);
        if !matched && norm_goal != goal {
            for mi in 0usize..m_vals.len() { m_vals[mi] = Option::None; }
            matched = self.unify_meta_term(concl, norm_goal, m_fvs.as_slice(), &mut m_vals, 24u32);
        }
        if !matched {
            let abbrev_concl = self.unfold_abbrevs(concl, 16u32);
            if abbrev_concl != concl {
                for mi in 0usize..m_vals.len() { m_vals[mi] = Option::None; }
                matched = self.unify_meta_term(abbrev_concl, norm_goal, m_fvs.as_slice(), &mut m_vals, 24u32);
            }
        }
        if !matched {
            return Option::None;
        }
        // If any metavariable is still unbound, match premises (and their conjuncts) against `st.hyps`!
        let mut any_unbound = false;
        for mi in 0usize..m_vals.len() {
            if m_vals[mi].is_none() { any_unbound = true; break; }
        }
        if any_unbound && !prems.is_empty() {
            let mut p_conjs = Vec::<TermId>::new();
            for pi in 0usize..prems.len() {
                self.collect_and_conjuncts(prems[pi], &mut p_conjs, 4u32);
            }
            for _pass in 0usize..2usize {
                for pci in 0usize..p_conjs.len() {
                    let mut p_cur = p_conjs[pci];
                    for mi in 0usize..m_fvs.len() {
                        if let Option::Some(v) = m_vals[mi] {
                            p_cur = self.subst_fvar(p_cur, m_fvs[mi], v);
                        }
                    }
                    let mut p_has_unbound = false;
                    for mi in 0usize..m_fvs.len() {
                        if m_vals[mi].is_none() && self.term_contains_fvar(p_cur, m_fvs[mi]) {
                            p_has_unbound = true;
                            break;
                        }
                    }
                    if !p_has_unbound {
                        continue;
                    }
                    for hi in 0usize..st.hyps.len() {
                        let mut trial = Vec::<Option<TermId>>::with_capacity(m_vals.len());
                        for mi in 0usize..m_vals.len() { trial.push(m_vals[mi]); }
                        if self.unify_meta_term(p_cur, st.hyps[hi].prop_term, m_fvs.as_slice(), &mut trial, 16u32) {
                            for mi in 0usize..m_vals.len() { m_vals[mi] = trial[mi]; }
                            break;
                        }
                    }
                }
            }
        }
        for mi in 0usize..m_vals.len() {
            if m_vals[mi].is_none() {
                return Option::None;
            }
        }
        // Verify substituted conclusion is def-eq to `goal`.
        let mut inst_concl = concl;
        for mi in 0usize..m_fvs.len() {
            if let Option::Some(v) = m_vals[mi] {
                inst_concl = self.subst_fvar(inst_concl, m_fvs[mi], v);
            }
        }
        if inst_concl != goal && !self.is_def_eq(inst_concl, goal) {
            return Option::None;
        }
        // Build proof term by applying bound metas and proving instantiated premises!
        let mut res_pf = hpf;
        let mut m_idx: usize = 0usize;
        let mut p_idx: usize = 0usize;
        for bi in 0usize..binder_kinds.len() {
            if binder_kinds[bi] {
                if let Option::Some(v) = m_vals[m_idx] {
                    res_pf = self.arena.app(res_pf, v);
                } else {
                    return Option::None;
                }
                m_idx += 1usize;
            } else {
                let mut inst_p = prems[p_idx];
                p_idx += 1usize;
                for mi in 0usize..m_fvs.len() {
                    if let Option::Some(v) = m_vals[mi] {
                        inst_p = self.subst_fvar(inst_p, m_fvs[mi], v);
                    }
                }
                // Fast check in `st.hyps` first, else recurse into `prove_goal`.
                let mut p_pf_opt: Option<TermId> = Option::None;
                for hi in 0usize..st.hyps.len() {
                    if st.hyps[hi].prop_term == inst_p || self.is_def_eq(st.hyps[hi].prop_term, inst_p) {
                        p_pf_opt = Option::Some(st.hyps[hi].proof_term);
                        break;
                    }
                }
                if p_pf_opt.is_none() && depth > 0u32 {
                    if let Result::Ok(ppf) = self.prove_goal(st, inst_p, depth - 1u32) {
                        p_pf_opt = Option::Some(ppf);
                    }
                }
                match p_pf_opt {
                    Option::Some(ppf) => res_pf = self.arena.app(res_pf, ppf),
                    Option::None => return Option::None,
                }
            }
        }
        Option::Some(res_pf)
    }

    fn try_specialize_hyp_to_goal(
        &mut self,
        st: &mut ProofState,
        cur_pf: TermId,
        cur_ty: TermId,
        goal: TermId,
        depth: u32,
        binders_left: u32,
    ) -> Option<TermId> with Alloc + div
        decreases binders_left
    {
        if cur_ty == goal {
            return Option::Some(cur_pf);
        }
        let cur_is_forall = match self.arena.term_node(cur_ty) { TermNode::ForallE { .. } => true, _ => false };
        let goal_is_forall = match self.arena.term_node(goal) { TermNode::ForallE { .. } => true, _ => false };
        if (!cur_is_forall || goal_is_forall) && self.prop_head_compatible(cur_ty, goal) && self.is_def_eq(cur_ty, goal) {
            return Option::Some(cur_pf);
        }
        if binders_left == 0u32 {
            return Option::None;
        }
        if !self.hyp_can_specialize_to_goal(cur_ty, goal, binders_left) {
            return Option::None;
        }
        if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(cur_ty) {
            if self.arena.loose_bvar_bound(body) == 0u32 {
                // Non-dependent implication `dom -> body`: check if `body` can reach `goal`, then prove `dom`!
                if body == goal || (self.prop_head_compatible(body, goal) && self.is_def_eq(body, goal)) {
                    if depth > 0u32 {
                        if let Result::Ok(arg_pf) = self.prove_goal(st, dom, depth - 1u32) {
                            return Option::Some(self.arena.app(cur_pf, arg_pf));
                        }
                    }
                } else if depth > 0u32 && self.hyp_can_specialize_to_goal(body, goal, binders_left - 1u32) {
                    // Check if `dom` is directly in `st.hyps` (fast path) and recurse!
                    for hi in 0usize..st.hyps.len() {
                        if st.hyps[hi].prop_term == dom || self.is_def_eq(st.hyps[hi].prop_term, dom) {
                            let next_pf = self.arena.app(cur_pf, st.hyps[hi].proof_term);
                            if let Option::Some(r) = self.try_specialize_hyp_to_goal(st, next_pf, body, goal, depth, binders_left - 1u32) {
                                return Option::Some(r);
                            }
                        }
                    }
                }
            } else {
                // Universal binder `forall (x : dom), body`: try matching `st.vars` of type `dom`!
                for vi in 0usize..st.vars.len() {
                    if st.vars[vi].ty == dom {
                        let cand = st.vars[vi].term;
                        if let Result::Ok(inst_p) = instantiate1(&mut self.arena, body, cand) {
                            let next_pf = self.arena.app(cur_pf, cand);
                            if let Option::Some(r) = self.try_specialize_hyp_to_goal(st, next_pf, inst_p, goal, depth, binders_left - 1u32) {
                                return Option::Some(r);
                            }
                        }
                    }
                }
            }
        }
        Option::None
    }

    fn try_disjoint_ctors(
        &mut self,
        ind_idx: u32,
        ind_ty: TermId,
        lhs: TermId,
        rhs: TermId,
        lc: NameId,
        rc: NameId,
        heq: TermId,
        goal: TermId,
    ) -> Option<TermId> with Alloc {
        let mut rec_name = NameId::ANONYMOUS;
        let mut num_params: usize = 0usize;
        let mut num_ctors: usize = 0usize;
        let mut l_cidx: u64 = 0u64;
        let mut r_cidx: u64 = 0u64;
        let mut ctor_field_lists = Vec::<Vec<(NameId, TermId, bool)>>::new();
        if let Option::Some(im) = self.inducts.get(&ind_idx) {
            rec_name = im.rec_name;
            num_params = im.num_params as usize;
            num_ctors = im.ctors.len();
            for ci in 0usize..im.ctors.len() {
                if im.ctors[ci].cic_name == lc {
                    l_cidx = im.ctors[ci].cidx as u64;
                }
                if im.ctors[ci].cic_name == rc {
                    r_cidx = im.ctors[ci].cidx as u64;
                }
                let mut fl = Vec::<(NameId, TermId, bool)>::with_capacity(im.ctors[ci].fields.len());
                for fi in 0usize..im.ctors[ci].fields.len() {
                    fl.push((im.ctors[ci].fields[fi].name, im.ctors[ci].fields[fi].ty, im.ctors[ci].fields[fi].is_rec));
                }
                ctor_field_lists.push(fl);
            }
        } else {
            return Option::None;
        }
        if l_cidx == r_cidx || num_ctors < 2usize {
            return Option::None;
        }
        let (_, targs) = self.unfold_app_head(ind_ty);
        let nat = self.base.nat_ty;
        let (ft, t) = self.fresh_fvar();
        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, ind_ty, ft, nat);
        let mut tag_app = self.arena.const_term(rec_name, &[self.base.lvl_one]);
        for pi in 0usize..num_params {
            if pi < targs.len() {
                tag_app = self.arena.app(tag_app, targs[pi]);
            }
        }
        tag_app = self.arena.app(tag_app, mot);
        for ci in 0usize..num_ctors {
            let mut body = self.arena.nat_lit(ci as u64);
            let fl = &ctor_field_lists[ci];
            let mut rec_count: usize = 0usize;
            for fi in 0usize..fl.len() {
                if fl[fi].2 {
                    rec_count += 1usize;
                }
            }
            for _ in 0usize..rec_count {
                let (fih, _) = self.fresh_fvar();
                body = self.mk_lam_fv(self.base.nm_ih, BinderInfo::Default, nat, fih, body);
            }
            let mut fi = fl.len();
            while fi > 0usize decreases fi {
                fi -= 1usize;
                let (ff, _) = self.fresh_fvar();
                body = self.mk_lam_fv(fl[fi].0, BinderInfo::Default, fl[fi].1, ff, body);
            }
            tag_app = self.arena.app(tag_app, body);
        }
        let tag_fn = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, ind_ty, ft, self.arena.app(tag_app, t));
        let eq_nat = self.mk_congr_arg(ind_ty, nat, lhs, rhs, tag_fn, heq);
        let beq_f = self.mk_eq_refl(self.base.bool_ty, self.base.bool_false);
        let ne_lr = self.mk_app3(
            self.base.nat_ne_of_beq_eq_false,
            self.arena.nat_lit(l_cidx),
            self.arena.nat_lit(r_cidx),
            beq_f,
        );
        let fals = self.arena.app(ne_lr, eq_nat);
        Option::Some(self.mk_app2(self.base.false_elim_0, goal, fals))
    }

    fn find_known_outer_ite(&mut self, st: &mut ProofState, t: TermId, limit: u32, visited: &mut HashMap<u32, bool>) -> Option<(TermId, TermId, TermId, TermId, TermId, TermId, bool, TermId)> with Alloc + div
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        let tid = t.index();
        if visited.contains_key(&tid) {
            return Option::None;
        }
        let _ = visited.insert(tid, true);
        let next = limit - 1u32;
        if let Option::Some((head, a0, a1, a2, a3, a4)) = self.unfold_app5(t) {
            if head == self.base.ite_1 && !self.arena.has_bvar(t) {
                if let Result::Ok(hc) = self.prove_goal(st, a1, 2u32) {
                    return Option::Some((t, a0, a1, a2, a3, a4, true, hc));
                }
                let not_c = self.arena.app(self.base.not_c, a1);
                if let Result::Ok(hnc) = self.prove_goal(st, not_c, 2u32) {
                    return Option::Some((t, a0, a1, a2, a3, a4, false, hnc));
                }
            }
        }
        match self.arena.term_node(t) {
            TermNode::App { fun, arg } => {
                if let Option::Some(r) = self.find_known_outer_ite(st, fun, next, visited) {
                    return Option::Some(r);
                }
                if let Option::Some(r) = self.find_known_outer_ite(st, arg, next, visited) {
                    return Option::Some(r);
                }
            }
            TermNode::Proj { expr, .. } => {
                if let Option::Some(r) = self.find_known_outer_ite(st, expr, next, visited) {
                    return Option::Some(r);
                }
            }
            _ => {}
        }
        Option::None
    }

    fn try_split_ite_in_goal(&mut self, st: &mut ProofState, goal: TermId, depth: u32) -> Option<TermId> with Alloc + div {
        if depth < 1u32 {
            return Option::None;
        }
        // Outermost-first loop peeling ALL `ite`s whose branch is ALREADY known in `st` (O(1) per ite, zero branching!).
        let mut cur_goal = goal;
        let mut steps = Vec::<(TermId, TermId, TermId, TermId, TermId)>::new();
        for _ in 0usize..24usize {
            let mut vis_k = HashMap::<u32, bool>::new();
            let Option::Some((ite_term, ty, cond, dec, t_br, e_br, is_left, h_br)) = self.find_known_outer_ite(st, cur_goal, 96u32, &mut vis_k) else {
                break;
            };
            let chosen = if is_left { t_br } else { e_br };
            let eq_br = self.mk_app6(if is_left { self.base.ite_eq_left_1 } else { self.base.ite_eq_right_1 }, cond, dec, h_br, ty, t_br, e_br);
            let goal_next = self.replace_subterm(cur_goal, ite_term, chosen, 256u32);
            if goal_next == cur_goal {
                break;
            }
            steps.push((cur_goal, ite_term, ty, chosen, eq_br));
            cur_goal = goal_next;
        }
        if !steps.is_empty() {
            if let Result::Ok(mut pf_inner) = self.prove_goal(st, cur_goal, depth) {
                let mut si = steps.len();
                while si > 0usize decreases si {
                    si -= 1usize;
                    let (prev_goal, ite_term, ty, chosen, eq_br) = steps[si];
                    let (fx, x) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, ty, fx, self.replace_subterm(prev_goal, ite_term, x, 256u32));
                    pf_inner = self.mk_eq_ndrec(ty, chosen, mot, pf_inner, ite_term, self.mk_eq_symm(ty, ite_term, chosen, eq_br));
                }
                return Option::Some(pf_inner);
            }
        }
        if depth < 2u32 {
            return Option::None;
        }
        let mut vis_i = HashMap::<u32, bool>::new();
        let ite_found = self.find_ite_subterm(goal, 64u32, &mut vis_i)?;
        let (ite_term, ty, cond, dec, t_br, e_br) = ite_found;

        // Direct shortcut: if `cond` or `Not cond` is already provable, simplify `ite` without branching!
        if let Result::Ok(hc) = self.prove_goal(st, cond, 6u32) {
            let eq_t = self.mk_app6(self.base.ite_eq_left_1, cond, dec, hc, ty, t_br, e_br);
            let goal_t = self.replace_subterm(goal, ite_term, t_br, 256u32);
            if goal_t != goal {
                if let Result::Ok(pf_inner) = self.prove_goal(st, goal_t, depth) {
                    let (fx, x) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, ty, fx, self.replace_subterm(goal, ite_term, x, 256u32));
                    return Option::Some(self.mk_eq_ndrec(ty, t_br, mot, pf_inner, ite_term, self.mk_eq_symm(ty, ite_term, t_br, eq_t)));
                }
            }
        }
        let not_c_short = self.arena.app(self.base.not_c, cond);
        if let Result::Ok(hnc) = self.prove_goal(st, not_c_short, 6u32) {
            let eq_f = self.mk_app6(self.base.ite_eq_right_1, cond, dec, hnc, ty, t_br, e_br);
            let goal_f = self.replace_subterm(goal, ite_term, e_br, 256u32);
            if goal_f != goal {
                if let Result::Ok(pf_inner) = self.prove_goal(st, goal_f, depth) {
                    let (fx, x) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, ty, fx, self.replace_subterm(goal, ite_term, x, 256u32));
                    return Option::Some(self.mk_eq_ndrec(ty, e_br, mot, pf_inner, ite_term, self.mk_eq_symm(ty, ite_term, e_br, eq_f)));
                }
            }
        }

        let (fh_t, ht) = self.fresh_fvar();
        let mut st_t = st.clone_state();
        self.assume_hyp(&mut st_t, ht, cond, 2u32);
        let eq_t = self.mk_app6(self.base.ite_eq_left_1, cond, dec, ht, ty, t_br, e_br);
        let goal_t = self.replace_subterm(goal, ite_term, t_br, 256u32);
        if goal_t == goal {
            return Option::None;
        }
        let pf_t_inner = match self.prove_goal(&mut st_t, goal_t, depth - 1u32) {
            Result::Ok(p) => p,
            Result::Err(_) => return Option::None,
        };
        let (fx, x) = self.fresh_fvar();
        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, ty, fx, self.replace_subterm(goal, ite_term, x, 256u32));
        let pf_t = self.mk_eq_ndrec(ty, t_br, mot, pf_t_inner, ite_term, self.mk_eq_symm(ty, ite_term, t_br, eq_t));

        let not_c = self.arena.app(self.base.not_c, cond);
        let (fh_f, hf) = self.fresh_fvar();
        let mut st_f = st.clone_state();
        self.assume_hyp(&mut st_f, hf, not_c, 2u32);
        let eq_f = self.mk_app6(self.base.ite_eq_right_1, cond, dec, hf, ty, t_br, e_br);
        let goal_f = self.replace_subterm(goal, ite_term, e_br, 256u32);
        let pf_f_inner = match self.prove_goal(&mut st_f, goal_f, depth - 1u32) {
            Result::Ok(p) => p,
            Result::Err(_) => return Option::None,
        };
        let pf_f = self.mk_eq_ndrec(ty, e_br, mot, pf_f_inner, ite_term, self.mk_eq_symm(ty, ite_term, e_br, eq_f));

        let lam_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, cond, fh_t, pf_t);
        let lam_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fh_f, pf_f);
        Option::Some(self.mk_app5(self.base.decidable_by_cases_0, cond, goal, dec, lam_t, lam_f))
    }

    fn find_ite_subterm(&self, t: TermId, limit: u32, visited: &mut HashMap<u32, bool>) -> Option<(TermId, TermId, TermId, TermId, TermId, TermId)> with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Option::None;
        }
        let tid = t.index();
        if visited.contains_key(&tid) {
            return Option::None;
        }
        let _ = visited.insert(tid, true);
        let next = limit - 1u32;
        // Innermost-first search so nested `ite` conditions/arguments simplify before outer `ite`s.
        match self.arena.term_node(t) {
            TermNode::App { fun, arg } => {
                if let Option::Some(r) = self.find_ite_subterm(fun, next, visited) {
                    return Option::Some(r);
                }
                if let Option::Some(r) = self.find_ite_subterm(arg, next, visited) {
                    return Option::Some(r);
                }
            }
            TermNode::Proj { expr, .. } => {
                if let Option::Some(r) = self.find_ite_subterm(expr, next, visited) {
                    return Option::Some(r);
                }
            }
            _ => {}
        }
        if let Option::Some((head, a0, a1, a2, a3, a4)) = self.unfold_app5(t) {
            if let TermNode::Const { name, .. } = self.arena.term_node(head) {
                if name == self.base.nm_ite {
                    return Option::Some((t, a0, a1, a2, a3, a4));
                }
            }
        }
        Option::None
    }

    fn try_rewrite_with_eq_hyps(&mut self, st: &mut ProofState, goal: TermId, depth: u32) -> Option<TermId> with Alloc + div {
        if depth < 2u32 {
            return Option::None;
        }
        let mut i = st.hyps.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if let Option::Some((hh, eq_ty, lhs, rhs)) = self.unfold_app3(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_eq {
                        let hpf = st.hyps[i].proof_term;
                        // Try exact `lhs -> rhs` (plus definitionally-equal `norm(lhs) -> rhs` so `Decidable.byCases`
                        // args unfolded outside `Lam` and un-unfolded inside `Lam` rewrite in lockstep!),
                        // then symmetric `rhs -> lhs` for FVar equalities, then normalized `norm(lhs) -> norm(rhs)`.
                        let lhs_is_fv = match self.arena.term_node(lhs) { TermNode::FVar(_) => true, _ => false };
                        let nl_opt = if !lhs_is_fv {
                            let nl0 = self.normalize_term(lhs, 32u32);
                            if nl0 != lhs { Option::Some(nl0) } else { Option::None }
                        } else { Option::None };
                        if lhs != rhs && !self.term_contains_subterm(rhs, lhs, 16u32) && self.term_contains_subterm(goal, lhs, 64u32) {
                            let g1 = self.replace_subterm(goal, lhs, rhs, 256u32);
                            let new_goal = match nl_opt { Option::Some(nl0) => self.replace_subterm(g1, nl0, rhs, 256u32), Option::None => g1 };
                            if new_goal != goal {
                                let mut st2 = st.clone_state();
                                st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                if let Result::Ok(pf_new) = self.prove_goal(&mut st2, new_goal, depth - 1u32) {
                                    let (fx, x) = self.fresh_fvar();
                                    let m1 = self.replace_subterm(goal, lhs, x, 256u32);
                                    let m2 = match nl_opt { Option::Some(nl0) => self.replace_subterm(m1, nl0, x, 256u32), Option::None => m1 };
                                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, eq_ty, fx, m2);
                                    return Option::Some(self.mk_eq_ndrec(eq_ty, rhs, mot, pf_new, lhs, self.mk_eq_symm(eq_ty, lhs, rhs, hpf)));
                                }
                            }
                        }
                        if let TermNode::FVar(_) = self.arena.term_node(rhs) {
                            if rhs != lhs && !self.term_contains_subterm(lhs, rhs, 16u32) && self.term_contains_subterm(goal, rhs, 64u32) {
                                let new_goal = self.replace_subterm(goal, rhs, lhs, 256u32);
                                if new_goal != goal {
                                    let mut st2 = st.clone_state();
                                    st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                    if let Result::Ok(pf_new) = self.prove_goal(&mut st2, new_goal, depth - 1u32) {
                                        let (fx, x) = self.fresh_fvar();
                                        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, eq_ty, fx, self.replace_subterm(goal, rhs, x, 256u32));
                                        let sym_h = self.mk_eq_symm(eq_ty, lhs, rhs, hpf);
                                        return Option::Some(self.mk_eq_ndrec(eq_ty, lhs, mot, pf_new, rhs, self.mk_eq_symm(eq_ty, rhs, lhs, sym_h)));
                                    }
                                }
                            }
                        }
                        if !lhs_is_fv {
                            let nl = match nl_opt { Option::Some(nl0) => nl0, Option::None => lhs };
                            let nr = self.normalize_term(rhs, 32u32);
                            if (nl != lhs || nr != rhs) && nl != nr && !self.term_contains_subterm(nr, nl, 16u32) && self.term_contains_subterm(goal, nl, 64u32) {
                                let g1 = self.replace_subterm(goal, nl, nr, 256u32);
                                let new_goal = if nl != lhs { self.replace_subterm(g1, lhs, nr, 256u32) } else { g1 };
                                if new_goal != goal {
                                    let mut st2 = st.clone_state();
                                    st2.hyps[i] = HypBind { proof_term: self.base.true_intro, prop_term: self.base.true_ty };
                                    if let Result::Ok(pf_new) = self.prove_goal(&mut st2, new_goal, depth - 1u32) {
                                        let (fx, x) = self.fresh_fvar();
                                        let m1 = self.replace_subterm(goal, nl, x, 256u32);
                                        let m2 = if nl != lhs { self.replace_subterm(m1, lhs, x, 256u32) } else { m1 };
                                        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, eq_ty, fx, m2);
                                        return Option::Some(self.mk_eq_ndrec(eq_ty, nr, mot, pf_new, nl, self.mk_eq_symm(eq_ty, nl, nr, hpf)));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Option::None
    }

    // ---- Equality & `Nat` Algebra Proof-Term Synthesis ----------------------------------------------

    fn try_prove_eq(
        &mut self,
        st: &mut ProofState,
        ty: TermId,
        lhs: TermId,
        rhs: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        // 1. Definitional equality (`Eq.refl`).
        if self.is_def_eq(lhs, rhs) {
            return Option::Some(self.mk_eq_refl(ty, lhs));
        }

        // 2. Direct match & symmetry from hypotheses (`lhs = rhs` or `rhs = lhs` in hyps).
        let mut i = st.hyps.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if let Option::Some((hh, h0, h1, h2)) = self.unfold_app3(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_eq && h0 == ty {
                        if self.is_def_eq(h1, lhs) && self.is_def_eq(h2, rhs) {
                            return Option::Some(st.hyps[i].proof_term);
                        }
                        if self.is_def_eq(h1, rhs) && self.is_def_eq(h2, lhs) {
                            return Option::Some(self.mk_eq_symm(ty, h1, h2, st.hyps[i].proof_term));
                        }
                    }
                }
            }
        }

        // 3. `Prop` extensionality (`propext`).
        if ty == self.base.prop_ty && depth >= 2u32 {
            let iff_p = self.mk_app2(self.base.iff_c, lhs, rhs);
            if let Result::Ok(iff_pf) = self.prove_goal(st, iff_p, depth - 1u32) {
                return Option::Some(self.mk_app3(self.base.propext, lhs, rhs, iff_pf));
            }
        }

        // 4. Transitivity through equality hypotheses (`lhs = mid` and `mid = rhs`).
        let mut i = st.hyps.len();
        while i > 0usize decreases i {
            i -= 1usize;
            if let Option::Some((hh, h0, a1, b1)) = self.unfold_app3(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_eq && h0 == ty {
                        let h1 = st.hyps[i].proof_term;
                        if self.is_def_eq(a1, lhs) {
                            for j in 0usize..st.hyps.len() {
                                if i == j { continue; }
                                if let Option::Some((h2h, h20, h21, h22)) = self.unfold_app3(st.hyps[j].prop_term) {
                                    if let TermNode::Const { name: n2, .. } = self.arena.term_node(h2h) {
                                        if n2 == self.base.nm_eq && h20 == ty {
                                            if self.is_def_eq(h21, b1) && self.is_def_eq(h22, rhs) {
                                                return Option::Some(self.mk_eq_trans(ty, lhs, b1, rhs, h1, st.hyps[j].proof_term));
                                            }
                                            if self.is_def_eq(h22, b1) && self.is_def_eq(h21, rhs) {
                                                let h2s = self.mk_eq_symm(ty, h21, h22, st.hyps[j].proof_term);
                                                return Option::Some(self.mk_eq_trans(ty, lhs, b1, rhs, h1, h2s));
                                            }
                                        }
                                    }
                                }
                            }
                        } else if self.is_def_eq(b1, lhs) {
                            for j in 0usize..st.hyps.len() {
                                if i == j { continue; }
                                if let Option::Some((h2h, h20, h21, h22)) = self.unfold_app3(st.hyps[j].prop_term) {
                                    if let TermNode::Const { name: n2, .. } = self.arena.term_node(h2h) {
                                        if n2 == self.base.nm_eq && h20 == ty {
                                            if self.is_def_eq(h21, a1) && self.is_def_eq(h22, rhs) {
                                                let h1s = self.mk_eq_symm(ty, a1, b1, h1);
                                                return Option::Some(self.mk_eq_trans(ty, lhs, a1, rhs, h1s, st.hyps[j].proof_term));
                                            }
                                            if self.is_def_eq(h22, a1) && self.is_def_eq(h21, rhs) {
                                                let h1s = self.mk_eq_symm(ty, a1, b1, h1);
                                                let h2s = self.mk_eq_symm(ty, h21, h22, st.hyps[j].proof_term);
                                                return Option::Some(self.mk_eq_trans(ty, lhs, a1, rhs, h1s, h2s));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 5. `Nat` arithmetic & algebra identities (direct + AC additive/multiplicative normalizer + antisymm).
        if ty == self.base.nat_ty {
            if let Option::Some(pf) = self.try_prove_nat_eq(st, lhs, rhs, depth) {
                return Option::Some(pf);
            }
        }

        // 5a. `Bool` reflection to `Prop` (`Nat.ble`/`Nat.beq`/`Bool.and`/`Bool.or`/`Bool.not`/`Decidable.decide` = `Bool.true`).
        if ty == self.base.bool_ty && rhs == self.base.bool_true {
            let (bt, btr, bfa, d) = (self.base.bool_ty, self.base.bool_true, self.base.bool_false, BinderInfo::Default);
            let lhs_w = self.reduce_whnf(lhs, 8u32);
            let sub_d = if depth > 0u32 { depth - 1u32 } else { 0u32 };
            if let Option::Some((bh, ba0, ba1)) = self.unfold_app2(lhs_w) {
                if let TermNode::Const { name: bnm, .. } = self.arena.term_node(bh) {
                    if bnm == self.base.nm_nat_ble {
                        if let Option::Some(hle) = self.try_prove_nat_le(st, ba0, ba1, depth) {
                            return Option::Some(self.mk_app3(self.base.nat_ble_eq_true_of_le, ba0, ba1, hle));
                        }
                    } else if bnm == self.base.nm_nat_beq {
                        if let Option::Some(heq) = self.try_prove_nat_eq(st, ba0, ba1, depth) {
                            let nat = self.base.nat_ty;
                            let (fn_, n_v) = self.fresh_fvar();
                            let (fk, k_v) = self.fresh_fvar();
                            let (fih, ih_v) = self.fresh_fvar();
                            let beq_refl_a = self.mk_app4(self.base.nat_rec_0,
                                self.mk_lam_fv(self.base.nm_x, d, nat, fn_, self.mk_eq(bt, self.mk_app2(self.base.nat_beq, n_v, n_v), btr)),
                                self.mk_eq_refl(bt, btr),
                                self.mk_lam_fv(self.base.nm_x, d, nat, fk, self.mk_lam_fv(self.base.nm_ih, d, self.mk_eq(bt, self.mk_app2(self.base.nat_beq, k_v, k_v), btr), fih, ih_v)),
                                ba0);
                            let (fx, x) = self.fresh_fvar();
                            let mot = self.mk_lam_fv(self.base.nm_x, d, nat, fx,
                                self.mk_eq(bt, self.mk_app2(self.base.nat_beq, ba0, x), btr));
                            return Option::Some(self.mk_eq_ndrec(nat, ba0, mot, beq_refl_a, ba1, heq));
                        }
                    } else if bnm == self.base.nm_bool_and && depth > 0u32 {
                        let p0_opt = match self.try_prove_eq(st, bt, ba0, btr, sub_d) { Option::Some(p) => Option::Some(p), Option::None => match self.prove_goal(st, self.mk_eq(bt, ba0, btr), sub_d) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None } };
                        if let Option::Some(p0) = p0_opt {
                            let p1_opt = match self.try_prove_eq(st, bt, ba1, btr, sub_d) { Option::Some(p) => Option::Some(p), Option::None => match self.prove_goal(st, self.mk_eq(bt, ba1, btr), sub_d) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None } };
                            if let Option::Some(p1) = p1_opt {
                                let (fx, x) = self.fresh_fvar();
                                let mot0 = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_eq(bt, self.mk_app2(self.base.bool_and, x, ba1), btr));
                                return Option::Some(self.mk_eq_ndrec(bt, btr, mot0, p1, ba0, self.mk_eq_symm(bt, ba0, btr, p0)));
                            }
                        }
                    } else if bnm == self.base.nm_bool_or && depth > 0u32 {
                        let p0_opt = match self.try_prove_eq(st, bt, ba0, btr, sub_d) { Option::Some(p) => Option::Some(p), Option::None => match self.prove_goal(st, self.mk_eq(bt, ba0, btr), sub_d) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None } };
                        if let Option::Some(p0) = p0_opt {
                            let (fx, x) = self.fresh_fvar();
                            let mot0 = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_eq(bt, self.mk_app2(self.base.bool_or, x, ba1), btr));
                            return Option::Some(self.mk_eq_ndrec(bt, btr, mot0, self.mk_eq_refl(bt, btr), ba0, self.mk_eq_symm(bt, ba0, btr, p0)));
                        }
                        let p1_opt = match self.try_prove_eq(st, bt, ba1, btr, sub_d) { Option::Some(p) => Option::Some(p), Option::None => match self.prove_goal(st, self.mk_eq(bt, ba1, btr), sub_d) { Result::Ok(p) => Option::Some(p), Result::Err(_) => Option::None } };
                        if let Option::Some(p1) = p1_opt {
                            let (fx, x) = self.fresh_fvar();
                            let mot0 = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_eq(bt, self.mk_app2(self.base.bool_or, x, ba1), btr));
                            return Option::Some(self.mk_app4(self.base.bool_rec_0, mot0, p1, self.mk_eq_refl(bt, btr), ba0));
                        }
                    } else if bnm == self.base.nm_decidable_decide && depth > 0u32 {
                        if let Result::Ok(hp) = self.prove_goal(st, ba0, sub_d) {
                            let (fd, dv) = self.fresh_fvar();
                            let (fhf, hnf) = self.fresh_fvar();
                            let (fht, _) = self.fresh_fvar();
                            let mot = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.decidable_c, ba0), fd,
                                self.mk_eq(bt, self.mk_app2(self.base.decidable_decide, ba0, dv), btr));
                            let br_f = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, ba0), fhf,
                                self.mk_app2(self.base.false_elim_0, self.mk_eq(bt, bfa, btr), self.arena.app(hnf, hp)));
                            let br_t = self.mk_lam_fv(self.base.nm_h, d, ba0, fht, self.mk_eq_refl(bt, btr));
                            return Option::Some(self.mk_dec_rec_cases(ba0, mot, br_f, br_t, ba1));
                        }
                    }
                }
            } else if let Option::Some((bh, ba0)) = self.unfold_app1(lhs_w) {
                if let TermNode::Const { name: bnm, .. } = self.arena.term_node(bh) {
                    if bnm == self.base.nm_bool_not && depth > 0u32 {
                        if let Result::Ok(hnot) = self.prove_goal(st, self.arena.app(self.base.not_c, self.mk_eq(bt, ba0, btr)), sub_d) {
                            let (fx, x) = self.fresh_fvar();
                            let mot = self.mk_lam_fv(self.base.nm_x, d, bt, fx, self.mk_arrow(self.arena.app(self.base.not_c, self.mk_eq(bt, x, btr)), self.mk_eq(bt, self.arena.app(self.base.bool_not, x), btr)));
                            let (fhf, _) = self.fresh_fvar(); let (fht, ht) = self.fresh_fvar();
                            let br_f = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, self.mk_eq(bt, bfa, btr)), fhf, self.mk_eq_refl(bt, btr));
                            let br_t = self.mk_lam_fv(self.base.nm_h, d, self.arena.app(self.base.not_c, self.mk_eq(bt, btr, btr)), fht,
                                self.mk_app2(self.base.false_elim_0, self.mk_eq(bt, bfa, btr), self.arena.app(ht, self.mk_eq_refl(bt, btr))));
                            return Option::Some(self.arena.app(self.mk_app4(self.base.bool_rec_0, mot, br_f, br_t, ba0), hnot));
                        }
                    }
                }
            }
        }

        // 5b. `List` snoc/append/map helper identities (`_list_len_snoc`, `_list_get_snoc_lt`, `_list_get_snoc_eq`, `_list_len_append`).
        if self.helpers.list_helpers_emitted {
            let (lh_l, la_l) = self.unfold_app_head(lhs);
            if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh_l) {
                if ln == self.helpers.list_len_name && la_l.len() == 2usize {
                    let (th0, ta0) = self.unfold_app_head(la_l[1usize]);
                    if let TermNode::Const { name: tn0, .. } = self.arena.term_node(th0) { if tn0 == self.helpers.list_take_name && ta0.len() == 3usize && depth >= 2u32 { if let Option::Some(hle) = self.try_prove_nat_le(st, ta0[1usize], self.mk_app2(self.helpers.list_len_def, ta0[0usize], ta0[2usize]), depth - 1u32) { self.ensure_list_take_helpers(); let s1 = self.mk_app4(self.helpers.list_len_take, ta0[0usize], ta0[1usize], ta0[2usize], hle); if self.is_def_eq(ta0[1usize], rhs) { return Option::Some(s1); } if let Option::Some(s2) = self.try_prove_eq(st, ty, ta0[1usize], rhs, depth - 1u32) { return Option::Some(self.mk_eq_trans(ty, lhs, ta0[1usize], rhs, s1, s2)); } } } }
                    let list_arg = self.reduce_whnf(la_l[1usize], 24u32);
                    if let Option::Some((ety, xs, x)) = self.match_snoc_list(list_arg) {
                        let step1 = self.mk_app3(self.helpers.list_len_snoc, ety, xs, x);
                        let mid = self.arena.app(self.base.nat_succ, self.mk_app2(self.helpers.list_len_def, ety, xs));
                        if self.is_def_eq(mid, rhs) {
                            return Option::Some(step1);
                        }
                        if depth >= 2u32 {
                            if let Option::Some(step2) = self.try_prove_eq(st, ty, mid, rhs, depth - 1u32) {
                                return Option::Some(self.mk_eq_trans(ty, lhs, mid, rhs, step1, step2));
                            }
                        }
                    } else {
                        let (ah, aa) = self.unfold_app_head(list_arg);
                        if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                            if an == self.base.nm_list_append && aa.len() == 3usize {
                                let step1 = self.mk_app3(self.helpers.list_len_append, aa[0usize], aa[1usize], aa[2usize]);
                                let mid = self.mk_app2(
                                    self.base.nat_add,
                                    self.mk_app2(self.helpers.list_len_def, aa[0usize], aa[1usize]),
                                    self.mk_app2(self.helpers.list_len_def, aa[0usize], aa[2usize]),
                                );
                                if self.is_def_eq(mid, rhs) {
                                    return Option::Some(step1);
                                }
                                if depth >= 2u32 {
                                    if let Option::Some(step2) = self.try_prove_eq(st, ty, mid, rhs, depth - 1u32) {
                                        return Option::Some(self.mk_eq_trans(ty, lhs, mid, rhs, step1, step2));
                                    }
                                }
                            }
                        }
                    }
                } else if ln == self.helpers.list_get_name && la_l.len() == 4usize && depth >= 2u32 {
                    let (th0, ta0) = self.unfold_app_head(la_l[1usize]);
                    if let TermNode::Const { name: tn0, .. } = self.arena.term_node(th0) { if tn0 == self.helpers.list_take_name && ta0.len() == 3usize { if let Option::Some(hlt) = self.try_prove_nat_lt(st, la_l[2usize], ta0[1usize], depth - 1u32) { self.ensure_list_take_helpers(); let s1 = self.mk_app6(self.helpers.list_get_take, ta0[0usize], la_l[3usize], ta0[1usize], ta0[2usize], la_l[2usize], hlt); let mid = self.mk_app4(self.helpers.list_get_def, ta0[0usize], ta0[2usize], la_l[2usize], la_l[3usize]); if self.is_def_eq(mid, rhs) { return Option::Some(s1); } if let Result::Ok(s2) = self.prove_goal(st, self.mk_eq(ty, mid, rhs), depth - 1u32) { return Option::Some(self.mk_eq_trans(ty, lhs, mid, rhs, s1, s2)); } } } }
                    let list_arg = self.reduce_whnf(la_l[1usize], 24u32);
                    if let Option::Some((ety, xs, x_el)) = self.match_snoc_list(list_arg) {
                        let nat = self.base.nat_ty;
                        let len_xs = self.mk_app2(self.helpers.list_len_def, ety, xs);
                        let idx_t = la_l[2usize];
                        let def_t = la_l[3usize];
                        let mut hlt_opt = self.try_prove_nat_lt(st, idx_t, len_xs, depth - 1u32);
                        if hlt_opt.is_none() {
                            for hi in 0usize..st.hyps.len() {
                                let (hh, ha) = self.unfold_app_head(st.hyps[hi].prop_term);
                                if let TermNode::Const { name: hn, .. } = self.arena.term_node(hh) {
                                    if hn == self.base.nm_eq && ha.len() == 3usize && ha[0usize] == nat && self.is_def_eq(ha[1usize], len_xs) {
                                        if let Option::Some(hlt_b) = self.try_prove_nat_lt(st, idx_t, ha[2usize], depth - 1u32) {
                                            let (fx, x) = self.fresh_fvar();
                                            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_lt, idx_t, x));
                                            let sym = self.mk_eq_symm(nat, ha[1usize], ha[2usize], st.hyps[hi].proof_term);
                                            hlt_opt = Option::Some(self.mk_eq_ndrec(nat, ha[2usize], mot, hlt_b, ha[1usize], sym));
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if let Option::Some(hlt) = hlt_opt {
                            let step1 = self.mk_app6(self.helpers.list_get_snoc_lt, ety, x_el, def_t, xs, idx_t, hlt);
                            let mid = self.mk_app4(self.helpers.list_get_def, ety, xs, idx_t, def_t);
                            if self.is_def_eq(mid, rhs) {
                                return Option::Some(step1);
                            }
                            if let Option::Some(step2) = self.try_prove_eq(st, ty, mid, rhs, depth - 1u32) {
                                return Option::Some(self.mk_eq_trans(ty, lhs, mid, rhs, step1, step2));
                            }
                        }
                        let mut heq_opt = self.try_prove_nat_eq(st, idx_t, len_xs, depth - 1u32);
                        if heq_opt.is_none() {
                            for hi in 0usize..st.hyps.len() {
                                let (hh, ha) = self.unfold_app_head(st.hyps[hi].prop_term);
                                if let TermNode::Const { name: hn, .. } = self.arena.term_node(hh) {
                                    if hn == self.base.nm_eq && ha.len() == 3usize && ha[0usize] == nat && self.is_def_eq(ha[1usize], len_xs) {
                                        if let Option::Some(heq_b) = self.try_prove_nat_eq(st, idx_t, ha[2usize], depth - 1u32) {
                                            let sym = self.mk_eq_symm(nat, ha[1usize], ha[2usize], st.hyps[hi].proof_term);
                                            heq_opt = Option::Some(self.mk_eq_trans(nat, idx_t, ha[2usize], ha[1usize], heq_b, sym));
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        if let Option::Some(heq) = heq_opt {
                            let snoc_t = self.mk_app3(self.helpers.list_snoc_def, ety, xs, x_el);
                            let step_eq = self.mk_app4(self.helpers.list_get_snoc_eq, ety, x_el, def_t, xs);
                            let (fx, x) = self.fresh_fvar();
                            let f_get = self.mk_lam_fv(
                                self.base.nm_x,
                                BinderInfo::Default,
                                nat,
                                fx,
                                self.mk_app4(self.helpers.list_get_def, ety, snoc_t, x, def_t),
                            );
                            let step0 = self.mk_congr_arg(nat, ty, idx_t, len_xs, f_get, heq);
                            let mid1 = self.mk_app4(self.helpers.list_get_def, ety, snoc_t, len_xs, def_t);
                            let step_to_x = self.mk_eq_trans(ty, lhs, mid1, x_el, step0, step_eq);
                            if self.is_def_eq(x_el, rhs) {
                                return Option::Some(step_to_x);
                            }
                            if let Option::Some(step2) = self.try_prove_eq(st, ty, x_el, rhs, depth - 1u32) {
                                return Option::Some(self.mk_eq_trans(ty, lhs, x_el, rhs, step_to_x, step2));
                            }
                        }
                    }
                }
                if ln == self.helpers.list_get_name && la_l.len() == 4usize && depth >= 2u32 {
                    for hi in 0usize..st.hyps.len() {
                        let (hh, ha) = self.unfold_app_head(st.hyps[hi].prop_term);
                        if let TermNode::Const { name: hn, .. } = self.arena.term_node(hh) { if hn == self.base.nm_eq && ha.len() == 3usize && ha[0usize] == ty && self.is_def_eq(ha[2usize], rhs) && ha[1usize] != lhs { let (gh1, ga1) = self.unfold_app_head(ha[1usize]); if let TermNode::Const { name: gn1, .. } = self.arena.term_node(gh1) { if gn1 == self.helpers.list_get_name && ga1.len() == 4usize { if let Option::Some(p_eq) = self.try_prove_eq(st, ty, ha[1usize], lhs, depth - 1u32) { return Option::Some(self.mk_eq_trans(ty, lhs, ha[1usize], rhs, self.mk_eq_symm(ty, ha[1usize], lhs, p_eq), st.hyps[hi].proof_term)); } } } } }
                    }
                }
            }
        }

        // 6. General N-ary structural congruence (`congrArg` across arbitrary application arities, on raw or WHNF terms).
        if depth >= 2u32 {
            let mut pass = 0u32;
            while pass < 2u32 decreases 2u32 - pass {
                let (cl, cr) = if pass == 0u32 {
                    (lhs, rhs)
                } else {
                    let nl = self.reduce_whnf(lhs, 16u32);
                    let nr = self.reduce_whnf(rhs, 16u32);
                    if nl == lhs && nr == rhs {
                        break;
                    }
                    (nl, nr)
                };
                pass += 1u32;
                let (lh, la) = self.unfold_app_head(cl);
                let (rh, ra) = self.unfold_app_head(cr);
                if lh == rh && la.len() == ra.len() && la.len() >= 1usize && la.len() <= 8usize {
                    let mut cur_args = Vec::<TermId>::new();
                    for ai in 0usize..la.len() { cur_args.push(la[ai]); }
                    let mut cur_term = cl;
                    let mut acc_pf = self.mk_eq_refl(ty, cl);
                    let mut any_diff = false;
                    let mut all_ok = true;
                    for ai in 0usize..la.len() {
                        if self.is_def_eq(cur_args[ai], ra[ai]) {
                            continue;
                        }
                        any_diff = true;
                        let aty = self.infer_cic_ty(cur_args[ai], st.vars.as_slice());
                        if let TermNode::Sort(_) = self.arena.term_node(aty) {
                            all_ok = false;
                            break;
                        }
                        if let Option::Some(pk) = self.try_prove_eq(st, aty, cur_args[ai], ra[ai], depth - 1u32) {
                            let (fx, x) = self.fresh_fvar();
                            let mut body = lh;
                            for bi in 0usize..cur_args.len() {
                                body = self.arena.app(body, if bi == ai { x } else { cur_args[bi] });
                            }
                            let fk = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, aty, fx, body);
                            let step_k = self.mk_congr_arg(aty, ty, cur_args[ai], ra[ai], fk, pk);
                            cur_args[ai] = ra[ai];
                            let mut next_term = lh;
                            for bi in 0usize..cur_args.len() {
                                next_term = self.arena.app(next_term, cur_args[bi]);
                            }
                            acc_pf = self.mk_eq_trans(ty, cl, cur_term, next_term, acc_pf, step_k);
                            cur_term = next_term;
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if all_ok && any_diff {
                        return Option::Some(acc_pf);
                    }
                }
            }
        }

        Option::None
    }

    fn match_snoc_list(&self, t: TermId) -> Option<(TermId, TermId, TermId)> {
        if let Option::Some((ah, a0, a1, a2)) = self.unfold_app3(t) {
            if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                if an == self.helpers.list_snoc_name {
                    return Option::Some((a0, a1, a2));
                }
                if an == self.base.nm_list_append {
                    if let Option::Some((rh, _, r1, r2)) = self.unfold_app3(a2) {
                        if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
                            if rn == self.base.nm_list_cons {
                                if let Option::Some((nh, _)) = self.unfold_app1(r2) {
                                    if let TermNode::Const { name: nn, .. } = self.arena.term_node(nh) {
                                        if nn == self.base.nm_list_nil {
                                            return Option::Some((a0, a1, r1));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Option::None
    }

    fn try_prove_nat_eq(
        &mut self,
        st: &mut ProofState,
        lhs: TermId,
        rhs: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        let nat = self.base.nat_ty;
        if self.is_def_eq(lhs, rhs) {
            return Option::Some(self.mk_eq_refl(nat, lhs));
        }
        let (lh, la) = self.unfold_app_head(lhs);
        let (rh, ra) = self.unfold_app_head(rhs);

        if let TermNode::Const { name, .. } = self.arena.term_node(lh) {
            if name == self.base.nm_nat_mod && la.len() == 2usize && self.is_def_eq(la[0usize], rhs) {
                let m_mod = la[1usize];
                for hi in 0usize..st.hyps.len() {
                    if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[hi].prop_term) {
                        if let TermNode::Const { name: hn, .. } = self.arena.term_node(hh) {
                            if hn == self.base.nm_nat_lt && self.is_def_eq(h0, rhs) && self.is_def_eq(h1, m_mod) {
                                let hlt = st.hyps[hi].proof_term;
                                self.ensure_nat_mod_helpers();
                                return Option::Some(self.mk_app3(self.helpers.nat_mod_eq_of_lt, rhs, m_mod, hlt));
                            }
                        }
                    }
                }
            }
        }
        // Direct algebraic identities.
        if let Option::Some((la0, la1)) = self.match_nat_max(lhs) {
            if let Option::Some(0u64) = self.try_nat_lit(la0) {
                if self.is_def_eq(la1, rhs) {
                    return Option::Some(self.arena.app(self.helpers.nat_max_zero_left, la1));
                }
            }
            if let Option::Some(0u64) = self.try_nat_lit(la1) {
                if self.is_def_eq(la0, rhs) {
                    return Option::Some(self.arena.app(self.helpers.nat_max_zero_right, la0));
                }
            }
            if let Option::Some((ra0, ra1)) = self.match_nat_max(rhs) {
                if self.is_def_eq(la0, ra1) && self.is_def_eq(la1, ra0) {
                    return Option::Some(self.mk_app2(self.helpers.nat_max_comm, la0, la1));
                }
                // `max (max a b) c = max a (max b c)`
                if let (Option::Some((l0a0, l0a1)), Option::Some((r1a0, r1a1))) = (self.match_nat_max(la0), self.match_nat_max(ra1)) {
                    if self.is_def_eq(l0a0, ra0) && self.is_def_eq(l0a1, r1a0) && self.is_def_eq(la1, r1a1) {
                        return Option::Some(self.mk_app3(self.helpers.nat_max_assoc, l0a0, l0a1, la1));
                    }
                }
                // `max a (max b c) = max (max a b) c`
                if let (Option::Some((l1a0, l1a1)), Option::Some((r0a0, r0a1))) = (self.match_nat_max(la1), self.match_nat_max(ra0)) {
                    if self.is_def_eq(la0, r0a0) && self.is_def_eq(l1a0, r0a1) && self.is_def_eq(l1a1, ra1) {
                        return Option::Some(self.mk_eq_symm(nat, rhs, lhs, self.mk_app3(self.helpers.nat_max_assoc, la0, l1a0, l1a1)));
                    }
                }
                // `max a (max b c) = max b (max a c)` (left-commutativity of `max`)
                if let (Option::Some((l1a0, l1a1)), Option::Some((r1a0, r1a1))) = (self.match_nat_max(la1), self.match_nat_max(ra1)) {
                    if self.is_def_eq(la0, r1a0) && self.is_def_eq(l1a0, ra0) && self.is_def_eq(l1a1, r1a1) {
                        let a = la0;
                        let b = l1a0;
                        let c = l1a1;
                        let md = self.helpers.nat_max_def;
                        let mab = self.mk_app2(md, a, b);
                        let mba = self.mk_app2(md, b, a);
                        let mid1 = self.mk_app2(md, mab, c);
                        let mid2 = self.mk_app2(md, mba, c);
                        let s1 = self.mk_eq_symm(nat, mid1, lhs, self.mk_app3(self.helpers.nat_max_assoc, a, b, c));
                        let (fx, x) = self.fresh_fvar();
                        let f_c = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(md, x, c));
                        let s2 = self.mk_congr_arg(nat, nat, mab, mba, f_c, self.mk_app2(self.helpers.nat_max_comm, a, b));
                        let s3 = self.mk_app3(self.helpers.nat_max_assoc, b, a, c);
                        return Option::Some(self.mk_eq_trans(nat, lhs, mid2, rhs, self.mk_eq_trans(nat, lhs, mid1, mid2, s1, s2), s3));
                    }
                }
            }
            if let Option::Some(p) = self.try_prove_nat_max_eq_arg(st, lhs, la0, la1, rhs, depth) {
                return Option::Some(p);
            }
        }
        if let Option::Some((ra0, ra1)) = self.match_nat_max(rhs) {
            if let Option::Some(p) = self.try_prove_nat_max_eq_arg(st, rhs, ra0, ra1, lhs, depth) {
                return Option::Some(self.mk_eq_symm(nat, rhs, lhs, p));
            }
        }
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_nat_add && la.len() == 2usize {
                // a + b = b + a
                if rh == lh && ra.len() == 2usize && la[0usize] == ra[1usize] && la[1usize] == ra[0usize] {
                    return Option::Some(self.mk_app2(self.base.nat_add_comm, la[0usize], la[1usize]));
                }
                // (a - b) + b = a when b <= a
                let (l0h, l0a) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: n0, .. } = self.arena.term_node(l0h) {
                    if n0 == self.base.nm_nat_sub && l0a.len() == 2usize && l0a[0usize] == rhs && l0a[1usize] == la[1usize] {
                        if let Option::Some(hle) = self.try_prove_nat_le(st, la[1usize], rhs, depth) {
                            return Option::Some(self.mk_app3(self.base.nat_sub_add_cancel, rhs, la[1usize], hle));
                        }
                    }
                }
                // a + (b - a) = b when a <= b
                let (l1h, l1a) = self.unfold_app_head(la[1usize]);
                if let TermNode::Const { name: n1, .. } = self.arena.term_node(l1h) {
                    if n1 == self.base.nm_nat_sub && l1a.len() == 2usize && l1a[0usize] == rhs && l1a[1usize] == la[0usize] {
                        if let Option::Some(hle) = self.try_prove_nat_le(st, la[0usize], rhs, depth) {
                            return Option::Some(self.mk_app3(self.base.nat_add_sub_of_le, la[0usize], rhs, hle));
                        }
                    }
                }
                // Nested `(a + (b - a)) + c = rhs` -> simplify `a + (b - a) = b` when `a <= b`!
                if depth > 0u32 {
                    let (a0h, a0a) = self.unfold_app_head(la[0usize]);
                    if let TermNode::Const { name: a0n, .. } = self.arena.term_node(a0h) {
                        if a0n == self.base.nm_nat_add && a0a.len() == 2usize {
                            let (s1h, s1a) = self.unfold_app_head(a0a[1usize]);
                            if let TermNode::Const { name: s1n, .. } = self.arena.term_node(s1h) {
                                if s1n == self.base.nm_nat_sub && s1a.len() == 2usize && self.is_def_eq(s1a[1usize], a0a[0usize]) {
                                    if let Option::Some(hle) = self.try_prove_nat_le(st, a0a[0usize], s1a[0usize], depth - 1u32) {
                                        let p_inner = self.mk_app3(self.base.nat_add_sub_of_le, a0a[0usize], s1a[0usize], hle);
                                        let mid = self.mk_app2(self.base.nat_add, s1a[0usize], la[1usize]);
                                        if let Option::Some(p_rest) = self.try_prove_nat_eq(st, mid, rhs, depth - 1u32) {
                                            let (fx, x) = self.fresh_fvar();
                                            let f_add = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, la[1usize]));
                                            let p1 = self.mk_congr_arg(nat, nat, la[0usize], s1a[0usize], f_add, p_inner);
                                            return Option::Some(self.mk_eq_trans(nat, lhs, mid, rhs, p1, p_rest));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else if ln == self.base.nm_nat_mul && la.len() == 2usize {
                // a * 0 = 0 / 0 * a = 0
                if let Option::Some(0u64) = self.try_nat_lit(rhs) {
                    if let Option::Some(0u64) = self.try_nat_lit(la[0usize]) {
                        return Option::Some(self.arena.app(self.helpers.nat_zero_mul, la[1usize]));
                    }
                    if let Option::Some(0u64) = self.try_nat_lit(la[1usize]) {
                        return Option::Some(self.arena.app(self.helpers.nat_mul_zero, la[0usize]));
                    }
                }
                // a * b = b * a
                if rh == lh && ra.len() == 2usize && la[0usize] == ra[1usize] && la[1usize] == ra[0usize] {
                    return Option::Some(self.mk_app2(self.helpers.nat_mul_comm, la[0usize], la[1usize]));
                }
                // a * (b + c) = a * b + a * c
                let (r1h, r1a) = self.unfold_app_head(la[1usize]);
                if let TermNode::Const { name: n1, .. } = self.arena.term_node(r1h) {
                    if n1 == self.base.nm_nat_add && r1a.len() == 2usize {
                        let exp = self.mk_app2(
                            self.base.nat_add,
                            self.mk_app2(self.base.nat_mul, la[0usize], r1a[0usize]),
                            self.mk_app2(self.base.nat_mul, la[0usize], r1a[1usize]),
                        );
                        if self.is_def_eq(exp, rhs) {
                            return Option::Some(self.mk_app3(self.helpers.nat_left_distrib, la[0usize], r1a[0usize], r1a[1usize]));
                        }
                    }
                }
                // (a + b) * c = a * c + b * c
                let (l0h, l0a) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: n0, .. } = self.arena.term_node(l0h) {
                    if n0 == self.base.nm_nat_add && l0a.len() == 2usize {
                        let exp = self.mk_app2(
                            self.base.nat_add,
                            self.mk_app2(self.base.nat_mul, l0a[0usize], la[1usize]),
                            self.mk_app2(self.base.nat_mul, l0a[1usize], la[1usize]),
                        );
                        if self.is_def_eq(exp, rhs) {
                            return Option::Some(self.mk_app3(self.helpers.nat_right_distrib, l0a[0usize], l0a[1usize], la[1usize]));
                        }
                    }
                }
            } else if ln == self.base.nm_nat_pow && la.len() == 2usize {
                let (eh, ea) = self.unfold_app_head(la[1usize]);
                if let TermNode::Const { name: en, .. } = self.arena.term_node(eh) {
                    if en == self.base.nm_nat_add && ea.len() == 2usize {
                        let exp = self.mk_app2(
                            self.base.nat_mul,
                            self.mk_app2(self.base.nat_pow, la[0usize], ea[0usize]),
                            self.mk_app2(self.base.nat_pow, la[0usize], ea[1usize]),
                        );
                        if self.is_def_eq(exp, rhs) {
                            return Option::Some(self.mk_app3(self.helpers.nat_pow_add, la[0usize], ea[0usize], ea[1usize]));
                        }
                    }
                }
            }
        }

        // `Nat.div` and `Nat.sub` direct rules.
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_nat_sub && la.len() == 2usize {
                let (s0h, s0a) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: s0n, .. } = self.arena.term_node(s0h) {
                    if s0n == self.base.nm_nat_add && s0a.len() == 2usize {
                        if self.is_def_eq(s0a[1usize], la[1usize]) && self.is_def_eq(s0a[0usize], rhs) {
                            return Option::Some(self.mk_app2(self.helpers.nat_add_sub_cancel, s0a[0usize], s0a[1usize]));
                        }
                    }
                }
                if self.try_nat_lit(rhs) == Option::Some(0u64) && depth > 0u32 {
                    if let Option::Some(vb) = self.try_nat_lit(la[1usize]) {
                        if vb > 0u64 {
                            if let Option::Some(heq) = self.try_prove_nat_eq(st, la[0usize], la[1usize], depth - 1u32) {
                                let (fx, x) = self.fresh_fvar();
                                let f_sub = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_sub, x, la[1usize]));
                                return Option::Some(self.mk_congr_arg(nat, nat, la[0usize], la[1usize], f_sub, heq));
                            }
                        }
                    }
                }
            } else if ln == self.base.nm_nat_div && la.len() == 2usize {
                if let Option::Some(0u64) = self.try_nat_lit(rhs) {
                    if let Option::Some(hlt) = self.try_prove_nat_lt(st, la[0usize], la[1usize], depth) {
                        return Option::Some(self.mk_app3(self.helpers.nat_div_eq_zero_of_lt, la[0usize], la[1usize], hlt));
                    }
                }
                // `(a + b * q) / b = q` when `0 < b` and `a < b`
                let (d0h, d0a) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: d0n, .. } = self.arena.term_node(d0h) {
                    if d0n == self.base.nm_nat_add && d0a.len() == 2usize {
                        let (m1h, m1a) = self.unfold_app_head(d0a[1usize]);
                        if let TermNode::Const { name: m1n, .. } = self.arena.term_node(m1h) {
                            if m1n == self.base.nm_nat_mul && m1a.len() == 2usize && self.is_def_eq(m1a[0usize], la[1usize]) && self.is_def_eq(m1a[1usize], rhs) {
                                let z = self.arena.nat_lit(0u64);
                                if let Option::Some(hb) = self.try_prove_nat_lt(st, z, la[1usize], depth) {
                                    if let Option::Some(hab) = self.try_prove_nat_lt(st, d0a[0usize], la[1usize], depth) {
                                        return Option::Some(self.mk_app5(self.helpers.nat_div_add_mul, d0a[0usize], la[1usize], rhs, hb, hab));
                                    }
                                }
                            }
                        }
                    } else if d0n == self.base.nm_nat_div && d0a.len() == 2usize {
                        let exp = self.mk_app2(self.base.nat_div, d0a[0usize], self.mk_app2(self.base.nat_mul, d0a[1usize], la[1usize]));
                        if self.is_def_eq(exp, rhs) {
                            return Option::Some(self.mk_app3(self.helpers.nat_div_div, d0a[0usize], d0a[1usize], la[1usize]));
                        }
                    }
                }
            } else if ln == self.base.nm_nat_mod && la.len() == 2usize {
                // `(a + b * k) % k = a % k`, `(a + k * b) % k = a % k`, `(b * k) % k = 0`, `(k * b) % k = 0`!
                let k = la[1usize];
                let (m0h, m0a) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: m0n, .. } = self.arena.term_node(m0h) {
                    if m0n == self.base.nm_nat_add && m0a.len() == 2usize {
                        let (p1h, p1a) = self.unfold_app_head(m0a[1usize]);
                        if let TermNode::Const { name: p1n, .. } = self.arena.term_node(p1h) {
                            if p1n == self.base.nm_nat_mul && p1a.len() == 2usize {
                                if self.is_def_eq(p1a[1usize], k) {
                                    let a = m0a[0usize]; let b = p1a[0usize];
                                    let mid = self.mk_app2(self.base.nat_mod, a, k);
                                    if self.is_def_eq(mid, rhs) {
                                        self.ensure_nat_mod_helpers();
                                        return Option::Some(self.mk_app3(self.helpers.nat_mod_add_mul_right, a, b, k));
                                    }
                                    if depth > 0u32 {
                                        if let Option::Some(p2) = self.try_prove_nat_eq(st, mid, rhs, depth - 1u32) {
                                            self.ensure_nat_mod_helpers();
                                            let p1 = self.mk_app3(self.helpers.nat_mod_add_mul_right, a, b, k);
                                            return Option::Some(self.mk_eq_trans(nat, lhs, mid, rhs, p1, p2));
                                        }
                                    }
                                } else if self.is_def_eq(p1a[0usize], k) {
                                    let a = m0a[0usize]; let b = p1a[1usize];
                                    let mid = self.mk_app2(self.base.nat_mod, a, k);
                                    let swapped = self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, a, self.mk_app2(self.base.nat_mul, b, k)), k);
                                    if self.is_def_eq(mid, rhs) {
                                        self.ensure_nat_mod_helpers();
                                        let (fx, x) = self.fresh_fvar();
                                        let f_m = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_mod, self.mk_app2(self.base.nat_add, a, x), k));
                                        let s1 = self.mk_congr_arg(nat, nat, m0a[1usize], self.mk_app2(self.base.nat_mul, b, k), f_m, self.mk_app2(self.helpers.nat_mul_comm, k, b));
                                        let s2 = self.mk_app3(self.helpers.nat_mod_add_mul_right, a, b, k);
                                        return Option::Some(self.mk_eq_trans(nat, lhs, swapped, mid, s1, s2));
                                    }
                                }
                            }
                        }
                    } else if m0n == self.base.nm_nat_mul && m0a.len() == 2usize && self.try_nat_lit(rhs) == Option::Some(0u64) {
                        let z = self.arena.nat_lit(0u64);
                        if self.is_def_eq(m0a[1usize], k) {
                            self.ensure_nat_mod_helpers();
                            let b = m0a[0usize];
                            let z_bk = self.mk_app2(self.base.nat_add, z, la[0usize]);
                            let (fx, x) = self.fresh_fvar();
                            let f_m = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_mod, x, k));
                            let s1 = self.mk_congr_arg(nat, nat, la[0usize], z_bk, f_m, self.mk_eq_symm(nat, z_bk, la[0usize], self.arena.app(self.base.nat_zero_add, la[0usize])));
                            let s2 = self.mk_app3(self.helpers.nat_mod_add_mul_right, z, b, k);
                            return Option::Some(self.mk_eq_trans(nat, lhs, self.mk_app2(self.base.nat_mod, z_bk, k), self.mk_app2(self.base.nat_mod, z, k), s1, s2));
                        } else if self.is_def_eq(m0a[0usize], k) {
                            self.ensure_nat_mod_helpers();
                            let b = m0a[1usize];
                            let bk = self.mk_app2(self.base.nat_mul, b, k);
                            let z_bk = self.mk_app2(self.base.nat_add, z, bk);
                            let (fx, x) = self.fresh_fvar();
                            let f_m = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_mod, x, k));
                            let s0 = self.mk_congr_arg(nat, nat, la[0usize], bk, f_m, self.mk_app2(self.helpers.nat_mul_comm, k, b));
                            let s1 = self.mk_congr_arg(nat, nat, bk, z_bk, f_m, self.mk_eq_symm(nat, z_bk, bk, self.arena.app(self.base.nat_zero_add, bk)));
                            let s2 = self.mk_app3(self.helpers.nat_mod_add_mul_right, z, b, k);
                            return Option::Some(self.mk_eq_trans(nat, lhs, self.mk_app2(self.base.nat_mod, z_bk, k), self.mk_app2(self.base.nat_mod, z, k), self.mk_eq_trans(nat, lhs, self.mk_app2(self.base.nat_mod, bk, k), self.mk_app2(self.base.nat_mod, z_bk, k), s0, s1), s2));
                        }
                    }
                }
            }
        }

        // General AC-normalization for `Nat.add` expressions (proves any permutation/reassociation + 0-drop!).
        let (cl, pl) = self.canon_nat_add_proof(lhs, 16u32);
        let (cr, pr) = self.canon_nat_add_proof(rhs, 16u32);
        if cl == cr {
            let pr_sym = self.mk_eq_symm(nat, rhs, cr, pr);
            return Option::Some(self.mk_eq_trans(nat, lhs, cl, rhs, pl, pr_sym));
        }

        // General AC-normalization for `Nat.mul` expressions!
        let (ml, pml) = self.canon_nat_mul_proof(lhs, 16u32);
        let (mr, pmr) = self.canon_nat_mul_proof(rhs, 16u32);
        if ml == mr {
            let pmr_sym = self.mk_eq_symm(nat, rhs, mr, pmr);
            return Option::Some(self.mk_eq_trans(nat, lhs, ml, rhs, pml, pmr_sym));
        }

        // Antisymmetry: `lhs <= rhs` and `rhs <= lhs` (including derived `i < Nat.succ k => i <= k` and ACI `nat_max`!) -> `lhs = rhs`.
        if depth >= 1u32 {
            let is_max_eq = self.match_nat_max(lhs).is_some() || self.match_nat_max(rhs).is_some();
            let le_d = if is_max_eq && depth >= 3u32 { 3u32 } else { 1u32 };
            let mut pl_r_opt = self.try_prove_nat_le(st, lhs, rhs, le_d);
            if pl_r_opt.is_none() && self.try_nat_lit(rhs) == Option::Some(0u64) { // `x <= 0` from `x < 1`
                let one = self.arena.nat_lit(1u64);
                if let Option::Some(h) = self.try_prove_nat_lt(st, lhs, one, 2u32) {
                    pl_r_opt = Option::Some(self.mk_app3(self.base.nat_le_of_succ_le_succ, lhs, rhs, h));
                }
            }
            let pr_l_opt = self.try_prove_nat_le(st, rhs, lhs, le_d);
            if let (Option::Some(pl_r), Option::Some(pr_l)) = (pl_r_opt, pr_l_opt) {
                return Option::Some(self.mk_app4(self.helpers.nat_le_antisymm, lhs, rhs, pl_r, pr_l));
            }
            // Trichotomy contradiction: ONLY when `depth >= 4u32` (never re-entered from `try_prove_by_contradiction`'s depth-3 call!).
            if depth >= 4u32 {
                let mut has_univ_nat = false;
                for hi in 0usize..st.hyps.len() {
                    if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(st.hyps[hi].prop_term) {
                        if dom == nat && self.arena.loose_bvar_bound(body) > 0u32 {
                            has_univ_nat = true;
                            break;
                        }
                    }
                }
                if has_univ_nat {
                    let pair_opt: Option<(TermId, TermId, TermId, bool)> = match pl_r_opt {
                        Option::Some(p) => Option::Some((lhs, rhs, p, false)),
                        Option::None => match pr_l_opt {
                            Option::Some(p) => Option::Some((rhs, lhs, p, true)),
                            Option::None => Option::None,
                        },
                    };
                    if let Option::Some((lo_t, hi_t, hle, swapped)) = pair_opt {
                        let eq_p = self.mk_eq(nat, lo_t, hi_t);
                        let lt_p = self.mk_app2(self.base.nat_lt, lo_t, hi_t);
                        let (feq, heq) = self.fresh_fvar();
                        let (flt, hlt) = self.fresh_fvar();
                        let mut st_lt = st.clone_state();
                        self.assume_hyp(&mut st_lt, hlt, lt_p, 4u32);
                        let z = self.arena.nat_lit(0u64);
                        let hpos_hi = self.mk_app5(self.base.nat_lt_of_le_of_lt, z, lo_t, hi_t, self.arena.app(self.base.nat_zero_le, lo_t), hlt);
                        self.assume_hyp(&mut st_lt, hpos_hi, self.mk_app2(self.base.nat_lt, z, hi_t), 3u32);
                        let hi_m1 = self.mk_app2(self.base.nat_sub, hi_t, self.arena.nat_lit(1u64));
                        let hlen_u = st_lt.hyps.len();
                        for hui in 0usize..hlen_u {
                            let uhp = st_lt.hyps[hui].prop_term;
                            let uhpf = st_lt.hyps[hui].proof_term;
                            if let TermNode::ForallE { dom, body, .. } = self.arena.term_node(uhp) {
                                if dom == nat && self.arena.loose_bvar_bound(body) > 0u32 {
                                    if let Result::Ok(ip) = instantiate1(&mut self.arena, body, hi_m1) {
                                        let ipf = self.arena.app(uhpf, hi_m1);
                                        if let TermNode::ForallE { dom: gdom, body: gbody, .. } = self.arena.term_node(ip) {
                                            if self.arena.loose_bvar_bound(gbody) == 0u32 {
                                                if let Result::Ok(pg) = self.prove_goal(&mut st_lt, gdom, 3u32) {
                                                    self.assume_hyp(&mut st_lt, self.arena.app(ipf, pg), gbody, 3u32);
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if let Result::Ok(pf_f) = self.prove_goal(&mut st_lt, self.base.false_ty, 3u32) {
                            let d = BinderInfo::Default;
                            let g_eq = self.mk_eq(nat, lhs, rhs);
                            let br_eq = self.mk_lam_fv(self.base.nm_h, d, eq_p, feq, if swapped { self.mk_eq_symm(nat, lo_t, hi_t, heq) } else { heq });
                            let br_lt = self.mk_lam_fv(self.base.nm_h, d, lt_p, flt, self.mk_app2(self.base.false_elim_0, g_eq, pf_f));
                            return Option::Some(self.mk_app6(self.base.or_elim, eq_p, lt_p, g_eq, self.mk_app3(self.base.nat_eq_or_lt_of_le, lo_t, hi_t, hle), br_eq, br_lt));
                        }
                    }
                }
            }
        }

        Option::None
    }

    fn mk_congr_bin_nat(
        &mut self,
        op: TermId,
        t: TermId,
        a: TermId,
        a_c: TermId,
        pa: TermId,
        b: TermId,
        b_c: TermId,
        pb: TermId,
    ) -> (TermId, TermId) with Alloc {
        let nat = self.base.nat_ty;
        let mid1 = self.mk_app2(op, a_c, b);
        let mid2 = self.mk_app2(op, a_c, b_c);
        let (fx, x) = self.fresh_fvar();
        let fa = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(op, x, b));
        let s1 = self.mk_congr_arg(nat, nat, a, a_c, fa, pa);
        let (fy, y) = self.fresh_fvar();
        let fb = self.mk_lam_fv(self.base.nm_y, BinderInfo::Default, nat, fy, self.mk_app2(op, a_c, y));
        let s2 = self.mk_congr_arg(nat, nat, b, b_c, fb, pb);
        (mid2, self.mk_eq_trans(nat, t, mid1, mid2, s1, s2))
    }

    fn insert_atom_ac(
        &mut self,
        op: TermId,
        op_nm: NameId,
        left_comm: TermId,
        comm: TermId,
        a: TermId,
        b: TermId,
        limit: u32,
    ) -> (TermId, TermId) with Alloc
        decreases limit
    {
        let nat = self.base.nat_ty;
        let ab = self.mk_app2(op, a, b);
        if limit == 0u32 {
            return (ab, self.mk_eq_refl(nat, ab));
        }
        let next = limit - 1u32;
        let (bh, ba) = self.unfold_app_head(b);
        if let TermNode::Const { name, .. } = self.arena.term_node(bh) {
            if name == op_nm && ba.len() == 2usize {
                let b0 = ba[0usize];
                let b1 = ba[1usize];
                if self.nat_atom_le(a, b0) {
                    return (ab, self.mk_eq_refl(nat, ab));
                }
                let a_b1 = self.mk_app2(op, a, b1);
                let t3 = self.mk_app2(op, b0, a_b1);
                let p_lc = self.mk_app3(left_comm, a, b0, b1);
                let (ins, p_ins) = self.insert_atom_ac(op, op_nm, left_comm, comm, a, b1, next);
                let fin = self.mk_app2(op, b0, ins);
                let (fz, z) = self.fresh_fvar();
                let fb0 = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz, self.mk_app2(op, b0, z));
                let p_cong = self.mk_congr_arg(nat, nat, a_b1, ins, fb0, p_ins);
                return (fin, self.mk_eq_trans(nat, ab, t3, fin, p_lc, p_cong));
            }
        }
        if self.nat_atom_le(a, b) {
            (ab, self.mk_eq_refl(nat, ab))
        } else {
            (self.mk_app2(op, b, a), self.mk_app2(comm, a, b))
        }
    }

    /// Produces `(canon_t, proof : Eq Nat t canon_t)` where `canon_t` is a sorted right-associated
    /// `Nat.add` sum with `0`s eliminated, proved strictly via `Nat.add_assoc`, `Nat.add_comm`,
    /// `Nat.add_left_comm`, `Nat.zero_add`, and `Eq.refl`/`Eq.trans`/`congrArg`.
    pub(crate) fn canon_nat_add_proof(&mut self, t: TermId, limit: u32) -> (TermId, TermId) with Alloc
        decreases limit
    {
        let nat = self.base.nat_ty;
        if limit == 0u32 {
            return (t, self.mk_eq_refl(nat, t));
        }
        let next = limit - 1u32;
        let (head, args) = self.unfold_app_head(t);
        if let TermNode::Const { name, .. } = self.arena.term_node(head) {
            if name == self.base.nm_nat_add && args.len() == 2usize {
                let (a_c, pa) = self.canon_nat_add_proof(args[0usize], next);
                let (b_c, pb) = self.canon_nat_add_proof(args[1usize], next);
                let (mid2, p_ab) = self.mk_congr_bin_nat(self.base.nat_add, t, args[0usize], a_c, pa, args[1usize], b_c, pb);
                let (merged, p_merge) = self.merge_canon_ac(false, a_c, b_c, next);
                return (merged, self.mk_eq_trans(nat, t, mid2, merged, p_ab, p_merge));
            } else if name == self.base.nm_nat_mul && args.len() == 2usize && limit >= 2u32 {
                // Distribute `Nat.mul` over `Nat.add` and canonicalize monomial products so any `Nat` polynomial identity closes!
                let (a_c, pa) = self.canon_nat_add_proof(args[0usize], next);
                let (b_c, pb) = self.canon_nat_add_proof(args[1usize], next);
                let (mid2, p_ab) = self.mk_congr_bin_nat(self.base.nat_mul, t, args[0usize], a_c, pa, args[1usize], b_c, pb);
                let (ah, aa) = self.unfold_app_head(a_c);
                if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                    if an == self.base.nm_nat_add && aa.len() == 2usize {
                        let dist = self.mk_app2(self.base.nat_add,
                            self.mk_app2(self.base.nat_mul, aa[0usize], b_c),
                            self.mk_app2(self.base.nat_mul, aa[1usize], b_c));
                        let p_d = self.mk_app3(self.helpers.nat_right_distrib, aa[0usize], aa[1usize], b_c);
                        let (fin, p_fin) = self.canon_nat_add_proof(dist, next);
                        return (fin, self.mk_eq_trans(nat, t, mid2, fin, p_ab, self.mk_eq_trans(nat, mid2, dist, fin, p_d, p_fin)));
                    }
                }
                let (bh, ba) = self.unfold_app_head(b_c);
                if let TermNode::Const { name: bn, .. } = self.arena.term_node(bh) {
                    if bn == self.base.nm_nat_add && ba.len() == 2usize {
                        let dist = self.mk_app2(self.base.nat_add,
                            self.mk_app2(self.base.nat_mul, a_c, ba[0usize]),
                            self.mk_app2(self.base.nat_mul, a_c, ba[1usize]));
                        let p_d = self.mk_app3(self.helpers.nat_left_distrib, a_c, ba[0usize], ba[1usize]);
                        let (fin, p_fin) = self.canon_nat_add_proof(dist, next);
                        return (fin, self.mk_eq_trans(nat, t, mid2, fin, p_ab, self.mk_eq_trans(nat, mid2, dist, fin, p_d, p_fin)));
                    }
                }
                let (mc, pmc) = self.canon_nat_mul_proof(mid2, next);
                return (mc, self.mk_eq_trans(nat, t, mid2, mc, p_ab, pmc));
            }
        }
        (t, self.mk_eq_refl(nat, t))
    }

    fn merge_canon_ac(&mut self, is_mul: bool, a: TermId, b: TermId, limit: u32) -> (TermId, TermId) with Alloc
        decreases limit
    {
        let nat = self.base.nat_ty;
        let (op, op_nm, assoc, lcomm, comm) = if is_mul {
            (self.base.nat_mul, self.base.nm_nat_mul, self.helpers.nat_mul_assoc, self.helpers.nat_mul_left_comm, self.helpers.nat_mul_comm)
        } else {
            (self.base.nat_add, self.base.nm_nat_add, self.base.nat_add_assoc, self.base.nat_add_left_comm, self.base.nat_add_comm)
        };
        let ab = self.mk_app2(op, a, b);
        if limit == 0u32 {
            return (ab, self.mk_eq_refl(nat, ab));
        }
        let next = limit - 1u32;
        if is_mul {
            let zero = self.arena.nat_lit(0u64);
            if let Option::Some(0u64) = self.try_nat_lit(a) {
                return (zero, self.arena.app(self.helpers.nat_zero_mul, b));
            }
            if let Option::Some(0u64) = self.try_nat_lit(b) {
                return (zero, self.arena.app(self.helpers.nat_mul_zero, a));
            }
            if let Option::Some(1u64) = self.try_nat_lit(b) {
                return (a, self.arena.app(self.base.nat_zero_add, a));
            }
            if let Option::Some(1u64) = self.try_nat_lit(a) {
                let ba_t = self.mk_app2(op, b, a);
                return (b, self.mk_eq_trans(nat, ab, ba_t, b, self.mk_app2(comm, a, b), self.arena.app(self.base.nat_zero_add, b)));
            }
        } else {
            if let Option::Some(0u64) = self.try_nat_lit(a) {
                return (b, self.arena.app(self.base.nat_zero_add, b));
            }
            if let Option::Some(0u64) = self.try_nat_lit(b) {
                return (a, self.mk_eq_refl(nat, a));
            }
        }
        let (ah, aa) = self.unfold_app_head(a);
        if let TermNode::Const { name, .. } = self.arena.term_node(ah) {
            if name == op_nm && aa.len() == 2usize {
                let x = aa[0usize];
                let y = aa[1usize];
                let yb = self.mk_app2(op, y, b);
                let x_yb = self.mk_app2(op, x, yb);
                let p_assoc = self.mk_app3(assoc, x, y, b);
                let (yb_c, p_yb) = self.merge_canon_ac(is_mul, y, b, next);
                let x_ybc = self.mk_app2(op, x, yb_c);
                let (fz, z) = self.fresh_fvar();
                let fx_op = self.mk_lam_fv(self.base.nm_z, BinderInfo::Default, nat, fz, self.mk_app2(op, x, z));
                let p_cong = self.mk_congr_arg(nat, nat, yb, yb_c, fx_op, p_yb);
                let p1 = self.mk_eq_trans(nat, ab, x_yb, x_ybc, p_assoc, p_cong);
                let (fin, p_ins) = self.insert_atom_ac(op, op_nm, lcomm, comm, x, yb_c, next);
                return (fin, self.mk_eq_trans(nat, ab, x_ybc, fin, p1, p_ins));
            }
        }
        self.insert_atom_ac(op, op_nm, lcomm, comm, a, b, next)
    }

    /// Total order on `Nat` AC atoms placing numeric literals first so `Nat.add`/`Nat.mul`
    /// never leave large numeric literals in their recursive second argument.
    fn nat_atom_le(&self, a: TermId, b: TermId) -> bool {
        let al = match self.arena.term_node(a) { TermNode::NatLit(_) => true, _ => false };
        let bl = match self.arena.term_node(b) { TermNode::NatLit(_) => true, _ => false };
        if al != bl { al } else { a.index() <= b.index() }
    }

    /// Produces `(canon_t, proof : Eq Nat t canon_t)` for `Nat.mul` products via `nat_mul_assoc` & `nat_mul_comm`.
    fn canon_nat_mul_proof(&mut self, t: TermId, limit: u32) -> (TermId, TermId) with Alloc
        decreases limit
    {
        let nat = self.base.nat_ty;
        if limit == 0u32 {
            return (t, self.mk_eq_refl(nat, t));
        }
        let next = limit - 1u32;
        let (head, args) = self.unfold_app_head(t);
        if let TermNode::Const { name, .. } = self.arena.term_node(head) {
            if name == self.base.nm_nat_mul && args.len() == 2usize {
                let (a_c, pa) = self.canon_nat_mul_proof(args[0usize], next);
                let (b_c, pb) = self.canon_nat_mul_proof(args[1usize], next);
                let (mid2, p_ab) = self.mk_congr_bin_nat(self.base.nat_mul, t, args[0usize], a_c, pa, args[1usize], b_c, pb);
                let (merged, p_merge) = self.merge_canon_ac(true, a_c, b_c, next);
                return (merged, self.mk_eq_trans(nat, t, mid2, merged, p_ab, p_merge));
            }
        }
        (t, self.mk_eq_refl(nat, t))
    }

    // ---- `Nat` Order (`Nat.le` / `Nat.lt`) Proof-Term Synthesis -------------------------------------

    /// Finds the tightest available upper bound `(ub, pf : t <= ub)` in `st.hyps` (preferring the
    /// smallest concrete `Nat` literal, then a tight `lt` bound `c - 1`, then a symbolic bound).
    pub(crate) fn best_nat_upper_bound(&mut self, st: &ProofState, t: TermId, depth: u32) -> (TermId, TermId) with Alloc + div decreases depth {
        if depth == 0u32 {
            return (t, self.arena.app(self.base.nat_le_refl, t));
        }
        if let Option::Some(_) = self.try_nat_lit(t) {
            return (t, self.arena.app(self.base.nat_le_refl, t));
        }
        let mut best_const: Option<(u64, TermId, TermId)> = Option::None;
        let mut best_sym: Option<(TermId, TermId)> = Option::None;
        for i in 0usize..st.hyps.len() {
            if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_nat_le && self.is_def_eq(h0, t) && !self.is_def_eq(h1, t) {
                        let h1n = self.normalize_term(h1, 6u32);
                        if let Option::Some(c) = self.try_nat_lit(h1n) {
                            let take = match best_const {
                                Option::Some((bc, _, _)) => c < bc,
                                Option::None => true,
                            };
                            if take {
                                best_const = Option::Some((c, h1, st.hyps[i].proof_term));
                            }
                        } else if best_sym.is_none() {
                            best_sym = Option::Some((h1, st.hyps[i].proof_term));
                        }
                    } else if name == self.base.nm_nat_lt && self.is_def_eq(h0, t) {
                        let h1n = self.normalize_term(h1, 6u32);
                        if let Option::Some(c) = self.try_nat_lit(h1n) {
                            if c > 0u64 {
                                let cm1 = c - 1u64;
                                let take = match best_const {
                                    Option::Some((bc, _, _)) => cm1 < bc,
                                    Option::None => true,
                                };
                                if take {
                                    let cm1_t = self.arena.nat_lit(cm1);
                                    let pf = self.mk_app3(self.base.nat_le_of_succ_le_succ, h0, cm1_t, st.hyps[i].proof_term);
                                    best_const = Option::Some((cm1, cm1_t, pf));
                                }
                            }
                        } else if best_sym.is_none() {
                            best_sym = Option::Some((h1, self.mk_app3(self.base.nat_le_of_succ_le, h0, h1, st.hyps[i].proof_term)));
                        }
                    }
                }
            }
        }
        if let Option::Some((bc, ub, pf)) = best_const {
            if bc < 0xffff_ffff_ffff_ffffu64 {
                return (ub, pf);
            }
        }
        if let Option::Some((ub, pf)) = best_sym {
            return (ub, pf);
        }
        // Also recognize `t = a % k` with concrete `k > 0` => `a % k <= k - 1` via `Nat.mod_lt`!
        let (th, ta) = self.unfold_app_head(t);
        if let TermNode::Const { name: tn, .. } = self.arena.term_node(th) {
            if tn == self.base.nm_nat_sub && ta.len() == 2usize && self.try_nat_lit(ta[1usize]) == Option::Some(1u64) {
                // `a - 1 <= b` from `a <= b + 1` (or `a <= Nat.succ b`) and `1 <= a` (i.e. `0 < a`)!
                let a = ta[0usize];
                let one = self.arena.nat_lit(1u64);
                let z = self.arena.nat_lit(0u64);
                let mut hpos_opt: Option<TermId> = Option::None;
                let mut hb_opt: Option<(TermId, TermId)> = Option::None;
                for i in 0usize..st.hyps.len() {
                    if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[i].prop_term) {
                        if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                            if name == self.base.nm_nat_lt && self.is_def_eq(h0, z) && self.is_def_eq(h1, a) {
                                hpos_opt = Option::Some(st.hyps[i].proof_term);
                            } else if name == self.base.nm_nat_le && self.is_def_eq(h0, one) && self.is_def_eq(h1, a) {
                                hpos_opt = Option::Some(st.hyps[i].proof_term);
                            } else if name == self.base.nm_nat_le && self.is_def_eq(h0, a) {
                                let (rh, ra) = self.unfold_app_head(h1);
                                if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
                                    if rn == self.base.nm_nat_add && ra.len() == 2usize && self.try_nat_lit(ra[1usize]) == Option::Some(1u64) {
                                        hb_opt = Option::Some((ra[0usize], st.hyps[i].proof_term));
                                    } else if rn == self.base.nm_nat_succ && ra.len() == 1usize {
                                        hb_opt = Option::Some((ra[0usize], st.hyps[i].proof_term));
                                    }
                                }
                            }
                        }
                    }
                }
                if let (Option::Some(hpos), Option::Some((b, h_le))) = (hpos_opt, hb_opt) {
                    let nat = self.base.nat_ty;
                    let cancel = self.mk_app3(self.base.nat_sub_add_cancel, a, one, hpos);
                    let (fx, x) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, x, self.mk_app2(self.base.nat_add, b, one)));
                    let h_succ = self.mk_eq_ndrec(nat, a, mot, h_le, self.mk_app2(self.base.nat_add, t, one), self.mk_eq_symm(nat, self.mk_app2(self.base.nat_add, t, one), a, cancel));
                    let pf = self.mk_app3(self.base.nat_le_of_succ_le_succ, t, b, h_succ);
                    return (b, pf);
                }
            }
            if tn == self.base.nm_nat_sub && ta.len() == 2usize {
                return (ta[0usize], self.mk_app2(self.base.nat_sub_le, ta[0usize], ta[1usize]));
            }
            if tn == self.base.nm_nat_mod && ta.len() == 2usize {
                if let Option::Some(kv) = self.try_nat_lit(ta[1usize]) {
                    if kv > 0u64 {
                        let km1_t = self.arena.nat_lit(kv - 1u64);
                        let z = self.arena.nat_lit(0u64);
                        let hpos = self.mk_app3(
                            self.base.nat_le_of_ble_eq_true,
                            self.arena.app(self.base.nat_succ, z),
                            ta[1usize],
                            self.mk_eq_refl(self.base.bool_ty, self.base.bool_true),
                        );
                        let hmod_lt = self.mk_app3(self.base.nat_mod_lt, ta[0usize], ta[1usize], hpos);
                        let pf = self.mk_app3(self.base.nat_le_of_succ_le_succ, t, km1_t, hmod_lt);
                        return (km1_t, pf);
                    }
                }
            }
            if tn == self.base.nm_bool_rec && ta.len() == 4usize {
                let (uf, pf_f) = self.best_nat_upper_bound(st, ta[1usize], depth - 1u32);
                let (ut, pf_t) = self.best_nat_upper_bound(st, ta[2usize], depth - 1u32);
                let ufn = self.normalize_term(uf, 6u32);
                let utn = self.normalize_term(ut, 6u32);
                if let (Option::Some(cf), Option::Some(ct)) = (self.try_nat_lit(ufn), self.try_nat_lit(utn)) {
                    let mx = if cf >= ct { cf } else { ct };
                    let mx_t = self.arena.nat_lit(mx);
                    let rfl_t = self.mk_eq_refl(self.base.bool_ty, self.base.bool_true);
                    let p_f_mx = if cf == mx { pf_f } else {
                        let c_le = self.mk_app3(self.base.nat_le_of_ble_eq_true, uf, mx_t, rfl_t);
                        self.mk_app5(self.base.nat_le_trans, ta[1usize], uf, mx_t, pf_f, c_le)
                    };
                    let p_t_mx = if ct == mx { pf_t } else {
                        let c_le = self.mk_app3(self.base.nat_le_of_ble_eq_true, ut, mx_t, rfl_t);
                        self.mk_app5(self.base.nat_le_trans, ta[2usize], ut, mx_t, pf_t, c_le)
                    };
                    let (fb, bv) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(
                        self.base.nm_b, BinderInfo::Default, self.base.bool_ty, fb,
                        self.mk_app2(self.base.nat_le, self.mk_app4(self.base.bool_rec_1, ta[0usize], ta[1usize], ta[2usize], bv), mx_t),
                    );
                    let pf = self.mk_app4(self.base.bool_rec_0, mot, p_f_mx, p_t_mx, ta[3usize]);
                    return (mx_t, pf);
                }
            }
            if tn == self.base.nm_nat_add && ta.len() == 2usize {
                let (u0, p0) = self.best_nat_upper_bound(st, ta[0usize], depth - 1u32);
                let (u1, p1) = self.best_nat_upper_bound(st, ta[1usize], depth - 1u32);
                if u0 != ta[0usize] || u1 != ta[1usize] {
                    let u0n = self.normalize_term(u0, 6u32);
                    let u1n = self.normalize_term(u1, 6u32);
                    if let (Option::Some(c0), Option::Some(c1)) = (self.try_nat_lit(u0n), self.try_nat_lit(u1n)) {
                        if c0 <= 0xffff_ffff_ffff_ffffu64 - c1 {
                            let sum_t = self.arena.nat_lit(c0 + c1);
                            let mid = self.mk_app2(self.base.nat_add, u0, ta[1usize]);
                            let sum_u = self.mk_app2(self.base.nat_add, u0, u1);
                            let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, ta[0usize], u0, p0, ta[1usize]);
                            let s2 = self.mk_app4(self.base.nat_add_le_add_left, ta[1usize], u1, p1, u0);
                            let s12 = self.mk_app5(self.base.nat_le_trans, t, mid, sum_u, s1, s2);
                            let c_le = self.mk_app3(self.base.nat_le_of_ble_eq_true, sum_u, sum_t, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true));
                            let pf = self.mk_app5(self.base.nat_le_trans, t, sum_u, sum_t, s12, c_le);
                            return (sum_t, pf);
                        }
                    }
                }
            }
            if tn == self.base.nm_nat_mul && ta.len() == 2usize {
                let (u0, p0) = self.best_nat_upper_bound(st, ta[0usize], depth - 1u32);
                let (u1, p1) = self.best_nat_upper_bound(st, ta[1usize], depth - 1u32);
                if u0 != ta[0usize] || u1 != ta[1usize] {
                    let u0n = self.normalize_term(u0, 6u32);
                    let u1n = self.normalize_term(u1, 6u32);
                    if let (Option::Some(c0), Option::Some(c1)) = (self.try_nat_lit(u0n), self.try_nat_lit(u1n)) {
                        if c1 == 0u64 || c0 <= 0xffff_ffff_ffff_ffffu64 / c1 {
                            let prod_t = self.arena.nat_lit(c0 * c1);
                            let mid = self.mk_app2(self.base.nat_mul, u0, ta[1usize]);
                            let prod_u = self.mk_app2(self.base.nat_mul, u0, u1);
                            let s1 = self.mk_app4(self.helpers.nat_mul_le_mul_right, ta[0usize], u0, ta[1usize], p0);
                            let s2 = self.mk_app4(self.helpers.nat_mul_le_mul_left, ta[1usize], u1, u0, p1);
                            let s12 = self.mk_app5(self.base.nat_le_trans, t, mid, prod_u, s1, s2);
                            let c_le = self.mk_app3(self.base.nat_le_of_ble_eq_true, prod_u, prod_t, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true));
                            let pf = self.mk_app5(self.base.nat_le_trans, t, prod_u, prod_t, s12, c_le);
                            return (prod_t, pf);
                        }
                    }
                }
            }
        }
        if let Option::Some((_, ub, pf)) = best_const {
            return (ub, pf);
        }
        (t, self.arena.app(self.base.nat_le_refl, t))
    }

    fn try_prove_nat_le(
        &mut self,
        st: &mut ProofState,
        lhs: TermId,
        rhs: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        if self.is_def_eq(lhs, rhs) {
            return Option::Some(self.arena.app(self.base.nat_le_refl, lhs));
        }
        if let Option::Some(0u64) = self.try_nat_lit(lhs) {
            return Option::Some(self.arena.app(self.base.nat_zero_le, rhs));
        }
        // Concrete `Nat` comparison in O(1) via `Nat.le_of_ble_eq_true`.
        let nl = self.normalize_term(lhs, 12u32);
        let nr = self.normalize_term(rhs, 12u32);
        if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(nl), self.try_nat_lit(nr)) {
            if va <= vb {
                return Option::Some(self.mk_app3(
                    self.base.nat_le_of_ble_eq_true,
                    lhs,
                    rhs,
                    self.mk_eq_refl(self.base.bool_ty, self.base.bool_true),
                ));
            }
        }
        if big_lit_le(&self.arena, nl, nr, false) {
            return Option::Some(self.mk_app3(self.base.nat_le_of_ble_eq_true, lhs, rhs, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true)));
        }

        // Direct structural rules.
        let (lh, la) = self.unfold_app_head(lhs);
        let (rh, ra) = self.unfold_app_head(rhs);
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_bool_rec && la.len() == 4usize && depth > 0u32 {
                if let Option::Some(pf_f) = self.try_prove_nat_le(st, la[1usize], rhs, depth - 1u32) {
                    if let Option::Some(pf_t) = self.try_prove_nat_le(st, la[2usize], rhs, depth - 1u32) {
                        let (fb, bv) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(
                            self.base.nm_b, BinderInfo::Default, self.base.bool_ty, fb,
                            self.mk_app2(self.base.nat_le, self.mk_app4(self.base.bool_rec_1, la[0usize], la[1usize], la[2usize], bv), rhs),
                        );
                        return Option::Some(self.mk_app4(self.base.bool_rec_0, mot, pf_f, pf_t, la[3usize]));
                    }
                }
            }
            if ln == self.base.nm_ite && la.len() == 5usize && depth > 0u32 {
                let (fh1, h1) = self.fresh_fvar();
                let (fh2, h2) = self.fresh_fvar();
                let not_c = self.arena.app(self.base.not_c, la[1usize]);
                let mut st_t = st.clone_state();
                self.assume_hyp(&mut st_t, h1, la[1usize], 4u32);
                if let Option::Some(pf_t) = self.try_prove_nat_le(&mut st_t, la[3usize], rhs, depth - 1u32) {
                    let mut st_f = st.clone_state();
                    self.assume_hyp(&mut st_f, h2, not_c, 4u32);
                    if let Option::Some(pf_f) = self.try_prove_nat_le(&mut st_f, la[4usize], rhs, depth - 1u32) {
                        let (fx, x) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, self.base.nat_ty, fx, self.mk_app2(self.base.nat_le, x, rhs));
                        let eq_t = self.mk_app6(self.base.ite_eq_left_1, la[1usize], la[2usize], h1, la[0usize], la[3usize], la[4usize]);
                        let eq_f = self.mk_app6(self.base.ite_eq_right_1, la[1usize], la[2usize], h2, la[0usize], la[3usize], la[4usize]);
                        let br_t = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, la[1usize], fh1, self.mk_eq_ndrec(self.base.nat_ty, la[3usize], mot, pf_t, lhs, self.mk_eq_symm(self.base.nat_ty, lhs, la[3usize], eq_t)));
                        let br_f = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, not_c, fh2, self.mk_eq_ndrec(self.base.nat_ty, la[4usize], mot, pf_f, lhs, self.mk_eq_symm(self.base.nat_ty, lhs, la[4usize], eq_f)));
                        return Option::Some(self.mk_app5(self.base.decidable_by_cases_0, la[1usize], self.mk_app2(self.base.nat_le, lhs, rhs), la[2usize], br_t, br_f));
                    }
                }
            }
            if ln == self.base.nm_nat_sub && la.len() == 2usize {
                if self.is_def_eq(la[0usize], rhs) {
                    return Option::Some(self.mk_app2(self.base.nat_sub_le, la[0usize], la[1usize]));
                }
                if depth > 0u32 {
                    if self.try_nat_lit(la[1usize]) == Option::Some(1u64) {
                        let (ub, pub_pf) = self.best_nat_upper_bound(st, lhs, 2u32);
                        if ub != lhs && !self.is_def_eq(ub, la[0usize]) {
                            if self.is_def_eq(ub, rhs) {
                                return Option::Some(pub_pf);
                            }
                            if let Option::Some(rest) = self.try_prove_nat_le(st, ub, rhs, depth - 1u32) {
                                return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, ub, rhs, pub_pf, rest));
                            }
                        }
                    }
                    if let Option::Some(p) = self.try_prove_nat_le(st, la[0usize], rhs, depth - 1u32) {
                        return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, la[0usize], rhs, self.mk_app2(self.base.nat_sub_le, la[0usize], la[1usize]), p));
                    }
                }
            }
            if ln == self.base.nm_nat_div && la.len() == 2usize {
                if self.is_def_eq(la[0usize], rhs) {
                    return Option::Some(self.mk_app2(self.base.nat_div_le_self, la[0usize], la[1usize]));
                }
                if depth > 0u32 {
                    // Direct transitivity `a / k <= a <= rhs`.
                    if let Option::Some(pa) = self.try_prove_nat_le(st, la[0usize], rhs, depth - 1u32) {
                        return Option::Some(self.mk_app5(
                            self.base.nat_le_trans, lhs, la[0usize], rhs,
                            self.mk_app2(self.base.nat_div_le_self, la[0usize], la[1usize]), pa,
                        ));
                    }
                    // Quotient bound: `a <= ua`, `k > 0`, `ua / k <= rhs` (i.e. `ua < k * (rhs + 1)`) => `a / k <= rhs`
                    // via `_nat_mul_div_le`, `_nat_mul_le_mul_left`, `Nat.lt_irrefl`, `_nat_le_of_not_lt`!
                    if let (Option::Some(kv), Option::Some(rv)) = (self.try_nat_lit(la[1usize]), self.try_nat_lit(nr)) {
                        if kv > 0u64 && rv < 0xffff_ffff_ffff_ffffu64 {
                            let s_rhs = self.arena.app(self.base.nat_succ, rhs);
                            let k_sr = self.mk_app2(self.base.nat_mul, la[1usize], s_rhs);
                            // Check if `a <= ua` with concrete `ua / kv <= rv` (so exact `ua < kv * (rv + 1)` without u64 overflow!).
                            let (ua, pa_ua) = self.best_nat_upper_bound(st, la[0usize], 6u32);
                            let uan = self.normalize_term(ua, 6u32);
                            let h_a_lt_opt = if let Option::Some(uav) = self.try_nat_lit(uan) {
                                if (uav / kv) <= rv {
                                    let h_ua_lt = self.mk_app3(
                                        self.base.nat_le_of_ble_eq_true,
                                        self.arena.app(self.base.nat_succ, ua),
                                        k_sr,
                                        self.mk_eq_refl(self.base.bool_ty, self.base.bool_true),
                                    );
                                    Option::Some(self.mk_app5(self.base.nat_lt_of_le_of_lt, la[0usize], ua, k_sr, pa_ua, h_ua_lt))
                                } else {
                                    Option::None
                                }
                            } else {
                                self.try_prove_nat_lt(st, la[0usize], k_sr, depth - 1u32)
                            };
                            if let Option::Some(h_a_lt) = h_a_lt_opt {
                                let k_div = self.mk_app2(self.base.nat_mul, la[1usize], lhs);
                                let h_mul_le = self.mk_app2(self.helpers.nat_mul_div_le, la[0usize], la[1usize]);
                                let h_kd_lt = self.mk_app5(self.base.nat_lt_of_le_of_lt, k_div, la[0usize], k_sr, h_mul_le, h_a_lt);
                                let (fhc, hc) = self.fresh_fvar();
                                let lt_goal = self.mk_app2(self.base.nat_lt, rhs, lhs);
                                let h_ge = self.mk_app4(self.helpers.nat_mul_le_mul_left, s_rhs, lhs, la[1usize], hc);
                                let h_contra = self.mk_app2(
                                    self.base.nat_lt_irrefl,
                                    k_sr,
                                    self.mk_app5(self.base.nat_lt_of_le_of_lt, k_sr, k_div, k_sr, h_ge, h_kd_lt),
                                );
                                let h_not = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, lt_goal, fhc, h_contra);
                                return Option::Some(self.mk_app3(self.helpers.nat_le_of_not_lt, rhs, lhs, h_not));
                            }
                        }
                    }
                }
            }
            if ln == self.base.nm_nat_mod && la.len() == 2usize && depth > 0u32 {
                // `a % k <= rhs` from `0 < k` and `k - 1 <= rhs` (i.e. `k <= rhs + 1`) via `Nat.mod_lt`!
                let z = self.arena.nat_lit(0u64);
                if let Option::Some(hpos) = self.try_prove_nat_lt(st, z, la[1usize], depth - 1u32) {
                    let hmod_lt = self.mk_app3(self.base.nat_mod_lt, la[0usize], la[1usize], hpos);
                    let s_rhs = self.arena.app(self.base.nat_succ, rhs);
                    if let Option::Some(hk_le) = self.try_prove_nat_le(st, la[1usize], s_rhs, depth - 1u32) {
                        let s_mod_le = self.mk_app5(self.base.nat_le_trans, self.arena.app(self.base.nat_succ, lhs), la[1usize], s_rhs, hmod_lt, hk_le);
                        return Option::Some(self.mk_app3(self.base.nat_le_of_succ_le_succ, lhs, rhs, s_mod_le));
                    }
                }
            }
            if ln == self.base.nm_nat_add && la.len() == 2usize && depth > 0u32 {
                // `a + b <= c` via `Nat.add_le_of_le_sub` (proves `lo + (hi - lo) / 2 <= hi` & `base + len <= cap`!).
                let (a, b) = (la[0usize], la[1usize]);
                if let Option::Some(h_bc) = self.try_prove_nat_le(st, b, rhs, depth - 1u32) {
                    let sub_cb = self.mk_app2(self.base.nat_sub, rhs, b);
                    if let Option::Some(h_a) = self.try_prove_nat_le(st, a, sub_cb, depth - 1u32) {
                        return Option::Some(self.mk_app5(self.base.nat_add_le_of_le_sub, a, b, rhs, h_bc, h_a));
                    }
                }
                if let Option::Some(h_ac) = self.try_prove_nat_le(st, a, rhs, depth - 1u32) {
                    let sub_ca = self.mk_app2(self.base.nat_sub, rhs, a);
                    if let Option::Some(h_b) = self.try_prove_nat_le(st, b, sub_ca, depth - 1u32) {
                        let nat = self.base.nat_ty;
                        let p_ba = self.mk_app5(self.base.nat_add_le_of_le_sub, b, a, rhs, h_ac, h_b);
                        let (fx, x) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, x, rhs));
                        return Option::Some(self.mk_eq_ndrec(nat, self.mk_app2(self.base.nat_add, b, a), mot, p_ba, lhs, self.mk_app2(self.base.nat_add_comm, b, a)));
                    }
                }
                // Midpoint / sub-bound transitivity: `a + (c - a) / k <= c <= rhs`, `a + (c - a) <= c <= rhs`, or `(c - b) + b <= c <= rhs`!
                let (bh, ba) = self.unfold_app_head(b);
                let mut mid_c_opt: Option<TermId> = Option::None;
                if let TermNode::Const { name: bn, .. } = self.arena.term_node(bh) {
                    if bn == self.base.nm_nat_sub && ba.len() == 2usize && self.is_def_eq(ba[1usize], a) {
                        mid_c_opt = Option::Some(ba[0usize]);
                    } else if bn == self.base.nm_nat_div && ba.len() == 2usize {
                        let (dh, da) = self.unfold_app_head(ba[0usize]);
                        if let TermNode::Const { name: dn, .. } = self.arena.term_node(dh) {
                            if dn == self.base.nm_nat_sub && da.len() == 2usize && self.is_def_eq(da[1usize], a) {
                                mid_c_opt = Option::Some(da[0usize]);
                            }
                        }
                    }
                }
                if mid_c_opt.is_none() {
                    let (ah, aa) = self.unfold_app_head(a);
                    if let TermNode::Const { name: an, .. } = self.arena.term_node(ah) {
                        if an == self.base.nm_nat_sub && aa.len() == 2usize && self.is_def_eq(aa[1usize], b) {
                            mid_c_opt = Option::Some(aa[0usize]);
                        }
                    }
                }
                if let Option::Some(mid_c) = mid_c_opt {
                    if !self.is_def_eq(mid_c, rhs) {
                        if let Option::Some(p_mid) = self.try_prove_nat_le(st, lhs, mid_c, depth - 1u32) {
                            if let Option::Some(p_c) = self.try_prove_nat_le(st, mid_c, rhs, depth - 1u32) {
                                return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, mid_c, rhs, p_mid, p_c));
                            }
                        }
                    }
                }
                // Transitivity through `c` whenever a hypothesis mentions `c - a` or `c - b` (e.g. `len <= src.len() - start` -> `start + i <= src.len() <= usize::MAX`)!
                for hi in 0usize..st.hyps.len() {
                    if let Option::Some((hh, _, h1)) = self.unfold_app2(st.hyps[hi].prop_term) {
                        if let TermNode::Const { name: hn, .. } = self.arena.term_node(hh) {
                            if hn == self.base.nm_nat_le || hn == self.base.nm_nat_lt {
                                let (sh, sa) = self.unfold_app_head(h1);
                                if let TermNode::Const { name: sn, .. } = self.arena.term_node(sh) {
                                    if sn == self.base.nm_nat_sub && sa.len() == 2usize && (self.is_def_eq(sa[1usize], a) || self.is_def_eq(sa[1usize], b)) {
                                        let cand_c = sa[0usize];
                                        if !self.is_def_eq(cand_c, rhs) {
                                            if let Option::Some(p_mid) = self.try_prove_nat_le(st, lhs, cand_c, depth - 1u32) {
                                                if let Option::Some(p_c) = self.try_prove_nat_le(st, cand_c, rhs, depth - 1u32) {
                                                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, cand_c, rhs, p_mid, p_c));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                // `a + b <= rhs` from tightest upper bounds `a <= ua`, `b <= ub`, and `ua + ub <= rhs`!
                let (ua, pa) = self.best_nat_upper_bound(st, a, 6u32);
                let (ub, pb) = self.best_nat_upper_bound(st, b, 6u32);
                if ua != a || ub != b {
                    let sum_u = self.mk_app2(self.base.nat_add, ua, ub);
                    if let Option::Some(h_u) = self.try_prove_nat_le(st, sum_u, rhs, depth - 1u32) {
                        let mid = self.mk_app2(self.base.nat_add, ua, b);
                        let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, a, ua, pa, b);
                        let s2 = self.mk_app4(self.base.nat_add_le_add_left, b, ub, pb, ua);
                        let s12 = self.mk_app5(self.base.nat_le_trans, lhs, mid, sum_u, s1, s2);
                        return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, sum_u, rhs, s12, h_u));
                    }
                }
            }
            if ln == self.base.nm_nat_mul && la.len() == 2usize && depth > 0u32 {
                // `a * b <= rhs` from tightest upper bounds `a <= ua`, `b <= ub`, and `ua * ub <= rhs`!
                let (a, b) = (la[0usize], la[1usize]);
                let (ua, pa) = self.best_nat_upper_bound(st, a, 6u32);
                let (ub, pb) = self.best_nat_upper_bound(st, b, 6u32);
                if ua != a || ub != b {
                    let prod_u = self.mk_app2(self.base.nat_mul, ua, ub);
                    if let Option::Some(h_u) = self.try_prove_nat_le(st, prod_u, rhs, depth - 1u32) {
                        let mid = self.mk_app2(self.base.nat_mul, ua, b);
                        let s1 = self.mk_app4(self.helpers.nat_mul_le_mul_right, a, ua, b, pa);
                        let s2 = self.mk_app4(self.helpers.nat_mul_le_mul_left, b, ub, ua, pb);
                        let s12 = self.mk_app5(self.base.nat_le_trans, lhs, mid, prod_u, s1, s2);
                        return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, prod_u, rhs, s12, h_u));
                    }
                }
            }
            if ln == self.base.nm_nat_succ && la.len() == 1usize && rh == lh && ra.len() == 1usize && depth > 0u32 {
                if let Option::Some(p) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                    return Option::Some(self.mk_app3(self.base.nat_succ_le_succ, la[0usize], ra[0usize], p));
                }
            }
        }
        if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
            if rn == self.base.nm_nat_succ && ra.len() == 1usize {
                if self.is_def_eq(lhs, ra[0usize]) {
                    return Option::Some(self.arena.app(self.base.nat_le_succ, lhs));
                }
                if depth > 0u32 {
                    if let Option::Some(p) = self.try_prove_nat_le(st, lhs, ra[0usize], depth - 1u32) {
                        return Option::Some(self.mk_app3(self.base.nat_le_succ_of_le, lhs, ra[0usize], p));
                    }
                }
            } else if rn == self.base.nm_nat_add && ra.len() == 2usize {
                if self.is_def_eq(lhs, ra[0usize]) {
                    return Option::Some(self.mk_app2(self.base.nat_le_add_right, ra[0usize], ra[1usize]));
                }
                if self.is_def_eq(lhs, ra[1usize]) {
                    return Option::Some(self.mk_app2(self.helpers.nat_le_add_left, ra[1usize], ra[0usize]));
                }
                if depth > 0u32 {
                    if let Option::Some(p0) = self.try_prove_nat_le(st, lhs, ra[0usize], depth - 1u32) {
                        return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, ra[0usize], rhs, p0, self.mk_app2(self.base.nat_le_add_right, ra[0usize], ra[1usize])));
                    }
                    if let Option::Some(p1) = self.try_prove_nat_le(st, lhs, ra[1usize], depth - 1u32) {
                        return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, ra[1usize], rhs, p1, self.mk_app2(self.helpers.nat_le_add_left, ra[1usize], ra[0usize])));
                    }
                }
                let (r0h, r0a) = self.unfold_app_head(ra[0usize]);
                if let TermNode::Const { name: r0n, .. } = self.arena.term_node(r0h) {
                    if r0n == self.base.nm_nat_sub && r0a.len() == 2usize && self.is_def_eq(r0a[0usize], lhs) && self.is_def_eq(r0a[1usize], ra[1usize]) && depth > 0u32 {
                        if let Option::Some(hle) = self.try_prove_nat_le(st, ra[1usize], lhs, depth - 1u32) {
                            let (ft, t) = self.fresh_fvar();
                            return Option::Some(self.mk_eq_ndrec(self.base.nat_ty, lhs, self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, self.base.nat_ty, ft, self.mk_app2(self.base.nat_le, lhs, t)), self.arena.app(self.base.nat_le_refl, lhs), rhs, self.mk_eq_symm(self.base.nat_ty, rhs, lhs, self.mk_app3(self.base.nat_sub_add_cancel, lhs, ra[1usize], hle))));
                        }
                    }
                }
            }
        }
        if let Option::Some((la0, la1)) = self.match_nat_max(lhs) {
            if depth > 0u32 {
                if let Option::Some(pa) = self.try_prove_nat_le(st, la0, rhs, depth - 1u32) {
                    if let Option::Some(pb) = self.try_prove_nat_le(st, la1, rhs, depth - 1u32) {
                        return Option::Some(self.prove_max_le_bound(la0, la1, rhs, pa, pb));
                    }
                }
            }
        }
        if let Option::Some((ra0, ra1)) = self.match_nat_max(rhs) {
            if self.is_def_eq(lhs, ra0) {
                return Option::Some(self.mk_app2(self.helpers.nat_le_max_left, ra0, ra1));
            }
            if self.is_def_eq(lhs, ra1) {
                return Option::Some(self.mk_app2(self.helpers.nat_le_max_right, ra0, ra1));
            }
            if depth > 0u32 {
                if let Option::Some(p0) = self.try_prove_nat_le(st, lhs, ra0, depth - 1u32) {
                    let lm = self.mk_app2(self.helpers.nat_le_max_left, ra0, ra1);
                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, ra0, rhs, p0, lm));
                }
                if let Option::Some(p1) = self.try_prove_nat_le(st, lhs, ra1, depth - 1u32) {
                    let rm = self.mk_app2(self.helpers.nat_le_max_right, ra0, ra1);
                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, ra1, rhs, p1, rm));
                }
            }
        }

        // Additive & multiplicative & power monotonicity.
        if lh == rh && la.len() == 2usize && ra.len() == 2usize && depth > 0u32 {
            if let TermNode::Const { name, .. } = self.arena.term_node(lh) {
                if name == self.base.nm_nat_add {
                    if self.is_def_eq(la[0usize], ra[0usize]) {
                        if let Option::Some(p) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                            return Option::Some(self.mk_app4(self.base.nat_add_le_add_left, la[1usize], ra[1usize], p, la[0usize]));
                        }
                    } else if self.is_def_eq(la[1usize], ra[1usize]) {
                        if let Option::Some(p) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                            return Option::Some(self.mk_app4(self.helpers.nat_add_le_add_right, la[0usize], ra[0usize], p, la[1usize]));
                        }
                    } else if let Option::Some(p1) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                        if let Option::Some(p2) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                            let mid = self.mk_app2(self.base.nat_add, ra[0usize], la[1usize]);
                            let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, la[0usize], ra[0usize], p1, la[1usize]);
                            let s2 = self.mk_app4(self.base.nat_add_le_add_left, la[1usize], ra[1usize], p2, ra[0usize]);
                            return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, mid, rhs, s1, s2));
                        }
                    }
                } else if name == self.base.nm_nat_mul {
                    if self.is_def_eq(la[0usize], ra[0usize]) {
                        if let Option::Some(p) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                            return Option::Some(self.mk_app4(self.helpers.nat_mul_le_mul_left, la[1usize], ra[1usize], la[0usize], p));
                        }
                    } else if self.is_def_eq(la[1usize], ra[1usize]) {
                        if let Option::Some(p) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                            return Option::Some(self.mk_app4(self.helpers.nat_mul_le_mul_right, la[0usize], ra[0usize], la[1usize], p));
                        }
                    } else {
                        if let Option::Some(p0) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                            if let Option::Some(p1) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                                let mid = self.mk_app2(self.base.nat_mul, ra[0usize], la[1usize]);
                                let s1 = self.mk_app4(self.helpers.nat_mul_le_mul_right, la[0usize], ra[0usize], la[1usize], p0);
                                let s2 = self.mk_app4(self.helpers.nat_mul_le_mul_left, la[1usize], ra[1usize], ra[0usize], p1);
                                return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, mid, rhs, s1, s2));
                            }
                        }
                    }
                } else if name == self.base.nm_nat_pow && self.is_def_eq(la[0usize], ra[0usize]) {
                    let z = self.arena.nat_lit(0u64);
                    if let Option::Some(hpos) = self.try_prove_nat_lt(st, z, la[0usize], depth - 1u32) {
                        if let Option::Some(p) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                            return Option::Some(self.mk_app5(self.helpers.nat_pow_mono, la[0usize], la[1usize], ra[1usize], hpos, p));
                        }
                    }
                }
            }
        }
        // `y * (x / y) <= x` and `(x / y) * y <= x` directly via `_nat_mul_div_le`.
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_nat_mul && la.len() == 2usize {
                let (dh, da) = self.unfold_app_head(la[1usize]);
                if let TermNode::Const { name: dn, .. } = self.arena.term_node(dh) {
                    if dn == self.base.nm_nat_div && da.len() == 2usize && self.is_def_eq(da[1usize], la[0usize]) && self.is_def_eq(da[0usize], rhs) {
                        return Option::Some(self.mk_app2(self.helpers.nat_mul_div_le, rhs, la[0usize]));
                    }
                }
                let (dh0, da0) = self.unfold_app_head(la[0usize]);
                if let TermNode::Const { name: dn0, .. } = self.arena.term_node(dh0) {
                    if dn0 == self.base.nm_nat_div && da0.len() == 2usize && self.is_def_eq(da0[1usize], la[1usize]) && self.is_def_eq(da0[0usize], rhs) {
                        let p0 = self.mk_app2(self.helpers.nat_mul_div_le, rhs, la[1usize]);
                        let comm = self.mk_app2(self.helpers.nat_mul_comm, la[1usize], la[0usize]);
                        let (ft, t) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, self.base.nat_ty, ft, self.mk_app2(self.base.nat_le, t, rhs));
                        return Option::Some(self.mk_eq_ndrec(self.base.nat_ty, self.mk_app2(self.base.nat_mul, la[1usize], la[0usize]), mot, p0, lhs, comm));
                    }
                }
            }
        }

        // From `Eq Nat lhs rhs` / `Eq Nat rhs lhs` in hypotheses (`Eq.ndrec (Nat.le_refl ...) h`).
        for i in 0usize..st.hyps.len() {
            if let Option::Some((hh, h0, h1, h2)) = self.unfold_app3(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_eq && h0 == self.base.nat_ty {
                        let nat = self.base.nat_ty;
                        if self.is_def_eq(h1, lhs) {
                            let (fx, x) = self.fresh_fvar();
                            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, h1, x));
                            let le_eq = self.mk_eq_ndrec(nat, h1, mot, self.arena.app(self.base.nat_le_refl, h1), h2, st.hyps[i].proof_term);
                            if self.is_def_eq(h2, rhs) { return Option::Some(le_eq); }
                            if depth > 0u32 && !self.is_def_eq(h2, lhs) { if let Option::Some(rest) = self.try_prove_nat_le(st, h2, rhs, depth - 1u32) { return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, h2, rhs, le_eq, rest)); } }
                        }
                        if self.is_def_eq(h2, lhs) && self.is_def_eq(h1, rhs) {
                            let sym = self.mk_eq_symm(nat, h1, h2, st.hyps[i].proof_term);
                            let (fx, x) = self.fresh_fvar();
                            let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, h2, x));
                            let refl_le = self.arena.app(self.base.nat_le_refl, h2);
                            return Option::Some(self.mk_eq_ndrec(nat, h2, mot, refl_le, h1, sym));
                        }
                    }
                }
            }
        }

        // `Nat.le (Nat.succ a) b` (and `Nat.le 1 b`) is definitionally `Nat.lt a b` (`Nat.lt 0 b`) in Lean 4 CIC!
        let pred_lhs_opt: Option<TermId> = match self.arena.term_node(nl) {
            TermNode::App { fun: sf, arg: a0 } => if sf == self.base.nat_succ { Option::Some(a0) } else { Option::None },
            _ => match self.try_nat_lit(nl) {
                Option::Some(v) => if v > 0u64 { Option::Some(self.arena.nat_lit(v - 1u64)) } else { Option::None },
                Option::None => Option::None,
            },
        };
        if let Option::Some(a0) = pred_lhs_opt {
            for i in 0usize..st.hyps.len() {
                if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[i].prop_term) {
                    if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                        if name == self.base.nm_nat_lt
                            && self.is_def_eq(h0, a0)
                        {
                            if self.is_def_eq(h1, rhs) {
                                return Option::Some(st.hyps[i].proof_term);
                            }
                            if depth > 0u32 {
                                if let Option::Some(rest) = self.try_prove_nat_le(st, h1, rhs, depth - 1u32) {
                                    return Option::Some(self.mk_app5(
                                        self.base.nat_le_trans,
                                        self.arena.app(self.base.nat_succ, a0),
                                        h1,
                                        rhs,
                                        st.hyps[i].proof_term,
                                        rest,
                                    ));
                                }
                            }
                        }
                    }
                }
            }
            if depth > 0u32 && self.try_nat_lit(a0) == Option::Some(0u64) {
                if let Option::Some(hlt) = self.try_prove_nat_lt(st, a0, rhs, depth - 1u32) {
                    return Option::Some(hlt);
                }
            }
        }
        // `lhs <= rhs - 1` from `lhs < rhs`: `Nat.le_of_succ_le_succ` after `rhs = (rhs - 1) + 1`!
        if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
            if rn == self.base.nm_nat_sub && ra.len() == 2usize && self.try_nat_lit(ra[1usize]) == Option::Some(1u64) && depth > 0u32 {
                if let Option::Some(hlt) = self.try_prove_nat_lt(st, lhs, ra[0usize], depth - 1u32) {
                    let nat = self.base.nat_ty;
                    let z = self.arena.nat_lit(0u64);
                    let one = self.arena.nat_lit(1u64);
                    let hpos = self.mk_app5(self.base.nat_lt_of_le_of_lt, z, lhs, ra[0usize], self.arena.app(self.base.nat_zero_le, lhs), hlt);
                    let h_sub_add = self.mk_app3(self.base.nat_sub_add_cancel, ra[0usize], one, hpos);
                    let (fx, x) = self.fresh_fvar();
                    let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_lt, lhs, x));
                    let h_lt_succ = self.mk_eq_ndrec(nat, ra[0usize], mot, hlt, self.mk_app2(self.base.nat_add, rhs, one), self.mk_eq_symm(nat, self.mk_app2(self.base.nat_add, rhs, one), ra[0usize], h_sub_add));
                    return Option::Some(self.mk_app3(self.base.nat_le_of_succ_le_succ, lhs, rhs, h_lt_succ));
                }
            }
        }

        // From `Nat.lt lhs rhs` or `Nat.lt lhs (Nat.succ rhs)` or transitivity through `Nat.le`/`Nat.lt` hypotheses.
        for i in 0usize..st.hyps.len() {
            if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_nat_lt {
                        if self.is_def_eq(h0, lhs) {
                            let h1w = self.reduce_whnf(h1, 8u32);
                            if let TermNode::App { fun: sf, arg: sk } = self.arena.term_node(h1w) {
                                if sf == self.base.nat_succ && self.is_def_eq(sk, rhs) {
                                    return Option::Some(self.mk_app3(self.base.nat_le_of_succ_le_succ, h0, sk, st.hyps[i].proof_term));
                                }
                            }
                            let le_h = self.mk_app3(self.base.nat_le_of_succ_le, h0, h1, st.hyps[i].proof_term);
                            if self.is_def_eq(h1, rhs) {
                                return Option::Some(le_h);
                            }
                            if depth > 0u32 {
                                if let Option::Some(rest) = self.try_prove_nat_le(st, h1, rhs, depth - 1u32) {
                                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, h1, rhs, le_h, rest));
                                }
                            }
                        } else if self.is_def_eq(h1, rhs) && depth > 0u32 {
                            if let Option::Some(hle) = self.try_prove_nat_le(st, lhs, h0, depth - 1u32) {
                                let le_h = self.mk_app3(self.base.nat_le_of_succ_le, h0, h1, st.hyps[i].proof_term);
                                return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, h0, rhs, hle, le_h));
                            }
                        }
                    } else if name == self.base.nm_nat_le {
                        if self.is_def_eq(h0, lhs) {
                            if self.is_def_eq(h1, rhs) {
                                return Option::Some(st.hyps[i].proof_term);
                            }
                            if depth > 0u32 && !self.is_def_eq(h1, lhs) {
                                if let Option::Some(rest) = self.try_prove_nat_le(st, h1, rhs, depth - 1u32) {
                                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, h1, rhs, st.hyps[i].proof_term, rest));
                                }
                            }
                        } else if self.is_def_eq(h1, rhs) {
                            if let (Option::Some(va), Option::Some(vc)) = (self.try_nat_lit(nl), self.try_nat_lit(self.normalize_term(h0, 4u32))) {
                                if va <= vc {
                                    let c_le = self.mk_app3(self.base.nat_le_of_ble_eq_true, lhs, h0, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true));
                                    return Option::Some(self.mk_app5(self.base.nat_le_trans, lhs, h0, rhs, c_le, st.hyps[i].proof_term));
                                }
                            }
                        }
                    }
                }
            }
        }

        if depth > 0u32 && (nl != lhs || nr != rhs) {
            if let Option::Some(p) = self.try_prove_nat_le(st, nl, nr, depth - 1u32) {
                return Option::Some(p);
            }
        }

        Option::None
    }

    fn try_prove_nat_lt(
        &mut self,
        st: &mut ProofState,
        lhs: TermId,
        rhs: TermId,
        depth: u32,
    ) -> Option<TermId> with Alloc + div {
        // Concrete `Nat` comparison via `Nat.le_of_ble_eq_true (Nat.succ lhs) rhs`.
        let nl = self.normalize_term(lhs, 12u32);
        let nr = self.normalize_term(rhs, 12u32);
        if let (Option::Some(va), Option::Some(vb)) = (self.try_nat_lit(nl), self.try_nat_lit(nr)) {
            if va < vb {
                let s_lhs = self.arena.app(self.base.nat_succ, lhs);
                return Option::Some(self.mk_app3(
                    self.base.nat_le_of_ble_eq_true,
                    s_lhs,
                    rhs,
                    self.mk_eq_refl(self.base.bool_ty, self.base.bool_true),
                ));
            }
        }
        if big_lit_le(&self.arena, nl, nr, true) {
            let s_lhs = self.arena.app(self.base.nat_succ, lhs);
            return Option::Some(self.mk_app3(self.base.nat_le_of_ble_eq_true, s_lhs, rhs, self.mk_eq_refl(self.base.bool_ty, self.base.bool_true)));
        }
        let (lh, la) = self.unfold_app_head(lhs);
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_nat_add && la.len() == 2usize && depth > 0u32 {
                // `a + b < rhs` is definitionally `a + (b + 1) <= rhs` (`Nat.add a (Nat.succ b) = Nat.succ (Nat.add a b)`),
                // so prove via `Nat.add_le_of_le_sub` (`a <= rhs` and `b < rhs - a`)!
                let (a, b) = (la[0usize], la[1usize]);
                let sb = self.arena.app(self.base.nat_succ, b);
                if let Option::Some(h_ac) = self.try_prove_nat_le(st, a, rhs, depth - 1u32) {
                    let sub_ca = self.mk_app2(self.base.nat_sub, rhs, a);
                    if let Option::Some(h_sb) = self.try_prove_nat_le(st, sb, sub_ca, depth - 1u32) {
                        let nat = self.base.nat_ty;
                        let p_ba = self.mk_app5(self.base.nat_add_le_of_le_sub, sb, a, rhs, h_ac, h_sb);
                        let (fx, x) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_le, x, rhs));
                        return Option::Some(self.mk_eq_ndrec(nat, self.mk_app2(self.base.nat_add, sb, a), mot, p_ba, self.mk_app2(self.base.nat_add, a, sb), self.mk_app2(self.base.nat_add_comm, sb, a)));
                    }
                }
                // `a + b < rhs` when `rhs = c + d` (`a < c` and `b <= d`, or `a <= c` and `b < d`)!
                let (rh2, ra2) = self.unfold_app_head(rhs);
                if let TermNode::Const { name: rn2, .. } = self.arena.term_node(rh2) {
                    if rn2 == self.base.nm_nat_add && ra2.len() == 2usize {
                        if let Option::Some(pa) = self.try_prove_nat_le(st, a, ra2[0usize], depth - 1u32) {
                            if let Option::Some(pb) = self.try_prove_nat_lt(st, b, ra2[1usize], depth - 1u32) {
                                let mid = self.mk_app2(self.base.nat_add, ra2[0usize], sb);
                                let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, a, ra2[0usize], pa, sb);
                                let s2 = self.mk_app4(self.base.nat_add_le_add_left, sb, ra2[1usize], pb, ra2[0usize]);
                                return Option::Some(self.mk_app5(self.base.nat_le_trans, self.mk_app2(self.base.nat_add, a, sb), mid, rhs, s1, s2));
                            }
                        }
                    }
                }
            }
            if ln == self.base.nm_nat_sub && la.len() == 2usize && depth > 0u32 {
                // `a - b < rhs` from `0 < a`, `0 < b`, and `a <= rhs` via `Nat.sub_lt` + `Nat.lt_of_lt_of_le`!
                let z = self.arena.nat_lit(0u64);
                if let Option::Some(ha) = self.try_prove_nat_lt(st, z, la[0usize], depth - 1u32) {
                    if let Option::Some(hb) = self.try_prove_nat_lt(st, z, la[1usize], depth - 1u32) {
                        let hsub = self.mk_app4(self.base.nat_sub_lt, la[0usize], la[1usize], ha, hb);
                        if self.is_def_eq(la[0usize], rhs) {
                            return Option::Some(hsub);
                        }
                        if let Option::Some(hle) = self.try_prove_nat_le(st, la[0usize], rhs, depth - 1u32) {
                            return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, lhs, la[0usize], rhs, hsub, hle));
                        }
                    }
                }
            }
            if ln == self.base.nm_nat_mod && la.len() == 2usize && depth > 0u32 {
                let z = self.arena.nat_lit(0u64);
                if let Option::Some(hpos) = self.try_prove_nat_lt(st, z, la[1usize], depth - 1u32) {
                    let hmod = self.mk_app3(self.base.nat_mod_lt, la[0usize], la[1usize], hpos);
                    if self.is_def_eq(la[1usize], rhs) {
                        return Option::Some(hmod);
                    }
                    if let Option::Some(hk) = self.try_prove_nat_le(st, la[1usize], rhs, depth - 1u32) {
                        return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, lhs, la[1usize], rhs, hmod, hk));
                    }
                }
            }
        }
        let (rh, ra) = self.unfold_app_head(rhs);
        if let TermNode::Const { name: rn, .. } = self.arena.term_node(rh) {
            if rn == self.base.nm_nat_succ && ra.len() == 1usize {
                if let Option::Some(0u64) = self.try_nat_lit(lhs) {
                    return Option::Some(self.arena.app(self.base.nat_zero_lt_succ, ra[0usize]));
                }
                if self.is_def_eq(lhs, ra[0usize]) {
                    return Option::Some(self.arena.app(self.base.nat_lt_succ_self, lhs));
                }
                // `Nat.succ a < Nat.succ b` from `a < b` via `Nat.succ_le_succ (Nat.succ a) b hlt`!
                if let TermNode::App { fun: lf, arg: la0 } = self.arena.term_node(lhs) {
                    if lf == self.base.nat_succ && depth > 0u32 {
                        if let Option::Some(hlt) = self.try_prove_nat_lt(st, la0, ra[0usize], depth - 1u32) {
                            return Option::Some(self.mk_app3(self.base.nat_succ_le_succ, lhs, ra[0usize], hlt));
                        }
                    }
                }
                if depth > 0u32 {
                    if let Option::Some(hle) = self.try_prove_nat_le(st, lhs, ra[0usize], depth - 1u32) {
                        return Option::Some(self.mk_app3(self.base.nat_lt_succ_of_le, lhs, ra[0usize], hle));
                    }
                }
            } else if rn == self.base.nm_nat_add && ra.len() == 2usize {
                if self.is_def_eq(lhs, ra[0usize]) {
                    if let Option::Some(1u64) = self.try_nat_lit(ra[1usize]) {
                        return Option::Some(self.arena.app(self.base.nat_lt_add_one, lhs));
                    }
                    if depth > 0u32 {
                        let z = self.arena.nat_lit(0u64);
                        if let Option::Some(hb) = self.try_prove_nat_lt(st, z, ra[1usize], depth - 1u32) {
                            return Option::Some(self.mk_app4(self.base.nat_add_lt_add_left, z, ra[1usize], hb, lhs));
                        }
                    }
                }
                if self.is_def_eq(lhs, ra[1usize]) && depth > 0u32 {
                    let z = self.arena.nat_lit(0u64);
                    if let Option::Some(ha) = self.try_prove_nat_lt(st, z, ra[0usize], depth - 1u32) {
                        let p0 = self.mk_app4(self.base.nat_add_lt_add_left, z, ra[0usize], ha, lhs);
                        let comm = self.mk_app2(self.base.nat_add_comm, lhs, ra[0usize]);
                        let (ft, t) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, self.base.nat_ty, ft, self.mk_app2(self.base.nat_lt, lhs, t));
                        return Option::Some(self.mk_eq_ndrec(self.base.nat_ty, self.mk_app2(self.base.nat_add, lhs, ra[0usize]), mot, p0, rhs, comm));
                    }
                }
                if let Option::Some(0u64) = self.try_nat_lit(lhs) {
                    if depth > 0u32 {
                        let z = self.arena.nat_lit(0u64);
                        if let Option::Some(hb) = self.try_prove_nat_lt(st, z, ra[1usize], depth - 1u32) {
                            return Option::Some(self.mk_app3(self.base.nat_add_pos_right, ra[1usize], ra[0usize], hb));
                        }
                        if let Option::Some(ha) = self.try_prove_nat_lt(st, z, ra[0usize], depth - 1u32) {
                            return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, z, ra[0usize], rhs, ha, self.mk_app2(self.base.nat_le_add_right, ra[0usize], ra[1usize])));
                        }
                    }
                }
            } else if rn == self.base.nm_nat_sub && ra.len() == 2usize && self.try_nat_lit(lhs) == Option::Some(0u64) && depth > 0u32 {
                let (a, b, z, nat) = (ra[0usize], ra[1usize], self.arena.nat_lit(0u64), self.base.nat_ty);
                if let Option::Some(hba) = self.try_prove_nat_lt(st, b, a, depth - 1u32) {
                    let (zb, rb) = (self.mk_app2(self.base.nat_add, z, b), self.mk_app2(self.base.nat_add, rhs, b));
                    let (fx1, x1) = self.fresh_fvar(); let (fx2, x2) = self.fresh_fvar();
                    let p1 = self.mk_eq_ndrec(nat, b, self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx1, self.mk_app2(self.base.nat_lt, x1, a)), hba, zb, self.mk_eq_symm(nat, zb, b, self.arena.app(self.base.nat_zero_add, b)));
                    let p2 = self.mk_eq_ndrec(nat, a, self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx2, self.mk_app2(self.base.nat_lt, zb, x2)), p1, rb, self.mk_eq_symm(nat, rb, a, self.mk_app3(self.base.nat_sub_add_cancel, a, b, self.mk_app3(self.base.nat_le_of_succ_le, b, a, hba))));
                    return Option::Some(self.mk_app4(self.helpers.nat_lt_of_add_lt_add_right, z, rhs, b, p2));
                }
            } else if rn == self.base.nm_nat_mul && ra.len() == 2usize {
                if let Option::Some(0u64) = self.try_nat_lit(lhs) {
                    if depth > 0u32 {
                        let z = self.arena.nat_lit(0u64);
                        if let Option::Some(ha) = self.try_prove_nat_lt(st, z, ra[0usize], depth - 1u32) {
                            if let Option::Some(hb) = self.try_prove_nat_lt(st, z, ra[1usize], depth - 1u32) {
                                return Option::Some(self.mk_app4(self.base.nat_mul_pos, ra[0usize], ra[1usize], ha, hb));
                            }
                        }
                    }
                }
                // `lhs < 2 * c` (or `c * 2`) -> rewrite `2 * c = c + c`!
                if depth > 0u32 && (self.try_nat_lit(ra[0usize]) == Option::Some(2u64) || self.try_nat_lit(ra[1usize]) == Option::Some(2u64)) {
                    let is_l2 = self.try_nat_lit(ra[0usize]) == Option::Some(2u64);
                    let c = if is_l2 { ra[1usize] } else { ra[0usize] };
                    let cc = self.mk_app2(self.base.nat_add, c, c);
                    if let Option::Some(hlt) = self.try_prove_nat_lt(st, lhs, cc, depth - 1u32) {
                        let nat = self.base.nat_ty;
                        let z = self.arena.nat_lit(0u64);
                        let c2 = self.mk_app2(self.base.nat_mul, c, self.arena.nat_lit(2u64));
                        let (fx, x) = self.fresh_fvar();
                        let p_c2_cc = self.mk_congr_arg(nat, nat, self.mk_app2(self.base.nat_add, z, c), c,
                            self.mk_lam_fv(self.base.nm_x, BinderInfo::Default, nat, fx, self.mk_app2(self.base.nat_add, x, c)),
                            self.arena.app(self.base.nat_zero_add, c));
                        let p_rhs_cc = if is_l2 {
                            self.mk_eq_trans(nat, rhs, c2, cc, self.mk_app2(self.helpers.nat_mul_comm, self.arena.nat_lit(2u64), c), p_c2_cc)
                        } else {
                            p_c2_cc
                        };
                        let (ft, t) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft, self.mk_app2(self.base.nat_lt, lhs, t));
                        return Option::Some(self.mk_eq_ndrec(nat, cc, mot, hlt, rhs, self.mk_eq_symm(nat, rhs, cc, p_rhs_cc)));
                    }
                }
                // `x < y * (x / y + 1)` via `_nat_lt_mul_div_succ`.
                if depth > 0u32 {
                    let r1n = self.normalize_term(ra[1usize], 8u32);
                    if let TermNode::App { fun: sf, arg: q_t } = self.arena.term_node(r1n) {
                        if sf == self.base.nat_succ {
                            let (qh, qa) = self.unfold_app_head(q_t);
                            if let TermNode::Const { name: qn, .. } = self.arena.term_node(qh) {
                                if qn == self.base.nm_nat_div && qa.len() == 2usize && self.is_def_eq(qa[0usize], lhs) && self.is_def_eq(qa[1usize], ra[0usize]) {
                                    let z = self.arena.nat_lit(0u64);
                                    if let Option::Some(hy) = self.try_prove_nat_lt(st, z, ra[0usize], depth - 1u32) {
                                        return Option::Some(self.mk_app3(self.helpers.nat_lt_mul_div_succ, lhs, ra[0usize], hy));
                                    }
                                }
                            }
                        }
                    }
                }
            } else if rn == self.base.nm_nat_pow && ra.len() == 2usize {
                if let Option::Some(0u64) = self.try_nat_lit(lhs) {
                    if depth > 0u32 {
                        let z = self.arena.nat_lit(0u64);
                        if let Option::Some(ha) = self.try_prove_nat_lt(st, z, ra[0usize], depth - 1u32) {
                            return Option::Some(self.mk_app3(self.base.nat_pow_pos, ra[0usize], ra[1usize], ha));
                        }
                    }
                }
            }
        }
        // `Nat.mod a b < b`, `a + c < b + c`, `a + b < a + c`, `a - b < c`, and `a / b < c`!
        let (lh, la) = self.unfold_app_head(lhs);
        if let TermNode::Const { name: ln, .. } = self.arena.term_node(lh) {
            if ln == self.base.nm_nat_mod && la.len() == 2usize && self.is_def_eq(la[1usize], rhs) && depth > 0u32 {
                let z = self.arena.nat_lit(0u64);
                if let Option::Some(hb) = self.try_prove_nat_lt(st, z, rhs, depth - 1u32) {
                    return Option::Some(self.mk_app3(self.base.nat_mod_lt, la[0usize], rhs, hb));
                }
            } else if ln == self.base.nm_nat_add && la.len() == 2usize && rh == lh && ra.len() == 2usize && depth > 0u32 {
                if self.is_def_eq(la[0usize], ra[0usize]) {
                    if let Option::Some(hlt) = self.try_prove_nat_lt(st, la[1usize], ra[1usize], depth - 1u32) {
                        return Option::Some(self.mk_app4(self.base.nat_add_lt_add_left, la[1usize], ra[1usize], hlt, la[0usize]));
                    }
                } else if self.is_def_eq(la[1usize], ra[1usize]) {
                    if let Option::Some(hlt) = self.try_prove_nat_lt(st, la[0usize], ra[0usize], depth - 1u32) {
                        let nat = self.base.nat_ty;
                        let p0 = self.mk_app4(self.base.nat_add_lt_add_left, la[0usize], ra[0usize], hlt, la[1usize]);
                        let cl = self.mk_app2(self.base.nat_add_comm, la[1usize], la[0usize]);
                        let cr = self.mk_app2(self.base.nat_add_comm, la[1usize], ra[0usize]);
                        let l_ca = self.mk_app2(self.base.nat_add, la[1usize], la[0usize]);
                        let r_ca = self.mk_app2(self.base.nat_add, la[1usize], ra[0usize]);
                        let (ft1, t1) = self.fresh_fvar();
                        let mot1 = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft1, self.mk_app2(self.base.nat_lt, t1, r_ca));
                        let p1 = self.mk_eq_ndrec(nat, l_ca, mot1, p0, lhs, cl);
                        let (ft2, t2) = self.fresh_fvar();
                        let mot2 = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft2, self.mk_app2(self.base.nat_lt, lhs, t2));
                        return Option::Some(self.mk_eq_ndrec(nat, r_ca, mot2, p1, rhs, cr));
                    }
                } else {
                    // `a + b < c + d` from `(a < c && b <= d)` or `(a <= c && b < d)`!
                    let mid = self.mk_app2(self.base.nat_add, ra[0usize], la[1usize]);
                    if let Option::Some(p_ac) = self.try_prove_nat_lt(st, la[0usize], ra[0usize], depth - 1u32) {
                        if let Option::Some(p_bd) = self.try_prove_nat_le(st, la[1usize], ra[1usize], depth - 1u32) {
                            let s1 = match self.try_prove_nat_lt(st, lhs, mid, depth - 1u32) { Option::Some(p) => p, Option::None => {
                                let nat = self.base.nat_ty;
                                let p0 = self.mk_app4(self.base.nat_add_lt_add_left, la[0usize], ra[0usize], p_ac, la[1usize]);
                                let l_ca = self.mk_app2(self.base.nat_add, la[1usize], la[0usize]);
                                let m_ca = self.mk_app2(self.base.nat_add, la[1usize], ra[0usize]);
                                let (ft1, t1) = self.fresh_fvar();
                                let p1 = self.mk_eq_ndrec(nat, l_ca, self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft1, self.mk_app2(self.base.nat_lt, t1, m_ca)), p0, lhs, self.mk_app2(self.base.nat_add_comm, la[1usize], la[0usize]));
                                let (ft2, t2) = self.fresh_fvar();
                                self.mk_eq_ndrec(nat, m_ca, self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft2, self.mk_app2(self.base.nat_lt, lhs, t2)), p1, mid, self.mk_app2(self.base.nat_add_comm, la[1usize], ra[0usize]))
                            }};
                            let s2 = self.mk_app4(self.base.nat_add_le_add_left, la[1usize], ra[1usize], p_bd, ra[0usize]);
                            return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, lhs, mid, rhs, s1, s2));
                        }
                    }
                    if let Option::Some(p_ac) = self.try_prove_nat_le(st, la[0usize], ra[0usize], depth - 1u32) {
                        if let Option::Some(p_bd) = self.try_prove_nat_lt(st, la[1usize], ra[1usize], depth - 1u32) {
                            let s1 = self.mk_app4(self.helpers.nat_add_le_add_right, la[0usize], ra[0usize], p_ac, la[1usize]);
                            let s2 = self.mk_app4(self.base.nat_add_lt_add_left, la[1usize], ra[1usize], p_bd, ra[0usize]);
                            return Option::Some(self.mk_app5(self.base.nat_lt_of_le_of_lt, lhs, mid, rhs, s1, s2));
                        }
                    }
                }
            } else if ln == self.base.nm_nat_sub && la.len() == 2usize && depth > 0u32 {
                // `a - b < rhs` from `0 < a`, `0 < b`, and `a <= rhs` via `Nat.sub_lt`!
                let (a, b, z) = (la[0usize], la[1usize], self.arena.nat_lit(0u64));
                if let Option::Some(ha) = self.try_prove_nat_lt(st, z, a, depth - 1u32) {
                    if let Option::Some(hb) = self.try_prove_nat_lt(st, z, b, depth - 1u32) {
                        let p_sub = self.mk_app4(self.base.nat_sub_lt, a, b, ha, hb);
                        if self.is_def_eq(a, rhs) {
                            return Option::Some(p_sub);
                        }
                        if let Option::Some(hle) = self.try_prove_nat_le(st, a, rhs, depth - 1u32) {
                            return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, lhs, a, rhs, p_sub, hle));
                        }
                    }
                }
                // `a - b < c` from `b <= a` and `a < c + b` (or `a < b + c`) via `Nat.sub_add_cancel` + `_nat_lt_of_add_lt_add_right`!
                let a = la[0usize];
                let b = la[1usize];
                let nat = self.base.nat_ty;
                if let Option::Some(hle) = self.try_prove_nat_le(st, b, a, depth - 1u32) {
                    let cb = self.mk_app2(self.base.nat_add, rhs, b);
                    let hlt_opt = match self.try_prove_nat_lt(st, a, cb, depth - 1u32) {
                        Option::Some(p) => Option::Some(p),
                        Option::None => {
                            let bc = self.mk_app2(self.base.nat_add, b, rhs);
                            match self.try_prove_nat_lt(st, a, bc, depth - 1u32) {
                                Option::Some(p_bc) => {
                                    let comm = self.mk_app2(self.base.nat_add_comm, b, rhs);
                                    let (ft, t) = self.fresh_fvar();
                                    let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft, self.mk_app2(self.base.nat_lt, a, t));
                                    Option::Some(self.mk_eq_ndrec(nat, bc, mot, p_bc, cb, comm))
                                }
                                Option::None => Option::None,
                            }
                        }
                    };
                    if let Option::Some(hlt) = hlt_opt {
                        let lhs_b = self.mk_app2(self.base.nat_add, lhs, b);
                        let heq = self.mk_eq_symm(nat, lhs_b, a, self.mk_app3(self.base.nat_sub_add_cancel, a, b, hle));
                        let (ft, t) = self.fresh_fvar();
                        let mot = self.mk_lam_fv(self.base.nm_t, BinderInfo::Default, nat, ft, self.mk_app2(self.base.nat_lt, t, cb));
                        let lt_ab = self.mk_eq_ndrec(nat, a, mot, hlt, lhs_b, heq);
                        return Option::Some(self.mk_app4(self.helpers.nat_lt_of_add_lt_add_right, lhs, rhs, b, lt_ab));
                    }
                }
            } else if ln == self.base.nm_nat_div && la.len() == 2usize && depth > 0u32 {
                // `a / b < c` from `a < b * c` (by contrapositive: `c <= a / b => b * c <= b * (a / b) <= a`)!
                let a = la[0usize];
                let b = la[1usize];
                let bc = self.mk_app2(self.base.nat_mul, b, rhs);
                if let Option::Some(hlt) = self.try_prove_nat_lt(st, a, bc, depth - 1u32) {
                    let le_ty = self.mk_app2(self.base.nat_le, rhs, lhs);
                    let (fh, hle) = self.fresh_fvar();
                    let bq = self.mk_app2(self.base.nat_mul, b, lhs);
                    let s1 = self.mk_app4(self.helpers.nat_mul_le_mul_left, rhs, lhs, b, hle);
                    let s2 = self.mk_app2(self.helpers.nat_mul_div_le, a, b);
                    let s_le = self.mk_app5(self.base.nat_le_trans, bc, bq, a, s1, s2);
                    let fals = self.mk_app4(self.helpers.nat_not_lt_of_le, a, bc, s_le, hlt);
                    let not_le = self.mk_lam_fv(self.base.nm_h, BinderInfo::Default, le_ty, fh, fals);
                    return Option::Some(self.mk_app3(self.base.nat_lt_of_not_le, rhs, lhs, not_le));
                }
            }
        }

        // Chaining through `Nat.lt` / `Nat.le` hypotheses (including `Nat.lt_of_succ_lt_succ`).
        let mut succ_lhs_opt: Option<TermId> = Option::None;
        let mut succ_rhs_opt: Option<TermId> = Option::None;
        for i in 0usize..st.hyps.len() {
            if let Option::Some((hh, h0, h1)) = self.unfold_app2(st.hyps[i].prop_term) {
                if let TermNode::Const { name, .. } = self.arena.term_node(hh) {
                    if name == self.base.nm_nat_lt {
                        if self.is_def_eq(h0, lhs) {
                            if self.is_def_eq(h1, rhs) {
                                return Option::Some(st.hyps[i].proof_term);
                            }
                            if depth > 0u32 {
                                if let Option::Some(hle) = self.try_prove_nat_le(st, h1, rhs, depth - 1u32) {
                                    return Option::Some(self.mk_app5(self.base.nat_lt_of_lt_of_le, lhs, h1, rhs, st.hyps[i].proof_term, hle));
                                }
                            }
                        } else {
                            let sl = match succ_lhs_opt {
                                Option::Some(v) => v,
                                Option::None => {
                                    let v = self.arena.app(self.base.nat_succ, lhs);
                                    succ_lhs_opt = Option::Some(v);
                                    v
                                }
                            };
                            if self.is_def_eq(h0, sl) {
                                let sr = match succ_rhs_opt {
                                    Option::Some(v) => v,
                                    Option::None => {
                                        let v = self.arena.app(self.base.nat_succ, rhs);
                                        succ_rhs_opt = Option::Some(v);
                                        v
                                    }
                                };
                                if self.is_def_eq(h1, sr) {
                                    return Option::Some(self.mk_app3(self.base.nat_lt_of_succ_lt_succ, lhs, rhs, st.hyps[i].proof_term));
                                }
                            }
                            if self.is_def_eq(h1, rhs) && depth > 0u32 && !self.is_def_eq(h0, lhs) {
                                if let Option::Some(hle) = self.try_prove_nat_le(st, lhs, h0, depth - 1u32) {
                                    return Option::Some(self.mk_app5(self.base.nat_lt_of_le_of_lt, lhs, h0, rhs, hle, st.hyps[i].proof_term));
                                }
                            }
                        }
                    } else if name == self.base.nm_nat_le {
                        let sl = match succ_lhs_opt {
                            Option::Some(v) => v,
                            Option::None => {
                                let v = self.arena.app(self.base.nat_succ, lhs);
                                succ_lhs_opt = Option::Some(v);
                                v
                            }
                        };
                        if self.is_def_eq(h0, sl) && self.is_def_eq(h1, rhs) {
                            return Option::Some(st.hyps[i].proof_term);
                        }
                        if self.is_def_eq(h0, lhs) && depth > 0u32 {
                            if let Option::Some(hlt) = self.try_prove_nat_lt(st, h1, rhs, depth - 1u32) {
                                return Option::Some(self.mk_app5(self.base.nat_lt_of_le_of_lt, lhs, h1, rhs, st.hyps[i].proof_term, hlt));
                            }
                        }
                    }
                }
            }
        }

        if depth > 0u32 {
            let sl = match succ_lhs_opt {
                Option::Some(v) => v,
                Option::None => self.arena.app(self.base.nat_succ, lhs),
            };
            if let Option::Some(p) = self.try_prove_nat_le(st, sl, rhs, depth - 1u32) {
                return Option::Some(p);
            }
        }
        if depth > 0u32 && (nl != lhs || nr != rhs) { if let Option::Some(p) = self.try_prove_nat_lt(st, nl, nr, depth - 1u32) { return Option::Some(p); } }

        Option::None
    }

    // ---- Term Substitution & Structural Inspection Utilities ----------------------------------------

    pub(crate) fn subst_fvar(&mut self, t: TermId, fv: FVarId, replacement: TermId) -> TermId with Alloc {
        if !self.arena.has_fvar(t) {
            return t;
        }
        let closed = match close_binder(&mut self.arena, t, fv) {
            Result::Ok(c) => c,
            Result::Err(_) => return t,
        };
        if closed == t {
            return t;
        }
        match instantiate1(&mut self.arena, closed, replacement) {
            Result::Ok(r) => r,
            Result::Err(_) => t,
        }
    }

    pub(crate) fn term_contains_fvar(&self, t: TermId, fv: FVarId) -> bool {
        if !self.arena.has_fvar(t) {
            return false;
        }
        self.term_contains_fvar_rec(t, fv, 48u32)
    }

    fn term_contains_fvar_rec(&self, t: TermId, fv: FVarId, limit: u32) -> bool
        decreases limit
    {
        if limit == 0u32 || !self.arena.has_fvar(t) {
            return false;
        }
        let next = limit - 1u32;
        match self.arena.term_node(t) {
            TermNode::FVar(f) => f == fv,
            TermNode::App { fun, arg } => {
                self.term_contains_fvar_rec(fun, fv, next) || self.term_contains_fvar_rec(arg, fv, next)
            }
            TermNode::Lam { dom, body, .. } | TermNode::ForallE { dom, body, .. } => {
                self.term_contains_fvar_rec(dom, fv, next) || self.term_contains_fvar_rec(body, fv, next)
            }
            TermNode::LetE { ty, val, body } => {
                self.term_contains_fvar_rec(ty, fv, next)
                    || self.term_contains_fvar_rec(val, fv, next)
                    || self.term_contains_fvar_rec(body, fv, next)
            }
            TermNode::Proj { expr, .. } => self.term_contains_fvar_rec(expr, fv, next),
            _ => false,
        }
    }

    pub(crate) fn term_contains_subterm(&self, t: TermId, target: TermId, limit: u32) -> bool with Alloc {
        if t == target {
            return true;
        }
        if t.index() <= target.index() {
            return false;
        }
        let mut visited = HashMap::<u32, bool>::new();
        self.term_contains_subterm_vis(t, target, limit, &mut visited)
    }

    fn term_contains_subterm_vis(&self, t: TermId, target: TermId, limit: u32, visited: &mut HashMap<u32, bool>) -> bool with Alloc
        decreases limit
    {
        if t == target {
            return true;
        }
        if limit == 0u32 || t.index() <= target.index() {
            return false;
        }
        let tid = t.index();
        if visited.contains_key(&tid) {
            return false;
        }
        let _ = visited.insert(tid, true);
        let next = limit - 1u32;
        match self.arena.term_node(t) {
            TermNode::App { fun, arg } => {
                self.term_contains_subterm_vis(fun, target, next, visited)
                    || self.term_contains_subterm_vis(arg, target, next, visited)
            }
            TermNode::Lam { dom, body, .. } | TermNode::ForallE { dom, body, .. } => {
                self.term_contains_subterm_vis(dom, target, next, visited)
                    || self.term_contains_subterm_vis(body, target, next, visited)
            }
            TermNode::LetE { ty, val, body } => {
                self.term_contains_subterm_vis(ty, target, next, visited)
                    || self.term_contains_subterm_vis(val, target, next, visited)
                    || self.term_contains_subterm_vis(body, target, next, visited)
            }
            TermNode::Proj { expr, .. } => self.term_contains_subterm_vis(expr, target, next, visited),
            _ => false,
        }
    }

    pub(crate) fn replace_subterm(&mut self, t: TermId, from: TermId, to: TermId, limit: u32) -> TermId with Alloc {
        if t == from {
            return to;
        }
        if t.index() <= from.index() {
            return t;
        }
        let mut memo = HashMap::<u32, TermId>::new();
        self.replace_subterm_memo(t, from, to, limit, &mut memo)
    }

    fn replace_subterm_memo(&mut self, t: TermId, from: TermId, to: TermId, limit: u32, memo: &mut HashMap<u32, TermId>) -> TermId with Alloc
        decreases limit
    {
        if t == from {
            return to;
        }
        if limit == 0u32 || t.index() <= from.index() {
            return t;
        }
        let tid = t.index();
        if let Option::Some(prev) = memo.get(&tid) {
            return *prev;
        }
        let next = limit - 1u32;
        let out = match self.arena.term_node(t) {
            TermNode::App { fun, arg } => {
                let f2 = self.replace_subterm_memo(fun, from, to, next, memo);
                let a2 = self.replace_subterm_memo(arg, from, to, next, memo);
                if f2 == fun && a2 == arg { t } else { self.arena.app(f2, a2) }
            }
            TermNode::Lam { bi, dom, body } => {
                let d2 = self.replace_subterm_memo(dom, from, to, next, memo);
                let b2 = self.replace_subterm_memo(body, from, to, next, memo);
                if d2 == dom && b2 == body {
                    t
                } else {
                    let bnm = self.arena.binder_display_name(t);
                    self.arena.lam(bnm, bi, d2, b2)
                }
            }
            TermNode::ForallE { bi, dom, body } => {
                let d2 = self.replace_subterm_memo(dom, from, to, next, memo);
                let b2 = self.replace_subterm_memo(body, from, to, next, memo);
                if d2 == dom && b2 == body {
                    t
                } else {
                    let bnm = self.arena.binder_display_name(t);
                    self.arena.forall_e(bnm, bi, d2, b2)
                }
            }
            TermNode::Proj { struct_name, field_idx, expr } => {
                let e2 = self.replace_subterm_memo(expr, from, to, next, memo);
                if e2 == expr { t } else { self.arena.proj(struct_name, field_idx, e2) }
            }
            _ => t,
        };
        let _ = memo.insert(tid, out);
        out
    }

    // ---- Whole-Unit Topological Elaboration & Direct `NdjsonExporter` Emission ----------------------

    fn emit_decl_common_wires(
        &self,
        ex: &mut NdjsonExporter,
        name: NameId,
        level_params: &[NameId],
        ty: TermId,
        val: TermId,
    ) -> Result<(u32, Digest, Vec<u32>, u32, u32), SpecElabErr> with Alloc {
        let (n_wire, n_dig) = match ex.emit_name_id_from_arena(&self.arena, name) {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
        };
        let mut lp_wires = Vec::<u32>::with_capacity(level_params.len());
        for li in 0usize..level_params.len() {
            let (lw, _) = match ex.emit_name_id_from_arena(&self.arena, level_params[li]) {
                Result::Ok(v) => v,
                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
            };
            lp_wires.push(lw);
        }
        let ty_wire = match ex.emit_term_from_arena(&self.arena, ty, 256u32) {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
        };
        let val_wire = match ex.emit_term_from_arena(&self.arena, val, 256u32) {
            Result::Ok(v) => v,
            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
        };
        Result::Ok((n_wire, n_dig, lp_wires, ty_wire, val_wire))
    }

    /// Emits every accumulated `SpecDecl` in `self.decls` onto `ex` in exact topological order,
    /// returning the count of newly emitted declarations.
    pub fn emit_to_exporter(&self, ex: &mut NdjsonExporter) -> Result<u64, SpecElabErr> with Alloc {
        if let Result::Err(e) = ex.ensure_meta_header() {
            return Result::Err(SpecElabErr::Export(e));
        }
        let mut emitted: u64 = 0u64;
        for di in 0usize..self.decls.len() {
            match &self.decls[di] {
                SpecDecl::Def { name, level_params, ty, val, hints } => {
                    let (n_wire, n_dig, lp_wires, ty_wire, val_wire) = self.emit_decl_common_wires(ex, *name, level_params.as_slice(), *ty, *val)?;
                    let mut all_wires = Vec::<u32>::with_capacity(1usize);
                    all_wires.push(n_wire);
                    let payload = DeclPayload::Def { name: n_wire, level_params: lp_wires, ty: ty_wire, val: val_wire, hints: hints.copy(), all: all_wires };
                    match ex.emit_decl(n_dig.copy(), n_dig, &payload, Option::None) {
                        Result::Ok(true) => emitted = emitted.saturating_add(1u64),
                        Result::Ok(false) => {}
                        Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                    }
                }
                SpecDecl::Thm { name, level_params, ty, val } => {
                    let (n_wire, n_dig, lp_wires, ty_wire, val_wire) = self.emit_decl_common_wires(ex, *name, level_params.as_slice(), *ty, *val)?;
                    let mut all_wires = Vec::<u32>::with_capacity(1usize);
                    all_wires.push(n_wire);
                    let payload = DeclPayload::Thm { name: n_wire, level_params: lp_wires, ty: ty_wire, val: val_wire, all: all_wires };
                    match ex.emit_decl(n_dig.copy(), n_dig, &payload, Option::None) {
                        Result::Ok(true) => emitted = emitted.saturating_add(1u64),
                        Result::Ok(false) => {}
                        Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                    }
                }
                SpecDecl::InductiveBlock { primary_name, types, ctors, recs } => {
                    let (_, prim_dig) = match ex.emit_name_id_from_arena(&self.arena, *primary_name) {
                        Result::Ok(v) => v,
                        Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                    };
                    let mut out_types = Vec::<InductTypeSpec>::with_capacity(types.len());
                    for ti in 0usize..types.len() {
                        let t = &types[ti];
                        let (nw, _) = match ex.emit_name_id_from_arena(&self.arena, t.name) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let mut lps = Vec::<u32>::with_capacity(t.level_params.len());
                        for li in 0usize..t.level_params.len() {
                            let (lw, _) = match ex.emit_name_id_from_arena(&self.arena, t.level_params[li]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            lps.push(lw);
                        }
                        let tyw = match ex.emit_term_from_arena(&self.arena, t.ty, 256u32) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let mut alls = Vec::<u32>::with_capacity(t.all.len());
                        for ai in 0usize..t.all.len() {
                            let (aw, _) = match ex.emit_name_id_from_arena(&self.arena, t.all[ai]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            alls.push(aw);
                        }
                        let mut cws = Vec::<u32>::with_capacity(t.ctors.len());
                        for ci in 0usize..t.ctors.len() {
                            let (cw, _) = match ex.emit_name_id_from_arena(&self.arena, t.ctors[ci]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            cws.push(cw);
                        }
                        out_types.push(InductTypeSpec {
                            name: nw,
                            level_params: lps,
                            ty: tyw,
                            num_params: t.num_params,
                            num_indices: t.num_indices,
                            all: alls,
                            ctors: cws,
                            num_nested: t.num_nested,
                            is_rec: t.is_rec,
                            is_reflexive: t.is_reflexive,
                        });
                    }
                    let mut out_ctors = Vec::<CtorSpec>::with_capacity(ctors.len());
                    for ci in 0usize..ctors.len() {
                        let c = &ctors[ci];
                        let (nw, _) = match ex.emit_name_id_from_arena(&self.arena, c.name) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let mut lps = Vec::<u32>::with_capacity(c.level_params.len());
                        for li in 0usize..c.level_params.len() {
                            let (lw, _) = match ex.emit_name_id_from_arena(&self.arena, c.level_params[li]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            lps.push(lw);
                        }
                        let tyw = match ex.emit_term_from_arena(&self.arena, c.ty, 256u32) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let (indw, _) = match ex.emit_name_id_from_arena(&self.arena, c.induct) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        out_ctors.push(CtorSpec {
                            name: nw,
                            level_params: lps,
                            ty: tyw,
                            induct: indw,
                            cidx: c.cidx,
                            num_params: c.num_params,
                            num_fields: c.num_fields,
                        });
                    }
                    let mut out_recs = Vec::<RecSpec>::with_capacity(recs.len());
                    for ri in 0usize..recs.len() {
                        let rc = &recs[ri];
                        let (nw, _) = match ex.emit_name_id_from_arena(&self.arena, rc.name) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let mut lps = Vec::<u32>::with_capacity(rc.level_params.len());
                        for li in 0usize..rc.level_params.len() {
                            let (lw, _) = match ex.emit_name_id_from_arena(&self.arena, rc.level_params[li]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            lps.push(lw);
                        }
                        let tyw = match ex.emit_term_from_arena(&self.arena, rc.ty, 256u32) {
                            Result::Ok(v) => v,
                            Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                        };
                        let mut alls = Vec::<u32>::with_capacity(rc.all.len());
                        for ai in 0usize..rc.all.len() {
                            let (aw, _) = match ex.emit_name_id_from_arena(&self.arena, rc.all[ai]) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            alls.push(aw);
                        }
                        let mut out_rules = Vec::<RecRuleSpec>::with_capacity(rc.rules.len());
                        for rui in 0usize..rc.rules.len() {
                            let rule = rc.rules[rui];
                            let (cw, _) = match ex.emit_name_id_from_arena(&self.arena, rule.ctor) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            let rhsw = match ex.emit_term_from_arena(&self.arena, rule.rhs, 256u32) {
                                Result::Ok(v) => v,
                                Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                            };
                            out_rules.push(RecRuleSpec {
                                ctor: cw,
                                nfields: rule.nfields,
                                rhs: rhsw,
                            });
                        }
                        out_recs.push(RecSpec {
                            name: nw,
                            level_params: lps,
                            ty: tyw,
                            all: alls,
                            num_params: rc.num_params,
                            num_indices: rc.num_indices,
                            num_motives: rc.num_motives,
                            num_minors: rc.num_minors,
                            rules: out_rules,
                            k: rc.k,
                        });
                    }
                    let payload = DeclPayload::InductiveBlock {
                        types: out_types,
                        ctors: out_ctors,
                        recs: out_recs,
                    };
                    match ex.emit_decl(prim_dig.copy(), prim_dig, &payload, Option::None) {
                        Result::Ok(true) => emitted = emitted.saturating_add(1u64),
                        Result::Ok(false) => {}
                        Result::Err(e) => return Result::Err(SpecElabErr::Export(e)),
                    }
                }
            }
        }
        Result::Ok(emitted)
    }
}

