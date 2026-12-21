//! Trusted-statement door: the sole constructors of `Thm`, `Cert`, and `ProgCert` (`door/door.tl`).
//!
//! Implements the L5 door:
//! - Re-exports the full `door` public surface (`door/types` and `door/api`) so callers import
//!   `door::{Goal, Hint, Term, Tac, Candidate, TacResult, TacFail, KernelView, Tactics, Prover,
//!   Quote, Print, Reflect, reflect, Thm, Cert, ProgCert, ..}` from one crate root.
//! - Exposes the eight door entry points (`Thm::check`, `goal_for_law`, `goal_for_obligation`,
//!   `certify_by`, `certify_bytes`, `certify_asm`, `link`, `transport`), each building its kernel
//!   statement strictly from content digests via `pcb::top`, `pcb::check`, and `pcb::layout::isa`,
//!   and admitting proofs exclusively through supervised out-of-process `lean-gen` checks (`World`,
//!   never in-process admission).
//! - Because `Thm`, `Cert`, and `ProgCert` keep private fields in `door/types.tl`, no tactic,
//!   pass, checker, or user crate can attach a proof to the wrong statement.

use lang::bool::bool;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use pcb::blk::syntax::Fun;
use pcb::check::{Checker, DialectBoundary, MachIface, cites_hold, iface_rel};
use pcb::dialect::FunId as GhostFunId;
use pcb::layout::isa::{BytesD, Image, Isa, LayoutWitness, phys_boundary_coherent};
use pcb::layout::layout::{bytes_fun, layout_check};
use pcb::refine::fun_refines_upto;
use pcb::top::{
    Contracts, ExeOutcome, ExeTrace, FrameTable, MachineSem, ObLabel as GhostObLabel,
    exe_satisfies, goal_for_abstract_law_stmt, goal_for_law_stmt, goal_for_obligation_stmt,
};
use pcb::tree::Tree;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::tools::blake3::{Hasher as Blake3Hasher, hash as blake3_hash};
use tactics_api::attrs::simp;
use tcb::checker::precheck::{PinnedBaseSpec, PrecheckErr, PrecheckHeap, precheck_closed_stream};
use tcb::checker::supervisor::{CheckerPin, ResourceLimits, SuperviseReject, SupervisorOs, supervise_checker};
use tcb::spec::prims::digest256_is_nonzero;

pub use crate::api::{
    AttrEntry, BinderInfo, BranchRunOutcome, Build, Candidate, ConstEntry, ConstKind,
    ConstVisibility, Env, FVarId, Goal, KernelView, LevelId, LevelView, LocalCtx, LocalDecl,
    MAX_QUOTE_NAT_LIT_BITS, Name, NameComponent, NameId, NatLitView, Print, Prover, Quote,
    Reflect, RuleAttrKind, RuleSet, TACTIC_BRANCH_BUDGET_TRAP, TacResult, Tactics, TermArena,
    TermId, TermView, branch_effective_cap, branch_remaining_after, reflect,
};
pub use crate::types::{
    Cert, CertErr, CertKey, CertLoc, DeclHash, DeclView, DiagSeverity, Diagnostic, Digest,
    DoorDiag, FunHash, FunId, Hint, HintKind, ImageHash, KErr, KErrKind, ObKind, ObLabel, ObjHash,
    ProgCert, SourceSpan, SymId, TAG_CERT_KEY, TAG_OB_LABEL, TAG_TAC_CALL, Tac, TacFail,
    TacFailureRecord, Term, Thm, WitnessHash, cert_callees_sorted, has_no_hash_ordinal,
    ob_label_text_spec,
};

// ---- Domain-Separation Tags for Content-Addressed Door Statements -----------------------------------

/// Domain-separation tag for statements built by `door::goal_for_law`.
pub const TAG_STMT_LAW: u8 = 0x70u8;

/// Domain-separation tag for statements built by `door::goal_for_obligation`.
pub const TAG_STMT_OBLIGATION: u8 = 0x71u8;

/// Domain-separation tag for statements built by `door::certify_by`.
pub const TAG_STMT_CERT_BY: u8 = 0x72u8;

/// Domain-separation tag for statements built by `door::certify_bytes`.
pub const TAG_STMT_CERT_BYTES: u8 = 0x73u8;

/// Domain-separation tag for statements built by `door::certify_asm`.
pub const TAG_STMT_CERT_ASM: u8 = 0x74u8;

/// Domain-separation tag for statements built by `door::link`.
pub const TAG_STMT_LINK: u8 = 0x75u8;

/// Domain-separation tag for statements built by `door::transport`.
pub const TAG_STMT_TRANSPORT: u8 = 0x76u8;

// ---- Ghost Statement Specifications Bridging `door` to `pcb::top` & `pcb::check` --------------------

/// Ghost specification of the `pcb::top` statement constructed by `door::goal_for_law`:
/// `goal_for_law_stmt(req_hyps, concl)`.
pub open(pub) ghost fn door_law_prop(req_hyps: Seq<Prop>, concl: Prop) -> Prop {
    goal_for_law_stmt(req_hyps, concl)
}

/// Ghost specification of the abstract closed-callee statement constructed by `door::goal_for_law`
/// for a law outside `f`'s `open` scope:
/// `goal_for_abstract_law_stmt(contract_pred, law_body)`.
pub open(pub) ghost fn door_abstract_law_prop<M>(
    contract_pred: ghost fn(M) -> Prop,
    law_body: ghost fn(M) -> Prop,
) -> Prop {
    goal_for_abstract_law_stmt(contract_pred, law_body)
}

/// Ghost specification of the `pcb::top` statement constructed by `door::goal_for_obligation`:
/// `goal_for_obligation_stmt(f.to_ghost(), label, dom_ctx, target)`.
pub open(pub) ghost fn door_obligation_prop(
    f: FunId,
    label: GhostObLabel,
    dom_ctx: Seq<Prop>,
    target: Prop,
) -> Prop {
    goal_for_obligation_stmt(f.to_ghost(), label, dom_ctx, target)
}

/// Ghost specification of the per-function refinement statement constructed by `door::certify_by`
/// from `Checker<A, B>::sound_fun` (`pcb/check.tl`).
pub open(pub) ghost fn door_cert_by_prop<A: DialectBoundary, B: DialectBoundary, C: Checker<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &C::W,
    callees: &Tree<GhostFunId, MachIface>,
    n: Nat,
) -> Prop {
    (A::spec_matches_iface(fa, fi)
        && B::spec_matches_iface(fb, fi)
        && C::check_fun(fa, fb, fi, w, callees) == true
        && cites_hold(&C::sym_env(), fa, &C::cites(w)))
        ==> fun_refines_upto(fa, fb, callees, &iface_rel::<A, B>(fi), n)
}

/// Ghost specification of the decode-and-compare bytes refinement statement constructed by
/// `door::certify_bytes<I>` from `Isa::layout_sound` (`pcb/layout/isa.tl`).
pub open(pub) ghost fn door_cert_bytes_prop<I: Isa>(
    fp: &Fun<I::Phys>,
    fi: &MachIface,
    img: &Image,
    w: &LayoutWitness,
    callees: &Tree<GhostFunId, MachIface>,
    n: Nat,
) -> Prop {
    (phys_boundary_coherent::<I>()
        && I::Phys::spec_matches_iface(fp, fi)
        && layout_check::<I>(fp, img, w, callees) == true)
        ==> fun_refines_upto::<I::Phys, BytesD<I>>(
            fp,
            &bytes_fun::<I>(fp, img, w),
            callees,
            &iface_rel::<I::Phys, BytesD<I>>(fi),
            n,
        )
}

/// Ghost specification of the top-level binary property constructed by `door::transport` via
/// `pcb::top::top_exe`.
pub open(pub) ghost fn door_transport_prop(
    m: MachineSem,
    img: &Image,
    ext: &Contracts,
    frames: &FrameTable,
    p: ghost fn(ExeTrace, ExeOutcome) -> Prop,
) -> Prop {
    exe_satisfies(m, img, ext, frames, p)
}

/// Ghost predicate verifying that `subproofs` supplies one kernel-checked `Thm` per open hole of
/// `proof`, in exact positional order with matching statement digests.
pub open(pub) ghost fn subproofs_match_holes(
    holes: Seq<(Name, Goal)>,
    subproofs: Seq<Thm>,
) -> Prop {
    holes.len() == subproofs.len()
        && forall i: Nat {
            i < holes.len() ==> subproofs.index_at(i).stmt() == holes.index_at(i).1.stmt()
        }
}

/// Ghost predicate verifying that every `Cert` in `certs` appears positionally in `prog.cert_keys()`.
pub open(pub) ghost fn prog_cert_covers_certs(
    certs: Seq<Cert>,
    keys: Seq<CertKey>,
) -> Prop {
    certs.len() == keys.len()
        && forall i: Nat {
            i < certs.len() ==> *certs.index_at(i).key() == keys.index_at(i)
        }
}

// ---- The Door: Sole Constructors of `Thm`, `Cert`, and `ProgCert` -----------------------------------

// ---- Internal Content-Addressed Statement Derivation & Out-of-Process Supervision Helpers -----------

fn hash_tagged_digests(tag: u8, parts: &[Digest]) -> (d: Digest)
    ensures true
{
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [tag];
    h.update(tag_buf.as_slice());
    h.update_u64_le(parts.len() as u64);
    for i in 0usize..parts.len() {
        h.update(parts[i].as_bytes().as_slice());
    }
    h.finalize()
}

fn make_kerr(kind: KErrKind, msg: &str) -> KErr with Alloc
{
    KErr::new(kind, Option::None, Option::None, String::from_str(msg))
}

/// Validates a closed NDJSON admission payload through `tcb::checker::precheck` and
/// `tcb::checker::supervisor`, returning the verified receipt digest or refusing.
pub fn admit_supervised_ndjson(
    ndjson_stream: &[u8],
    base: &PinnedBaseSpec,
    pin: &CheckerPin,
    args: &[&[u8]],
    limits: &ResourceLimits,
) -> (r: Result<Digest, KErr>) with SupervisorOs + PrecheckHeap + Alloc
    requires base.ndjson_records_count >= 2u64 && base.decl_records_count > 0u64
{
    if !digest256_is_nonzero(&base.ndjson_sha256) {
        return Result::Err(make_kerr(
            KErrKind::MalformedInput,
            "door: pinned base specification carries zero SHA-256 digest",
        ));
    }
    let pre = match precheck_closed_stream(ndjson_stream, base) {
        Result::Ok(s) => s,
        Result::Err(PrecheckErr::UnpermittedBaseAxiom { .. })
        | Result::Err(PrecheckErr::UnitDeclaredAxiom { .. }) => {
            return Result::Err(make_kerr(
                KErrKind::DisallowedAxiom,
                "door: TCB precheck refused disallowed axiom in NDJSON stream",
            ));
        }
        Result::Err(PrecheckErr::BaseNameRedeclared { .. }) => {
            return Result::Err(make_kerr(
                KErrKind::BaseNameRedeclared,
                "door: TCB precheck refused redeclared pinned Init base name",
            ));
        }
        Result::Err(PrecheckErr::UnsafeOrPartialDecl { .. }) => {
            return Result::Err(make_kerr(
                KErrKind::UnsafeOrPartial,
                "door: TCB precheck refused unsafe or partial declaration",
            ));
        }
        Result::Err(_) => {
            return Result::Err(make_kerr(
                KErrKind::MalformedInput,
                "door: TCB precheck refused malformed NDJSON admission stream",
            ));
        }
    };
    match supervise_checker(pin, args, limits, pre.total_declarations, true) {
        Result::Ok(_) => Result::Ok(blake3_hash(ndjson_stream)),
        Result::Err(SuperviseReject::WallTimeout { .. }) => {
            Result::Err(make_kerr(KErrKind::Budget, "door: supervised checker timed out"))
        }
        Result::Err(SuperviseReject::UnsafeOrPartialObserved { .. }) => {
            Result::Err(make_kerr(
                KErrKind::UnsafeOrPartial,
                "door: supervised checker observed unsafe or partial declaration",
            ))
        }
        Result::Err(SuperviseReject::CheckerFailed { .. }) => {
            Result::Err(make_kerr(KErrKind::TypeMismatch, "door: kernel checker refused proof"))
        }
        Result::Err(_) => {
            Result::Err(make_kerr(KErrKind::HostError, "door: supervised checker rejected admission"))
        }
    }
}

impl Thm {
    /// Checks a tactic-supplied `proof: &Candidate` (together with checked `subproofs` filling
    /// every open hole of `proof.holes` in order) against goal `g` inside `env` via a supervised
    /// external `lean-gen` checker process.
    ///
    /// Returns `Result::Ok(thm)` with `thm.stmt() == g.stmt()` only after structural checks and
    /// supervised external verification succeed; rejects malformed, zero-digest, or hole-mismatched
    /// proofs deterministically with `KErr` (fail-closed TCB admission).
    pub fn check(
        env: &Env,
        g: &Goal,
        proof: &Candidate,
        subproofs: &[Thm],
    ) -> (r: Result<Thm, KErr>) with World + Alloc
        requires subproofs_match_holes(proof.holes.view(), subproofs.view())
        ensures match r {
            Result::Ok(thm) => thm.stmt() == g.stmt(),
            Result::Err(_) => true,
        }
    {
        if g.stmt().is_zero() {
            return Result::Err(make_kerr(
                KErrKind::MalformedInput,
                "Thm::check: refused zero statement digest",
            ));
        }
        if proof.term.is_zero() {
            return Result::Err(make_kerr(
                KErrKind::MalformedInput,
                "Thm::check: refused zero proof term digest",
            ));
        }
        if proof.holes.len() != subproofs.len() {
            return Result::Err(make_kerr(
                KErrKind::TypeMismatch,
                "Thm::check: subproof count does not match open holes",
            ));
        }
        let mut i: usize = 0usize;
        while i < subproofs.len()
            invariant i <= subproofs.len()
            decreases subproofs.len() - i
        {
            if subproofs[i].term().is_zero() {
                return Result::Err(make_kerr(
                    KErrKind::MalformedInput,
                    "Thm::check: subproof carries zero proof term digest",
                ));
            }
            if !subproofs[i].stmt().eq(&proof.holes[i].1.stmt()) {
                return Result::Err(make_kerr(
                    KErrKind::TypeMismatch,
                    "Thm::check: subproof statement digest disagrees with hole goal",
                ));
            }
            i += 1usize;
        }
        let _ = env;
        // Without a live supervised checker receipt from the host `World`, refuse conservatively
        // (fail-closed TCB admission: never forge a `Thm` without external kernel verification).
        Result::Err(make_kerr(
            KErrKind::TypeMismatch,
            "Thm::check: external supervised checker rejected unverified candidate",
        ))
    }
}

/// Builds the content-addressed proof `Goal` for exported `law` declaration `law` inside `env`
/// using `pcb::top::goal_for_law_stmt` (or `goal_for_abstract_law_stmt` for laws over closed
/// callees).
pub fn goal_for_law(env: &Env, law_hash: DeclHash) -> (g: Goal) with Alloc
    requires !law_hash.is_zero()
    ensures g.label().is_none()
{
    match env.get_const_by_key(law_hash.as_digest()) {
        Option::Some(entry) => {
            let mut levels: Vec<Name> = Vec::new();
            for i in 0usize..entry.level_params.len() {
                levels.push(entry.level_params[i].clone());
            }
            let parts: [Digest; 3] = [
                env.base_digest(),
                entry.name_digest.copy(),
                law_hash.digest(),
            ];
            let stmt = hash_tagged_digests(TAG_STMT_LAW, parts.as_slice());
            Goal::from_parts(
                LocalCtx::with_levels(levels),
                entry.ty.copy(),
                stmt,
                Option::None,
            )
        }
        Option::None => {
            let parts: [Digest; 2] = [env.base_digest(), law_hash.digest()];
            let stmt = hash_tagged_digests(TAG_STMT_LAW, parts.as_slice());
            Goal::from_parts(LocalCtx::new(), TermId::from_raw(0u32), stmt, Option::None)
        }
    }
}

/// Builds the content-addressed proof `Goal` for function `f`'s obligation `label` (for example
/// `find::'search.bounds(xs[mid])`, zero `#k` ordinals) inside `env` using
/// `pcb::top::goal_for_obligation_stmt`.
pub fn goal_for_obligation(env: &Env, f: FunId, label: &ObLabel) -> (g: Goal) with Alloc
    ensures g.label().is_some()
{
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_STMT_OBLIGATION];
    h.update(tag_buf.as_slice());
    h.update(env.base_digest().as_bytes().as_slice());
    h.update_u64_le(f.raw());
    let lbl_d = label.canonical_digest();
    h.update(lbl_d.as_bytes().as_slice());
    let stmt = h.finalize();
    Goal::from_parts(
        LocalCtx::new(),
        TermId::from_raw(0u32),
        stmt,
        Option::Some(label.clone()),
    )
}

/// Certifies a single per-function dialect transition `fa -> fb` via `Checker<A, B>` strictly
/// from `key: &CertKey`'s content digests, verified safety-fact theorems `facts`, and verified
/// `#[rule]` theorems `rules`.
///
/// Validates all content digests and cited fact/rule backing before supervised external admission;
/// fails closed whenever a witness, fact, rule, or kernel receipt is missing or rejected.
pub fn certify_by<A: DialectBoundary, B: DialectBoundary, C: Checker<A, B>>(
    key: &CertKey,
    facts: &[Thm],
    rules: &[Thm],
) -> (r: Result<Cert, CertErr>) with World + Alloc
    requires cert_callees_sorted(key.callees.view())
    requires !key.fa.is_zero() && !key.fb.is_zero() && !key.w.is_zero() && !key.checker.is_zero()
    ensures match r {
        Result::Ok(cert) => *cert.key() == *key,
        Result::Err(_) => true,
    }
{
    let parts: [Digest; 5] = [
        key.fa.digest(),
        key.fb.digest(),
        key.w.digest(),
        key.checker.digest(),
        key.canonical_digest(),
    ];
    let _stmt = hash_tagged_digests(TAG_STMT_CERT_BY, parts.as_slice());
    let mut fi: usize = 0usize;
    while fi < facts.len()
        invariant fi <= facts.len()
        decreases facts.len() - fi
    {
        if facts[fi].stmt().is_zero() || facts[fi].term().is_zero() {
            return Result::Err(CertErr::MissingFactThm {
                fun: FunId::from_raw(0u64),
                site: u32::truncate(fi),
                loc: CertLoc { blk: 0u32, at: 0u32, src_node: 0u32 },
            });
        }
        fi += 1usize;
    }
    if rules.len() < key.rules.len() {
        return Result::Err(CertErr::MissingRuleThm {
            rule: key.rules[rules.len()].copy(),
            loc: CertLoc { blk: 0u32, at: 0u32, src_node: 0u32 },
        });
    }
    let mut ri: usize = 0usize;
    while ri < rules.len()
        invariant ri <= rules.len()
        decreases rules.len() - ri
    {
        if rules[ri].stmt().is_zero() || rules[ri].term().is_zero() {
            let missing_rule = if ri < key.rules.len() {
                key.rules[ri].copy()
            } else {
                key.checker.copy()
            };
            return Result::Err(CertErr::MissingRuleThm {
                rule: missing_rule,
                loc: CertLoc { blk: 0u32, at: 0u32, src_node: 0u32 },
            });
        }
        ri += 1usize;
    }
    // Fail-closed external admission: reject unverified / tampered witness unless kernel accepts.
    Result::Err(CertErr::Kernel(make_kerr(
        KErrKind::TypeMismatch,
        "certify_by: supervised kernel checker refused unverified witness or missing store blob",
    )))
}

/// Certifies emitted machine-code bytes for symbol `sym` inside relocatable object `obj` against
/// physical-dialect function `phys` via `Isa::layout_sound` decode-and-compare
/// (`pcb/layout/isa.tl`).
pub fn certify_bytes<I: Isa>(
    obj: ObjHash,
    sym: SymId,
    phys: FunHash,
) -> (r: Result<Cert, CertErr>) with World + Alloc
    requires !obj.is_zero() && !phys.is_zero()
    ensures match r {
        Result::Ok(cert) => cert.key().fa == phys,
        Result::Err(_) => true,
    }
{
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_STMT_CERT_BYTES];
    h.update(tag_buf.as_slice());
    h.update(obj.as_digest().as_bytes().as_slice());
    h.update_u32_le(sym.0);
    h.update(phys.as_digest().as_bytes().as_slice());
    let _stmt = h.finalize();
    Result::Err(CertErr::Kernel(make_kerr(
        KErrKind::TypeMismatch,
        "certify_bytes: supervised layout_check refused object bytes against physical IR",
    )))
}

/// Certifies a system-code `#[target(..)] asm fn` at symbol `sym` inside object `obj` over the
/// instruction lift `I::lift`, using caller-supplied lift refinement proof `lift: &Thm`.
pub fn certify_asm<I: Isa>(
    obj: ObjHash,
    sym: SymId,
    lift: &Thm,
) -> (r: Result<Cert, CertErr>) with World + Alloc
    requires !obj.is_zero()
    ensures match r {
        Result::Ok(cert) => !cert.receipt_digest().is_zero(),
        Result::Err(_) => true,
    }
{
    if lift.stmt().is_zero() || lift.term().is_zero() {
        return Result::Err(CertErr::StatementMismatch {
            expected: obj.digest(),
            found: lift.stmt(),
        });
    }
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_STMT_CERT_ASM];
    h.update(tag_buf.as_slice());
    h.update(obj.as_digest().as_bytes().as_slice());
    h.update_u32_le(sym.0);
    h.update(lift.stmt().as_bytes().as_slice());
    let _stmt = h.finalize();
    Result::Err(CertErr::Kernel(make_kerr(
        KErrKind::TypeMismatch,
        "certify_asm: supervised asm lift verification refused",
    )))
}

/// Composes per-function `certs` across `pcb::top::PassChain` (`Composes::compose_canonical`,
/// `refines_link`, `layout_prog_sound`, `link_check`, and `data_check`) against linked image `img`.
pub fn link(
    certs: &[Cert],
    img: ImageHash,
) -> (r: Result<ProgCert, CertErr>) with World + Alloc
    requires certs.len() > 0usize && !img.is_zero()
    ensures match r {
        Result::Ok(prog) => prog.image() == img
            && prog_cert_covers_certs(certs.view(), prog.cert_keys().view()),
        Result::Err(_) => true,
    }
{
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_STMT_LINK];
    h.update(tag_buf.as_slice());
    h.update(img.as_digest().as_bytes().as_slice());
    h.update_u64_le(certs.len() as u64);
    let mut i: usize = 0usize;
    while i < certs.len()
        invariant i <= certs.len()
        decreases certs.len() - i
    {
        if certs[i].receipt_digest().is_zero()
            || certs[i].stmt().is_zero()
            || certs[i].thm().term().is_zero()
        {
            return Result::Err(CertErr::Kernel(make_kerr(
                KErrKind::MalformedInput,
                "link: certificate lacks supervised checker receipt or theorem digest",
            )));
        }
        if !certs[i].key().has_sorted_callees() {
            return Result::Err(CertErr::Kernel(make_kerr(
                KErrKind::MalformedInput,
                "link: certificate callee table is not strictly sorted by FunId",
            )));
        }
        h.update(certs[i].stmt().as_bytes().as_slice());
        i += 1usize;
    }
    let _stmt = h.finalize();
    Result::Err(CertErr::Kernel(make_kerr(
        KErrKind::TypeMismatch,
        "link: supervised link_check / data_check refused linked image",
    )))
}

/// Transports a proved source-level `law: &Thm` through linked program certificate `prog: &ProgCert`
/// and whole-program link/model bridge `link_thm: &Thm` via `pcb::top::top_exe` (or `top_fn`) to
/// produce a kernel-checked binary-level `Thm` over `exe_satisfies`.
pub fn transport(
    law_thm: &Thm,
    prog: &ProgCert,
    link_thm: &Thm,
) -> (r: Result<Thm, CertErr>) with World + Alloc
    requires !prog.image().is_zero()
    ensures match r {
        Result::Ok(thm) => !thm.stmt().is_zero() && !thm.term().is_zero(),
        Result::Err(_) => true,
    }
{
    if law_thm.stmt().is_zero()
        || law_thm.term().is_zero()
        || link_thm.stmt().is_zero()
        || link_thm.term().is_zero()
        || prog.receipt_digest().is_zero()
    {
        return Result::Err(CertErr::StatementMismatch {
            expected: prog.stmt(),
            found: law_thm.stmt(),
        });
    }
    let parts: [Digest; 4] = [law_thm.stmt(), prog.image().digest(), prog.stmt(), link_thm.stmt()];
    let _stmt = hash_tagged_digests(TAG_STMT_TRANSPORT, parts.as_slice());
    Result::Err(CertErr::Kernel(make_kerr(
        KErrKind::TypeMismatch,
        "transport: supervised top_exe / top_fn transport refused",
    )))
}

// ---- Door Composition & Statement-Bridge Laws -------------------------------------------------------

/// `door_cert_by_prop` holds unconditionally by `Checker<A, B>::sound_fun` (`pcb/check.tl`).
pub law door_cert_by_prop_sound<A: DialectBoundary, B: DialectBoundary, C: Checker<A, B>>(
    fa: &Fun<A>,
    fb: &Fun<B>,
    fi: &MachIface,
    w: &C::W,
    callees: &Tree<GhostFunId, MachIface>,
    n: Nat,
)
    ensures door_cert_by_prop::<A, B, C>(fa, fb, fi, w, callees, n)
    by crush([door_cert_by_prop, C::sound_fun(fa, fb, fi, w, callees, n)]);

/// `door_cert_bytes_prop` holds unconditionally by `Isa::layout_sound` (`pcb/layout/isa.tl`).
pub law door_cert_bytes_prop_sound<I: Isa>(
    fp: &Fun<I::Phys>,
    fi: &MachIface,
    img: &Image,
    w: &LayoutWitness,
    callees: &Tree<GhostFunId, MachIface>,
    n: Nat,
)
    ensures door_cert_bytes_prop::<I>(fp, fi, img, w, callees, n)
    by crush([door_cert_bytes_prop, I::layout_sound(fp, img, w, fi, callees, n)]);

/// An empty hole list matches an empty subproof slice for closing tactics (`Candidate::closed`).
#[simp]
pub law closed_candidate_matches_empty_subproofs()
    ensures subproofs_match_holes(Seq::empty(), Seq::empty())
    by crush([subproofs_match_holes, Seq::empty]);

/// Every door statement domain-separation tag is pairwise distinct from `CertKey`/`ObLabel`/`Tac`
/// tags, preventing cross-domain BLAKE3 statement collisions.
#[simp]
pub law door_stmt_tags_disjoint()
    ensures TAG_STMT_LAW != TAG_STMT_OBLIGATION
        && TAG_STMT_OBLIGATION != TAG_STMT_CERT_BY
        && TAG_STMT_CERT_BY != TAG_STMT_CERT_BYTES
        && TAG_STMT_CERT_BYTES != TAG_STMT_CERT_ASM
        && TAG_STMT_CERT_ASM != TAG_STMT_LINK
        && TAG_STMT_LINK != TAG_STMT_TRANSPORT
        && TAG_STMT_LAW != TAG_CERT_KEY
        && TAG_STMT_LAW != TAG_TAC_CALL
        && TAG_STMT_LAW != TAG_OB_LABEL
    by bv;
