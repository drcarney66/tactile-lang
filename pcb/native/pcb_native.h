/*
 * pcb/native/pcb_native.h
 *
 * Untrusted C11 ABI for the native `pcb` evaluator and certificate pre-check
 * advice library compiled by Lean 4.35 (`leanc`) directly from the single
 * Lean source definitions in `pcb/lean` and `machine/lean`.
 *
 * Trust boundary:
 *   This library is UNTRUSTED advice. It runs in disposable worker processes and
 *   in the pass manager (`compiler/passes/precheck.tl`) to:
 *     1. evaluate Core `run_fun` natively (with Lean's GMP bignums for ghost `Int`
 *        spec expressions, counterexample runs in failure reports, differential
 *        fuzzer oracle, and comptime value cross-checks);
 *     2. pre-check the 4 per-function checks (`inst_check`, `Sim<CoreMir>`,
 *        `Sim<MirPhys>`, `layout_check`) and 2 per-program checks (`link_check`,
 *        `data_check`), bisecting over composed passes on refusal to drop or report
 *        the exact offending pass (`on_uncertified = "drop-pass" | "fail"`).
 *   Every accepted certificate and `lit == f()` theorem is still checked independently
 *   by the external supervised checker of record (`lean-gen`).
 */

#ifndef TACTILE_PCB_NATIVE_H
#define TACTILE_PCB_NATIVE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ========================================================================== *
 * 1. ABI Version & Interface Pinning (`pcb/lock.toml`)                  *
 * ========================================================================== */

#define PCB_NATIVE_ABI_VERSION_MAJOR 2u
#define PCB_NATIVE_ABI_VERSION_MINOR 0u
#define PCB_NATIVE_LEAN_VERSION_STR  "4.35.0"
#define PCB_NATIVE_DOMAIN_TAG        "tactile.pcb.interface.v1"

/* 32-byte SHA-256 / BLAKE3 content digest matching `door::Digest([u8; 32])`. */
typedef struct pcb_digest_t {
    uint8_t bytes[32];
} pcb_digest_t;

/* Borrowed immutable byte slice over serialized canonical `ir` / `door` payloads. */
typedef struct pcb_slice_t {
    const uint8_t *data;
    size_t         len;
} pcb_slice_t;

/* Mutable caller-allocated output buffer for serialized values or diagnostics. */
typedef struct pcb_mut_buf_t {
    uint8_t *data;
    size_t   cap;
    size_t   len;
} pcb_mut_buf_t;

/* Opaque handle to a Lean runtime context initialized once per worker thread/process. */
typedef struct pcb_native_ctx_t pcb_native_ctx_t;

/* ========================================================================== *
 * 2. Status, Verdict, and Refusal Location Codes (`door::CertErr`)     *
 * ========================================================================== */

typedef enum pcb_status_t {
    PCB_STATUS_OK                = 0,
    PCB_STATUS_REFUSED           = 1, /* Checker returned `false` (valid refusal). */
    PCB_STATUS_OUT_OF_FUEL       = 2, /* `run_fun` returned `None` within fuel quota. */
    PCB_STATUS_DECODE_ERR        = 3, /* Malformed canonical input buffer. */
    PCB_STATUS_BUF_TOO_SMALL     = 4, /* Output buffer capacity exceeded (`out->len` set to required bytes). */
    PCB_STATUS_DOMAIN_MISMATCH   = 5, /* `pcb/lock.toml` interface digest mismatch. */
    PCB_STATUS_INTERNAL_ERR      = 6  /* Unexpected Lean runtime failure. */
} pcb_status_t;

/* Mirrors `Pcb.Out`: terminal outcome of `run_fun` / `run_block`. */
typedef enum pcb_run_tag_t {
    PCB_RUN_NONE      = 0, /* Out of fuel (`Option.none`). */
    PCB_RUN_RET       = 1, /* `Out.Ret(vals, trace)` — normal return. */
    PCB_RUN_TRAPPED   = 2, /* `Out.Trapped(TrapCode { kind, fun, site })`. */
    PCB_RUN_EXHAUSTED = 3, /* `Out.Exhausted` (physical stack guard access). */
    PCB_RUN_STUCK     = 4  /* `Out.Stuck` (ill-typed/unmapped/failed check). */
} pcb_run_tag_t;

/* Mirrors `lang::TrapKind` / `Pcb.TrapKind`. */
typedef enum pcb_trap_kind_t {
    PCB_TRAP_OVERFLOW    = 0,
    PCB_TRAP_BOUNDS      = 1,
    PCB_TRAP_DIV_ZERO    = 2,
    PCB_TRAP_NARROW      = 3,
    PCB_TRAP_UNREACHABLE = 4,
    PCB_TRAP_REQUIRES    = 5,
    PCB_TRAP_ABORT       = 6  /* Carries 16-bit payload in `abort_code`. */
} pcb_trap_kind_t;

/* Checker kinds for the 4 per-function + 2 per-program checks. */
typedef enum pcb_checker_kind_t {
    PCB_CHECK_WF           = 0, /* Standalone `Pcb.wf` Core well-formedness check. */
    PCB_CHECK_RULE         = 1, /* Decidable `Pcb.rule_check` symbolic rewrite check. */
    PCB_CHECK_INST         = 2, /* `Pcb.inst_check` (mono + affine inlining + fused `wf`). */
    PCB_CHECK_SIM_CORE_MIR = 3, /* `Pcb.Sim<CoreMir>::check_fun` (Core -> MIR + MIR opts). */
    PCB_CHECK_SIM_MIR_A64  = 4, /* `Pcb.Sim<MirA64>::check_fun`  (MIR -> a64.sel -> a64.phys). */
    PCB_CHECK_SIM_MIR_X64  = 5, /* `Pcb.Sim<MirX64>::check_fun`  (MIR -> x64.sel -> x64.phys). */
    PCB_CHECK_LAYOUT_A64   = 6, /* `Pcb.layout_check` for AArch64 (`a64.phys` -> bytes). */
    PCB_CHECK_LAYOUT_X64   = 7, /* `Pcb.layout_check` for x86-64  (`x64.phys` -> bytes). */
    PCB_CHECK_LINK         = 8, /* `Pcb.link_check` (whole-image relocations, fixups, placements). */
    PCB_CHECK_DATA         = 9  /* `Pcb.data_check` (whole-image `wf_layout` + constant `Repr` bytes). */
} pcb_checker_kind_t;

/* Fine-grained refusal pinpoint for pass-manager bisection and `CertErr` diagnostics. */
typedef enum pcb_refusal_locus_t {
    PCB_LOCUS_NONE         = 0,
    PCB_LOCUS_WF           = 1, /* Failed Core `wf` closedness/linearity/tag/head invariant. */
    PCB_LOCUS_HEAD_MAP     = 2, /* Target block head / cut-set / parameter mismatch. */
    PCB_LOCUS_WALK_ENTRY   = 3, /* Instruction `WalkEntry` symbolic reading / rule mismatch. */
    PCB_LOCUS_FACT_CITE    = 4, /* Missing or mismatched `NoTrap` / `FactUse` at dropped check. */
    PCB_LOCUS_CALL_IFACE   = 5, /* `CallMap` or `MachIface` boundary mismatch. */
    PCB_LOCUS_REGION_KILL  = 6, /* Token `RegionFacts` or store kill-mask violation. */
    PCB_LOCUS_LIVENESS     = 7, /* Producer `LiveSet` failed post-fixpoint check. */
    PCB_LOCUS_INST_ZIP     = 8, /* Recomputed substitution/inlining differed from mono literal. */
    PCB_LOCUS_LAYOUT_WORD  = 9, /* Decoded code word / branch target / trap stub mismatch. */
    PCB_LOCUS_LINK_RELOC   = 10,/* Relocation range, symbol, segment permission, or fixup mismatch. */
    PCB_LOCUS_DATA_CONST   = 11 /* `wf_layout` or constant byte `Repr` mismatch. */
} pcb_refusal_locus_t;

/* Detailed pre-check result returned by every native checker entrypoint. */
typedef struct pcb_check_verdict_t {
    bool                accepted;     /* `true` iff the Lean boolean checker evaluated to `true`. */
    pcb_refusal_locus_t locus;        /* `PCB_LOCUS_NONE` when `accepted == true`. */
    uint64_t            fun_id;       /* Offending `FunId.raw` (0 if program-level). */
    uint32_t            block_id;     /* Offending block index (UINT32_MAX if N/A). */
    uint32_t            inst_idx;     /* Offending instruction / walk / reloc / const index. */
    uint32_t            walk_consumed;/* Number of `WalkEntry` records consumed before refusal. */
    uint32_t            facts_consumed;/* Number of `FactUse` records consumed before refusal. */
    uint64_t            eval_steps;   /* Deterministic step count spent during native check. */
} pcb_check_verdict_t;

/* Structured outcome of native `run_fun` / `eval_spec_expr` evaluation. */
typedef struct pcb_run_result_t {
    pcb_run_tag_t   tag;
    pcb_trap_kind_t trap_kind;  /* Valid when `tag == PCB_RUN_TRAPPED`. */
    uint16_t        abort_code; /* Valid when `trap_kind == PCB_TRAP_ABORT`. */
    uint64_t        trap_fun;   /* `TrapCode.fun.raw` when `tag == PCB_RUN_TRAPPED`. */
    uint32_t        trap_site;  /* `TrapCode.site` when `tag == PCB_RUN_TRAPPED`. */
    uint64_t        fuel_used;  /* Fuel units consumed (`<= fuel_limit`). */
} pcb_run_result_t;

/* Host callback supplying deterministic `Oracle::answer(trace, ext, args)` during `run_fun`. */
typedef pcb_status_t (*pcb_oracle_fn_t)(
    void        *user_data,
    uint64_t     extern_id,
    pcb_slice_t  encoded_trace,
    pcb_slice_t  encoded_args,
    pcb_mut_buf_t *out_encoded_answer
);

/* Host callback supplying userland `#[ext_op(def)]` evaluation (`Exts::eval`) during `run_fun`. */
typedef pcb_status_t (*pcb_ext_op_fn_t)(
    void        *user_data,
    uint64_t     op_key,
    pcb_slice_t  encoded_args,
    pcb_mut_buf_t *out_encoded_results
);

/* ========================================================================== *
 * 3. Lifecycle & Lock Verification                                           *
 * ========================================================================== */

/*
 * Initialize the Lean 4.35 runtime and allocate a reusable worker context.
 * Verifies that `expected_interface_digest` (if non-NULL) matches the compiled-in
 * `pcb/lock.toml` `interface_domain_sha256`.
 */
pcb_status_t pcb_native_init(
    const pcb_digest_t *expected_interface_digest,
    pcb_native_ctx_t  **out_ctx
);

/* Release a worker context created by `pcb_native_init`. */
void pcb_native_free(pcb_native_ctx_t *ctx);

/* Write the compiled-in `pcb/lock.toml` `interface_domain_sha256` into `out_digest`. */
void pcb_native_interface_digest(pcb_digest_t *out_digest);

/* Return ABI version packed as `(MAJOR << 16) | MINOR`. */
uint32_t pcb_native_abi_version(void);

/* ========================================================================== *
 * 4. Native `run_fun` & Ghost `Int` Spec Counterexample Evaluator*
 * ========================================================================== */

/*
 * Evaluate `Pcb.run_fun` natively on a canonical serialized `Prog<CoreD>` at `fun_id`
 * with `fuel_limit`, initial `encoded_args` (`List Val`), and `encoded_trace` (`CoreTrace`).
 * Writes serialized return `(List Val, CoreTrace)` into `out_payload` on `PCB_RUN_RET`.
 */
pcb_status_t pcb_native_run_core_fun(
    pcb_native_ctx_t *ctx,
    pcb_slice_t       encoded_prog,
    uint64_t          fun_id,
    uint64_t          fuel_limit,
    pcb_slice_t       encoded_args,
    pcb_slice_t       encoded_trace,
    pcb_oracle_fn_t   oracle_cb,
    pcb_ext_op_fn_t   ext_op_cb,
    void             *cb_user_data,
    pcb_run_result_t *out_result,
    pcb_mut_buf_t    *out_payload
);

/*
 * Evaluate a `CoreExpr` / `Contract` clause (`requires`, `ensures`, `invariant`) over
 * exact GMP `Int` arithmetic to test candidate counterexample
 * runs without truncating machine integers.
 */
pcb_status_t pcb_native_eval_contract_clause(
    pcb_native_ctx_t *ctx,
    pcb_slice_t       encoded_clause,
    pcb_slice_t       encoded_args,
    pcb_slice_t       encoded_results,
    pcb_slice_t       encoded_trace,
    bool             *out_holds
);

/* ========================================================================== *
 * 5. Native Per-Function & Per-Program Pre-Checkers       *
 * ========================================================================== */

/* Evaluate `Pcb.wf(prog, fun_id)` natively. */
pcb_status_t pcb_native_check_wf(
    pcb_native_ctx_t    *ctx,
    pcb_slice_t          encoded_core_prog,
    uint64_t             fun_id,
    pcb_check_verdict_t *out_verdict
);

/* Evaluate decidable `Pcb.rule_check(rule, bit_bound)` natively. */
pcb_status_t pcb_native_check_rule(
    pcb_native_ctx_t    *ctx,
    pcb_slice_t          encoded_rule,
    uint32_t             bit_bound,
    pcb_check_verdict_t *out_verdict
);

/*
 * Evaluate `Pcb.inst_check` (`Inst.lean`): recomputes generic type/dictionary
 * substitution, `CallInd` specialization, and affine-offset call inlining (fused with
 * `wf`) and compares structurally against `encoded_mono_fun`.
 */
pcb_status_t pcb_native_check_inst(
    pcb_native_ctx_t    *ctx,
    pcb_slice_t          encoded_generic_prog,
    pcb_slice_t          encoded_mono_fun,
    pcb_slice_t          encoded_inst_witness,
    pcb_slice_t          encoded_callees_ifaces,
    pcb_check_verdict_t *out_verdict
);

/*
 * Evaluate `Pcb.Sim<K>::check_fun` (`Sim.lean`) for `PCB_CHECK_SIM_CORE_MIR`,
 * `PCB_CHECK_SIM_MIR_A64`, or `PCB_CHECK_SIM_MIR_X64` over a single or composed
 * `SimWitness`.
 */
pcb_status_t pcb_native_check_sim_fun(
    pcb_native_ctx_t    *ctx,
    pcb_checker_kind_t   sim_kind,
    pcb_slice_t          encoded_src_fun,
    pcb_slice_t          encoded_tgt_fun,
    pcb_slice_t          encoded_sim_witness,
    pcb_slice_t          encoded_callees_ifaces,
    pcb_check_verdict_t *out_verdict
);

/*
 * Bisect a sequence of `num_steps` uncomposed `(fa_i, fb_i, witness_i)` pass triples
 * after a composed native check refusal,
 * writing the 0-based index of the first refusing pass into `*out_bad_step_idx`
 * and its refusal details into `*out_verdict`.
 */
pcb_status_t pcb_native_bisect_sim_steps(
    pcb_native_ctx_t    *ctx,
    pcb_checker_kind_t   sim_kind,
    size_t               num_steps,
    const pcb_slice_t   *step_funs,      /* Array of `num_steps + 1` serialized `Fun`s. */
    const pcb_slice_t   *step_witnesses, /* Array of `num_steps` serialized `SimWitness`es. */
    pcb_slice_t          encoded_callees_ifaces,
    size_t              *out_bad_step_idx,
    pcb_check_verdict_t *out_verdict
);

/*
 * Evaluate `Pcb.layout_check` (`Layout.lean`): decodes code words
 * from `encoded_image` and compares against `encoded_phys_fun`, resolved block branch
 * displacements, and the PC-to-`(fun, site, kind, imm16, abort_x0)` trap map.
 */
pcb_status_t pcb_native_check_layout(
    pcb_native_ctx_t    *ctx,
    pcb_checker_kind_t   layout_kind, /* `PCB_CHECK_LAYOUT_A64` or `PCB_CHECK_LAYOUT_X64`. */
    pcb_slice_t          encoded_phys_fun,
    pcb_slice_t          encoded_image,
    pcb_slice_t          encoded_layout_witness,
    pcb_slice_t          encoded_callees_ifaces,
    pcb_check_verdict_t *out_verdict
);

/*
 * Evaluate `Pcb.link_check` (`Link.lean`): verifies `wfImage`, every
 * relocation and fixup kind (`bl`, `adrp`+`add`/`ldr`, PC-rel 32, 64-bit pointers)
 * against `img.syms`, `FunId` collision-freedom, and object code-slice placement.
 */
pcb_status_t pcb_native_check_link(
    pcb_native_ctx_t    *ctx,
    pcb_slice_t          encoded_image,
    pcb_slice_t          encoded_fixup_map,
    pcb_slice_t          encoded_relocs,
    pcb_slice_t          encoded_obj_slices,
    pcb_slice_t          encoded_placements,
    pcb_check_verdict_t *out_verdict
);

/*
 * Evaluate `Pcb.data_check` (`Data.lean`): verifies `wf_layout`,
 * read-only segment permissions, alignment, bounds, and byte-level `CoreValRepr` (`Repr`)
 * of every constant's Core `Val` literal.
 */
pcb_status_t pcb_native_check_data(
    pcb_native_ctx_t    *ctx,
    pcb_slice_t          encoded_image,
    pcb_slice_t          encoded_fixup_map,
    pcb_slice_t          encoded_layout_table,
    uint32_t             num_tys,
    pcb_slice_t          encoded_ro_addrs,
    pcb_slice_t          encoded_fn_addrs,
    pcb_slice_t          encoded_consts,
    pcb_check_verdict_t *out_verdict
);

#ifdef __cplusplus
}
#endif

#endif /* TACTILE_PCB_NATIVE_H */
