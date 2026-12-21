//! Top-level release, export, syscall-shim, `_start`, `PassChain`, and statement-builder
//! ghost interface (`pcb::top`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Top.lean`:
//! - Machine/world execution model: `Slide`, `WorldEvent`, `ExeTrace`, `ExeOutcome`,
//!   `ExeStatus`, `ExeState`, `ImportContract`, `Contracts`, `ExeWorld`, `ext_satisfiable`,
//!   `FrameEntry`, `FrameTable`, `stack_size`, `stack_need`, `ImageTrapSite`, `MainModel`,
//!   `finishes`, `returns_with`, `traps_with`, `ExportSpec`, `load`, `MachineSem`,
//!   `run_exe`, `exe_satisfies`, `c_entry_ok`, `c_return_ok`, `fn_certified`
//! - `trace_corr` (Core/machine world trace correspondence)
//! - `shim_sound` (certified Linux syscall shims)
//! - `start_entry` (certified `_start` entry and exit handoff)
//! - `PassChain` (generic over `Composes` intermediate dialects)
//! - `top_fn` and `top_exe` (end-to-end release and export composition theorems)
//! - Ghost statement builders called by `door::goal_for_law` and `door::goal_for_obligation`:
//!   `ObKind`, `ObLabel`, `implies_chain`, `goal_for_law_stmt`, `goal_for_core_law_stmt`,
//!   `goal_for_abstract_law_stmt`, `instantiate_abstract_law`, `goal_for_obligation_stmt`,
//!   `ObEntry`, `obs_safe_prop`, `obs_post_prop`, `fun_obs_bundle`, `mk_obs_safe_of_goals`,
//!   `mk_obs_post_of_goals`, `mk_fun_obs_bundle`, `extract_safe_obligation`,
//!   `extract_post_obligation`.
//!
//! 100% ghost-only: zero executable items.

use crate::blk::syntax::{ExternId, Fun, Prog};
use crate::check::{Composes, DialectBoundary, MachIface, NatInf};
use crate::corelang::dialect::CoreD;
use crate::corelang::ext::Exts;
use crate::corelang::trace::{CoreTrace, Oracle, TraceEvent};
use crate::corelang::types::TyIx;
use crate::corelang::val::{Val, word_view_u64};
use crate::dialect::{FunId, TrapCode, TrapKind};
use crate::layout::data::{ConstEntry, LayoutTable, data_check, wf_layout};
use crate::layout::isa::{
    ByteMap, BytesD, Conv, Fixup, Image, Isa, LayoutWitness, ObjArch, ObjOs, Rtl, Segment, SymId,
    phys_boundary_coherent,
};
use crate::layout::layout::{bytes_prog, layout_check_prog};
use crate::layout::link::{FunPlacement, TaggedReloc, link_check};
use crate::model::lemmas::core_eq_model;
use crate::model::outcome::{CoreModelComp, Outcome};
use crate::radix::Radix;
use crate::refine::{Rel, iface_rel_prog, prog_req, refines_bwd};
use crate::spec::{Clause, Name, ObsPost, ObsSafe};
use crate::tree::Tree;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::proof::Proof;
use lang::seq::Seq;
use lang::str::str;
use tcb::spec::abi::import::ImportContract as TcbImportContract;
use tcb::spec::abi::layout_wf::LayoutTable as TcbLayoutTable;
use tcb::spec::machine::state::WorldEvent as TcbWorldEvent;
use tcb::spec::machine::word::word;
use tcb::spec::obj::image::Image as TcbImage;
use tcb::spec::top::{
    Contracts as TcbContracts, ExeOutcome as TcbExeOutcome, ExeWorld as TcbExeWorld,
    ExportSpec as TcbExportSpec, FrameTable as TcbFrameTable, Slide as TcbSlide,
    exe_satisfies as tcb_exe_satisfies, fn_certified as tcb_fn_certified,
};

/// Upper bound on user-space static segment virtual addresses (`64 TiB`).
#[kernel("Pcb.maxImageVaddr")]
pub ghost const MAX_IMAGE_VADDR: Nat = 0x400000000000;

/// Maximum certified main-thread stack request (`4 GiB`).
#[kernel("Pcb.maxRequestedStack")]
pub ghost const MAX_REQUESTED_STACK: Nat = 0x100000000;

/// Base floor of the high user-space stack mapping (`112 TiB`).
#[kernel("Pcb.minWorldStackBase")]
pub ghost const MIN_WORLD_STACK_BASE: Nat = 0x700000000000;

/// Ceiling of the high user-space stack mapping (`127 TiB`).
#[kernel("Pcb.maxWorldStackTop")]
pub ghost const MAX_WORLD_STACK_TOP: Nat = 0x7FFF00000000;

/// Reserved exit code returned by `_start` on Linux when `RLIMIT_STACK < img.requested_stack`.
#[kernel("Pcb.linuxRlimitShortfallExitCode")]
pub ghost const LINUX_RLIMIT_SHORTFALL_EXIT_CODE: u8 = 125;

/// Target OS page size in bytes (`16384` on AArch64 macOS, `4096` otherwise).
#[kernel("Pcb.targetPageBytes")]
pub ghost fn target_page_bytes(os: ObjOs, arch: ObjArch) -> Nat;

/// Loader virtual-address slide:
/// page-indexed offset in the OS ASLR range (`[0, 2^20)` target pages).
#[kernel("Pcb.Slide")]
pub ghost struct Slide {
    /// Page-indexed ASLR offset (`0 <= aslr_pages < 0x100000`).
    pub aslr_pages: Nat,
    /// Proof that `aslr_pages` lies within the 20-bit ASLR page range.
    pub in_range: Proof[self.aslr_pages < 0x100000],
}

impl Slide {
    /// Effective byte slide applied by `load` for `img` (`0` on Linux `ET_EXEC`,
    /// page-aligned on macOS).
    #[kernel("Pcb.Slide.byteOffset")]
    pub fn byte_offset(self, img: &Image) -> Nat;
}

/// On Linux static `ET_EXEC`, `slide.byte_offset(img) == 0`.
#[kernel("Pcb.Slide.byteOffset_linux")]
pub law slide_byte_offset_linux(s: Slide, img: &Image)
    requires img.os == ObjOs::Linux
    ensures s.byte_offset(img) == 0;

/// Every loader slide byte offset is 4 KiB page-aligned.
#[kernel("Pcb.Slide.byteOffset_mod_4096")]
pub law slide_byte_offset_mod_4096(s: Slide, img: &Image)
    ensures s.byte_offset(img) % 4096 == 0;

/// Upper bound on every loader slide byte offset (`<= 16 GiB`).
#[kernel("Pcb.Slide.byteOffset_bound")]
pub law slide_byte_offset_bound(s: Slide, img: &Image)
    ensures s.byte_offset(img) <= 0x400000000;

/// One machine-level world interaction recorded on `ExeTrace`.
#[kernel("Pcb.WorldEvent")]
pub ghost enum WorldEvent {
    /// OS system call `(sysno, arg_words, ret_word, pre_mem, post_mem)`.
    Svc(u64, Seq<u64>, u64, ByteMap, ByteMap),
    /// Imported foreign C/FFI call `(ext, sym, arg_words, ret_words, pre_mem, post_mem)`.
    ExtCall(ExternId, SymId, Seq<u64>, Seq<u64>, ByteMap, ByteMap),
}

/// Machine-level observable interaction trace.
#[kernel("Pcb.ExeTrace")]
pub ghost type ExeTrace = Seq<WorldEvent>;

/// Terminal observation of a finished executable run.
#[kernel("Pcb.ExeOutcome")]
pub ghost enum ExeOutcome {
    /// Normal process exit with 8-bit status code.
    Exit(u8),
    /// Hardware trap observed at `(pc, imm16, x0)`.
    Trap(u64, u16, u64),
}

/// Machine execution status after `n` architectural steps.
#[kernel("Pcb.ExeStatus")]
pub ghost enum ExeStatus {
    /// Still executing; more architectural steps remain.
    Running,
    /// Hit the unmapped stack guard page (excused only when `stack_need > stack_size`).
    Exhausted,
    /// Architectural fault or illegal memory access (never excused by `exe_satisfies`).
    Fault,
    /// Terminated normally with exit status code.
    Exited(u8),
    /// Returned to caller via C-ABI `ret` with return value placed in `conv.ret_regs`.
    Returned,
    /// Terminated on a hardware trap `(pc, imm16, x0)`.
    Trapped(u64, u16, u64),
}

/// Architectural machine state.
#[kernel("Pcb.ExeState")]
pub ghost struct ExeState {
    /// Architectural register file mapped by register index.
    pub regs: Radix<Nat>,
    /// Flat byte-addressed user-space memory image.
    pub mem: ByteMap,
    /// Current program counter virtual address.
    pub pc: Nat,
    /// Current stack pointer virtual address.
    pub sp: Nat,
    /// Lowest usable virtual address of the mapped stack.
    pub stack_base: Nat,
    /// Mapped usable stack byte length.
    pub stack_len: Nat,
    /// Lowest virtual address of the unmapped guard page region below the stack.
    pub guard_base: Nat,
    /// Guard page region byte length.
    pub guard_len: Nat,
    /// Current execution status.
    pub status: ExeStatus,
    /// Chronological machine-level world interaction trace so far.
    pub trace: ExeTrace,
}

/// Specification of one imported foreign C/FFI or syscall contract.
#[kernel("Pcb.ImportContract")]
pub ghost struct ImportContract {
    /// Core external function identifier.
    pub ext: ExternId,
    /// Linked symbol-table identifier for the import.
    pub sym: SymId,
    /// C-ABI parameter layout indices.
    pub param_tys: Seq<TyIx>,
    /// Optional C-ABI return layout index (`None` for `()`).
    pub ret_ty: Option<TyIx>,
    /// Declared worst-case stack byte bound of the imported function.
    pub stack_bound: Nat,
    /// Whether the import mints and returns an ownership token.
    pub returns_token: bool,
    /// Whether the import's contract asserts token freshness when `returns_token == true`.
    pub has_freshness: bool,
}

/// Bundle of foreign contracts and checked `LayoutTable` assumed by `exe_satisfies`.
#[kernel("Pcb.Contracts")]
pub ghost struct Contracts {
    /// Map of imported foreign/syscall contracts keyed by `ExternId`.
    pub imports: Tree<ExternId, ImportContract>,
    /// Checked `LayoutTable` governing C-ABI value representation.
    pub layouts: LayoutTable,
    /// Topological type count bounding `layouts`.
    pub num_tys: Nat,
    /// Whether any imported contract permits spawning OS threads (rejected today).
    pub allows_threads: bool,
}

/// Host environment and OS/foreign oracle.
#[kernel("Pcb.ExeWorld")]
pub ghost struct ExeWorld {
    /// Base virtual address of the main-thread stack mapping.
    pub stack_base: Nat,
    /// Byte length of the mapped main-thread stack.
    pub stack_len: Nat,
    /// Byte length of the unmapped guard region below `stack_base`.
    pub guard_len: Nat,
    /// Process argument count (`argc`).
    pub argc: u64,
    /// Host `RLIMIT_STACK` soft limit in bytes (checked by `_start` on Linux).
    pub rlimit_stack: Nat,
    /// Host oracle adherence predicate over `Contracts`.
    pub oracle_keeps: ghost fn(Contracts) -> Prop,
}

impl ExeWorld {
    /// Host world adherence predicate (`w.keeps(ext)`):
    /// enforces single-threaded execution, `wf_layout`, guard/stack geometry, token freshness,
    /// and oracle adherence.
    #[kernel("Pcb.ExeWorld.keeps")]
    pub fn keeps(self, ext: &Contracts) -> Prop;
}

/// Rejects thread-spawning contract bundles.
#[kernel("Pcb.threads_rejected_by_exe_world")]
pub law threads_rejected_by_exe_world(w: ExeWorld, ext: &Contracts)
    requires ext.allows_threads
    ensures !w.keeps(ext);

/// The extern contracts can be kept together in at least one host world.
#[kernel("Pcb.ext_satisfiable")]
pub ghost fn ext_satisfiable(ext: &Contracts) -> Prop;

/// Constructive answer-function satisfiability witness for `ext_satisfiable`.
#[kernel("Pcb.ext_satisfiable_of_answers")]
pub law ext_satisfiable_of_answers<Wo: Oracle>(
    ext: &Contracts,
    oracle_keeps: ghost fn(Contracts) -> Prop,
)
    requires ext.allows_threads == false
    requires wf_layout(ext.layouts, ext.num_tys)
    requires ext.imports.all(|_eid: ExternId, ic: ImportContract| !ic.returns_token || ic.has_freshness)
    requires oracle_keeps(*ext)
    ensures ext_satisfiable(ext);

/// Strict ordering `a > b` on `NatInf` (`stack_need(img, frames) > stack_size(img)`).
#[kernel("Pcb.natInfGt")]
pub ghost fn nat_inf_gt(a: NatInf, b: NatInf) -> Prop;

/// Certified stack frame record of one internal function or declared extern stack bound.
#[kernel("Pcb.FrameEntry")]
pub ghost struct FrameEntry {
    /// Symbol-table identifier of the function or extern.
    pub sym: SymId,
    /// Certified stack frame byte consumption of this function alone.
    pub frame_bytes: Nat,
    /// Direct callees invoked by this function.
    pub callees: Seq<SymId>,
    /// Whether this function performs an indirect call (forcing `NatInf::Inf` need).
    pub has_indirect_call: bool,
}

/// Balanced-tree `FrameTable` printed with `exe_satisfies`.
#[kernel("Pcb.FrameTable")]
pub ghost struct FrameTable {
    /// Frame records keyed by symbol identifier.
    pub entries: Tree<SymId, FrameEntry>,
    /// Entry-point symbol (`_start` or `main`).
    pub entry_sym: SymId,
    /// Maximum call-graph traversal depth used to bound acyclic frame summation.
    pub max_tiers: Nat,
}

/// Requested main-thread stack size embedded in `img`.
#[kernel("Pcb.stack_size")]
pub ghost fn stack_size(img: &Image) -> NatInf;

/// Largest sum of certified frame sizes and extern stack bounds along any call path from
/// the image entry (`NatInf::Inf` if the call graph recurses or makes an indirect call).
#[kernel("Pcb.stack_need")]
pub ghost fn stack_need(img: &Image, frames: &FrameTable) -> NatInf;

/// Image-level trap-site entry mapping static `vaddr` and `imm16` to
/// `(fun, site, kind, abort_x0)`.
#[kernel("Pcb.ImageTrapSite")]
pub ghost struct ImageTrapSite {
    /// Static virtual address of the trap instruction (`slide == 0`).
    pub vaddr: Nat,
    /// Hardware immediate encoded in the trap instruction (`brk #imm16`).
    pub imm16: u16,
    /// Owning source function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun`.
    pub site: Nat,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Optional `x0`/`rdi` tag distinguishing abort reasons.
    pub abort_x0: Option<Nat>,
}

/// Lookup of hardware trap `(pc, imm16, x0)` at `slide_bytes` in `trap_map`.
#[kernel("Pcb.resolveImageTrapSite")]
pub ghost fn resolve_image_trap_site(
    trap_map: Tree<Nat, ImageTrapSite>,
    slide_bytes: Nat,
    pc: u64,
    imm16: u16,
    x0: u64,
) -> Option<TrapCode>;

/// Generated `main::model` carrier for release laws over `fn main`.
#[kernel("Pcb.MainModel")]
pub ghost struct MainModel {
    /// Fuel-indexed model evaluator returning `Option<(ExeOutcome, ExeTrace)>`.
    pub run: ghost fn(ExeWorld, Nat) -> Option<(ExeOutcome, ExeTrace)>,
}

/// `main`'s model finishes at some fuel bound in world `w` with `(out, t)`.
#[kernel("Pcb.finishes")]
pub ghost fn finishes(m: MainModel, w: ExeWorld, out: ExeOutcome, t: ExeTrace) -> Prop;

/// `main`'s model exits cleanly with exit status `code` and trace `t`.
#[kernel("Pcb.returns_with")]
pub ghost fn returns_with(m: MainModel, w: ExeWorld, t: ExeTrace, code: u8) -> Prop;

/// `main`'s model traps at a hardware site resolving to `tc` with trace `t`.
#[kernel("Pcb.traps_with")]
pub ghost fn traps_with(
    m: MainModel,
    w: ExeWorld,
    t: ExeTrace,
    trap_map: Tree<Nat, ImageTrapSite>,
    slide_bytes: Nat,
    tc: TrapCode,
) -> Prop;

/// Exported C-ABI function specification printed by `tl-replay --print`.
#[kernel("Pcb.ExportSpec")]
pub ghost struct ExportSpec {
    /// Internal Core function identifier of the export.
    pub fid: FunId,
    /// C-ABI parameter layout indices.
    pub param_tys: Seq<TyIx>,
    /// Optional C-ABI return layout index (`None` for `()`).
    pub ret_ty: Option<TyIx>,
    /// Worst-case stack byte requirement of this export.
    pub frame_need: NatInf,
    /// Declared memory footprint bound in bytes.
    pub footprint: Nat,
    /// Callee-saved register indices preserved by this export.
    pub callee_saved: Seq<Nat>,
    /// PC-to-trap-site map covering all trap instructions reachable from this export.
    pub trap_map: Tree<Nat, ImageTrapSite>,
    /// Precondition predicate over Core arguments and initial trace.
    pub requires_pred: ghost fn(Seq<Val>, CoreTrace) -> Prop,
    /// Postcondition predicate over `(args, pre_trace, ret_vals, post_trace)`.
    pub ensures_pred: ghost fn(Seq<Val>, CoreTrace, Seq<Val>, CoreTrace) -> Prop,
    /// Core model computation indexed by `(world, args, pre_trace)`.
    pub model: ghost fn(ExeWorld, Seq<Val>, CoreTrace) -> CoreModelComp,
}

/// Check that `img` is a loadable user-space executable image.
#[kernel("Pcb.checkLoadableImage")]
pub ghost fn check_loadable_image(img: &Image) -> bool;

/// Per-target executable loader `load(img, slide, w)`.
#[kernel("Pcb.load")]
pub ghost fn load(img: &Image, slide: Slide, w: ExeWorld) -> Option<ExeState>;

/// Every `check_loadable_image`-validated image loads cleanly with 16-byte-aligned `sp`
/// in every world `w` keeping `ext` and at every `slide`.
#[kernel("Pcb.load_some_of_checkLoadable")]
pub law load_some_of_check_loadable(img: &Image, ext: &Contracts, w: ExeWorld, slide: Slide)
    requires check_loadable_image(img)
    requires w.keeps(ext)
    ensures exists s0: ExeState {
        load(img, slide, w) == Option::Some(s0)
            && s0.status == ExeStatus::Running
            && s0.trace.len() == 0
            && s0.sp % 16 == 0
            && w.stack_base <= s0.sp
            && s0.sp < s0.stack_base + s0.stack_len
    };

/// Parameterized/machine step driver (`run_exe`).
#[kernel("Pcb.MachineSem")]
pub ghost struct MachineSem {
    /// Single-step architectural state transition function.
    pub step: ghost fn(Image, ExeWorld, ExeState) -> ExeState,
}

/// Run loaded executable `img` from `s0` in `w` for `n` architectural steps.
#[kernel("Pcb.run_exe")]
pub ghost fn run_exe(m: MachineSem, img: &Image, s0: ExeState, w: ExeWorld, n: Nat) -> ExeState;

/// Top-level executable release statement:
/// in every world `w` keeping `ext` and at every load address `slide`, `load` succeeds and
/// every finished run satisfies `p` (with `Exhausted` excused only when
/// `stack_need(img, frames) > stack_size(img)`, and `Fault` never excused).
#[kernel("Pcb.exe_satisfies")]
pub ghost fn exe_satisfies(
    m: MachineSem,
    img: &Image,
    ext: &Contracts,
    frames: &FrameTable,
    p: ghost fn(ExeTrace, ExeOutcome) -> Prop,
) -> Prop;

/// C-ABI argument register placement predicate over `conv.arg_regs` (`Pcb.argsInRegs`).
#[kernel("Pcb.argsInRegs")]
pub ghost fn args_in_regs(arg_regs: Seq<Nat>, args: Seq<Val>, regs: Radix<Nat>) -> Prop;

/// C-ABI return register placement predicate over `conv.ret_regs` (`Pcb.retInRegs`).
#[kernel("Pcb.retInRegs")]
pub ghost fn ret_in_regs(ret_regs: Seq<Nat>, ret_vals: Seq<Val>, regs: Radix<Nat>) -> Prop;

/// Executable segment loaded into memory at `cseg.vaddr + slide_bytes` (`Pcb.rxSegmentLoaded`).
#[kernel("Pcb.rxSegmentLoaded")]
pub ghost fn rx_segment_loaded(mem: ByteMap, cseg: Segment, slide_bytes: Nat) -> Prop;

/// C-convention entry state predicate for an exported function `f` at
/// `cseg.vaddr + sym_off + slide_bytes` (`Pcb.CEntryOk`).
#[kernel("Pcb.CEntryOk")]
pub ghost fn c_entry_ok(
    conv: Conv,
    layouts: LayoutTable,
    num_tys: Nat,
    f: &ExportSpec,
    slide_bytes: Nat,
    cseg: Segment,
    sym_off: Nat,
    s0: ExeState,
    args: Seq<Val>,
) -> Prop;

/// C-convention normal return predicate for an exported function `f`
/// (`Pcb.CReturnOk`).
#[kernel("Pcb.CReturnOk")]
pub ghost fn c_return_ok(
    conv: Conv,
    f: &ExportSpec,
    s0: ExeState,
    s: ExeState,
    ret_vals: Seq<Val>,
) -> Prop;

/// Top-level exported C-ABI function certification statement.
#[kernel("Pcb.fn_certified")]
pub ghost fn fn_certified(
    m: MachineSem,
    conv: Conv,
    img: &Image,
    sym: SymId,
    layouts: LayoutTable,
    num_tys: Nat,
    ext: &Contracts,
    f: &ExportSpec,
) -> Prop;

/// Relates a Core value list `vals` to machine words `words` and byte memory `mem`
/// under `layouts` at `slide_bytes`.
#[kernel("Pcb.AbiBoundaryRepr")]
pub ghost fn abi_boundary_repr(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    vals: Seq<Val>,
    words: Seq<u64>,
    mem: ByteMap,
) -> Prop;

/// Event-level correspondence between one Core `TraceEvent` and one machine `WorldEvent`
/// (`Svc` syscall or `ExtCall` foreign call).
#[kernel("Pcb.event_corr")]
pub ghost fn event_corr(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    cev: TraceEvent,
    wev: WorldEvent,
) -> Prop;

/// Chronological event-by-event correspondence between Core's `CoreTrace` and the machine's
/// `ExeTrace`.
#[kernel("Pcb.trace_corr")]
pub ghost fn trace_corr(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    ct: CoreTrace,
    wt: ExeTrace,
) -> Prop;

/// Singleton `trace_corr` introduction from one `event_corr`.
#[kernel("Pcb.trace_corr_single")]
pub law trace_corr_single(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    cev: TraceEvent,
    wev: WorldEvent,
)
    requires event_corr(layouts, num_tys, slide_bytes, syscall_exts, cev, wev)
    ensures trace_corr(
        layouts,
        num_tys,
        slide_bytes,
        syscall_exts,
        Seq::singleton(cev),
        Seq::singleton(wev),
    );

/// Concatenation preservation of `trace_corr`.
#[kernel("Pcb.trace_corr_append")]
pub law trace_corr_append(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    ct1: CoreTrace,
    ct2: CoreTrace,
    wt1: ExeTrace,
    wt2: ExeTrace,
)
    requires trace_corr(layouts, num_tys, slide_bytes, syscall_exts, ct1, wt1)
    requires trace_corr(layouts, num_tys, slide_bytes, syscall_exts, ct2, wt2)
    ensures trace_corr(
        layouts,
        num_tys,
        slide_bytes,
        syscall_exts,
        ct1 ++ ct2,
        wt1 ++ wt2,
    );

/// Corresponding Core and machine traces have equal lengths.
#[kernel("Pcb.trace_corr_length")]
pub law trace_corr_length(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    ct: CoreTrace,
    wt: ExeTrace,
)
    requires trace_corr(layouts, num_tys, slide_bytes, syscall_exts, ct, wt)
    ensures ct.len() == wt.len();

/// Transport any Core-trace release law `q` across `trace_corr` to the machine-trace
/// boolean predicate `p`.
#[kernel("Pcb.trace_corr_transport")]
pub law trace_corr_transport(
    layouts: LayoutTable,
    num_tys: Nat,
    slide_bytes: Nat,
    syscall_exts: Tree<ExternId, u64>,
    q: ghost fn(CoreTrace, ExeOutcome) -> Prop,
    p: ghost fn(ExeTrace, ExeOutcome) -> bool,
    ct: CoreTrace,
    wt: ExeTrace,
    out: ExeOutcome,
)
    requires forall ct0: CoreTrace, wt0: ExeTrace, out0: ExeOutcome {
        trace_corr(layouts, num_tys, slide_bytes, syscall_exts, ct0, wt0) && q(ct0, out0)
            ==> p(wt0, out0)
    }
    requires trace_corr(layouts, num_tys, slide_bytes, syscall_exts, ct, wt)
    requires q(ct, out)
    ensures p(wt, out);

/// Structural test whether register `r` is protected (`r == conv.sp_reg` or
/// `r` in `conv.callee_saved`).
#[kernel("Pcb.isProtectedShimReg")]
pub ghost fn is_protected_shim_reg(conv: Conv, r: Nat) -> bool;

/// Kernel-evaluated RTL checker for a Linux syscall shim:
/// checks zero memory stores or control-flow transfers, no writes to protected registers,
/// `sysno` loaded into `conv.syscall_num_reg`, exactly one `RtlOp::Svc`, and clean `RtlOp::Ret`.
#[kernel("Pcb.checkShimRtl")]
pub ghost fn check_shim_rtl(conv: Conv, reg_tier: Nat, sysno: Nat, rtl: Rtl) -> bool;

/// Response of the host OS kernel to one `svc` instruction: `(ret_word, post_mem)`.
#[kernel("Pcb.SvcResponder")]
pub ghost type SvcResponder = ghost fn(u64, Seq<u64>, ByteMap) -> (u64, ByteMap);

/// Operational RTL execution of a syscall shim.
#[kernel("Pcb.execShimRtl")]
pub ghost fn exec_shim_rtl(
    conv: Conv,
    reg_tier: Nat,
    on_svc: SvcResponder,
    regs: Radix<Nat>,
    mem: ByteMap,
    acc: ExeTrace,
    rtl: Rtl,
) -> Option<(Radix<Nat>, ByteMap, ExeTrace)>;

/// Operational soundness theorem for certified Linux syscall shims:
/// every shim passing `check_shim_rtl` executes to completion with exactly one `Svc` event
/// for `sysno`, preserves `sp` and all callee-saved registers, and respects any memory footprint.
#[kernel("Pcb.shim_sound")]
pub law shim_sound(
    conv: Conv,
    reg_tier: Nat,
    sysno: Nat,
    rtl: Rtl,
    on_svc: SvcResponder,
    regs: Radix<Nat>,
    mem: ByteMap,
)
    requires Radix::bounded_tier(reg_tier, regs)
    requires check_shim_rtl(conv, reg_tier, sysno, rtl)
    ensures exists regs_post: Radix<Nat>, mem_post: ByteMap, arg_words: Seq<u64>, ret_word: u64 {
        exec_shim_rtl(conv, reg_tier, on_svc, regs, mem, Seq::empty(), rtl)
            == Option::Some((
                regs_post,
                mem_post,
                Seq::singleton(WorldEvent::Svc(
                    word_view_u64(sysno),
                    arg_words,
                    ret_word,
                    mem,
                    mem_post,
                )),
            ))
            && (ret_word, mem_post) == on_svc(word_view_u64(sysno), arg_words, mem)
            && regs_post.get(conv.sp_reg) == regs.get(conv.sp_reg)
            && (forall cs: Nat {
                conv.callee_saved.contains(cs) ==> regs_post.get(cs) == regs.get(cs)
            })
            && (forall footprint_pred: ghost fn(Nat) -> bool {
                (forall a: Nat {
                    footprint_pred(a) == false
                        ==> on_svc(word_view_u64(sysno), arg_words, mem).1.get(a) == mem.get(a)
                }) ==> (forall a: Nat {
                    footprint_pred(a) == false ==> mem_post.get(a) == mem.get(a)
                })
            })
    };

/// Map `main`'s Core return value (`()` -> `0`, `u8` -> `code`) to its process exit status.
#[kernel("Pcb.valToMainExitCode")]
pub ghost fn val_to_main_exit_code(vals: Seq<Val>) -> Option<u8>;

/// Architectural contract of `std::os::rt::_start` (`#[ffi("_start")]`,
/// `Pcb.StartRoutineSpec`): Linux `RLIMIT_STACK` pre-check with
/// exit code `125`, static handler setup, C-convention call to `main`, and exit status forwarding.
#[kernel("Pcb.StartRoutineSpec")]
pub ghost fn start_routine_spec(
    m: MachineSem,
    conv: Conv,
    img: &Image,
    layouts: LayoutTable,
    num_tys: Nat,
    main_sym: SymId,
    main_export: &ExportSpec,
) -> Prop;

/// Certified `_start` entry and exit handoff theorem:
/// combines `check_loadable_image`, `start_routine_spec`, and `fn_certified` for `main`.
#[kernel("Pcb.start_entry")]
pub law start_entry(
    m: MachineSem,
    conv: Conv,
    img: &Image,
    ext: &Contracts,
    main_sym: SymId,
    main_export: &ExportSpec,
)
    requires check_loadable_image(img)
    requires start_routine_spec(m, conv, img, ext.layouts, ext.num_tys, main_sym, main_export)
    requires (main_export.requires_pred)(Seq::empty(), Seq::empty())
    requires fn_certified(m, conv, img, main_sym, ext.layouts, ext.num_tys, ext, main_export)
    ensures forall w: ExeWorld, slide: Slide {
        w.keeps(ext) ==> exists s0: ExeState {
            load(img, slide, w) == Option::Some(s0)
                && s0.sp % 16 == 0
                && forall n: Nat {
                    match run_exe(m, img, s0, w, n).status {
                        ExeStatus::Running => true,
                        ExeStatus::Exhausted => nat_inf_gt(main_export.frame_need, stack_size(img)),
                        ExeStatus::Fault => false,
                        ExeStatus::Returned => false,
                        ExeStatus::Exited(code) =>
                            (img.os == ObjOs::Linux
                                && w.rlimit_stack < img.requested_stack
                                && code == LINUX_RLIMIT_SHORTFALL_EXIT_CODE
                                && run_exe(m, img, s0, w, n).trace.len() == 0)
                            || exists ret_vals: Seq<Val>, ct: CoreTrace, k: Nat {
                                val_to_main_exit_code(ret_vals) == Option::Some(code)
                                    && (main_export.model)(w, Seq::empty(), Seq::empty())(k)
                                        == Option::Some(Outcome::Ok((ret_vals, ct)))
                                    && (main_export.ensures_pred)(
                                        Seq::empty(),
                                        Seq::empty(),
                                        ret_vals,
                                        ct,
                                    )
                            },
                        ExeStatus::Trapped(pc, imm16, x0) =>
                            exists tc: TrapCode, k: Nat {
                                resolve_image_trap_site(
                                    main_export.trap_map,
                                    slide.byte_offset(img),
                                    pc,
                                    imm16,
                                    x0,
                                ) == Option::Some(tc)
                                    && (main_export.model)(w, Seq::empty(), Seq::empty())(k)
                                        == Option::Some(Outcome::Trap(tc))
                            },
                    }
                }
        }
    };

/// Arbitrary-length compositional refinement chain across `Composes` intermediate dialects.
#[kernel("Pcb.PassChain")]
pub ghost struct PassChain<A: DialectBoundary, B: DialectBoundary> {
    /// Function machine-interface table shared across every step of the chain.
    pub ifaces: Tree<FunId, MachIface>,
    /// Source program at the head of the chain.
    pub src: Prog<A>,
    /// Target program at the tail of the chain.
    pub tgt: Prog<B>,
}

/// Construct a one-step `PassChain` directly from `refines_bwd(p, q, &iface_rel_prog(ifaces))`.
#[kernel("Pcb.PassChain.single")]
pub ghost fn pass_chain_single<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
    p: &Prog<A>,
    q: &Prog<B>,
) -> PassChain<A, B>
    requires refines_bwd(p, q, &iface_rel_prog::<A, B>(ifaces));

/// Construct a one-step `PassChain` from any custom relation `r` implying `iface_rel_prog(ifaces)`.
#[kernel("Pcb.PassChain.ofImplies")]
pub ghost fn pass_chain_of_implies<A: DialectBoundary, B: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
    p: &Prog<A>,
    q: &Prog<B>,
    r: &Rel<A, B>,
) -> PassChain<A, B>
    requires r.implies(&iface_rel_prog::<A, B>(ifaces))
    requires refines_bwd(p, q, r);

/// Prepend one certified pass `A -> M` onto a `PassChain<M, B>` across any `M: Composes`
/// intermediate dialect.
#[kernel("Pcb.PassChain.step")]
pub ghost fn pass_chain_step<
    A: DialectBoundary,
    M: DialectBoundary + Composes,
    B: DialectBoundary,
>(
    ifaces: &Tree<FunId, MachIface>,
    p: &Prog<A>,
    mid: &Prog<M>,
    q: &Prog<B>,
    rest: &PassChain<M, B>,
) -> PassChain<A, B>
    requires refines_bwd(p, mid, &iface_rel_prog::<A, M>(ifaces))
    requires iface_rel_prog::<M, B>(ifaces).init_req(mid)
    requires rest.ifaces == *ifaces && rest.src == *mid && rest.tgt == *q;

/// Composes an arbitrary-length `PassChain` across `Composes` intermediate dialects into a
/// single `refines_bwd(&chain.src, &chain.tgt, &iface_rel_prog(&chain.ifaces))`.
#[kernel("Pcb.PassChain.sound")]
pub law pass_chain_sound<A: DialectBoundary, B: DialectBoundary>(chain: &PassChain<A, B>)
    ensures refines_bwd(&chain.src, &chain.tgt, &iface_rel_prog::<A, B>(&chain.ifaces));

/// Append `layout_check_prog` (`I::Phys -> BytesD<I>`) onto any `Composes` pass chain
/// from source dialect `A` to `I::Phys`.
#[kernel("Pcb.PassChain.appendLayout")]
pub ghost fn pass_chain_append_layout<I: Isa, A: DialectBoundary>(
    ifaces: &Tree<FunId, MachIface>,
    p: &Prog<A>,
    p_phys: &Prog<I::Phys>,
    img: &Image,
    witnesses: &Tree<FunId, LayoutWitness>,
    chain_to_phys: &PassChain<A, I::Phys>,
) -> PassChain<A, BytesD<I>>
where
    I::Phys: Composes,
    requires phys_boundary_coherent::<I>()
    requires chain_to_phys.ifaces == *ifaces
        && chain_to_phys.src == *p
        && chain_to_phys.tgt == *p_phys
    requires layout_check_prog::<I>(p_phys, img, ifaces, witnesses)
    requires iface_rel_prog::<I::Phys, BytesD<I>>(ifaces).init_req(p_phys)
    requires forall f: FunId, fp: Fun<I::Phys>, fi: MachIface {
        p_phys.funs.get(f) == Option::Some(fp) && ifaces.get(f) == Option::Some(fi)
            ==> I::Phys::spec_matches_iface(&fp, &fi)
                && BytesD::<I>::spec_matches_iface(
                    &Fun {
                        arity: fp.arity,
                        entry: fp.entry,
                        blocks: Tree::Leaf,
                        sites: fp.sites,
                        spec: fp.spec,
                    },
                    &fi,
                )
    };

/// Architectural bridge from a linked, relocated `BytesD<I>` program in `img` (after
/// `link_check` and `data_check`) to machine steps `run_exe(m, img)` for exported `fid`
/// (`Pcb.BytesMachineBridge`).
#[kernel("Pcb.BytesMachineBridge")]
pub ghost fn bytes_machine_bridge<I: Isa>(
    m: MachineSem,
    img: &Image,
    ext: &Contracts,
    syscall_exts: Tree<ExternId, u64>,
    witnesses: &Tree<FunId, LayoutWitness>,
    ifaces: &Tree<FunId, MachIface>,
    p_phys: ghost fn(ExeWorld) -> Prog<I::Phys>,
    fid: FunId,
    sym: SymId,
    f_spec: &ExportSpec,
) -> Prop;

/// Top-level exported function certification theorem:
/// delivers `fn_certified` for an exported function `sym` (`f_spec.fid`) in `img` from
/// `link_check`, `data_check`, `core_eq_model`, a `Composes`-generic `PassChain`, and
/// `bytes_machine_bridge`.
#[kernel("Pcb.top_fn")]
pub law top_fn<I: Isa, X: Exts, Wo: Oracle>(
    m: MachineSem,
    img: &Image,
    fixup_map: Radix<Fixup>,
    relocs: Seq<TaggedReloc>,
    obj_slices: Tree<FunId, ByteMap>,
    placements: Seq<FunPlacement>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    consts: Seq<ConstEntry>,
    ext: &Contracts,
    syscall_exts: Tree<ExternId, u64>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
    p_core_w: ghost fn(ExeWorld) -> Prog<CoreD<Wo, X>>,
    p_phys: ghost fn(ExeWorld) -> Prog<I::Phys>,
    sym: SymId,
    f_spec: &ExportSpec,
)
    requires link_check(img, fixup_map, relocs, obj_slices, placements)
    requires data_check(*img, fixup_map, ext.layouts, ext.num_tys, ro_addrs, fn_addrs, consts)
    requires exists i: Nat {
        i < placements.len()
            && placements.index_at(i).fid == f_spec.fid
            && placements.index_at(i).sym_id == sym
    }
    requires forall w: ExeWorld {
        w.keeps(ext) ==> core_eq_model(
            &p_core_w(w),
            f_spec.fid,
            |args: Seq<Val>, tr: CoreTrace| (f_spec.model)(w, args, tr),
            f_spec.ensures_pred,
        )
    }
    requires forall w: ExeWorld, fd: Fun<CoreD<Wo, X>> {
        w.keeps(ext) && p_core_w(w).funs.get(f_spec.fid) == Option::Some(fd)
            ==> fd.arity == f_spec.param_tys.len()
    }
    requires forall w: ExeWorld, args: Seq<Val> {
        w.keeps(ext)
            && args.len() == f_spec.param_tys.len()
            && (f_spec.requires_pred)(args, Seq::empty())
            ==> prog_req(&p_core_w(w), f_spec.fid, args, Seq::empty())
    }
    requires forall w: ExeWorld {
        w.keeps(ext) ==> exists chain: PassChain<CoreD<Wo, X>, BytesD<I>> {
            chain.ifaces == *ifaces
                && chain.src == p_core_w(w)
                && chain.tgt == bytes_prog::<I>(&p_phys(w), img, witnesses)
        }
    }
    requires bytes_machine_bridge::<I>(
        m,
        img,
        ext,
        syscall_exts,
        witnesses,
        ifaces,
        p_phys,
        f_spec.fid,
        sym,
        f_spec,
    )
    ensures fn_certified(m, I::conv(), img, sym, ext.layouts, ext.num_tys, ext, f_spec);

/// End-to-end executable release theorem:
/// delivers `exe_satisfies(m, img, ext, frames, p)`, generic over any `Composes` pass chain,
/// combining `check_loadable_image`, `link_check`, `data_check`, `start_routine_spec`,
/// `core_eq_model`, `bytes_machine_bridge`, and `trace_corr` transport.
#[kernel("Pcb.top_exe")]
pub law top_exe<I: Isa, X: Exts, Wo: Oracle>(
    m: MachineSem,
    img: &Image,
    fixup_map: Radix<Fixup>,
    relocs: Seq<TaggedReloc>,
    obj_slices: Tree<FunId, ByteMap>,
    placements: Seq<FunPlacement>,
    ro_addrs: Tree<Nat, (Nat, Nat)>,
    fn_addrs: Tree<FunId, (Nat, Nat)>,
    consts: Seq<ConstEntry>,
    ext: &Contracts,
    frames: &FrameTable,
    syscall_exts: Tree<ExternId, u64>,
    ifaces: &Tree<FunId, MachIface>,
    witnesses: &Tree<FunId, LayoutWitness>,
    p_core_w: ghost fn(ExeWorld) -> Prog<CoreD<Wo, X>>,
    p_phys: ghost fn(ExeWorld) -> Prog<I::Phys>,
    main_sym: SymId,
    main_spec: &ExportSpec,
    p: ghost fn(ExeTrace, ExeOutcome) -> Prop,
)
    requires check_loadable_image(img)
    requires link_check(img, fixup_map, relocs, obj_slices, placements)
    requires data_check(*img, fixup_map, ext.layouts, ext.num_tys, ro_addrs, fn_addrs, consts)
    requires exists i: Nat {
        i < placements.len()
            && placements.index_at(i).fid == main_spec.fid
            && placements.index_at(i).sym_id == main_sym
    }
    requires (main_spec.requires_pred)(Seq::empty(), Seq::empty())
    requires start_routine_spec(m, I::conv(), img, ext.layouts, ext.num_tys, main_sym, main_spec)
    requires forall w: ExeWorld {
        w.keeps(ext) && nat_inf_gt(main_spec.frame_need, stack_size(img))
            ==> nat_inf_gt(stack_need(img, frames), stack_size(img))
    }
    requires forall w: ExeWorld {
        w.keeps(ext) ==> core_eq_model(
            &p_core_w(w),
            main_spec.fid,
            |args: Seq<Val>, tr: CoreTrace| (main_spec.model)(w, args, tr),
            main_spec.ensures_pred,
        )
    }
    requires forall w: ExeWorld, fd: Fun<CoreD<Wo, X>> {
        w.keeps(ext) && p_core_w(w).funs.get(main_spec.fid) == Option::Some(fd)
            ==> fd.arity == main_spec.param_tys.len()
    }
    requires forall w: ExeWorld, args: Seq<Val> {
        w.keeps(ext)
            && args.len() == main_spec.param_tys.len()
            && (main_spec.requires_pred)(args, Seq::empty())
            ==> prog_req(&p_core_w(w), main_spec.fid, args, Seq::empty())
    }
    requires forall w: ExeWorld {
        w.keeps(ext) ==> exists chain: PassChain<CoreD<Wo, X>, BytesD<I>> {
            chain.ifaces == *ifaces
                && chain.src == p_core_w(w)
                && chain.tgt == bytes_prog::<I>(&p_phys(w), img, witnesses)
        }
    }
    requires bytes_machine_bridge::<I>(
        m,
        img,
        ext,
        syscall_exts,
        witnesses,
        ifaces,
        p_phys,
        main_spec.fid,
        main_sym,
        main_spec,
    )
    requires img.os == ObjOs::Linux
        ==> p(Seq::empty(), ExeOutcome::Exit(LINUX_RLIMIT_SHORTFALL_EXIT_CODE))
    requires forall w: ExeWorld, slide: Slide, ret_vals: Seq<Val>, code: u8,
        ct: CoreTrace, wt: ExeTrace, k: Nat {
        w.keeps(ext)
            && val_to_main_exit_code(ret_vals) == Option::Some(code)
            && (main_spec.model)(w, Seq::empty(), Seq::empty())(k)
                == Option::Some(Outcome::Ok((ret_vals, ct)))
            && (main_spec.ensures_pred)(Seq::empty(), Seq::empty(), ret_vals, ct)
            && trace_corr(ext.layouts, ext.num_tys, slide.byte_offset(img), syscall_exts, ct, wt)
            ==> p(wt, ExeOutcome::Exit(code))
    }
    requires forall w: ExeWorld, slide: Slide, pc: u64, imm16: u16, x0: u64,
        tc: TrapCode, ct: CoreTrace, wt: ExeTrace, k: Nat {
        w.keeps(ext)
            && resolve_image_trap_site(
                main_spec.trap_map,
                slide.byte_offset(img),
                pc,
                imm16,
                x0,
            ) == Option::Some(tc)
            && (main_spec.model)(w, Seq::empty(), Seq::empty())(k)
                == Option::Some(Outcome::Trap(tc))
            && trace_corr(ext.layouts, ext.num_tys, slide.byte_offset(img), syscall_exts, ct, wt)
            ==> p(wt, ExeOutcome::Trap(pc, imm16, x0))
    }
    ensures exe_satisfies(m, img, ext, frames, p);

/// Closed enumeration of Tactile obligation kinds.
#[kernel("Pcb.ObKind")]
pub ghost enum ObKind {
    /// Checked arithmetic overflow/underflow obligation.
    Overflow,
    /// Checked division/remainder non-zero divisor obligation.
    DivZero,
    /// Checked bit-shift count range obligation.
    ShiftRange,
    /// Checked slice/array index bounds obligation.
    Bounds,
    /// Checked integer narrowing range obligation.
    Narrow,
    /// Non-negativity obligation for `Int -> Nat` conversion.
    NatNonNeg,
    /// Call-site `requires` precondition obligation.
    Requires,
    /// Function return `ensures` postcondition obligation.
    Ensures,
    /// Control-abort `exits` obligation.
    Exits,
    /// `ok_if` success condition obligation.
    OkIf,
    /// Loop or handler `invariant` preservation/entry obligation.
    Invariant,
    /// Loop or recursion `decreases` termination measure obligation.
    Decreases,
    /// Explicit `assert` obligation.
    Assert,
    /// `unreachable()` dead-branch obligation.
    Unreachable,
    /// Specification well-formedness obligation.
    SpecWf,
    /// Comptime literal evaluation obligation.
    ComptimeLit,
    /// Struct `invariant` packing obligation at module boundaries.
    StructInv,
}

impl ObKind {
    /// Whether an `ObKind` belongs to `ObsPost` (`Ensures`, `Exits`, `OkIf`) rather than
    /// `ObsSafe`.
    #[kernel("Pcb.ObKind.isPost")]
    pub fn is_post(self) -> bool;
}

/// Positional-ordinal-free obligation label `<scope>.<kind>[(<anchor>)]`.
#[kernel("Pcb.ObLabel")]
pub ghost struct ObLabel {
    /// Enclosing module/item/loop scope path.
    pub scope: Seq<Name>,
    /// Semantic obligation kind.
    pub kind: ObKind,
    /// Optional explicit clause label (`requires name:`, `invariant name:`, etc.).
    pub clause_name: Option<Name>,
    /// Source-anchor text identifying the expression site without positional `#k` ordinals.
    pub anchor: str,
}

/// Build an implication chain `H_1 ==> H_2 ==> ... ==> concl` by structural recursion over `hyps`.
#[kernel("Pcb.impliesChain")]
pub ghost fn implies_chain(hyps: Seq<Prop>, concl: Prop) -> Prop;

/// Ghost statement constructed by `door::goal_for_law` for a `law` item with `requires`
/// hypotheses `req_hyps` and `ensures` conclusion `concl`.
#[kernel("Pcb.goal_for_law_stmt")]
pub ghost fn goal_for_law_stmt(req_hyps: Seq<Prop>, concl: Prop) -> Prop;

/// Core-clause variant of `goal_for_law_stmt` over `eval_pre_clauses`.
#[kernel("Pcb.goal_for_core_law_stmt")]
pub ghost fn goal_for_core_law_stmt(
    pre: Seq<Clause>,
    concl: Prop,
    args: Seq<Val>,
    tr: CoreTrace,
) -> Prop;

/// Abstract closed-callee variant of `goal_for_law_stmt`:
/// elaborates a law outside `f`'s `open` scope over every model `m: M` satisfying
/// `contract_pred`, so closed body edits never invalidate the law's read set.
#[kernel("Pcb.goal_for_abstract_law_stmt")]
pub ghost fn goal_for_abstract_law_stmt<M>(
    contract_pred: ghost fn(M) -> Prop,
    law_body: ghost fn(M) -> Prop,
) -> Prop;

/// Instantiate an abstract law proved over `goal_for_abstract_law_stmt` with `f`'s model.
#[kernel("Pcb.instantiate_abstract_law")]
pub law instantiate_abstract_law<M>(
    contract_pred: ghost fn(M) -> Prop,
    law_body: ghost fn(M) -> Prop,
    m: M,
)
    requires goal_for_abstract_law_stmt(contract_pred, law_body)
    requires contract_pred(m)
    ensures law_body(m);

/// Ghost statement constructed by `door::goal_for_obligation(env, f, label)`:
/// states `target` under the dominator-prefix and
/// cone-sliced hypothesis chain `dom_ctx`.
#[kernel("Pcb.goal_for_obligation_stmt")]
pub ghost fn goal_for_obligation_stmt(
    f: FunId,
    label: ObLabel,
    dom_ctx: Seq<Prop>,
    target: Prop,
) -> Prop;

/// One obligation record inside a function's two-part `Obs` bundle.
#[kernel("Pcb.ObEntry")]
pub ghost struct ObEntry {
    /// Obligation label identifying the site and kind.
    pub label: ObLabel,
    /// Dominator-prefix and cone-sliced hypothesis chain for this site.
    pub dom_ctx: Seq<Prop>,
    /// Target proposition to prove under `dom_ctx`.
    pub target: Prop,
}

/// Conjunction of all `ObsSafe` (`!label.kind.is_post()`) obligation statements of `f`.
#[kernel("Pcb.obsSafeProp")]
pub ghost fn obs_safe_prop(f: FunId, entries: Seq<ObEntry>) -> Prop;

/// Conjunction of all `ObsPost` (`label.kind.is_post()`) obligation statements of `f`.
#[kernel("Pcb.obsPostProp")]
pub ghost fn obs_post_prop(f: FunId, entries: Seq<ObEntry>) -> Prop;

/// Two-part `Obs` bundle carrier for function `f`.
#[kernel("Pcb.FunObsBundle")]
pub ghost fn fun_obs_bundle(f: FunId, entries: Seq<ObEntry>) -> Prop;

/// Assemble `ObsSafe` alone (sufficient for `core_eq_safe` and `no_trap_of_core_eq`
/// even while `ObsPost` obligations remain open).
#[kernel("Pcb.mk_obs_safe_of_goals")]
pub law mk_obs_safe_of_goals(f: FunId, entries: Seq<ObEntry>)
    requires forall i: Nat {
        i < entries.len() && entries.index_at(i).label.kind.is_post() == false
            ==> goal_for_obligation_stmt(
                f,
                entries.index_at(i).label,
                entries.index_at(i).dom_ctx,
                entries.index_at(i).target,
            )
    }
    ensures exists _safe: ObsSafe<Proof[obs_safe_prop(f, entries)]> {
        obs_safe_prop(f, entries)
    };

/// Assemble `ObsPost` from proved postcondition, exit, and `ok_if` obligation goals.
#[kernel("Pcb.mk_obs_post_of_goals")]
pub law mk_obs_post_of_goals(f: FunId, entries: Seq<ObEntry>)
    requires forall i: Nat {
        i < entries.len() && entries.index_at(i).label.kind.is_post()
            ==> goal_for_obligation_stmt(
                f,
                entries.index_at(i).label,
                entries.index_at(i).dom_ctx,
                entries.index_at(i).target,
            )
    }
    ensures exists _post: ObsPost<Proof[obs_post_prop(f, entries)]> {
        obs_post_prop(f, entries)
    };

/// Assemble the full two-part `fun_obs_bundle` from `ObsSafe` and `ObsPost`.
#[kernel("Pcb.mk_fun_obs_bundle")]
pub law mk_fun_obs_bundle(
    f: FunId,
    entries: Seq<ObEntry>,
    h_safe: ObsSafe<Proof[obs_safe_prop(f, entries)]>,
    h_post: ObsPost<Proof[obs_post_prop(f, entries)]>,
)
    ensures fun_obs_bundle(f, entries);

/// Extract any individual `ObsSafe` obligation's proof from a proved `ObsSafe` bundle.
#[kernel("Pcb.extract_safe_obligation")]
pub law extract_safe_obligation(
    f: FunId,
    entries: Seq<ObEntry>,
    i: Nat,
    h_safe: ObsSafe<Proof[obs_safe_prop(f, entries)]>,
)
    requires i < entries.len()
    requires entries.index_at(i).label.kind.is_post() == false
    ensures goal_for_obligation_stmt(
        f,
        entries.index_at(i).label,
        entries.index_at(i).dom_ctx,
        entries.index_at(i).target,
    );

// ---- Normative L0 `tcb::spec::top` Projection & Equivalence Bridges ---------------------------------

/// Projects `pcb::top::Slide` onto normative L0 `tcb::spec::top::Slide`.
pub open(pub) ghost fn to_tcb_slide(s: Slide, img: &Image) -> TcbSlide {
    TcbSlide(s.byte_offset(img))
}

/// Projects `pcb::top::ExeOutcome` onto normative L0 `tcb::spec::top::ExeOutcome`.
pub open(pub) ghost fn to_tcb_outcome(o: ExeOutcome) -> TcbExeOutcome {
    match o {
        ExeOutcome::Exit(code) => TcbExeOutcome::Exit(u8::truncate(code)),
        ExeOutcome::Trap(pc, imm, x0) => TcbExeOutcome::Trap(word(pc), u16::truncate(imm), word(x0)),
    }
}

/// Equivalence bridge linking `pcb::top::exe_satisfies` (used by `door` and `pcb::lean::Top`)
/// to normative L0 `tcb::spec::top::exe_satisfies` under compatible image/contract/frame projections.
pub open(pub) ghost fn pcb_tcb_exe_bridge(
    pcb_img: &Image,
    tcb_img: TcbImage,
    pcb_ext: &Contracts,
    tcb_ext: TcbContracts,
    pcb_frames: &FrameTable,
    tcb_frames: TcbFrameTable,
    sem: MachineSem,
    pcb_p: ghost fn(ExeTrace, ExeOutcome) -> Prop,
    tcb_p: ghost fn(tcb::spec::top::ExeTrace, TcbExeOutcome) -> bool,
) -> Prop {
    exe_satisfies(sem, pcb_img, pcb_ext, pcb_frames, pcb_p)
        ==> tcb_exe_satisfies(tcb_img, tcb_ext, tcb_frames, tcb_p)
}

/// Equivalence bridge linking `pcb::top::fn_certified` to normative L0 `tcb::spec::top::fn_certified`.
pub open(pub) ghost fn pcb_tcb_fn_bridge(
    pcb_img: &Image,
    tcb_img: TcbImage,
    pcb_sym: SymId,
    tcb_sym: tcb::spec::obj::image::SymId,
    pcb_layouts: LayoutTable,
    tcb_layouts: TcbLayoutTable,
    pcb_num_tys: Nat,
    pcb_ext: &Contracts,
    pcb_spec: &ExportSpec,
    tcb_spec: TcbExportSpec,
    sem: MachineSem,
    conv: Conv,
) -> Prop {
    fn_certified(sem, conv, pcb_img, pcb_sym, pcb_layouts, pcb_num_tys, pcb_ext, pcb_spec)
        ==> tcb_fn_certified(tcb_img, tcb_sym, tcb_layouts, tcb_spec)
}

/// Extract any individual `ObsPost` obligation's proof from a proved `ObsPost` bundle.
#[kernel("Pcb.extract_post_obligation")]
pub law extract_post_obligation(
    f: FunId,
    entries: Seq<ObEntry>,
    i: Nat,
    h_post: ObsPost<Proof[obs_post_prop(f, entries)]>,
)
    requires i < entries.len()
    requires entries.index_at(i).label.kind.is_post()
    ensures goal_for_obligation_stmt(
        f,
        entries.index_at(i).label,
        entries.index_at(i).dom_ctx,
        entries.index_at(i).target,
    );
