//! Ghost machine/image primitives, `Isa` decode-and-compare trait, and `BytesD` dialect
//! (`pcb::layout::isa`).
//!
//! Binds the Lean kernel definitions from `pcb/lean/Layout.lean`:
//! `SymId`, `ObjArch`, `ObjOs`, `SegPerm`, `ByteMap` (`Bytes` / `Words` / `Chunks16`),
//! little-endian readers (`read_le32` + `read_le32_eq_bytes`), `Segment`, `Fixup`, `Symbol`,
//! `Image`, `Conv`, `RtlOp`, `Rtl`, `TrapSiteEntry`, `LayoutWitness`, `Isa` (backed in Lean by
//! the proof-free `Pcb.IsaData` split plus `#[kernel("Pcb.layout_sound")] law layout_sound`),
//! `BytesOp`, `BytesD`, and `phys_boundary_coherent`.
//!
//! 100% ghost-only: zero executable items.

use crate::blk::sem::{Out, run_fun};
use crate::blk::syntax::{Callee, Edge, ExternId, Fun, Opnd, Prog, Term};
use crate::check::{Composes, DialectBoundary, MachIface, iface_rel};
use crate::corelang::trace::CoreTrace;
use crate::corelang::val::{Bin, Val, W};
use crate::dialect::{Dialect, DialectReq, FunId, Step, TrapKind};
use crate::layout::layout::{bytes_fun, layout_check};
use crate::radix::Radix;
use crate::refine::fun_refines_upto;
use crate::sim::rule::SymEnv;
use crate::spec::{Name, eval_pre_clauses};
use crate::tree::{KeyOrd, Tree};
use lang::ghost_num::{Int, Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use tcb::spec::machine::rtl::Rtl as TcbRtl;
use tcb::spec::machine::state::Conv as TcbConv;
use tcb::spec::obj::image::{
    Fixup as TcbFixup, Image as TcbImage, ObjArch as TcbObjArch, ObjOs as TcbObjOs,
    SegPerm as TcbSegPerm, Segment as TcbSegment, SymId as TcbSymId, Symbol as TcbSymbol,
};

/// Index into an object or image symbol table.
#[kernel("Pcb.SymId")]
pub ghost struct SymId {
    /// Zero-based symbol-table index.
    pub raw: u32,
}

impl SymId {
    /// Decidable equality on `SymId`.
    #[kernel("Pcb.SymId.beq")]
    pub fn beq(a: SymId, b: SymId) -> bool;

    /// Strict total order on `SymId`.
    #[kernel("Pcb.SymId.lt")]
    pub fn lt(a: SymId, b: SymId) -> bool;
}

/// Reflection of `SymId::beq` to propositional equality.
#[kernel("Pcb.SymId.eq_of_beq")]
pub law sym_id_eq_of_beq(a: SymId, b: SymId)
    requires SymId::beq(a, b)
    ensures a == b;

impl KeyOrd for SymId {
    #[kernel("Pcb.SymId.beq")]
    fn eq(a: SymId, b: SymId) -> bool;

    #[kernel("Pcb.SymId.lt")]
    fn lt(a: SymId, b: SymId) -> bool;
}

/// Supported Tactile target architectures (`tcb/spec/obj/image.tl`).
#[kernel("Pcb.ObjArch")]
pub ghost enum ObjArch {
    /// 64-bit ARM (AArch64 / arm64).
    Aarch64,
    /// 64-bit x86 (x86-64 / AMD64).
    X86_64,
}

impl ObjArch {
    /// Decidable equality on `ObjArch`.
    #[kernel("Pcb.ObjArch.beq")]
    pub fn beq(a: ObjArch, b: ObjArch) -> bool;
}

/// Reflection of `ObjArch::beq` to propositional equality.
#[kernel("Pcb.ObjArch.eq_of_beq")]
pub law obj_arch_eq_of_beq(a: ObjArch, b: ObjArch)
    requires ObjArch::beq(a, b)
    ensures a == b;

/// Supported Tactile target operating systems (`tcb/spec/obj/image.tl`).
#[kernel("Pcb.ObjOs")]
pub ghost enum ObjOs {
    /// Apple macOS (Mach-O 64-bit).
    Macos,
    /// Linux (static ELF `ET_EXEC`).
    Linux,
}

impl ObjOs {
    /// Decidable equality on `ObjOs`.
    #[kernel("Pcb.ObjOs.beq")]
    pub fn beq(a: ObjOs, b: ObjOs) -> bool;
}

/// Reflection of `ObjOs::beq` to propositional equality.
#[kernel("Pcb.ObjOs.eq_of_beq")]
pub law obj_os_eq_of_beq(a: ObjOs, b: ObjOs)
    requires ObjOs::beq(a, b)
    ensures a == b;

/// Loadable segment permissions (`W xor X` enforced: `R`, `RX`, `RW`; never `RWX`).
#[kernel("Pcb.SegPerm")]
pub ghost enum SegPerm {
    /// Read-only data segment.
    R,
    /// Read-execute code segment.
    RX,
    /// Read-write data segment.
    RW,
}

impl SegPerm {
    /// Decidable equality on `SegPerm`.
    #[kernel("Pcb.SegPerm.beq")]
    pub fn beq(a: SegPerm, b: SegPerm) -> bool;

    /// Whether the segment is readable (`true` for all valid `SegPerm`s).
    #[kernel("Pcb.SegPerm.isReadable")]
    pub fn is_readable(self) -> bool;

    /// Whether the segment is executable (`RX` only).
    #[kernel("Pcb.SegPerm.isExecutable")]
    pub fn is_executable(self) -> bool;

    /// Whether the segment is writable (`RW` only).
    #[kernel("Pcb.SegPerm.isWritable")]
    pub fn is_writable(self) -> bool;
}

/// Reflection of `SegPerm::beq` to propositional equality.
#[kernel("Pcb.SegPerm.eq_of_beq")]
pub law seg_perm_eq_of_beq(a: SegPerm, b: SegPerm)
    requires SegPerm::beq(a, b)
    ensures a == b;

/// O(depth) random-access byte map (`Pcb.ByteMap`): supports per-byte `Radix<u8>`,
/// 32-bit little-endian word-packed `Radix<Nat>`, or 512-bit (16-word / 64-byte) chunk-packed
/// `Radix<Nat>` (`Chunks16`, 8x under's 4,096-bit literal cap).
#[kernel("Pcb.ByteMap")]
pub ghost enum ByteMap {
    /// Per-byte random-access map (`Pcb.ByteMap.bytes`).
    Bytes(Radix<u8>),
    /// 32-bit little-endian word-packed map (`Pcb.ByteMap.words`).
    Words(Radix<Nat>),
    /// 512-bit (16-word / 64-byte) chunk-packed map (`Pcb.ByteMap.chunks16`).
    Chunks16(Radix<Nat>),
}

impl ByteMap {
    /// Read one raw `u8` at byte offset `off` from any `ByteMap` representation (`Pcb.ByteMap.get`).
    #[kernel("Pcb.ByteMap.get")]
    pub fn get(self, off: Nat) -> Option<u8>;
}

/// Read one byte from `ByteMap` as a masked `Nat` (`< 256`).
#[kernel("Pcb.readByte")]
pub ghost fn read_byte(m: ByteMap, off: Nat) -> Option<Nat>;

/// Read a 16-bit little-endian word from `ByteMap` as a masked `Nat`.
#[kernel("Pcb.readLe16")]
pub ghost fn read_le16(m: ByteMap, off: Nat) -> Option<Nat>;

/// Read a 32-bit little-endian word from `ByteMap` as a masked `Nat`:
/// single `Radix.get` lookup on 4-byte-aligned `ByteMap::Words` / `ByteMap::Chunks16`,
/// proved equivalent to 4-byte `Radix<u8>` reads by `read_le32_eq_bytes`.
#[kernel("Pcb.readLe32")]
pub ghost fn read_le32(m: ByteMap, off: Nat) -> Option<Nat>;

/// Word- and 16-word chunk-packed `read_le32` agrees with 4-byte little-endian `ByteMap::get`
/// across all `ByteMap` representations (`Bytes`, `Words`, `Chunks16`).
#[kernel("Pcb.readLe32_eq_bytes")]
pub law read_le32_eq_bytes(m: ByteMap, off: Nat)
    ensures read_le32(m, off) == match (m.get(off), m.get(off + 1), m.get(off + 2), m.get(off + 3)) {
        (Option::Some(b0), Option::Some(b1), Option::Some(b2), Option::Some(b3)) =>
            Option::Some(
                ((b0 as Nat)
                    + (b1 as Nat) * 256
                    + (b2 as Nat) * 65536
                    + (b3 as Nat) * 16777216) as Nat,
            ),
        _ => Option::None,
    };

/// Read a 64-bit little-endian word from `ByteMap` as a masked `Nat`.
#[kernel("Pcb.readLe64")]
pub ghost fn read_le64(m: ByteMap, off: Nat) -> Option<Nat>;

/// Structural check that `rem` bytes of `slice` starting at `idx` match `seg` at
/// `base_off + idx`.
#[kernel("Pcb.sliceBytesAgree")]
pub ghost fn slice_bytes_agree(
    seg: ByteMap,
    base_off: Nat,
    slice: ByteMap,
    idx: Nat,
    rem: Nat,
) -> bool;

/// Pointwise extraction from `slice_bytes_agree`.
#[kernel("Pcb.sliceBytesAgree_get")]
pub law slice_bytes_agree_get(
    seg: ByteMap,
    base_off: Nat,
    slice: ByteMap,
    idx: Nat,
    rem: Nat,
    k: Nat,
)
    requires slice_bytes_agree(seg, base_off, slice, idx, rem)
    requires idx <= k && k < idx + rem
    ensures exists b: u8 {
        seg.get(base_off + k) == Option::Some(b) && slice.get(k) == Option::Some(b)
    };

/// Loadable image segment (`tcb/spec/obj/image.tl`).
#[kernel("Pcb.Segment")]
pub ghost struct Segment {
    /// Interned segment name (e.g. `__TEXT`, `__DATA`, `.rodata`).
    pub name: Name,
    /// Static virtual base address (`slide == 0`).
    pub vaddr: Nat,
    /// Initialized byte length present in the image file.
    pub filesz: Nat,
    /// Total virtual memory length (`filesz <= memsz`, trailing bytes zero-filled).
    pub memsz: Nat,
    /// Required segment virtual-address alignment in bytes.
    pub align: Nat,
    /// Segment memory protection (`W xor X`).
    pub perm: SegPerm,
    /// Random-access initialized byte contents of the segment.
    pub bytes: ByteMap,
}

/// Loader fixup entry (macOS chained rebase/bind; empty on Linux static `ET_EXEC`).
#[kernel("Pcb.Fixup")]
pub ghost enum Fixup {
    /// 64-bit chained rebase at `(seg_idx, off)` targeting static virtual address `target_vaddr`.
    Rebase64(Nat, Nat, Nat),
    /// 64-bit chained bind at `(seg_idx, off)` targeting imported external symbol `ext`.
    Bind64(Nat, Nat, ExternId),
}

/// Symbol table entry (`Tree<SymId, Symbol>`).
#[kernel("Pcb.Symbol")]
pub ghost struct Symbol {
    /// Symbol-table identifier.
    pub id: SymId,
    /// Interned link symbol name.
    pub name: Name,
    /// Segment index holding this symbol when `defined == true`.
    pub seg_idx: Nat,
    /// Byte offset inside segment `seg_idx`.
    pub off: Nat,
    /// Symbol byte span.
    pub size: Nat,
    /// Whether this symbol is defined inside the image (`false` for imports).
    pub defined: bool,
    /// Whether this symbol refers to executable code rather than data.
    pub is_code: bool,
    /// Associated internal `FunId`, if any.
    pub fun_id: Option<FunId>,
    /// Associated imported `ExternId`, if any.
    pub ext_id: Option<ExternId>,
}

/// Linked executable or shared-library image (`tcb/spec/obj/image.tl`).
#[kernel("Pcb.Image")]
pub ghost struct Image {
    /// Target CPU architecture.
    pub arch: ObjArch,
    /// Target operating system / object container format.
    pub os: ObjOs,
    /// Indexed loadable segments (`0 ..< num_segments`).
    pub segments: Radix<Segment>,
    /// Number of loadable segments in `segments`.
    pub num_segments: Nat,
    /// Balanced-tree symbol table keyed by `SymId`.
    pub syms: Tree<SymId, Symbol>,
    /// Sequential loader fixup list (empty on Linux static `ET_EXEC`).
    pub fixups: Seq<Fixup>,
    /// Segment index of the image entry point (`_start`).
    pub entry_seg: Nat,
    /// Byte offset of the image entry point within `entry_seg`.
    pub entry_off: Nat,
    /// Requested main-thread stack size embedded in the image header.
    pub requested_stack: Nat,
}

/// Calling and syscall register convention.
#[kernel("Pcb.Conv")]
pub ghost struct Conv {
    /// Register indices carrying integer/pointer call arguments in order.
    pub arg_regs: Seq<Nat>,
    /// Register indices carrying integer/pointer return values in order.
    pub ret_regs: Seq<Nat>,
    /// Register indices preserved across C-ABI calls.
    pub callee_saved: Seq<Nat>,
    /// Link register index (`Some(30)` on AArch64; `None` on stack-return x86-64).
    pub link_reg: Option<Nat>,
    /// Stack pointer register index.
    pub sp_reg: Nat,
    /// Frame pointer register index.
    pub frame_reg: Nat,
    /// Required stack pointer alignment in bytes at call boundaries.
    pub stack_align: Nat,
    /// ABI red-zone size in bytes below `sp`.
    pub red_zone: Nat,
    /// Register index holding the OS syscall number.
    pub syscall_num_reg: Nat,
    /// Register indices carrying OS syscall arguments in order.
    pub syscall_arg_regs: Seq<Nat>,
    /// Register index receiving the OS syscall return value.
    pub syscall_ret_reg: Nat,
}

/// Unnested register-transfer micro-operation (`machine::Rtl`).
#[kernel("Pcb.RtlOp")]
pub ghost enum RtlOp {
    /// Register-to-register move `(dst, src)`.
    MovReg(Nat, Nat),
    /// Immediate move `(dst, width, imm)`.
    MovImm(Nat, W, Nat),
    /// Binary ALU operation `(op, width, dst, lhs, rhs)`.
    BinOp(Bin, W, Nat, Nat, Nat),
    /// Memory load `(width, dst, base, disp)`.
    Load(W, Nat, Nat, Int),
    /// Memory store `(width, base, src, disp)`.
    Store(W, Nat, Nat, Int),
    /// Conditional PC-relative branch `(cond_reg, rel_off)`.
    CondBranch(Nat, Int),
    /// Unconditional PC-relative branch `(rel_off)`.
    Branch(Int),
    /// PC-relative direct call `(rel_off)`.
    CallRel(Int),
    /// Indirect register call `(target_reg)`.
    CallReg(Nat),
    /// Function return.
    Ret,
    /// Supervisor/system call instruction with immediate `(imm)`.
    Svc(Nat),
    /// Architectural trap instruction (`brk #imm16` / `ud2`) with immediate `(imm)`.
    Trap(Nat),
}

/// Sequence of lifted RTL micro-operations for one machine instruction.
#[kernel("Pcb.Rtl")]
pub ghost type Rtl = Seq<RtlOp>;

/// Entry in the function/image PC-to-trap map:
/// relates a trap instruction at relative byte offset `pc_off` (`brk #imm16` / `ud2`)
/// to `(fun, site, kind, imm16, abort_x0)`.
#[kernel("Pcb.TrapSiteEntry")]
pub ghost struct TrapSiteEntry {
    /// Owning function identifier.
    pub fun: FunId,
    /// Source-level trap site index inside `fun.sites`.
    pub site: Nat,
    /// Semantic trap kind reported at this site.
    pub kind: TrapKind,
    /// Encoded hardware immediate (`brk #imm16` on AArch64; `0` on `ud2`).
    pub imm16: Nat,
    /// Optional `x0`/`rdi` tag distinguishing abort reasons sharing an immediate.
    pub abort_x0: Option<Nat>,
}

/// Per-function layout witness:
/// places function `fid` in `RX` segment `seg_idx` at `[code_off, code_off + code_len)`,
/// with `Radix<Nat>` block offsets and `Tree<Nat, TrapSiteEntry>` trap stubs.
#[kernel("Pcb.LayoutWitness")]
pub ghost struct LayoutWitness {
    /// Function identifier verified by this layout witness.
    pub fid: FunId,
    /// Executable segment index in `img.segments`.
    pub seg_idx: Nat,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: Nat,
    /// Byte length of the function's code slice.
    pub code_len: Nat,
    /// Map from block id to byte offset relative to `code_off`.
    pub blk_offsets: Radix<Nat>,
    /// Map from relative trap-stub byte offset to `TrapSiteEntry`.
    pub trap_sites: Tree<Nat, TrapSiteEntry>,
}

impl LayoutWitness {
    /// Relocated witness placing the same function code slice in segment `seg_idx_new`
    /// at `code_off_new`.
    #[kernel("Pcb.LayoutWitness.relocate")]
    pub fn relocate(self, seg_idx_new: Nat, code_off_new: Nat) -> LayoutWitness;
}

/// Decode-and-compare instruction-set interface
/// connecting physical dialect `Phys` (`a64.phys`, `x64.phys`) to decoded segment bytes,
/// `Rtl` lifting, `Conv`, and out-of-line trap stubs (`brk #imm16` + `abort_x0`).
///
/// In `pcb/lean/Layout.lean`, computational decode/compare fields are split into proof-free
/// `Pcb.IsaData` (zero `Prop`, zero `DialectBoundary`, zero `Rtl` lifter) extended by `Pcb.Isa`,
/// keeping closed-stream layout certificate preambles free of proof closure.
#[kernel("Pcb.Isa")]
pub ghost trait Isa {
    /// Target instruction representation decoded from executable segment bytes.
    type Insn;

    /// Physical machine-register dialect (`a64.phys`, `x64.phys`).
    type Phys: DialectBoundary;

    /// Symbolic rewrite environment for this ISA.
    fn sym_env() -> SymEnv;

    /// Decoder: decodes one instruction and its byte size `sz` at byte offset `at_off`.
    fn decode(m: ByteMap, at_off: Nat) -> Option<(Self::Insn, Nat)>;

    /// Lifter into the register-transfer IR.
    fn lift(insn: Self::Insn) -> Rtl;

    /// Calling, stack, and syscall register convention.
    fn conv() -> Conv;

    /// Per-word physical op comparator (`layout_check`).
    fn is(op: Self::Phys::Op, insn: Self::Insn) -> bool;

    /// Classifies in-block conditional trap ops (`trap_if`) carrying `(kind, abort_x0)`.
    fn is_trap_if(op: Self::Phys::Op) -> Option<(TrapKind, Option<Nat>)>;

    /// Extracts relative out-of-line trap-stub target `stub_off` from a `b.cond` instruction
    /// at `pc_off`.
    fn cond_trap_target(op: Self::Phys::Op, pc_off: Nat, insn: Self::Insn) -> Option<Nat>;

    /// Verifies a decoded trap instruction (`brk #imm16` / `ud2`) against
    /// `(kind, imm16, abort_x0)`.
    fn is_trap_insn(kind: TrapKind, imm16: Nat, abort_x0: Option<Nat>, insn: Self::Insn) -> bool;

    /// Verifies direct/extern call instruction at `pc_off`.
    fn is_call_insn(cal: Callee, pc_off: Nat, insn: Self::Insn) -> bool;

    /// Verifies indirect call instruction (`blr`).
    fn is_call_ind_insn(fn_op: Opnd<Self::Phys>, insn: Self::Insn) -> bool;

    /// Whether an unconditional jump `edge` may fall through cleanly with 0 branch words.
    fn can_fallthrough(edge: Edge<Self::Phys>) -> bool;

    /// Verifies unconditional branch instruction at `pc_off` targeting `tgt_off`.
    fn is_jump_insn(edge: Edge<Self::Phys>, pc_off: Nat, tgt_off: Nat, insn: Self::Insn) -> bool;

    /// Verifies conditional branch instruction at `pc_off` targeting `true_off` on `cond`.
    fn is_cond_branch_insn(
        cond: Opnd<Self::Phys>,
        t_edge: Edge<Self::Phys>,
        pc_off: Nat,
        true_off: Nat,
        insn: Self::Insn,
    ) -> bool;

    /// Verifies switch dispatch sequence starting at `pc_off` with default target `dflt_off`.
    fn is_switch_insn(
        scrut: Opnd<Self::Phys>,
        pc_off: Nat,
        dflt_off: Nat,
        insn: Self::Insn,
    ) -> bool;

    /// Verifies tail-call instruction at `pc_off`.
    fn is_tail_call_insn(cal: Callee, pc_off: Nat, insn: Self::Insn) -> bool;

    /// Verifies return instruction (`ret`).
    fn is_return_insn(rets: Seq<Opnd<Self::Phys>>, insn: Self::Insn) -> bool;

    /// Decoded normal-instruction step semantics.
    fn exec_insn(
        op: Self::Phys::Op,
        insn: Self::Insn,
        args: Seq<Self::Phys::Val>,
        st: Self::Phys::St,
    ) -> Step<Self::Phys::Val, Self::Phys::St>;

    /// Decoded conditional-trap (`b.cond` -> `brk #imm16`) step semantics.
    fn exec_cond_trap(
        op: Self::Phys::Op,
        br_insn: Self::Insn,
        te: TrapSiteEntry,
        trap_insn: Self::Insn,
        args: Seq<Self::Phys::Val>,
        st: Self::Phys::St,
    ) -> Step<Self::Phys::Val, Self::Phys::St>;

    /// Locality of instruction decoding: `decode` at `off` reading `sz` bytes depends only
    /// on bytes in `[off, off + sz)`.
    law decode_local(m1: ByteMap, m2: ByteMap, shift: Nat, off: Nat, sz: Nat, insn: Self::Insn)
        requires Self::decode(m1, off) == Option::Some((insn, sz))
        requires forall k: Nat { k < sz ==> m2.get(shift + off + k) == m1.get(off + k) }
        ensures Self::decode(m2, shift + off) == Option::Some((insn, sz));

    /// Single-instruction decode-step agreement for ordinary `Phys` operations.
    law is_sound(
        op: Self::Phys::Op,
        insn: Self::Insn,
        args: Seq<Self::Phys::Val>,
        st: Self::Phys::St,
    )
        requires Self::is_trap_if(op) == Option::None
        requires Self::is(op, insn)
        ensures Self::exec_insn(op, insn, args, st) == Self::Phys::op(op, args, st);

    /// Decode-step agreement for in-block `trap_if` lowered to `b.cond stub_off` +
    /// out-of-line `brk #imm16`.
    law cond_trap_sound(
        op: Self::Phys::Op,
        kind: TrapKind,
        abort_x0: Option<Nat>,
        pc_off: Nat,
        stub_off: Nat,
        br_insn: Self::Insn,
        trap_insn: Self::Insn,
        te: TrapSiteEntry,
        args: Seq<Self::Phys::Val>,
        st: Self::Phys::St,
    )
        requires Self::is_trap_if(op) == Option::Some((kind, abort_x0))
        requires Self::cond_trap_target(op, pc_off, br_insn) == Option::Some(stub_off)
        requires Self::is_trap_insn(te.kind, te.imm16, te.abort_x0, trap_insn)
        requires te.kind == kind && te.abort_x0 == abort_x0
        ensures Self::exec_cond_trap(op, br_insn, te, trap_insn, args, st)
            == Self::Phys::op(op, args, st);

    /// Generic layout soundness theorem: whenever `layout_check` holds,
    /// `bytes_fun` refines `fp` under `iface_rel(fi)` at every fuel bound `n`.
    #[kernel("Pcb.layout_sound")]
    law layout_sound(
        fp: &Fun<Self::Phys>,
        img: &Image,
        w: &LayoutWitness,
        fi: &MachIface,
        callees: &Tree<FunId, MachIface>,
        n: Nat,
    )
        requires phys_boundary_coherent::<Self>()
        requires Self::Phys::spec_matches_iface(fp, fi)
        requires layout_check::<Self>(fp, img, w, callees)
        ensures fun_refines_upto(
            fp,
            &bytes_fun::<Self>(fp, img, w),
            callees,
            &iface_rel::<Self::Phys, BytesD<Self>>(fi),
            n,
        );
}

/// Decoded byte-level operation in `BytesD<I>`: pairs the physical operation with the
/// actual decoded machine word(s) extracted from the executable segment bytes.
#[kernel("Pcb.BytesOp")]
pub ghost enum BytesOp<I: Isa> {
    /// Non-trapping physical op paired with its decoded machine instruction.
    Normal(I::Phys::Op, I::Insn),
    /// Conditional-trap physical op paired with its branch instruction, trap-site entry, and stub instruction.
    CondTrap(I::Phys::Op, I::Insn, TrapSiteEntry, I::Insn),
    /// Decoding failure or out-of-range code byte (steps to `Step::Stuck`).
    Invalid,
}

/// Decoded machine-byte dialect `BytesD<I>` (`bytes_fun` target dialect).
#[kernel("Pcb.BytesD")]
pub ghost struct BytesD<I: Isa>;

impl<I: Isa> Dialect for BytesD<I> {
    type Val = I::Phys::Val;
    type St = I::Phys::St;
    type Op = BytesOp<I>;
    type Ty = I::Phys::Ty;
    type Spec = I::Phys::Spec;

    #[kernel("Pcb.BytesD")]
    fn op(
        bop: BytesOp<I>,
        args: Seq<I::Phys::Val>,
        st: I::Phys::St,
    ) -> Step<I::Phys::Val, I::Phys::St>;

    #[kernel("Pcb.BytesD")]
    fn test(v: I::Phys::Val) -> Option<bool>;

    #[kernel("Pcb.BytesD")]
    fn key(v: I::Phys::Val) -> Option<Nat>;

    #[kernel("Pcb.BytesD")]
    fn fn_target(v: I::Phys::Val) -> Option<FunId>;

    #[kernel("Pcb.BytesD")]
    fn ext_call(
        eid: ExternId,
        args: Seq<I::Phys::Val>,
        st: I::Phys::St,
    ) -> Step<I::Phys::Val, I::Phys::St>;
}

impl<I: Isa> DialectReq for BytesD<I> {
    #[kernel("Pcb.bytesDialectReq")]
    fn req(spec: I::Phys::Spec, args: Seq<I::Phys::Val>, st: I::Phys::St) -> Prop;
}

impl<I: Isa> DialectBoundary for BytesD<I> {
    #[kernel("Pcb.bytesDialectBoundary")]
    fn entry_repr(
        fi: &MachIface,
        f: FunId,
        args: Seq<I::Phys::Val>,
        st: I::Phys::St,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    ) -> Prop;

    #[kernel("Pcb.bytesDialectBoundary")]
    fn ret_repr(
        fi: &MachIface,
        f: FunId,
        args: Seq<I::Phys::Val>,
        st: I::Phys::St,
        ret: Seq<I::Phys::Val>,
        st_post: I::Phys::St,
        abs_ret: Seq<Val>,
        tr_post: CoreTrace,
    ) -> Prop;

    #[kernel("Pcb.bytesDialectBoundary")]
    fn may_exhaust() -> bool;

    #[kernel("Pcb.bytesDialectBoundary")]
    fn spec_matches_iface(fd: &Fun<BytesD<I>>, fi: &MachIface) -> Prop;

    #[kernel("Pcb.bytesDialectBoundary")]
    law entry_implies_req(
        fd: &Fun<BytesD<I>>,
        fi: &MachIface,
        f: FunId,
        args: Seq<I::Phys::Val>,
        st: I::Phys::St,
        abs_args: Seq<Val>,
        tr: CoreTrace,
    );
}

impl<I: Isa> Composes for BytesD<I>
where
    I::Phys: Composes,
{
    #[kernel("Pcb.bytesComposes")]
    law compose_canonical<A: DialectBoundary, B: DialectBoundary>(i: &MachIface);
}

/// Translate an `Opnd<I::Phys>` to `Opnd<BytesD<I>>` (identical representation).
#[kernel("Pcb.physOpndToBytes")]
pub ghost fn phys_opnd_to_bytes<I: Isa>(o: Opnd<I::Phys>) -> Opnd<BytesD<I>>;

/// Translate a list of physical operands to `BytesD<I>` operands.
#[kernel("Pcb.physOpndsToBytes")]
pub ghost fn phys_opnds_to_bytes<I: Isa>(os: Seq<Opnd<I::Phys>>) -> Seq<Opnd<BytesD<I>>>;

/// Translate a physical edge to `BytesD<I>`.
#[kernel("Pcb.physEdgeToBytes")]
pub ghost fn phys_edge_to_bytes<I: Isa>(e: Edge<I::Phys>) -> Edge<BytesD<I>>;

/// Translate a physical switch table to `BytesD<I>`.
#[kernel("Pcb.physSwitchTreeToBytes")]
pub ghost fn phys_switch_tree_to_bytes<I: Isa>(
    t: Tree<Nat, Edge<I::Phys>>,
) -> Tree<Nat, Edge<BytesD<I>>>;

/// Translate a physical terminator to `BytesD<I>`.
#[kernel("Pcb.physTermToBytes")]
pub ghost fn phys_term_to_bytes<I: Isa>(term: Term<I::Phys>) -> Term<BytesD<I>>;

/// Translate `Out<BytesD<I>>` to `Out<I::Phys>` (identical payload types).
#[kernel("Pcb.bytesOutToPhys")]
pub ghost fn bytes_out_to_phys<I: Isa>(out: Out<BytesD<I>>) -> Out<I::Phys>;

/// Boundary coherence condition on `I::Phys` for `layout_sound` (`Pcb.PhysBoundaryCoherent`):
/// identical physical inputs/outputs match deterministically across `iface_rel`.
#[kernel("Pcb.PhysBoundaryCoherent")]
pub ghost fn phys_boundary_coherent<I: Isa>() -> Prop;

/// Establish `phys_boundary_coherent::<I>()` from its five coherence obligations.
#[kernel("Pcb.PhysBoundaryCoherent.mk")]
pub law mk_phys_boundary_coherent<I: Isa>()
    requires I::Phys::may_exhaust() == false
    requires forall fi: MachIface, f: FunId, a: Seq<I::Phys::Val>, b: Seq<I::Phys::Val>,
        s: I::Phys::St, t: I::Phys::St, abs_args: Seq<Val>, tr: CoreTrace {
        I::Phys::entry_repr(&fi, f, a, s, abs_args, tr)
            && I::Phys::entry_repr(&fi, f, b, t, abs_args, tr)
            ==> a == b && s == t
    }
    requires forall fi: MachIface, f: FunId, a: Seq<I::Phys::Val>, s: I::Phys::St,
        abs_args: Seq<Val>, tr: CoreTrace, r1: Seq<I::Phys::Val>, r2: Seq<I::Phys::Val>,
        s1: I::Phys::St, s2: I::Phys::St, abs_ret: Seq<Val>, tr_post: CoreTrace {
        I::Phys::entry_repr(&fi, f, a, s, abs_args, tr)
            && I::Phys::ret_repr(&fi, f, a, s, r1, s1, abs_ret, tr_post)
            && I::Phys::ret_repr(&fi, f, a, s, r2, s2, abs_ret, tr_post)
            ==> r1 == r2 && s1 == s2
    }
    requires forall fi: MachIface, ga: Fun<I::Phys>, f: FunId,
        a: Seq<I::Phys::Val>, s: I::Phys::St {
        I::Phys::spec_matches_iface(&ga, &fi)
            && a.len() == ga.arity
            && I::Phys::req(ga.spec, a, s)
            ==> exists abs_args: Seq<Val>, tr: CoreTrace {
                abs_args.len() == fi.arity
                    && eval_pre_clauses(fi.pre_clauses, abs_args, tr)
                    && I::Phys::entry_repr(&fi, f, a, s, abs_args, tr)
            }
    }
    requires forall fi: MachIface, f: FunId, a: Seq<I::Phys::Val>, s: I::Phys::St,
        abs_args: Seq<Val>, tr: CoreTrace, r: Seq<I::Phys::Val>, s_post: I::Phys::St,
        p: Prog<I::Phys>, fp: Fun<I::Phys>, m: Nat {
        p.funs.get(f) == Option::Some(fp)
            && I::Phys::spec_matches_iface(&fp, &fi)
            && I::Phys::entry_repr(&fi, f, a, s, abs_args, tr)
            && run_fun(&p, m, f, a, s) == Option::Some(Out::Ret(r, s_post))
            ==> exists abs_ret: Seq<Val>, tr_post: CoreTrace {
                abs_ret.len() == fi.ret_arity
                    && I::Phys::ret_repr(&fi, f, a, s, r, s_post, abs_ret, tr_post)
            }
    }
    ensures phys_boundary_coherent::<I>();

// ---- Normative L0 `tcb::spec::obj` Projection Bridges -----------------------------------------------

/// Projects `pcb::layout::isa::ObjArch` onto normative L0 `tcb::spec::obj::image::ObjArch`.
pub open(pub) ghost fn to_tcb_arch(a: ObjArch) -> TcbObjArch {
    match a {
        ObjArch::Aarch64 => TcbObjArch::A64,
        ObjArch::X86_64 => TcbObjArch::X64,
    }
}

/// Projects `pcb::layout::isa::ObjOs` onto normative L0 `tcb::spec::obj::image::ObjOs`.
pub open(pub) ghost fn to_tcb_os(o: ObjOs) -> TcbObjOs {
    match o {
        ObjOs::Linux => TcbObjOs::Linux,
        ObjOs::Macos => TcbObjOs::MacOs,
    }
}

/// Projects `pcb::layout::isa::SegPerm` onto normative L0 `tcb::spec::obj::image::SegPerm`.
pub open(pub) ghost fn to_tcb_seg_perm(p: SegPerm) -> TcbSegPerm {
    match p {
        SegPerm::RX => TcbSegPerm::RX,
        SegPerm::R => TcbSegPerm::R,
        SegPerm::RW => TcbSegPerm::RW,
    }
}

/// Projects `pcb::layout::isa::SymId` onto normative L0 `tcb::spec::obj::image::SymId`.
pub open(pub) ghost fn to_tcb_sym_id(s: SymId) -> TcbSymId {
    TcbSymId(s.raw)
}

/// Projects `pcb::layout::isa::Fixup` onto normative L0 `tcb::spec::obj::image::Fixup`.
pub open(pub) ghost fn to_tcb_fixup(f: Fixup) -> TcbFixup {
    match f {
        Fixup::Rebase64(_seg_idx, off, target_vaddr) => TcbFixup::Rebase64 {
            vaddr: u64::narrow(off),
            target_vaddr: u64::narrow(target_vaddr),
            addend: 0u64,
        },
        Fixup::Bind64(_seg_idx, off, ext) => TcbFixup::Bind64 {
            vaddr: u64::narrow(off),
            sym: to_tcb_sym_id(SymId { raw: u32::truncate(ext.0) }),
            addend: 0i64,
        },
    }
}

/// Bijection proof: `to_tcb_arch` is injective across all Tactile target architectures.
pub law to_tcb_arch_injective(a: ObjArch, b: ObjArch)
    requires to_tcb_arch(a) == to_tcb_arch(b)
    ensures a == b
    by crush([to_tcb_arch]);

/// Bijection proof: `to_tcb_os` is injective across all Tactile target operating systems.
pub law to_tcb_os_injective(a: ObjOs, b: ObjOs)
    requires to_tcb_os(a) == to_tcb_os(b)
    ensures a == b
    by crush([to_tcb_os]);

/// Bijection proof: `to_tcb_seg_perm` preserves W^X segment permissions injectively.
pub law to_tcb_seg_perm_injective(a: SegPerm, b: SegPerm)
    requires to_tcb_seg_perm(a) == to_tcb_seg_perm(b)
    ensures a == b
    by crush([to_tcb_seg_perm]);
