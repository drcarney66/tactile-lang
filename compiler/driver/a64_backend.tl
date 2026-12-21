//! Unified `Core0 -> FunArena<MirDX> -> A64` Native Backend & Mach-O Emitter
//! (`compiler/driver/a64_backend.tl`).
//!
//! ZERO surface-AST readers: consumes ONLY `CoreElabOutput` (`FunArena<CoreDX>`) and the real
//! `compiler/lower/lower.tl::lower_core_fun` output (`LoweredMirFun` / `FunArena<MirDX>`),
//! dispatching pure leaf functions through `a64_opt_cert.tl` and general framed functions through
//! `compile_general_mir_fun`, assembling Apple Silicon 64-bit Mach-O `.o` via `compiler/obj/macho.tl`
//! and emitting 4-stage `PccFunArtifact`s (`cert_*_end_to_end`).

use crate::a64_opt_cert::{
    CoreMirLoweringResult, LoweredMirFun, run_real_core_to_mir_lowering, try_emit_certified_a64_from_core_mir,
};
use crate::pcc_emit::{PccFunArtifact, is_asmfn_certified_artifact};
use crate::prove_synth::KernelFnBinding;
use compiler::elab::core_build::{CoreElabOutput, ty_is_type_list};
use compiler::obj::macho::{build_a64_macho_object_full, write_macho64_object};
use door::types::DeclHash;
use ir::dialect::{
    Bin, BitSet, CmpRel, CoreDX, CoreOp, DefaultOracle, ExternId, FunId, PrimKey, Radix, Sg, TyIx,
    TyShape, Val, W,
};
use ir::fun::{Block, Callee, FunArena, Inst, Opnd, Term};
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::trap::TrapKind;
use machine::a64::dialect::A64CondX;
use machine::a64::emit::{
    A64RelocKind, EmittedFun, LayoutWitnessX, RelocRequest, append_word_le, encode_add_sub_imm,
    encode_alu_reg, encode_alu_reg_signed, encode_b, encode_b_cond, encode_bl, encode_cbz_cbnz,
    encode_cond_sel, encode_extend, encode_ldst_reg, encode_ldst_uoff, encode_lsl_imm,
    encode_madd_msub, encode_mov_reg, encode_movz, encode_ret, encode_stp_ldp, emit_mov_imm64,
};
use machine::a64::frame::FrameLayout;
use machine::a64::probes::{emit_probe_prologue_words, needs_stack_probe, plan_probe_prologue};
use machine::a64::ra::CalleeSaveRecordX;
use machine::a64::trap::{PendingTrapSite, TrapTable, emit_trap_stubs};
use machine::mir::dialect::{MirD, MirOpX, MirValX};
use pcb::corelang::ext::EmptyExts;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

pub struct BackendCompileResult {
    pub obj_bytes: Vec<u8>,
    pub fun_count: usize,
    pub total_insns: usize,
    pub total_brks: usize,
    pub mir_funs_ok: usize,
    pub mir_core_funs: usize,
    pub notrap_facts_cited: usize,
    pub pcc_artifacts: Vec<PccFunArtifact>,
    pub kernel_bindings: Vec<KernelFnBinding>,
    pub err: String,
}

impl Drop for BackendCompileResult {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let BackendCompileResult {
            obj_bytes,
            fun_count: _,
            total_insns: _,
            total_brks: _,
            mir_funs_ok: _,
            mir_core_funs: _,
            notrap_facts_cited: _,
            pcc_artifacts,
            kernel_bindings,
            err,
        } = self;
        let _ = (obj_bytes, pcc_artifacts, kernel_bindings, err);
    }
}
struct FnCodegen {
    fid: FunId,
    words: Vec<u32>,
    relocs: Vec<RelocRequest>,
    pending_traps: Vec<PendingTrapSite>,
    trap_patches: Vec<(usize, usize, Option<A64CondX>)>,
    ret_patches: Vec<usize>,
    frame_off: u32,
    outgoing_arg_bytes: u32,
    emit_err: bool,
    /// Bytes of literal buffers below `x29`.
    lit_bytes: u32,
    /// First construct this back end cannot compile; non-empty makes `finish` fail.
    bad: String,
}

impl Drop for FnCodegen {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FnCodegen {
            fid: _,
            words,
            relocs,
            pending_traps,
            trap_patches,
            ret_patches,
            frame_off: _,
            outgoing_arg_bytes: _,
            emit_err: _,
            lit_bytes: _,
            bad,
        } = self;
        let _ = (words, relocs, pending_traps, trap_patches, ret_patches, bad);
    }
}

impl FnCodegen {
    fn new(fid: FunId, outgoing_arg_bytes: u32) -> FnCodegen {
        FnCodegen {
            fid,
            words: Vec::new(),
            relocs: Vec::new(),
            pending_traps: Vec::new(),
            trap_patches: Vec::new(),
            ret_patches: Vec::new(),
            frame_off: outgoing_arg_bytes,
            outgoing_arg_bytes,
            emit_err: false,
            lit_bytes: 0u32,
            bad: String::new(),
        }
    }

    fn fail(&mut self, why: &str) with Alloc {
        if self.bad.is_empty() {
            self.bad.push_str("A64 backend: ");
            self.bad.push_str(why);
        }
    }

    fn alloc_stack(&mut self, bytes: u32) -> u32 {
        let sz = if bytes == 0u32 { 8u32 } else { ((bytes + 7u32) / 8u32) * 8u32 };
        let off = self.frame_off;
        self.frame_off += sz;
        off
    }

    fn emit_word(&mut self, res: Result<u32, machine::a64::emit::EmitErr>) with Alloc {
        match res {
            Result::Ok(w) => self.words.push(w),
            Result::Err(_) => {
                self.emit_err = true;
            }
        }
    }

    fn emit_ldst_uoff(&mut self, w: W, is_load: bool, rt: u32, rn: u32, off: u32) with Alloc {
        self.emit_word(encode_ldst_uoff(w, is_load, rt, rn, off));
    }

    fn emit_ldst_reg(&mut self, w: W, is_load: bool, rt: u32, rn: u32, rm: u32, scaled: bool) with Alloc {
        self.emit_word(encode_ldst_reg(w, is_load, rt, rn, rm, scaled));
    }

    fn emit_alu_reg(&mut self, w: W, op: Bin, set_flags: bool, rd: u32, rn: u32, rm: u32) with Alloc {
        self.emit_word(encode_alu_reg(w, op, set_flags, rd, rn, rm));
    }

    fn emit_alu_reg_signed(
        &mut self,
        w: W,
        op: Bin,
        is_signed: bool,
        set_flags: bool,
        rd: u32,
        rn: u32,
        rm: u32,
    ) with Alloc {
        self.emit_word(encode_alu_reg_signed(w, op, is_signed, set_flags, rd, rn, rm));
    }

    fn emit_add_sub_imm(
        &mut self,
        w: W,
        is_sub: bool,
        set_flags: bool,
        rd: u32,
        rn: u32,
        imm12: u32,
        sh12: bool,
    ) with Alloc {
        self.emit_word(encode_add_sub_imm(w, is_sub, set_flags, rd, rn, imm12, sh12));
    }

    fn emit_madd_msub(&mut self, w: W, is_sub: bool, rd: u32, rn: u32, rm: u32, ra: u32) with Alloc {
        self.emit_word(encode_madd_msub(w, is_sub, rd, rn, rm, ra));
    }

    fn emit_movz(&mut self, w: W, rd: u32, imm16: u16, hw: u32) with Alloc {
        self.emit_word(encode_movz(w, rd, imm16, hw));
    }

    fn emit_cond_sel(&mut self, w: W, is_inc: bool, cond: A64CondX, rd: u32, rn: u32, rm: u32) with Alloc {
        self.emit_word(encode_cond_sel(w, is_inc, cond, rd, rn, rm));
    }

    fn emit_mov_reg(&mut self, w: W, rd: u32, rm: u32) with Alloc {
        self.emit_word(encode_mov_reg(w, rd, rm));
    }

    fn emit_extend(&mut self, src_w: W, is_signed: bool, rd: u32, rn: u32) with Alloc {
        self.emit_word(encode_extend(src_w, is_signed, rd, rn));
    }

    fn emit_lsl_imm(&mut self, w: W, rd: u32, rn: u32, sh: u32) with Alloc {
        self.emit_word(encode_lsl_imm(w, rd, rn, sh));
    }

    fn emit_stp_ldp(&mut self, is_load: bool, mode: u32, rt1: u32, rt2: u32, rn: u32, imm7: i32) with Alloc {
        self.emit_word(encode_stp_ldp(is_load, mode, rt1, rt2, rn, imm7));
    }

    fn emit_bl_placeholder(&mut self) with Alloc {
        self.emit_word(encode_bl(0i32));
    }

    fn emit_imm64(&mut self, rd: u32, v: u64) with Alloc {
        if let Result::Err(_) = emit_mov_imm64(&mut self.words, rd, v) {
            self.emit_err = true;
        }
    }

    fn emit_ldr_base(&mut self, rt: u32, base_reg: u32, off: u32) with Alloc {
        if off < 32760u32 {
            self.emit_ldst_uoff(W::W64, true, rt, base_reg, off);
        } else {
            let pages = off / 4096u32;
            let rem = off % 4096u32;
            self.emit_add_sub_imm(W::W64, false, false, 17u32, base_reg, pages, true);
            self.emit_ldst_uoff(W::W64, true, rt, 17u32, rem);
        }
    }

    fn emit_ldr_sp(&mut self, rt: u32, off: u32) with Alloc {
        self.emit_ldr_base(rt, 31u32, off);
    }

    fn emit_str_sp(&mut self, rt: u32, off: u32) with Alloc {
        if off < 32760u32 {
            self.emit_ldst_uoff(W::W64, false, rt, 31u32, off);
        } else {
            let pages = off / 4096u32;
            let rem = off % 4096u32;
            self.emit_add_sub_imm(W::W64, false, false, 17u32, 31u32, pages, true);
            self.emit_ldst_uoff(W::W64, false, rt, 17u32, rem);
        }
    }

    fn emit_addr_sp(&mut self, rd: u32, off: u32) with Alloc {
        if off < 4096u32 {
            self.emit_add_sub_imm(W::W64, false, false, rd, 31u32, off, false);
        } else {
            let pages = off / 4096u32;
            let rem = off % 4096u32;
            self.emit_add_sub_imm(W::W64, false, false, rd, 31u32, pages, true);
            if rem > 0u32 {
                self.emit_add_sub_imm(W::W64, false, false, rd, rd, rem, false);
            }
        }
    }

    fn emit_copy_words_ptr(&mut self, dst_ptr_reg: u32, src_ptr_reg: u32, n_words: u32) with Alloc {
        if n_words == 0u32 { return; }
        // Uses x14=dst, x15=src, x16=cnt, x17=tmp
        if dst_ptr_reg != 14u32 { self.emit_mov_reg(W::W64, 14u32, dst_ptr_reg); }
        if src_ptr_reg != 15u32 { self.emit_mov_reg(W::W64, 15u32, src_ptr_reg); }
        self.emit_imm64(16u32, n_words as u64);
        let top = self.words.len();
        self.emit_ldst_uoff(W::W64, true, 17u32, 15u32, 0u32);
        self.emit_ldst_uoff(W::W64, false, 17u32, 14u32, 0u32);
        self.emit_add_sub_imm(W::W64, false, false, 14u32, 14u32, 8u32, false);
        self.emit_add_sub_imm(W::W64, false, false, 15u32, 15u32, 8u32, false);
        self.emit_add_sub_imm(W::W64, true, true, 16u32, 16u32, 1u32, false);
        let jb = self.emit_bcond_placeholder(A64CondX::Ne);
        self.patch_bcond(jb, A64CondX::Ne, top);
    }

    fn emit_copy_words_sp(&mut self, dst_off: u32, src_off: u32, n_words: u32) with Alloc {
        if n_words <= 16u32 {
            for i in 0u32..n_words {
                self.emit_ldr_sp(14u32, src_off + i * 8u32);
                self.emit_str_sp(14u32, dst_off + i * 8u32);
            }
        } else {
            self.emit_addr_sp(14u32, dst_off);
            self.emit_addr_sp(15u32, src_off);
            self.emit_copy_words_ptr(14u32, 15u32, n_words);
        }
    }

    fn emit_copy_from_ptr_to_sp(&mut self, dst_off: u32, ptr_reg: u32, n_words: u32) with Alloc {
        if n_words <= 16u32 {
            for i in 0u32..n_words {
                self.emit_ldst_uoff(W::W64, true, 16u32, ptr_reg, i * 8u32);
                self.emit_str_sp(16u32, dst_off + i * 8u32);
            }
        } else {
            self.emit_mov_reg(W::W64, 15u32, ptr_reg);
            self.emit_addr_sp(14u32, dst_off);
            self.emit_copy_words_ptr(14u32, 15u32, n_words);
        }
    }

    fn emit_copy_from_sp_to_ptr(&mut self, ptr_reg: u32, src_off: u32, n_words: u32) with Alloc {
        if n_words <= 16u32 {
            for i in 0u32..n_words {
                self.emit_ldr_sp(16u32, src_off + i * 8u32);
                self.emit_ldst_uoff(W::W64, false, 16u32, ptr_reg, i * 8u32);
            }
        } else {
            self.emit_mov_reg(W::W64, 14u32, ptr_reg);
            self.emit_addr_sp(15u32, src_off);
            self.emit_copy_words_ptr(14u32, 15u32, n_words);
        }
    }

    fn emit_trap_cond(&mut self, cond: A64CondX, kind: TrapKind) with Alloc {
        let sid = u32::truncate(self.pending_traps.len());
        let pidx = self.pending_traps.len();
        self.pending_traps.push(PendingTrapSite { fun: self.fid, site: sid, kind, abort_x0: Option::None });
        let widx = self.words.len();
        self.emit_word(encode_b_cond(cond, 0i32));
        self.trap_patches.push((widx, pidx, Option::Some(cond)));
    }

    fn emit_b_placeholder(&mut self) -> usize with Alloc {
        let idx = self.words.len();
        self.emit_word(encode_b(0i32));
        idx
    }

    fn emit_bcond_placeholder(&mut self, cond: A64CondX) -> usize with Alloc {
        let idx = self.words.len();
        self.emit_word(encode_b_cond(cond, 0i32));
        idx
    }

    fn emit_cbz_placeholder(&mut self, is_nz: bool, rt: u32) -> usize with Alloc {
        let idx = self.words.len();
        self.emit_word(encode_cbz_cbnz(W::W64, is_nz, rt, 0i32));
        idx
    }

    fn patch_b(&mut self, from_idx: usize, to_idx: usize) {
        let rel = i32::truncate(to_idx) - i32::truncate(from_idx);
        match encode_b(rel) {
            Result::Ok(w) => self.words.update(from_idx, |x| *x = w),
            Result::Err(_) => { self.emit_err = true; }
        }
    }

    fn patch_bcond(&mut self, from_idx: usize, cond: A64CondX, to_idx: usize) {
        let rel = i32::truncate(to_idx) - i32::truncate(from_idx);
        match encode_b_cond(cond, rel) {
            Result::Ok(w) => self.words.update(from_idx, |x| *x = w),
            Result::Err(_) => { self.emit_err = true; }
        }
    }

    fn patch_cbz(&mut self, from_idx: usize, is_nz: bool, rt: u32, to_idx: usize) {
        let rel = i32::truncate(to_idx) - i32::truncate(from_idx);
        match encode_cbz_cbnz(W::W64, is_nz, rt, rel) {
            Result::Ok(w) => self.words.update(from_idx, |x| *x = w),
            Result::Err(_) => { self.emit_err = true; }
        }
    }

    /// Finalizes a general framed MIR function into raw ARM64 machine bytes.
    /// Fails closed (`Result::Err`) if any A64 instruction or branch encoding failed.
    /// Returns `Option::None` for PCC (: zero backwards-reconstructed certs; only
    /// forward `Core0 -> MirD -> A64PhysD -> Bytes` artifacts from `a64_opt_cert.tl` are emitted).
    fn finish(
        mut self,
        total_frame_bytes: u32,
        body_start_idx: usize,
    ) -> Result<(EmittedFun, Option<PccFunArtifact>), String> with Alloc {
        if !self.bad.is_empty() {
            return Result::Err(self.bad.clone());
        }
        // Literal buffers sit directly below `x29`, above every `sp`-relative slot.
        let aligned = ((total_frame_bytes + self.lit_bytes + 15u32) / 16u32) * 16u32;
        let probed = needs_stack_probe(aligned);
        if aligned > 0u32 && !probed {
            match encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, aligned, false) {
                Result::Ok(w) => self.words.update(body_start_idx - 1usize, |x| *x = w),
                Result::Err(_) => { self.emit_err = true; }
            }
        } else if probed {
            // Large stack frame (> 1 KB): emit certified 4 KB stride stack-clash probe prologue
            // directly from `machine::a64::probes`.
            let plan = plan_probe_prologue(aligned);
            let probe_ws = emit_probe_prologue_words(plan);
            if probe_ws.len() >= 1usize {
                let delta = probe_ws.len() - 1usize;
                let mut rebuilt: Vec<u32> = Vec::with_capacity(self.words.len() + delta);
                for wi in 0usize..(body_start_idx - 1usize) {
                    rebuilt.push(self.words[wi]);
                }
                for pi in 0usize..probe_ws.len() {
                    rebuilt.push(probe_ws[pi]);
                }
                for wi in body_start_idx..self.words.len() {
                    rebuilt.push(self.words[wi]);
                }
                self.words = rebuilt;
                if delta > 0usize {
                    for ri in 0usize..self.ret_patches.len() {
                        let old = self.ret_patches[ri];
                        if old >= body_start_idx {
                            self.ret_patches.update(ri, |x| *x = old + delta);
                        }
                    }
                    for ti in 0usize..self.trap_patches.len() {
                        let (widx, pidx, copt) = self.trap_patches[ti];
                        if widx >= body_start_idx {
                            self.trap_patches.update(ti, |x| *x = (widx + delta, pidx, copt));
                        }
                    }
                    let dbytes = u32::truncate(delta) * 4u32;
                    for ri in 0usize..self.relocs.len() {
                        let old_off = self.relocs[ri].pc_off;
                        if old_off >= u32::truncate(body_start_idx) * 4u32 {
                            self.relocs.update(ri, |r| r.pc_off = old_off + dbytes);
                        }
                    }
                }
            }
        }
        let epilogue_idx = self.words.len();
        for i in 0usize..self.ret_patches.len() {
            self.patch_b(self.ret_patches[i], epilogue_idx);
        }
        if aligned > 0u32 {
            let pages = aligned / 4096u32;
            let rem = aligned % 4096u32;
            if pages > 0u32 {
                self.emit_add_sub_imm(W::W64, false, false, 31u32, 31u32, pages, true);
            }
            if rem > 0u32 {
                self.emit_add_sub_imm(W::W64, false, false, 31u32, 31u32, rem, false);
            }
        }
        self.emit_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32); // ldp x29, x30, [sp], #16
        self.words.push(encode_ret());

        let stub_base = u32::truncate(self.words.len()) * 4u32;
        let mut trap_table = TrapTable::new();
        if self.pending_traps.len() > 0usize {
            match emit_trap_stubs(stub_base, self.pending_traps.as_slice(), &mut trap_table) {
                Result::Ok(stubs) => {
                    for si in 0usize..stubs.len() {
                        for wi in 0usize..stubs[si].words.len() {
                            self.words.push(stubs[si].words[wi]);
                        }
                    }
                    for pi in 0usize..self.trap_patches.len() {
                        let (widx, sidx, cond_opt) = self.trap_patches[pi];
                        let tgt_word = (stubs[sidx].stub_entry_off / 4u32) as usize;
                        if let Option::Some(cond) = cond_opt {
                            let rel = i32::truncate(tgt_word) - i32::truncate(widx);
                            match encode_b_cond(cond, rel) {
                                Result::Ok(w) => self.words.update(widx, |x| *x = w),
                                Result::Err(_) => { self.emit_err = true; }
                            }
                        }
                    }
                }
                Result::Err(_) => { self.emit_err = true; }
            }
        }
        if self.emit_err {
            return Result::Err(String::from_str("A64 instruction encoding failed (fail-closed)"));
        }

        let mut code: Vec<u8> = Vec::with_capacity(self.words.len() * 4usize);
        for i in 0usize..self.words.len() {
            append_word_le(&mut code, self.words[i]);
        }
        let mut blk_offs: Radix<u32> = Radix::new();
        let _ = blk_offs.push(0u32);
        let witness = LayoutWitnessX {
            fid: self.fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len: u32::truncate(code.len()),
            blk_offsets: blk_offs,
            trap_sites: trap_table.sites.clone(),
        };
        let frame = FrameLayout {
            is_frameless_leaf: false,
            outgoing_arg_bytes: self.outgoing_arg_bytes,
            frame_bytes: aligned + 16u32,
            needs_probe: probed,
            has_probe: false,
            slots: Vec::new(),
            callee_save: CalleeSaveRecordX {
                clobbered_mask: BitSet::empty(),
                saved_mask: BitSet::empty(),
                restored_mask: BitSet::empty(),
                save_slots: Vec::new(),
            },
        };
        let em = EmittedFun {
            fid: self.fid,
            code,
            relocs: self.relocs,
            witness,
            trap_table,
            frame,
        };
        Result::Ok((em, Option::None))
    }
}

fn count_brks_in_code(code: &[u8]) -> usize {
    let mut n: usize = 0usize;
    let mut i: usize = 0usize;
    while i + 4usize <= code.len()
        decreases code.len() - i
    {
        let w: u32 = (code[i] as u32)
            | ((code[i + 1usize] as u32) << 8u32)
            | ((code[i + 2usize] as u32) << 16u32)
            | ((code[i + 3usize] as u32) << 24u32);
        if (w & 0xffe0_001fu32) == 0xd420_0000u32 {
            n += 1usize;
        }
        i += 4usize;
    }
    n
}

// ---- PCC Naming & Callee/Extern Integrity Helpers ---------------------------------------------------

fn sanitize_pcc_fn_name(sym: &str, existing: &[PccFunArtifact], fid: FunId) -> String with Alloc {
    let bs = sym.as_bytes();
    let mut buf: Vec<u8> = Vec::with_capacity(bs.len() + 8usize);
    if bs.len() == 0usize {
        buf.push(b'f');
    } else {
        let b0 = bs[0usize];
        if b'0' <= b0 && b0 <= b'9' {
            buf.push(b'f');
            buf.push(b'_');
        }
        for i in 0usize..bs.len() {
            let b = bs[i];
            let ok = (b'0' <= b && b <= b'9')
                || (b'A' <= b && b <= b'Z')
                || (b'a' <= b && b <= b'z')
                || b == b'_';
            if ok { buf.push(b); } else { buf.push(b'_'); }
        }
    }
    let mut name = match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str("fn_pcc"),
    };
    let mut dup = false;
    for i in 0usize..existing.len() {
        if existing[i].fn_name.as_str() == name.as_str() {
            dup = true;
            break;
        }
    }
    if dup {
        name.push_str("_fid");
        crate::prove_synth::push_u64_dec(&mut name, fid.0);
    }
    name
}

// ---- Top-Level A64 Backend + Mach-O Object Entry Points -------------------------------------

// ---- General Framed `Core0 -> FunArena<MirDX> -> A64 + 4-Stage PCC` Compiler (ZERO AST!) ------------
//
// Fixed arrays are values, as in Core0: their elements live inline in the owning frame slot, struct,
// or element, so copies never alias and returns never point into a dead frame. A slice is a
// `(ptr, len)` pair; an array used where a slice is expected is passed as its address and length.

/// Frame slot of one SSA value (or, with `off == 0`, just the layout of its type).
#[derive(Copy, Clone)]
struct MirSlot {
    off: u32,
    n_words: u32,
    is_slice: bool,
    is_arr: bool,
    arr_n: u32,
    elem_bytes: u32,
    ty: TyIx,
}

fn plain_slot(n_words: u32) -> MirSlot {
    MirSlot { off: 0u32, n_words, is_slice: false, is_arr: false, arr_n: 0u32, elem_bytes: 8u32, ty: TyIx::new(u32::MAX) }
}

fn slice_slot(elem_bytes: u32, ty: TyIx) -> MirSlot {
    MirSlot { off: 0u32, n_words: 2u32, is_slice: true, is_arr: false, arr_n: 0u32, elem_bytes, ty }
}

fn arr_slot(arr_n: u32, elem_bytes: u32, ty: TyIx) -> MirSlot {
    let bytes = (arr_n as u64) * (elem_bytes as u64);
    // Frames past 16 MiB cannot be encoded and fail closed in `finish`.
    let n_words = if bytes == 0u64 { 1u32 } else if bytes > 0x100_0000u64 { 0x40_0000u32 } else { u32::truncate((bytes + 7u64) / 8u64) };
    MirSlot { off: 0u32, n_words, is_slice: false, is_arr: true, arr_n, elem_bytes, ty }
}

fn elem_bytes_of(core_fun: &FunArena<CoreDX>, el: TyIx) -> u32 with div {
    match core_fun.spec.types.get(el.index() as usize) {
        Option::Some(TyShape::Word(W::W8)) | Option::Some(TyShape::Bool) => 1u32,
        Option::Some(TyShape::Word(W::W16)) => 2u32,
        Option::Some(TyShape::Word(W::W32)) => 4u32,
        _ => 8u32 * core_ty_slot_shape(core_fun, el).n_words,
    }
}

fn core_ty_slot_shape(core_fun: &FunArena<CoreDX>, ty: TyIx) -> MirSlot with div {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Slice(el)) => slice_slot(elem_bytes_of(core_fun, *el), ty),
        Option::Some(TyShape::Arr(el, n)) => {
            let count = if *n > 0x100_0000u64 { 0x100_0000u32 } else { u32::truncate(*n) };
            arr_slot(count, elem_bytes_of(core_fun, *el), ty)
        }
        Option::Some(TyShape::Agg(r)) => {
            if ty_is_type_list(core_fun.spec.types.as_slice(), ty) {
                return plain_slot(0u32);
            }
            if r.len() == 1usize {
                if let Option::Some(ft) = r.get(0usize) {
                    return core_ty_slot_shape(core_fun, *ft);
                }
            }
            let mut nw: u32 = 0u32;
            for fi in 0usize..r.len() {
                match r.get(fi) {
                    Option::Some(ft) => { nw += core_ty_slot_shape(core_fun, *ft).n_words; }
                    Option::None => { nw += 1u32; }
                }
            }
            plain_slot(if nw == 0u32 { 1u32 } else { nw })
        }
        _ => plain_slot(1u32),
    }
}

/// Width of a narrow scalar result (`bool` counts as a byte); a C callee leaves the bits above it
/// unspecified.
fn narrow_scalar_width(core_fun: &FunArena<CoreDX>, ty: TyIx) -> Option<W> with div {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Bool) => Option::Some(W::W8),
        Option::Some(TyShape::Word(w)) => if *w != W::W64 { Option::Some(*w) } else { Option::None },
        Option::Some(TyShape::Agg(r)) => {
            if r.len() == 1usize {
                if let Option::Some(ft) = r.get(0usize) {
                    return narrow_scalar_width(core_fun, *ft);
                }
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// Layout of one element of an array or slice type.
fn elem_shape(core_fun: &FunArena<CoreDX>, container: TyIx) -> Option<MirSlot> with div {
    match core_fun.spec.types.get(container.index() as usize) {
        Option::Some(TyShape::Arr(el, _)) | Option::Some(TyShape::Slice(el)) => Option::Some(core_ty_slot_shape(core_fun, *el)),
        _ => Option::None,
    }
}

/// Word offset and layout of field `fidx` of the aggregate type `agg_ty`.
fn agg_field_shape(core_fun: &FunArena<CoreDX>, agg_ty: TyIx, fidx: usize) -> Option<(u32, MirSlot)> with div {
    let Option::Some(TyShape::Agg(r)) = core_fun.spec.types.get(agg_ty.index() as usize) else {
        return Option::None;
    };
    let mut woff: u32 = 0u32;
    for i in 0usize..r.len() {
        let Option::Some(ft) = r.get(i) else { return Option::None; };
        let fsh = core_ty_slot_shape(core_fun, *ft);
        if i == fidx {
            return Option::Some((woff, fsh));
        }
        woff += fsh.n_words;
    }
    Option::None
}

/// Whether a value of type `ty` holds a fixed array (`arr`) or a slice (`!arr`) by value.
fn ty_holds(core_fun: &FunArena<CoreDX>, ty: TyIx, arr: bool) -> bool with div {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Arr(el, _)) => arr || ty_holds(core_fun, *el, arr),
        Option::Some(TyShape::Slice(_)) => !arr,
        Option::Some(TyShape::Agg(r)) => {
            for i in 0usize..r.len() {
                if let Option::Some(ft) = r.get(i) {
                    if ty_holds(core_fun, *ft, arr) { return true; }
                }
            }
            false
        }
        Option::Some(TyShape::Param(_)) => true,
        _ => false,
    }
}

/// Packs a literal array (string and byte-string constants) into little-endian frame words.
fn pack_lit(vals: &[Val]) -> Option<(Vec<u64>, u32)> with Alloc {
    let mut eb: u32 = 1u32;
    let mut words: Vec<u64> = Vec::new();
    for i in 0usize..vals.len() {
        let (v, b) = match &vals[i] {
            Val::Word(W::W8, n) => (*n, 1u32),
            Val::Word(W::W16, n) => (*n, 2u32),
            Val::Word(W::W32, n) => (*n, 4u32),
            Val::Word(W::W64, n) => (*n, 8u32),
            Val::Bool(x) => (if *x { 1u64 } else { 0u64 }, 1u32),
            _ => return Option::None,
        };
        if i > 0usize && b != eb { return Option::None; }
        eb = b;
        let at = i * (b as usize);
        if at / 8usize >= words.len() { words.push(0u64); }
        let sh = u32::truncate(at % 8usize) * 8u32;
        words.update(at / 8usize, |w| *w = *w | (v << sh));
    }
    if words.len() == 0usize { words.push(0u64); }
    Option::Some((words, eb))
}

fn lookup_core_fun(core_out: &CoreElabOutput, fid: FunId) -> Option<usize> {
    for cfi in 0usize..core_out.prog.funs.entries.len() {
        if core_out.prog.funs.entries[cfi].0 == fid {
            return Option::Some(cfi);
        }
    }
    Option::None
}

fn lookup_fn_ret_ty(core_out: &CoreElabOutput, fid: FunId) -> Option<TyIx> {
    for mi in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[mi].0 == fid {
            return Option::Some(core_out.fn_ret_meta[mi].2);
        }
    }
    Option::None
}

fn lookup_fn_mut_params(core_out: &CoreElabOutput, fid: FunId) -> Option<usize> {
    for mi in 0usize..core_out.fn_mut_params.len() {
        if core_out.fn_mut_params[mi].0 == fid {
            return Option::Some(mi);
        }
    }
    Option::None
}

fn find_mut_param_pos(core_out: &CoreElabOutput, mp_idx: Option<usize>, param_i: usize) -> Option<usize> {
    if let Option::Some(idx) = mp_idx {
        let mps = &core_out.fn_mut_params[idx].1;
        for k in 0usize..mps.len() {
            if mps[k] == param_i {
                return Option::Some(k);
            }
        }
    }
    Option::None
}

fn lookup_core_blk_opnd_ty(cb: &Block<CoreDX>, opnd: &Opnd<CoreDX>) -> Option<TyIx> {
    match opnd {
        Opnd::Param(p) => {
            if (*p as usize) < cb.params.len() { Option::Some(cb.params[*p as usize]) } else { Option::None }
        }
        Opnd::Res(r) => {
            let target = *r as usize;
            let mut cur: usize = 0usize;
            for ii in 0usize..cb.body.len() {
                let n = cb.body[ii].1.len();
                if target < cur + n {
                    return Option::Some(cb.body[ii].1[target - cur]);
                }
                cur += n;
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// Parameter `ai` of a direct callee, or `None` when the callee is external.
fn callee_param_ty(core_out: &CoreElabOutput, callee: &Callee, ai: usize) -> Option<(usize, TyIx)> {
    let Callee::Direct(cfid) = callee else { return Option::None; };
    let Option::Some(cfi) = lookup_core_fun(core_out, *cfid) else { return Option::None; };
    let cf = &core_out.prog.funs.entries[cfi].1;
    let eb = find_core_blk_idx(cf, cf.entry);
    if eb >= cf.blocks.entries.len() || ai >= cf.blocks.entries[eb].1.params.len() { return Option::None; }
    Option::Some((cfi, cf.blocks.entries[eb].1.params[ai]))
}

/// Layout argument `ai` is passed in: the callee's parameter layout, or for an external callee the
/// operand's own layout with an inline array passed as a `(ptr, len)` slice.
fn call_arg_shape(
    core_out: &CoreElabOutput,
    core_fun: &FunArena<CoreDX>,
    cb: &Block<CoreDX>,
    callee: &Callee,
    arg: &Opnd<CoreDX>,
    ai: usize,
) -> MirSlot with div {
    if let Option::Some((cfi, pty)) = callee_param_ty(core_out, callee, ai) {
        return core_ty_slot_shape(&core_out.prog.funs.entries[cfi].1, pty);
    }
    let sh = match lookup_core_blk_opnd_ty(cb, arg) {
        Option::Some(t) => core_ty_slot_shape(core_fun, t),
        Option::None => match arg {
            Opnd::Lit(Val::Arr(_)) => slice_slot(1u32, TyIx::new(u32::MAX)),
            _ => plain_slot(1u32),
        },
    };
    if sh.is_arr { slice_slot(sh.elem_bytes, sh.ty) } else { sh }
}

// ---- Liveness And Borrow Analysis --------------------------------------------------------------------

fn mark_core_opnd_param_live(opnd: &Opnd<CoreDX>, live: &mut Vec<bool>) -> bool {
    if let Opnd::Param(p) = opnd {
        let pi = *p as usize;
        if pi < live.len() && !live[pi] {
            live.update(pi, |x| *x = true);
            return true;
        }
    }
    false
}

/// Backward liveness of block parameters, indexed like `core_fun.blocks`; entry parameters are all
/// live. Dead carried locals get no stack slot and no edge copies.
fn core_live_params(core_fun: &FunArena<CoreDX>) -> Vec<Vec<bool>> with Alloc + div {
    let blks = &core_fun.blocks.entries;
    let entry = find_core_blk_idx(core_fun, core_fun.entry);
    let mut live: Vec<Vec<bool>> = Vec::with_capacity(blks.len());
    let mut total: usize = 0usize;
    for bi in 0usize..blks.len() {
        let n = blks[bi].1.params.len();
        let mut lv: Vec<bool> = Vec::with_capacity(n);
        for _ in 0usize..n { lv.push(bi == entry); }
        total += n;
        live.push(lv);
    }
    let mut changed = true;
    let mut rounds: usize = 0usize;
    // Every round that changes anything marks at least one more parameter live.
    while changed && rounds <= total
        decreases total + 1usize - rounds
    {
        changed = false;
        rounds += 1usize;
        for bi in 0usize..blks.len() {
            if bi == entry { continue; }
            let cb = &blks[bi].1;
            let mut mine = live[bi].clone();
            let mut chg = false;
            for ii in 0usize..cb.body.len() {
                match &cb.body[ii].0 {
                    Inst::Op(_, args) | Inst::Call(_, args) => {
                        for ai in 0usize..args.len() {
                            if mark_core_opnd_param_live(&args[ai], &mut mine) { chg = true; }
                        }
                    }
                    Inst::CallInd(callee, args) => {
                        if mark_core_opnd_param_live(callee, &mut mine) { chg = true; }
                        for ai in 0usize..args.len() {
                            if mark_core_opnd_param_live(&args[ai], &mut mine) { chg = true; }
                        }
                    }
                }
            }
            let (uses, edges) = core_term_parts(&cb.term);
            for ui in 0usize..uses.len() {
                if mark_core_opnd_param_live(&uses[ui], &mut mine) { chg = true; }
            }
            for ei in 0usize..edges.len() {
                let tdi = find_core_blk_idx(core_fun, edges[ei].0);
                if tdi >= blks.len() { continue; }
                let eargs = &edges[ei].1;
                for ai in 0usize..eargs.len() {
                    if ai < live[tdi].len() && live[tdi][ai] {
                        if mark_core_opnd_param_live(&eargs[ai], &mut mine) { chg = true; }
                    }
                }
            }
            if chg {
                live.update(bi, |x| *x = mine);
                changed = true;
            }
        }
    }
    live
}

/// A slice-holding value that may point into this function's own frame.
const TAINT_LOCAL: u64 = 1u64;
/// A sub-slice whose base `core_build` did not havoc: passing it by `&mut` is not written back by
/// the proof model (`f(&mut a[1..3])`).
const TAINT_SUB: u64 = 2u64;
/// A slice that may not be written through (shared, or not from a `&mut [T]` parameter): the proof
/// model never writes such a write back to the array behind it.
const TAINT_RO: u64 = 4u64;
/// Bits from here on name the blocks whose slots a slice points into. Those slots are overwritten
/// when the block runs again, so the slice must be dead by then.
const TAINT_ORIGIN0: u64 = 8u64;
const MAX_ORIGINS: u32 = 61u32;

/// The origin bit of block `bi`, assigned on first use.
fn origin_bit(origins: &mut Vec<u64>, used: &mut u32, bi: usize) -> Result<u64, String> with Alloc {
    if origins[bi] == 0u64 {
        if *used >= MAX_ORIGINS {
            return Result::Err(String::from_str("too many blocks take slices of local arrays"));
        }
        let bit = TAINT_ORIGIN0 << *used;
        origins.update(bi, |x| *x = bit);
        *used += 1u32;
    }
    Result::Ok(origins[bi])
}

/// `Select(true, x, x)`, the havoc `core_build` emits after a `&mut` borrow of root `x`.
fn havoc_root(inst: &Inst<CoreDX>) -> Option<Opnd<CoreDX>> with Alloc {
    let Inst::Op(t, args) = inst else { return Option::None; };
    let CoreOp::Select = t.op else { return Option::None; };
    if args.len() != 3usize || !same_value(&args[1usize], &args[2usize]) { return Option::None; }
    let Opnd::Lit(Val::Bool(true)) = &args[0usize] else { return Option::None; };
    Option::Some(args[1usize].clone())
}

fn same_value(a: &Opnd<CoreDX>, b: &Opnd<CoreDX>) -> bool {
    match (a, b) {
        (Opnd::Param(x), Opnd::Param(y)) => *x == *y,
        (Opnd::Res(x), Opnd::Res(y)) => *x == *y,
        _ => false,
    }
}

/// The instruction of `cb` that defines block result `r`.
fn def_inst(cb: &Block<CoreDX>, r: u32) -> Option<usize> {
    let mut first: usize = 0usize;
    for ii in 0usize..cb.body.len() {
        first += cb.body[ii].1.len();
        if (r as usize) < first { return Option::Some(ii); }
    }
    Option::None
}

/// Instructions projecting `v` out of `root` (`Get`/`Take`/`Index`), leaf first.
fn place_chain(cb: &Block<CoreDX>, v: &Opnd<CoreDX>, root: &Opnd<CoreDX>) -> Option<Vec<usize>> with Alloc {
    let mut cur = v.clone();
    let mut chain: Vec<usize> = Vec::new();
    while !same_value(&cur, root)
        decreases cb.body.len() + 1usize - chain.len()
    {
        let Opnd::Res(r) = cur else { return Option::None; };
        let Option::Some(j) = def_inst(cb, r) else { return Option::None; };
        let Inst::Op(t, args) = &cb.body[j].0 else { return Option::None; };
        match t.op {
            CoreOp::Get(_) | CoreOp::Take(_) | CoreOp::Index | CoreOp::IndexU(_) => {}
            _ => return Option::None,
        }
        if chain.len() >= cb.body.len() { return Option::None; }
        chain.push(j);
        cur = args[0usize].clone();
    }
    Option::Some(chain)
}

fn opnd_is_array(core_fun: &FunArena<CoreDX>, cb: &Block<CoreDX>, v: &Opnd<CoreDX>) -> bool with div {
    if let Opnd::Lit(Val::Arr(_)) = v { return true; }
    match lookup_core_blk_opnd_ty(cb, v) {
        Option::Some(t) => core_ty_slot_shape(core_fun, t).is_arr,
        Option::None => false,
    }
}

fn opnd_taint(v: &Opnd<CoreDX>, params: &[u64], results: &[u64]) -> u64 {
    match v {
        Opnd::Param(p) => if (*p as usize) < params.len() { params[*p as usize] } else { 0u64 },
        Opnd::Res(r) => if (*r as usize) < results.len() { results[*r as usize] } else { 0u64 },
        Opnd::Lit(_) => 0u64,
    }
}

/// Layout argument `a` of instruction `k` is stored as, for the ops that store operands.
fn arg_want_shape(core_fun: &FunArena<CoreDX>, cb: &Block<CoreDX>, k: usize, a: usize) -> Option<MirSlot> with div {
    let Inst::Op(t, args) = &cb.body[k].0 else { return Option::None; };
    if cb.body[k].1.len() == 0usize { return Option::None; }
    let rty = cb.body[k].1[0usize];
    match t.op {
        CoreOp::Make(_, _) | CoreOp::ArrSplat(_) => match core_fun.spec.types.get(rty.index() as usize) {
            Option::Some(TyShape::Arr(el, _)) => Option::Some(core_ty_slot_shape(core_fun, *el)),
            _ => match agg_field_shape(core_fun, rty, a) {
                Option::Some((_, f)) => Option::Some(f),
                Option::None => Option::None,
            },
        },
        CoreOp::SetField(f) => match agg_field_shape(core_fun, rty, f as usize) {
            Option::Some((_, fsh)) => if a == 1usize { Option::Some(fsh) } else { Option::None },
            Option::None => Option::None,
        },
        CoreOp::Select => if a >= 1usize { Option::Some(core_ty_slot_shape(core_fun, rty)) } else { Option::None },
        CoreOp::Update | CoreOp::UpdateU(_) => {
            if a != 2usize { return Option::None; }
            match lookup_core_blk_opnd_ty(cb, &args[0usize]) {
                Option::Some(bt) => elem_shape(core_fun, bt),
                Option::None => Option::None,
            }
        }
        _ => Option::None,
    }
}

/// Whether callee parameter `ai` is a true slice `[T]`, not a struct that collapses to one, whose
/// elements hold no slice.
fn callee_plain_slice(core_out: &CoreElabOutput, callee: &Callee, ai: usize) -> bool with div {
    let Option::Some((cfi, pty)) = callee_param_ty(core_out, callee, ai) else { return false; };
    let cf = &core_out.prog.funs.entries[cfi].1;
    let Option::Some(TyShape::Slice(el)) = cf.spec.types.get(pty.index() as usize) else { return false; };
    !ty_holds(cf, *el, false)
}

/// Fails closed on borrows the inline representation cannot honour, and returns for each `&mut`
/// sub-slice of an array nested in its root (`&mut st.buf[..]`, `&mut grid[i][..]`) the projection
/// chain that takes the slice from the root's own storage (`(block, SubSlice inst, chain)`).
fn analyze_borrows(
    core_out: &CoreElabOutput,
    core_fun: &FunArena<CoreDX>,
    fid: FunId,
    strict: bool,
    live: &[Vec<bool>],
) -> Result<Vec<(usize, usize, Vec<usize>)>, String> with Alloc + div {
    let blks = &core_fun.blocks.entries;
    let mut places: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    for bi in 0usize..blks.len() {
        let cb = &blks[bi].1;
        let mut first: usize = 0usize;
        for k in 1usize..cb.body.len() {
            let prev_res = first;
            first += cb.body[k - 1usize].1.len();
            let Option::Some(root) = havoc_root(&cb.body[k].0) else { continue; };
            let Inst::Op(t, args) = &cb.body[k - 1usize].0 else { continue; };
            match t.op {
                CoreOp::SubSlice => {
                    if let Opnd::Lit(_) = &args[0usize] {
                        return Result::Err(String::from_str("unsupported `&mut` borrow of a literal array"));
                    }
                    if opnd_is_array(core_fun, cb, &args[0usize]) {
                        if let Option::Some(chain) = place_chain(cb, &args[0usize], &root) {
                            if chain.len() > 0usize { places.push((bi, k - 1usize, chain)); }
                        }
                    }
                }
                CoreOp::Get(_) | CoreOp::Take(_) | CoreOp::Index | CoreOp::IndexU(_) => {
                    if cb.body[k - 1usize].1.len() > 0usize && ty_holds(core_fun, cb.body[k - 1usize].1[0usize], true) {
                        if let Option::Some(_) = place_chain(cb, &Opnd::Res(u32::truncate(prev_res)), &root) {
                            return Result::Err(String::from_str("unsupported `&mut` borrow of an array element or field"));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Least fixpoint of the taint bits over block parameters.
    let ret_ty = lookup_fn_ret_ty(core_out, fid);
    let mp_idx = lookup_fn_mut_params(core_out, fid);
    let entry = find_core_blk_idx(core_fun, core_fun.entry);
    let mut tp: Vec<Vec<u64>> = Vec::with_capacity(blks.len());
    let mut origins: Vec<u64> = Vec::with_capacity(blks.len());
    let mut used: u32 = 0u32;
    let mut bound: usize = 1usize;
    for bi in 0usize..blks.len() {
        let mut z: Vec<u64> = Vec::with_capacity(blks[bi].1.params.len());
        for _ in 0usize..blks[bi].1.params.len() { z.push(0u64); }
        bound += 64usize * z.len();
        tp.push(z);
        origins.push(0u64);
    }
    if entry < blks.len() {
        for pi in 0usize..blks[entry].1.params.len() {
            let pty = blks[entry].1.params[pi];
            let writable = find_mut_param_pos(core_out, mp_idx, pi).is_some() && core_ty_slot_shape(core_fun, pty).is_slice;
            if !writable && ty_holds(core_fun, pty, false) {
                tp.update(entry, |row| row.update(pi, |x| *x = TAINT_RO));
            }
        }
    }
    let mut changed = true;
    let mut rounds: usize = 0usize;
    while changed && rounds <= bound
        decreases bound + 1usize - rounds
    {
        changed = false;
        rounds += 1usize;
        for bi in 0usize..blks.len() {
            let cb = &blks[bi].1;
            let mut tr: Vec<u64> = Vec::new();
            for k in 0usize..cb.body.len() {
                let mut u: u64 = 0u64;
                match &cb.body[k].0 {
                    Inst::Op(t, args) => {
                        for a in 0usize..args.len() {
                            let mut ta = opnd_taint(&args[a], tp[bi].as_slice(), tr.as_slice());
                            if let Option::Some(w) = arg_want_shape(core_fun, cb, k, a) {
                                if w.is_slice && opnd_is_array(core_fun, cb, &args[a]) {
                                    ta = ta | TAINT_LOCAL;
                                    if let Opnd::Lit(_) = &args[a] {} else { ta = ta | origin_bit(&mut origins, &mut used, bi)?; }
                                }
                            }
                            let writes = match t.op {
                                CoreOp::Update | CoreOp::UpdateU(_) => !opnd_is_array(core_fun, cb, &args[0usize]),
                                _ => false,
                            };
                            if writes && a == 0usize && (ta & (TAINT_RO | TAINT_LOCAL)) != 0u64 {
                                return Result::Err(String::from_str("unsupported write through a shared or local slice"));
                            }
                            if writes && a == 2usize && (ta & TAINT_LOCAL) != 0u64 {
                                return Result::Err(String::from_str("unsupported store of a reference to a local through a slice"));
                            }
                            u = u | ta;
                        }
                        if let CoreOp::SubSlice = t.op {
                            let base_is_slice = match lookup_core_blk_opnd_ty(cb, &args[0usize]) {
                                Option::Some(bt) => core_ty_slot_shape(core_fun, bt).is_slice,
                                Option::None => false,
                            };
                            if !base_is_slice {
                                u = u | TAINT_LOCAL;
                                if let Opnd::Lit(_) = &args[0usize] {} else { u = u | origin_bit(&mut origins, &mut used, bi)?; }
                            }
                            let havoced = k + 1usize < cb.body.len() && havoc_root(&cb.body[k + 1usize].0).is_some();
                            // A reference stored through the view would not reach the taint of its array.
                            let nested = match core_fun.spec.types.get(cb.body[k].1[0usize].index() as usize) {
                                Option::Some(TyShape::Slice(el)) => ty_holds(core_fun, *el, false),
                                _ => true,
                            };
                            if strict && (!havoced || nested) { u = u | TAINT_SUB; }
                        }
                    }
                    Inst::Call(callee, args) => {
                        let cmp = match callee {
                            Callee::Direct(c) => lookup_fn_mut_params(core_out, *c),
                            Callee::Extern(_) => Option::None,
                        };
                        let mut at: Vec<u64> = Vec::with_capacity(args.len());
                        for a in 0usize..args.len() {
                            let mut ta = opnd_taint(&args[a], tp[bi].as_slice(), tr.as_slice());
                            let w = call_arg_shape(core_out, core_fun, cb, callee, &args[a], a);
                            let converted = w.is_slice && opnd_is_array(core_fun, cb, &args[a]);
                            if find_mut_param_pos(core_out, cmp, a).is_some() {
                                if (ta & TAINT_SUB) != 0u64 {
                                    return Result::Err(String::from_str("unsupported `&mut` sub-slice argument (the proof model does not write it back)"));
                                }
                                if w.is_slice && !converted && (ta & (TAINT_RO | TAINT_LOCAL)) != 0u64 {
                                    return Result::Err(String::from_str("unsupported `&mut` argument through a shared or local slice"));
                                }
                            }
                            if converted {
                                ta = ta | TAINT_LOCAL;
                                if let Opnd::Lit(_) = &args[a] {} else { ta = ta | origin_bit(&mut origins, &mut used, bi)?; }
                            }
                            at.push(ta);
                            u = u | ta;
                        }
                        // Output 0 is the return value; output `1 + k` the new value of the `k`-th `&mut`
                        // argument.
                        for oi in 0usize..cb.body[k].1.len() {
                            let mut out_t = u | TAINT_RO;
                            if oi >= 1usize {
                                if let Option::Some(mi) = cmp {
                                    let mps = &core_out.fn_mut_params[mi].1;
                                    if oi - 1usize < mps.len() && mps[oi - 1usize] < args.len() {
                                        let a = mps[oi - 1usize];
                                        if call_arg_shape(core_out, core_fun, cb, callee, &args[a], a).is_slice {
                                            out_t = at[a];
                                            // A callee cannot rebind a `&mut [T]`, but may store references in
                                            // its elements, or rebind a struct that collapses to slice shape.
                                            if !callee_plain_slice(core_out, callee, a) { out_t = out_t | (u - (u & (TAINT_SUB | TAINT_RO))); }
                                        }
                                    }
                                }
                            }
                            tr.push(if ty_holds(core_fun, cb.body[k].1[oi], false) { out_t } else { 0u64 });
                        }
                        continue;
                    }
                    Inst::CallInd(_, _) => {}
                }
                for oi in 0usize..cb.body[k].1.len() {
                    tr.push(if ty_holds(core_fun, cb.body[k].1[oi], false) { u } else { 0u64 });
                }
            }
            let (uses, edges) = core_term_parts(&cb.term);
            if let Term::Return(_) = &cb.term {
                for v in 0usize..uses.len() {
                    let want: Option<TyIx> = if v == 0usize {
                        ret_ty
                    } else if let Option::Some(mi) = mp_idx {
                        let mps = &core_out.fn_mut_params[mi].1;
                        if v <= mps.len() && mps[v - 1usize] < blks[entry].1.params.len() {
                            Option::Some(blks[entry].1.params[mps[v - 1usize]])
                        } else {
                            Option::None
                        }
                    } else {
                        Option::None
                    };
                    let Option::Some(wt) = want else { continue; };
                    if !ty_holds(core_fun, wt, false) { continue; }
                    let mut t = opnd_taint(&uses[v], tp[bi].as_slice(), tr.as_slice());
                    if core_ty_slot_shape(core_fun, wt).is_slice && opnd_is_array(core_fun, cb, &uses[v]) { t = t | TAINT_LOCAL; }
                    if (t & TAINT_LOCAL) != 0u64 {
                        return Result::Err(String::from_str("unsupported return of a reference into the function's own frame"));
                    }
                }
            }
            for ei in 0usize..edges.len() {
                let tdi = find_core_blk_idx(core_fun, edges[ei].0);
                if tdi >= blks.len() { continue; }
                let eargs = &edges[ei].1;
                for a in 0usize..eargs.len() {
                    if a >= tp[tdi].len() || !live[tdi][a] || !ty_holds(core_fun, blks[tdi].1.params[a], false) { continue; }
                    let mut t = opnd_taint(&eargs[a], tp[bi].as_slice(), tr.as_slice());
                    if core_ty_slot_shape(core_fun, blks[tdi].1.params[a]).is_slice && opnd_is_array(core_fun, cb, &eargs[a]) {
                        t = t | TAINT_LOCAL;
                        if let Opnd::Lit(_) = &eargs[a] {} else { t = t | origin_bit(&mut origins, &mut used, bi)?; }
                    }
                    if (t & origins[tdi]) != 0u64 {
                        return Result::Err(String::from_str("unsupported slice of a local array that is still used when its storage is reused"));
                    }
                    let old = tp[tdi][a];
                    if (old | t) != old {
                        tp.update(tdi, |row| row.update(a, |x| *x = old | t));
                        changed = true;
                    }
                }
            }
        }
    }
    if changed {
        return Result::Err(String::from_str("borrow analysis did not converge"));
    }
    Result::Ok(places)
}

/// Terminator operands read by the block itself, and its outgoing edges.
fn core_term_parts(term: &Term<CoreDX>) -> (Vec<Opnd<CoreDX>>, Vec<(u32, Vec<Opnd<CoreDX>>)>) with Alloc {
    let mut uses: Vec<Opnd<CoreDX>> = Vec::new();
    let mut edges: Vec<(u32, Vec<Opnd<CoreDX>>)> = Vec::new();
    match term {
        Term::Jump(e) => { edges.push((e.to, e.args.clone())); }
        Term::Branch(c, te, fe) => {
            uses.push(c.clone());
            edges.push((te.to, te.args.clone()));
            edges.push((fe.to, fe.args.clone()));
        }
        Term::Switch(s, cases, def_e) => {
            uses.push(s.clone());
            for ci in 0usize..cases.entries.len() {
                edges.push((cases.entries[ci].1.to, cases.entries[ci].1.args.clone()));
            }
            edges.push((def_e.to, def_e.args.clone()));
        }
        Term::Return(vals) => { uses = vals.clone(); }
        Term::TailCall(_, args) => { uses = args.clone(); }
        Term::Trap(_) => {}
    }
    (uses, edges)
}

// ---- Inline Value Moves ------------------------------------------------------------------------------

fn emit_load_mir_word(
    cg: &mut FnCodegen,
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    reg: u32,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) with Alloc {
    match lookup_mir_opnd_slot(opnd, p_slots, r_slots) {
        Option::Some(s) => cg.emit_ldr_sp(reg, s.off),
        Option::None => match opnd {
            Opnd::Lit(MirValX::Word64(_, v)) => cg.emit_imm64(reg, *v),
            Opnd::Lit(MirValX::Ptr(a)) => cg.emit_imm64(reg, *a),
            Opnd::Lit(MirValX::Bool(b)) => cg.emit_imm64(reg, if *b { 1u64 } else { 0u64 }),
            Opnd::Lit(MirValX::Unit) | Opnd::Lit(MirValX::TokRef(_)) => cg.emit_mov_reg(W::W64, reg, 31u32),
            _ => cg.fail("unsupported literal or operand in the A64 backend"),
        },
    }
}

/// Writes literal words into a fresh buffer below `x29`, never reused (slices into it stay valid for
/// the whole activation), and leaves its address in `rd` (not `x11`).
fn emit_lit_buf(cg: &mut FnCodegen, rd: u32, words: &[u64]) with Alloc {
    cg.lit_bytes += u32::truncate(words.len()) * 8u32;
    let off = cg.lit_bytes;
    cg.emit_add_sub_imm(W::W64, true, false, rd, 29u32, off / 4096u32, true);
    cg.emit_add_sub_imm(W::W64, true, false, rd, rd, off % 4096u32, false);
    for i in 0usize..words.len() {
        cg.emit_imm64(11u32, words[i]);
        cg.emit_ldst_uoff(W::W64, false, 11u32, rd, u32::truncate(i) * 8u32);
    }
}

/// Copies slot `src` into slot `dst`; an inline array copied into a slice becomes `(address, len)`.
fn emit_store_slot(cg: &mut FnCodegen, dst: MirSlot, src: MirSlot) with Alloc {
    if dst.is_slice && src.is_arr {
        if dst.elem_bytes != src.elem_bytes { cg.fail("array to slice element layout mismatch"); }
        cg.emit_addr_sp(9u32, src.off);
        cg.emit_str_sp(9u32, dst.off);
        cg.emit_imm64(9u32, src.arr_n as u64);
        cg.emit_str_sp(9u32, dst.off + 8u32);
    } else if (dst.is_arr && src.is_slice) || src.n_words > dst.n_words {
        cg.fail("value does not fit its destination layout");
    } else {
        if src.off != dst.off { cg.emit_copy_words_sp(dst.off, src.off, src.n_words); }
        for wi in src.n_words..dst.n_words { cg.emit_str_sp(31u32, dst.off + wi * 8u32); }
    }
}

/// Writes operand `opnd` into slot `dst`.
fn emit_store_val(
    cg: &mut FnCodegen,
    dst: MirSlot,
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) with Alloc {
    if let Option::Some(src) = lookup_mir_opnd_slot(opnd, p_slots, r_slots) {
        emit_store_slot(cg, dst, src);
        return;
    }
    if let Opnd::Lit(l) = opnd {
        let fits = match l {
            MirValX::Arr(_) => dst.is_arr || dst.is_slice,
            MirValX::Bool(_) => dst.n_words == 1u32 && !dst.is_arr && !dst.is_slice,
            _ => !dst.is_arr && !dst.is_slice,
        };
        if !fits { cg.fail("literal does not fit its destination layout"); }
    }
    if let Opnd::Lit(MirValX::Arr(vals)) = opnd {
        let Option::Some((words, eb)) = pack_lit(vals.as_slice()) else {
            cg.fail("unsupported array literal");
            return;
        };
        if dst.is_slice && dst.elem_bytes == eb {
            emit_lit_buf(cg, 9u32, words.as_slice());
            cg.emit_str_sp(9u32, dst.off);
            cg.emit_imm64(9u32, vals.len() as u64);
            cg.emit_str_sp(9u32, dst.off + 8u32);
        } else if dst.is_arr && dst.elem_bytes == eb && dst.arr_n as usize == vals.len() {
            for i in 0usize..words.len() {
                cg.emit_imm64(9u32, words[i]);
                cg.emit_str_sp(9u32, dst.off + u32::truncate(i) * 8u32);
            }
        } else {
            cg.fail("array literal does not fit its destination layout");
        }
        return;
    }
    emit_load_mir_word(cg, opnd, 9u32, p_slots, r_slots);
    cg.emit_str_sp(9u32, dst.off);
    for wi in 1u32..dst.n_words { cg.emit_str_sp(31u32, dst.off + wi * 8u32); }
}

/// Loads the element address of container `opnd` into `x9` and its length into `x10`; returns the
/// element size.
fn emit_load_base(
    cg: &mut FnCodegen,
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) -> u32 with Alloc {
    if let Option::Some(s) = lookup_mir_opnd_slot(opnd, p_slots, r_slots) {
        if s.is_arr {
            cg.emit_addr_sp(9u32, s.off);
            cg.emit_imm64(10u32, s.arr_n as u64);
        } else if s.is_slice {
            cg.emit_ldr_sp(9u32, s.off);
            cg.emit_ldr_sp(10u32, s.off + 8u32);
        } else {
            cg.fail("indexing a value that is neither an array nor a slice");
        }
        return s.elem_bytes;
    }
    if let Opnd::Lit(MirValX::Arr(vals)) = opnd {
        if let Option::Some((words, eb)) = pack_lit(vals.as_slice()) {
            emit_lit_buf(cg, 9u32, words.as_slice());
            cg.emit_imm64(10u32, vals.len() as u64);
            return eb;
        }
    }
    cg.fail("unsupported array literal");
    8u32
}

/// Loads or stores `x12` at `[x9 + x11 * eb]` for a scalar-sized element.
fn emit_ldst_elem_reg(cg: &mut FnCodegen, eb: u32, is_load: bool) with Alloc {
    if eb == 1u32 { cg.emit_ldst_reg(W::W8, is_load, 12u32, 9u32, 11u32, false); }
    else if eb == 2u32 { cg.emit_ldst_reg(W::W16, is_load, 12u32, 9u32, 11u32, true); }
    else if eb == 4u32 { cg.emit_ldst_reg(W::W32, is_load, 12u32, 9u32, 11u32, true); }
    else { cg.emit_ldst_reg(W::W64, is_load, 12u32, 9u32, 11u32, true); }
}

/// `reg_dst = reg_base + x11 * eb` (clobbers `x13`).
fn emit_elem_addr(cg: &mut FnCodegen, reg_dst: u32, reg_base: u32, eb: u32) with Alloc {
    cg.emit_imm64(13u32, eb as u64);
    cg.emit_alu_reg(W::W64, Bin::Mul, false, 13u32, 11u32, 13u32);
    cg.emit_alu_reg(W::W64, Bin::Add, false, reg_dst, reg_base, 13u32);
}

fn emit_copy_edge_args(
    cg: &mut FnCodegen,
    edge_args: &[Opnd<MirD<DefaultOracle, EmptyExts>>],
    src_p_slots: &[MirSlot],
    src_r_slots: &[MirSlot],
    dst_p_slots: &[MirSlot],
    is_self_edge: bool,
) with Alloc {
    let n = if edge_args.len() < dst_p_slots.len() { edge_args.len() } else { dst_p_slots.len() };
    // Distinct blocks have disjoint parameter slots; a self-edge stages through scratch slots first so
    // that cyclic swaps never clobber.
    let mut staged: Vec<MirSlot> = Vec::with_capacity(n);
    for i in 0usize..n {
        let mut t = dst_p_slots[i];
        if t.n_words != 0u32 {
            if is_self_edge { t.off = cg.alloc_stack(t.n_words * 8u32); }
            emit_store_val(cg, t, &edge_args[i], src_p_slots, src_r_slots);
        }
        staged.push(t);
    }
    if is_self_edge {
        for i in 0usize..n {
            cg.emit_copy_words_sp(dst_p_slots[i].off, staged[i].off, dst_p_slots[i].n_words);
        }
    }
}
fn find_mir_blk_dense(id_map: &[(u32, usize)], orig: u32) -> Option<usize> {
    for i in 0usize..id_map.len() {
        if id_map[i].0 == orig {
            return Option::Some(id_map[i].1);
        }
    }
    Option::None
}

fn lookup_mir_opnd_slot(
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) -> Option<MirSlot> {
    match opnd {
        Opnd::Param(p) => {
            let i = *p as usize;
            if i < p_slots.len() { Option::Some(p_slots[i]) } else { Option::None }
        }
        Opnd::Res(r) => {
            let i = *r as usize;
            if i < r_slots.len() { Option::Some(r_slots[i]) } else { Option::None }
        }
        Opnd::Lit(_) => Option::None,
    }
}

fn cmp_rel_to_a64_cond(rel: CmpRel, sg: Sg) -> A64CondX {
    match (rel, sg) {
        (CmpRel::Eq, _) => A64CondX::Eq,
        (CmpRel::Ne, _) => A64CondX::Ne,
        (CmpRel::Lt, Sg::U) => A64CondX::Cc,
        (CmpRel::Le, Sg::U) => A64CondX::Ls,
        (CmpRel::Lt, Sg::S) => A64CondX::Lt,
        (CmpRel::Le, Sg::S) => A64CondX::Le,
    }
}

fn signed_int_min_u64(w: W) -> u64 {
    match w {
        W::W8 => 0xffff_ffff_ffff_ff80u64,
        W::W16 => 0xffff_ffff_ffff_8000u64,
        W::W32 => 0xffff_ffff_8000_0000u64,
        W::W64 => 0x8000_0000_0000_0000u64,
    }
}

fn prim_key_is_signed(pk: PrimKey) -> bool {
    match pk {
        PrimKey::ArithWrap(_, Sg::S, _) | PrimKey::ArithFolded(_, Sg::S, _) => true,
        _ => false,
    }
}

/// How a MIR call is realised.
enum CallTarget {
    /// A function compiled into this object, or a declared `extern`: the symbol keeps its name.
    Linked,
    /// An import the program does not declare (a std contract, or a name elaboration could not
    /// resolve). Its symbol goes into a reserved namespace, so no library or object can bind it
    /// by accident: linking fails instead.
    Unlinked,
    /// The `trap`/`unreachable` intrinsic, which has no linkable symbol.
    Trap,
}

/// The source path recorded for an external callee of `caller`, or `""`.
fn extern_callee_path(core_out: &CoreElabOutput, caller: FunId, eid: ExternId) -> String with Alloc {
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == caller {
            let eps = &core_out.names.entries[ni].1.extern_paths.entries;
            for ei in 0usize..eps.len() {
                if eps[ei].0.raw() == eid.raw() { return eps[ei].1.clone(); }
            }
        }
    }
    String::new()
}

fn call_target(
    core_out: &CoreElabOutput,
    caller: FunId,
    callee: &Callee,
    declared_externs: &[ExternId],
) -> Result<CallTarget, String> with Alloc {
    let Callee::Extern(eid) = callee else { return Result::Ok(CallTarget::Linked); };
    for i in 0usize..declared_externs.len() {
        if declared_externs[i].raw() == eid.raw() { return Result::Ok(CallTarget::Linked); }
    }
    let path = extern_callee_path(core_out, caller, *eid);
    let p = path.as_str();
    if p == "trap" || p == "unreachable" || p == "lang::trap::trap" || p == "lang::trap::unreachable" {
        Result::Ok(CallTarget::Trap)
    } else if p.is_empty() {
        // The callee expression was dropped, so its effects would be too.
        Result::Err(String::from_str("unsupported call through a value"))
    } else {
        Result::Ok(CallTarget::Unlinked)
    }
}

fn intern_extern_sym_name(
    core_out: &CoreElabOutput,
    fid: FunId,
    eid: ExternId,
    linked: bool,
    ext_sym_names: &mut Vec<String>,
) -> u64 with Alloc {
    let raw_name = extern_callee_path(core_out, fid, eid);
    let mut sym = String::new();
    if !linked { sym.push_str("tl$unlinked$"); }
    if raw_name.is_empty() {
        sym.push_str("ext_");
        let mut v = eid.raw();
        if v == 0u64 {
            sym.push('0');
        } else {
            let mut rev = Vec::<u8>::new();
            while v > 0u64 decreases v {
                rev.push(u8::truncate(48u64 + (v % 10u64)));
                v /= 10u64;
            }
            let mut ri = rev.len();
            while ri > 0usize decreases ri {
                ri -= 1usize;
                sym.push(rev[ri] as char);
            }
        }
    } else {
        let bs = raw_name.as_bytes();
        for bi in 0usize..bs.len() {
            let c = bs[bi];
            let ok = (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || (c >= b'0' && c <= b'9') || c == b'_';
            sym.push(if ok { c as char } else { '_' });
        }
    }
    intern_sym(ext_sym_names, sym)
}

fn intern_sym(ext_sym_names: &mut Vec<String>, sym: String) -> u64 with Alloc {
    for i in 0usize..ext_sym_names.len() {
        if ext_sym_names[i].as_str() == sym.as_str() {
            return i as u64;
        }
    }
    let idx = ext_sym_names.len() as u64;
    ext_sym_names.push(sym);
    idx
}

/// Whether operand 0 of Core instruction `k` is a container elaboration lowered to a bare
/// word: an external type (`std::Vec` in a single-file build) with no layout here.
fn is_opaque_container(core_fun: &FunArena<CoreDX>, cb: &Block<CoreDX>, k: usize) -> bool {
    let Inst::Op(_, cargs) = &cb.body[k].0 else { return false; };
    if cargs.len() == 0usize { return false; }
    let Option::Some(t) = lookup_core_blk_opnd_ty(cb, &cargs[0usize]) else { return false; };
    match core_fun.spec.types.get(t.index() as usize) {
        Option::Some(TyShape::Word(_)) => true,
        _ => false,
    }
}

/// Calls the unlinked symbol for an operation of a library type this object does not contain,
/// so the object cannot link instead of guessing the type's layout.
fn emit_unlinked_op(cg: &mut FnCodegen, ext_sym_names: &mut Vec<String>, op: &str) with Alloc {
    let mut sym = String::from_str("tl$unlinked$");
    sym.push_str(op);
    let idx = intern_sym(ext_sym_names, sym);
    let call_off = u32::truncate(cg.words.len()) * 4u32;
    cg.relocs.push(RelocRequest {
        pc_off: call_off,
        kind: A64RelocKind::Bl26,
        target: Callee::Extern(ExternId::from_raw(idx)),
        addend: 0i32,
    });
    cg.emit_bl_placeholder();
}

fn find_core_blk_idx(core_fun: &FunArena<CoreDX>, orig_blk_id: u32) -> usize {
    for cbi in 0usize..core_fun.blocks.entries.len() {
        if core_fun.blocks.entries[cbi].0 == orig_blk_id {
            return cbi;
        }
    }
    core_fun.blocks.entries.len()
}


fn compile_general_mir_fun(
    core_out: &CoreElabOutput,
    lf: &LoweredMirFun,
    rewritten_mir: Option<&FunArena<MirD<DefaultOracle, EmptyExts>>>,
    ext_sym_names: &mut Vec<String>,
    declared_externs: &[ExternId],
    strict_borrows: bool,
) -> Result<(EmittedFun, Option<PccFunArtifact>), String> with Alloc + div {
    let mir_fun = match rewritten_mir {
        Option::Some(rw) => rw,
        Option::None => &lf.mir_fun,
    };
    compile_general_mir_fun_inner(core_out, lf, mir_fun, ext_sym_names, declared_externs, strict_borrows)
}

/// Placeholder offsets of result slots that are assigned during emission.
const OFF_TEMP: u32 = 0xffff_ffffu32;
const OFF_ALIAS: u32 = 0xffff_fffeu32;

fn core_operand_shape(v: &Opnd<CoreDX>, params: &[MirSlot], results: &[MirSlot]) -> MirSlot with Alloc {
    match v {
        Opnd::Param(p) => if (*p as usize) < params.len() { params[*p as usize] } else { plain_slot(1u32) },
        Opnd::Res(r) => if (*r as usize) < results.len() { results[*r as usize] } else { plain_slot(1u32) },
        Opnd::Lit(Val::Arr(vals)) => match pack_lit(vals.as_slice()) {
            Option::Some((_, eb)) => arr_slot(u32::truncate(vals.len()), eb, TyIx::new(u32::MAX)),
            Option::None => plain_slot(1u32),
        },
        Opnd::Lit(_) => plain_slot(1u32),
    }
}

/// Compiles any general framed `LoweredMirFun` (`Core0` + `FunArena<MirDX>`) into AAPCS64 ARM64
/// machine code with ZERO surface-AST reads and ZERO backwards-reconstructed fake PCC certs.
fn compile_general_mir_fun_inner(
    core_out: &CoreElabOutput,
    lf: &LoweredMirFun,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    ext_sym_names: &mut Vec<String>,
    declared_externs: &[ExternId],
    strict_borrows: bool,
) -> Result<(EmittedFun, Option<PccFunArtifact>), String> with Alloc + div {
    if lf.core_fun_idx >= core_out.prog.funs.entries.len() {
        return Result::Err(String::from_str("core_fun_idx out of range"));
    }
    let core_fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[lf.core_fun_idx].1;
    let nblks = mir_fun.blocks.entries.len();
    if nblks == 0usize { return Result::Err(String::from_str("MIR function has zero blocks")); }

    // Order blocks densely with `mir_fun.entry` at index `0`.
    let mut orig_order: Vec<usize> = Vec::with_capacity(nblks);
    let mut entry_pos: Option<usize> = Option::None;
    for bi in 0usize..nblks {
        if mir_fun.blocks.entries[bi].0 == mir_fun.entry {
            entry_pos = Option::Some(bi);
            break;
        }
    }
    let Option::Some(ep) = entry_pos else { return Result::Err(String::from_str("MIR entry block missing")); };
    orig_order.push(ep);
    for bi in 0usize..nblks {
        if bi != ep { orig_order.push(bi); }
    }
    let mut id_map: Vec<(u32, usize)> = Vec::with_capacity(nblks);
    let mut core_of: Vec<usize> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        let orig_blk_id = mir_fun.blocks.entries[orig_order[di]].0;
        id_map.push((orig_blk_id, di));
        let cbi = find_core_blk_idx(core_fun, orig_blk_id);
        let mblk = &mir_fun.blocks.entries[orig_order[di]].1;
        if cbi >= core_fun.blocks.entries.len()
            || core_fun.blocks.entries[cbi].1.body.len() != mblk.body.len()
            || core_fun.blocks.entries[cbi].1.params.len() != mblk.params.len()
        {
            return Result::Err(String::from_str("MIR block does not mirror its Core block"));
        }
        core_of.push(cbi);
    }
    let live = core_live_params(core_fun);
    let places = analyze_borrows(core_out, core_fun, lf.fid, strict_borrows, live.as_slice())?;

    // Pre-scan all `Inst::Call` sites to reserve outgoing AAPCS64 stack-arg area at `[sp, #0..]`
    // for calls with `> 8` argument words (`x0..x7` in registers, args `8..` at `[sp, #(k-8)*8]`).
    let mut max_out_stack_words: u32 = 0u32;
    for di in 0usize..nblks {
        let cb = &core_fun.blocks.entries[core_of[di]].1;
        for k in 0usize..cb.body.len() {
            if let Inst::Call(callee, args) = &cb.body[k].0 {
                let cmp = match callee {
                    Callee::Direct(c) => lookup_fn_mut_params(core_out, *c),
                    Callee::Extern(_) => Option::None,
                };
                let mut aw: u32 = 0u32;
                for ai in 0usize..args.len() {
                    let w = call_arg_shape(core_out, core_fun, cb, callee, &args[ai], ai).n_words;
                    aw += if find_mut_param_pos(core_out, cmp, ai).is_some() || w > 2u32 { 1u32 } else { w };
                }
                if aw > 8u32 && aw - 8u32 > max_out_stack_words { max_out_stack_words = aw - 8u32; }
            }
        }
    }
    let outgoing_arg_bytes = ((max_out_stack_words * 8u32 + 15u32) / 16u32) * 16u32;

    let mut cg = FnCodegen::new(lf.fid, outgoing_arg_bytes);

    // Prologue: `stp x29, x30, [sp, #-16]!; add x29, sp, #0; sub sp, sp, #0` (patched in `finish`)
    cg.emit_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32);
    cg.emit_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false);
    cg.emit_add_sub_imm(W::W64, true, false, 31u32, 31u32, 0u32, false);
    let body_start = cg.words.len();

    let ret_shape = match lookup_fn_ret_ty(core_out, lf.fid) {
        Option::Some(t) => core_ty_slot_shape(core_fun, t),
        Option::None => plain_slot(1u32),
    };
    let mut ret_ptr_slot: Option<u32> = Option::None;
    if ret_shape.n_words > 2u32 {
        let rps = cg.alloc_stack(8u32);
        cg.emit_str_sp(8u32, rps);
        ret_ptr_slot = Option::Some(rps);
    }

    // Pre-allocate stack slots for every block's LIVE parameters only.
    let mut all_p_slots: Vec<Vec<MirSlot>> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        let cb = &core_fun.blocks.entries[core_of[di]].1;
        let mut pslots: Vec<MirSlot> = Vec::with_capacity(cb.params.len());
        for pi in 0usize..cb.params.len() {
            if !live[core_of[di]][pi] {
                pslots.push(plain_slot(0u32));
                continue;
            }
            let mut s = core_ty_slot_shape(core_fun, cb.params[pi]);
            s.off = cg.alloc_stack(s.n_words * 8u32);
            pslots.push(s);
        }
        all_p_slots.push(pslots);
    }

    // Spill incoming AAPCS64 parameter registers `x0..x7` AND stack arguments `[x29, #16 + (k-8)*8]`
    // into entry block's param slots. Second-class `&mut` parameters arrive as a 64-bit pointer
    // (1 register/stack slot): save the pointer for copy-out on `Term::Return` and copy-in its value.
    let my_mp_idx = lookup_fn_mut_params(core_out, lf.fid);
    let mut mut_ptr_slots: Vec<(usize, u32)> = Vec::new();
    let mut reg: u32 = 0u32;
    for pi in 0usize..all_p_slots[0usize].len() {
        let ps = all_p_slots[0usize][pi];
        let is_mut = find_mut_param_pos(core_out, my_mp_idx, pi).is_some();
        if is_mut || ps.n_words > 2u32 {
            // The pointer is kept in `x15`: `emit_copy_from_ptr_to_sp` reads words through `x16`.
            if reg < 8u32 { cg.emit_mov_reg(W::W64, 15u32, reg); }
            else { cg.emit_ldr_base(15u32, 29u32, 16u32 + (reg - 8u32) * 8u32); }
            if is_mut {
                let pslot = cg.alloc_stack(8u32);
                cg.emit_str_sp(15u32, pslot);
                mut_ptr_slots.push((pi, pslot));
            }
            cg.emit_copy_from_ptr_to_sp(ps.off, 15u32, ps.n_words);
            reg += 1u32;
        } else {
            for wi in 0u32..ps.n_words {
                if reg < 8u32 {
                    cg.emit_str_sp(reg, ps.off + wi * 8u32);
                } else {
                    cg.emit_ldr_base(16u32, 29u32, 16u32 + (reg - 8u32) * 8u32);
                    cg.emit_str_sp(16u32, ps.off + wi * 8u32);
                }
                reg += 1u32;
            }
        }
    }

    // Result layouts of every block. Values holding arrays get their own slot (slices into them stay
    // valid for the whole activation); other temporaries share the region above `block_temp_base`.
    let mut results: Vec<Vec<MirSlot>> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        let cb = &core_fun.blocks.entries[core_of[di]].1;
        let mut rs: Vec<MirSlot> = Vec::new();
        for k in 0usize..cb.body.len() {
            for oi in 0usize..cb.body[k].1.len() {
                let mut sh = core_ty_slot_shape(core_fun, cb.body[k].1[oi]);
                let mut alias = false;
                if oi == 0usize {
                    match &cb.body[k].0 {
                        Inst::Op(t, args) => match t.op {
                            CoreOp::SubSlice => {
                                let b = core_operand_shape(&args[0usize], all_p_slots[di].as_slice(), rs.as_slice());
                                sh = slice_slot(b.elem_bytes, b.ty);
                            }
                            CoreOp::Update | CoreOp::UpdateU(_) => {
                                sh = core_operand_shape(&args[0usize], all_p_slots[di].as_slice(), rs.as_slice());
                            }
                            CoreOp::Select => {
                                if let Option::Some(root) = havoc_root(&cb.body[k].0) {
                                    match &root {
                                        Opnd::Lit(_) => {}
                                        _ => {
                                            sh = core_operand_shape(&root, all_p_slots[di].as_slice(), rs.as_slice());
                                            alias = true;
                                        }
                                    }
                                }
                            }
                            _ => {}
                        },
                        Inst::Call(callee, _) => {
                            if let Callee::Direct(c) = callee {
                                if let Option::Some(cfi) = lookup_core_fun(core_out, *c) {
                                    if let Option::Some(rt) = lookup_fn_ret_ty(core_out, *c) {
                                        let r = core_ty_slot_shape(&core_out.prog.funs.entries[cfi].1, rt);
                                        if r.n_words != sh.n_words || r.is_slice != sh.is_slice {
                                            return Result::Err(String::from_str("call result layout mismatch"));
                                        }
                                    }
                                }
                            }
                        }
                        Inst::CallInd(_, _) => {}
                    }
                }
                sh.off = if alias {
                    OFF_ALIAS
                } else if ty_holds(core_fun, sh.ty, true) {
                    cg.alloc_stack(sh.n_words * 8u32)
                } else {
                    OFF_TEMP
                };
                rs.push(sh);
            }
        }
        results.push(rs);
    }
    let mut scratch = plain_slot(1u32);
    scratch.off = cg.alloc_stack(8u32);
    let block_temp_base = cg.frame_off;
    let mut max_frame_off = block_temp_base;

    // Emit each basic block in dense order, recording branch patches to target blocks.
    let mut blk_starts: Vec<usize> = Vec::with_capacity(nblks);
    for _ in 0usize..nblks { blk_starts.push(0usize); }
    let mut b_patches: Vec<(usize, usize)> = Vec::new();

    for di in 0usize..nblks {
        cg.frame_off = block_temp_base;
        blk_starts.update(di, |x| *x = cg.words.len());
        let mblk = &mir_fun.blocks.entries[orig_order[di]].1;
        let cb = &core_fun.blocks.entries[core_of[di]].1;

        let mut r_slots: Vec<MirSlot> = results[di].clone();
        for ri in 0usize..r_slots.len() {
            if r_slots[ri].off == OFF_TEMP {
                let off = cg.alloc_stack(r_slots[ri].n_words * 8u32);
                r_slots.update(ri, |s| s.off = off);
            }
        }

        // Emit each instruction in `mblk.body`.
        let mut next_res: usize = 0usize;
        for k in 0usize..mblk.body.len() {
            let res_base = next_res;
            let n_outs = cb.body[k].1.len();
            next_res += n_outs;
            let dst = if n_outs > 0usize { r_slots[res_base] } else { scratch };
            match &mblk.body[k].0 {
                Inst::Op(mop, args) => {
                    if dst.off == OFF_ALIAS {
                        // `Select(true, x, x)`: the havoc of a `&mut` borrow keeps `x`'s storage, so
                        // writes through slices taken before it stay visible.
                        match lookup_mir_opnd_slot(&args[1usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                            Option::Some(src) => r_slots.update(res_base, |s| *s = src),
                            Option::None => cg.fail("havoc of an unavailable operand"),
                        }
                        continue;
                    }
                    let p = &all_p_slots[di];
                    match *mop {
                        MirOpX::Wrap(bin, w, pk) => {
                            if args.len() >= 2usize {
                                let is_signed = prim_key_is_signed(pk);
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                if bin == Bin::Shl {
                                    if let Opnd::Lit(MirValX::Word64(_, sh)) = &args[1usize] {
                                        if *sh > 0u64 && *sh < 64u64 && w == W::W64 {
                                            cg.emit_lsl_imm(W::W64, 9u32, 9u32, u32::truncate(*sh));
                                            cg.emit_str_sp(9u32, dst.off);
                                            continue;
                                        }
                                    }
                                }
                                emit_load_mir_word(&mut cg, &args[1usize], 10u32, p.as_slice(), r_slots.as_slice());
                                if w != W::W64 && (bin == Bin::Div || bin == Bin::Rem || bin == Bin::Shr || bin == Bin::Shl) {
                                    cg.emit_extend(w, is_signed, 9u32, 9u32);
                                    if bin == Bin::Shr || bin == Bin::Shl {
                                        cg.emit_extend(w, false, 10u32, 10u32);
                                    } else {
                                        cg.emit_extend(w, is_signed, 10u32, 10u32);
                                    }
                                }
                                if bin == Bin::Rem {
                                    cg.emit_alu_reg_signed(W::W64, Bin::Div, is_signed, false, 11u32, 9u32, 10u32);
                                    cg.emit_madd_msub(W::W64, true, 9u32, 11u32, 10u32, 9u32);
                                } else {
                                    cg.emit_alu_reg_signed(W::W64, bin, is_signed, false, 9u32, 9u32, 10u32);
                                }
                                if w != W::W64 {
                                    cg.emit_extend(w, false, 9u32, 9u32);
                                }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Chk(bin, sg, w) => {
                            if args.len() >= 2usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[1usize], 10u32, p.as_slice(), r_slots.as_slice());
                                let is_signed = sg == Sg::S;
                                if (bin == Bin::Add || bin == Bin::Sub || bin == Bin::Mul) && (w == W::W8 || w == W::W16) {
                                    // A64 has no 8/16-bit flag-setting ALU: extend to 64-bit, compute without
                                    // wraparound, and trap unless re-extension matches the exact 64-bit result.
                                    cg.emit_extend(w, is_signed, 9u32, 9u32);
                                    cg.emit_extend(w, is_signed, 10u32, 10u32);
                                    cg.emit_alu_reg(W::W64, bin, false, 9u32, 9u32, 10u32);
                                    cg.emit_extend(w, is_signed, 11u32, 9u32);
                                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 11u32);
                                    cg.emit_trap_cond(A64CondX::Ne, TrapKind::Overflow);
                                } else if bin == Bin::Add {
                                    cg.emit_alu_reg(w, Bin::Add, true, 9u32, 9u32, 10u32);
                                    cg.emit_trap_cond(if is_signed { A64CondX::Vs } else { A64CondX::Cs }, TrapKind::Overflow);
                                } else if bin == Bin::Sub {
                                    cg.emit_alu_reg(w, Bin::Sub, true, 9u32, 9u32, 10u32);
                                    cg.emit_trap_cond(if is_signed { A64CondX::Vs } else { A64CondX::Cc }, TrapKind::Overflow);
                                } else if bin == Bin::Mul {
                                    if w == W::W32 {
                                        cg.emit_extend(W::W32, is_signed, 9u32, 9u32);
                                        cg.emit_extend(W::W32, is_signed, 10u32, 10u32);
                                        cg.emit_alu_reg(W::W64, Bin::Mul, false, 9u32, 9u32, 10u32);
                                        cg.emit_extend(W::W32, is_signed, 11u32, 9u32);
                                        cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 11u32);
                                        cg.emit_trap_cond(A64CondX::Ne, TrapKind::Overflow);
                                    } else {
                                        cg.emit_alu_reg(W::W64, Bin::Mul, false, 11u32, 9u32, 10u32);
                                        let jzero = cg.emit_cbz_placeholder(false, 10u32);
                                        if is_signed {
                                            cg.emit_imm64(12u32, signed_int_min_u64(W::W64));
                                            cg.emit_alu_reg(W::W64, Bin::Xor, false, 12u32, 9u32, 12u32);
                                            cg.emit_imm64(13u32, u64::MAX);
                                            cg.emit_alu_reg(W::W64, Bin::Xor, false, 13u32, 10u32, 13u32);
                                            cg.emit_alu_reg(W::W64, Bin::Or, false, 12u32, 12u32, 13u32);
                                            cg.emit_add_sub_imm(W::W64, true, true, 31u32, 12u32, 0u32, false);
                                            cg.emit_trap_cond(A64CondX::Eq, TrapKind::Overflow);
                                        }
                                        cg.emit_alu_reg_signed(W::W64, Bin::Div, is_signed, false, 12u32, 11u32, 10u32);
                                        cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 12u32, 9u32);
                                        cg.emit_trap_cond(A64CondX::Ne, TrapKind::Overflow);
                                        let mul_done = cg.words.len();
                                        cg.patch_cbz(jzero, false, 10u32, mul_done);
                                        cg.emit_mov_reg(W::W64, 9u32, 11u32);
                                    }
                                } else if bin == Bin::Div || bin == Bin::Rem {
                                    if w != W::W64 {
                                        cg.emit_extend(w, is_signed, 9u32, 9u32);
                                        cg.emit_extend(w, is_signed, 10u32, 10u32);
                                    }
                                    cg.emit_add_sub_imm(W::W64, true, true, 31u32, 10u32, 0u32, false);
                                    cg.emit_trap_cond(A64CondX::Eq, TrapKind::DivZero);
                                    if is_signed {
                                        // zero-UB rule: trap on `dividend == INT_MIN(w) && divisor == -1`.
                                        cg.emit_imm64(11u32, signed_int_min_u64(w));
                                        cg.emit_alu_reg(W::W64, Bin::Xor, false, 11u32, 9u32, 11u32);
                                        cg.emit_imm64(12u32, u64::MAX);
                                        cg.emit_alu_reg(W::W64, Bin::Xor, false, 12u32, 10u32, 12u32);
                                        cg.emit_alu_reg(W::W64, Bin::Or, false, 11u32, 11u32, 12u32);
                                        cg.emit_add_sub_imm(W::W64, true, true, 31u32, 11u32, 0u32, false);
                                        cg.emit_trap_cond(A64CondX::Eq, TrapKind::Overflow);
                                    }
                                    if bin == Bin::Rem {
                                        cg.emit_alu_reg_signed(W::W64, Bin::Div, is_signed, false, 11u32, 9u32, 10u32);
                                        cg.emit_madd_msub(W::W64, true, 9u32, 11u32, 10u32, 9u32);
                                    } else {
                                        cg.emit_alu_reg_signed(W::W64, Bin::Div, is_signed, false, 9u32, 9u32, 10u32);
                                    }
                                } else if bin == Bin::Shl || bin == Bin::Shr {
                                    if w != W::W64 {
                                        cg.emit_extend(w, is_signed, 9u32, 9u32);
                                        cg.emit_extend(w, false, 10u32, 10u32);
                                    }
                                    cg.emit_imm64(11u32, w.bits() as u64);
                                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 10u32, 11u32);
                                    cg.emit_trap_cond(A64CondX::Cs, TrapKind::Overflow);
                                    cg.emit_alu_reg_signed(W::W64, bin, is_signed, false, 9u32, 9u32, 10u32);
                                } else {
                                    cg.emit_alu_reg(W::W64, bin, false, 9u32, 9u32, 10u32);
                                }
                                if w != W::W64 {
                                    cg.emit_extend(w, false, 9u32, 9u32);
                                }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Cmp(rel, sg, w) => {
                            if args.len() >= 2usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[1usize], 10u32, p.as_slice(), r_slots.as_slice());
                                if w != W::W64 {
                                    cg.emit_extend(w, sg == Sg::S, 9u32, 9u32);
                                    cg.emit_extend(w, sg == Sg::S, 10u32, 10u32);
                                }
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 10u32);
                                cg.emit_movz(W::W64, 11u32, 1u16, 0u32);
                                cg.emit_cond_sel(W::W64, false, cmp_rel_to_a64_cond(rel, sg), 9u32, 11u32, 31u32);
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::BNot => {
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                cg.emit_movz(W::W64, 10u32, 1u16, 0u32);
                                cg.emit_alu_reg(W::W64, Bin::Xor, false, 9u32, 9u32, 10u32);
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Not(w) => {
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                cg.emit_imm64(10u32, u64::MAX);
                                cg.emit_alu_reg(W::W64, Bin::Xor, false, 9u32, 9u32, 10u32);
                                if w != W::W64 { cg.emit_extend(w, false, 9u32, 9u32); }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Widen(sg, w_from, w_to) => {
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                if w_from != W::W64 {
                                    cg.emit_extend(w_from, sg == Sg::S, 9u32, 9u32);
                                }
                                // Narrow words are kept zero-extended: the 64-bit compares and tag
                                // tests that observe them must not see sign bits above `w_to`.
                                if sg == Sg::S && w_to != W::W64 {
                                    cg.emit_extend(w_to, false, 9u32, 9u32);
                                }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Trunc(_, w_to) => {
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                if w_to != W::W64 {
                                    cg.emit_extend(w_to, false, 9u32, 9u32);
                                }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Narrow(sf, wf, st, wt) => {
                            // A narrow still here is unproved (proved ones were lowered to `Trunc`):
                            // trap unless the source's mathematical value fits `(st, wt)`.
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                if wf != W::W64 { cg.emit_extend(wf, sf == Sg::S, 9u32, 9u32); }
                                if wt != W::W64 {
                                    cg.emit_extend(wt, st == Sg::S, 10u32, 9u32);
                                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 10u32);
                                    cg.emit_trap_cond(A64CondX::Ne, TrapKind::Narrow);
                                }
                                if (sf == Sg::S && st == Sg::U) || (sf == Sg::U && st == Sg::S && wf == W::W64) {
                                    cg.emit_add_sub_imm(W::W64, true, true, 31u32, 9u32, 0u32, false);
                                    cg.emit_trap_cond(A64CondX::Lt, TrapKind::Narrow);
                                }
                                if wt != W::W64 { cg.emit_extend(wt, false, 9u32, 9u32); }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        MirOpX::Select => {
                            if args.len() >= 3usize {
                                if dst.n_words == 1u32 && !dst.is_arr {
                                    emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                    emit_load_mir_word(&mut cg, &args[1usize], 10u32, p.as_slice(), r_slots.as_slice());
                                    emit_load_mir_word(&mut cg, &args[2usize], 11u32, p.as_slice(), r_slots.as_slice());
                                    cg.emit_add_sub_imm(W::W64, true, true, 31u32, 9u32, 0u32, false);
                                    cg.emit_cond_sel(W::W64, false, A64CondX::Ne, 9u32, 10u32, 11u32);
                                    cg.emit_str_sp(9u32, dst.off);
                                } else {
                                    emit_store_val(&mut cg, dst, &args[2usize], p.as_slice(), r_slots.as_slice());
                                    emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                    let skip = cg.emit_cbz_placeholder(false, 9u32);
                                    emit_store_val(&mut cg, dst, &args[1usize], p.as_slice(), r_slots.as_slice());
                                    let end = cg.words.len();
                                    cg.patch_cbz(skip, false, 9u32, end);
                                }
                            }
                        }
                        MirOpX::Len => {
                            if args.len() >= 1usize {
                                if is_opaque_container(core_fun, cb, k) {
                                    emit_unlinked_op(&mut cg, ext_sym_names, "len");
                                    cg.emit_str_sp(0u32, dst.off);
                                } else {
                                    emit_load_base(&mut cg, &args[0usize], p.as_slice(), r_slots.as_slice());
                                    cg.emit_str_sp(10u32, dst.off);
                                }
                            }
                        }
                        MirOpX::Index | MirOpX::IndexU => {
                            if args.len() >= 2usize && is_opaque_container(core_fun, cb, k) {
                                emit_unlinked_op(&mut cg, ext_sym_names, "index");
                                cg.emit_str_sp(0u32, dst.off);
                            } else if args.len() >= 2usize {
                                let eb = emit_load_base(&mut cg, &args[0usize], p.as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[1usize], 11u32, p.as_slice(), r_slots.as_slice());
                                if *mop == MirOpX::Index {
                                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 11u32, 10u32);
                                    cg.emit_trap_cond(A64CondX::Cs, TrapKind::Bounds);
                                }
                                if eb < 8u32 && dst.n_words == 1u32 {
                                    emit_ldst_elem_reg(&mut cg, eb, true);
                                    cg.emit_str_sp(12u32, dst.off);
                                } else if dst.n_words * 8u32 <= eb {
                                    emit_elem_addr(&mut cg, 9u32, 9u32, eb);
                                    cg.emit_copy_from_ptr_to_sp(dst.off, 9u32, dst.n_words);
                                } else {
                                    cg.fail("element layout mismatch");
                                }
                            }
                        }
                        MirOpX::Update | MirOpX::UpdateU => {
                            if args.len() >= 3usize && is_opaque_container(core_fun, cb, k) {
                                emit_store_val(&mut cg, dst, &args[0usize], p.as_slice(), r_slots.as_slice());
                                emit_unlinked_op(&mut cg, ext_sym_names, "update");
                            } else if args.len() >= 3usize {
                                // Copy the array (or slice descriptor), then write one element of it.
                                emit_store_val(&mut cg, dst, &args[0usize], p.as_slice(), r_slots.as_slice());
                                let eb = dst.elem_bytes;
                                let mut staged = plain_slot(eb / 8u32);
                                if eb >= 8u32 {
                                    if let Option::Some(el) = elem_shape(core_fun, dst.ty) { staged = el; }
                                    staged.off = cg.alloc_stack(eb);
                                    emit_store_val(&mut cg, staged, &args[2usize], p.as_slice(), r_slots.as_slice());
                                }
                                if dst.is_arr {
                                    cg.emit_addr_sp(9u32, dst.off);
                                    cg.emit_imm64(10u32, dst.arr_n as u64);
                                } else if dst.is_slice {
                                    cg.emit_ldr_sp(9u32, dst.off);
                                    cg.emit_ldr_sp(10u32, dst.off + 8u32);
                                } else {
                                    cg.fail("indexing a value that is neither an array nor a slice");
                                }
                                emit_load_mir_word(&mut cg, &args[1usize], 11u32, p.as_slice(), r_slots.as_slice());
                                if *mop == MirOpX::Update {
                                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 11u32, 10u32);
                                    cg.emit_trap_cond(A64CondX::Cs, TrapKind::Bounds);
                                }
                                if eb < 8u32 {
                                    emit_load_mir_word(&mut cg, &args[2usize], 12u32, p.as_slice(), r_slots.as_slice());
                                    emit_ldst_elem_reg(&mut cg, eb, false);
                                } else {
                                    emit_elem_addr(&mut cg, 14u32, 9u32, eb);
                                    cg.emit_copy_from_sp_to_ptr(14u32, staged.off, eb / 8u32);
                                }
                            }
                        }
                        MirOpX::SubSlice => {
                            if args.len() >= 3usize {
                                let mut eb = dst.elem_bytes;
                                let mut place: Option<usize> = Option::None;
                                for pl in 0usize..places.len() {
                                    if places[pl].0 == core_of[di] && places[pl].1 == k { place = Option::Some(pl); }
                                }
                                if let Option::Some(pl) = place {
                                    // Take the slice from the root's own storage: walk the projections.
                                    let chain = &places[pl].2;
                                    let root_k = chain[chain.len() - 1usize];
                                    let (Inst::Op(_, root_args), Inst::Op(_, root_cargs)) = (&mblk.body[root_k].0, &cb.body[root_k].0) else {
                                        return Result::Err(String::from_str("malformed borrow chain"));
                                    };
                                    let root = lookup_mir_opnd_slot(&root_args[0usize], p.as_slice(), r_slots.as_slice());
                                    let mut cur_ty = lookup_core_blk_opnd_ty(cb, &root_cargs[0usize]);
                                    let (Option::Some(rs), Option::Some(_)) = (root, cur_ty) else {
                                        return Result::Err(String::from_str("malformed borrow chain"));
                                    };
                                    cg.emit_addr_sp(9u32, rs.off);
                                    for s in 0usize..chain.len() {
                                        let j = chain[chain.len() - 1usize - s];
                                        let (Option::Some(pty), Inst::Op(jop, jargs)) = (cur_ty, &mblk.body[j].0) else {
                                            return Result::Err(String::from_str("malformed borrow chain"));
                                        };
                                        match *jop {
                                            MirOpX::Get(f) | MirOpX::Take(f) => {
                                                let Option::Some((woff, _)) = agg_field_shape(core_fun, pty, f as usize) else {
                                                    return Result::Err(String::from_str("malformed borrow chain"));
                                                };
                                                cg.emit_imm64(13u32, woff as u64 * 8u64);
                                                cg.emit_alu_reg(W::W64, Bin::Add, false, 9u32, 9u32, 13u32);
                                            }
                                            MirOpX::Index | MirOpX::IndexU => {
                                                let psh = core_ty_slot_shape(core_fun, pty);
                                                if psh.is_slice { cg.emit_ldr_base(9u32, 9u32, 0u32); }
                                                emit_load_mir_word(&mut cg, &jargs[1usize], 11u32, p.as_slice(), r_slots.as_slice());
                                                emit_elem_addr(&mut cg, 9u32, 9u32, psh.elem_bytes);
                                            }
                                            _ => cg.fail("malformed borrow chain"),
                                        }
                                        cur_ty = if cb.body[j].1.len() > 0usize { Option::Some(cb.body[j].1[0usize]) } else { Option::None };
                                    }
                                    let Option::Some(at) = cur_ty else {
                                        return Result::Err(String::from_str("malformed borrow chain"));
                                    };
                                    let ash = core_ty_slot_shape(core_fun, at);
                                    eb = ash.elem_bytes;
                                    cg.emit_imm64(10u32, ash.arr_n as u64);
                                } else {
                                    eb = emit_load_base(&mut cg, &args[0usize], p.as_slice(), r_slots.as_slice());
                                }
                                emit_load_mir_word(&mut cg, &args[1usize], 11u32, p.as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[2usize], 12u32, p.as_slice(), r_slots.as_slice());
                                // Trap unless `lo <= hi <= len`.
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 12u32, 11u32);
                                cg.emit_trap_cond(A64CondX::Cc, TrapKind::Bounds);
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 10u32, 12u32);
                                cg.emit_trap_cond(A64CondX::Cc, TrapKind::Bounds);
                                emit_elem_addr(&mut cg, 9u32, 9u32, eb);
                                cg.emit_str_sp(9u32, dst.off);
                                cg.emit_alu_reg(W::W64, Bin::Sub, false, 11u32, 12u32, 11u32);
                                cg.emit_str_sp(11u32, dst.off + 8u32);
                            }
                        }
                        MirOpX::ArrSplat(count) => {
                            if args.len() < 1usize || !dst.is_arr || dst.arr_n != count {
                                cg.fail("repeat expression does not match its array type");
                            } else if count > 0u32 {
                                let eb = dst.elem_bytes;
                                let mut staged = plain_slot(eb / 8u32);
                                if eb >= 8u32 {
                                    if let Option::Some(el) = elem_shape(core_fun, dst.ty) { staged = el; }
                                    staged.off = cg.alloc_stack(eb);
                                    emit_store_val(&mut cg, staged, &args[0usize], p.as_slice(), r_slots.as_slice());
                                } else {
                                    emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                }
                                cg.emit_addr_sp(14u32, dst.off);
                                cg.emit_imm64(16u32, count as u64);
                                let top = cg.words.len();
                                if eb >= 8u32 {
                                    for wi in 0u32..eb / 8u32 {
                                        cg.emit_ldr_sp(9u32, staged.off + wi * 8u32);
                                        cg.emit_ldst_uoff(W::W64, false, 9u32, 14u32, wi * 8u32);
                                    }
                                } else {
                                    let ew = if eb == 1u32 { W::W8 } else if eb == 2u32 { W::W16 } else { W::W32 };
                                    cg.emit_ldst_uoff(ew, false, 9u32, 14u32, 0u32);
                                }
                                cg.emit_add_sub_imm(W::W64, false, false, 14u32, 14u32, eb, false);
                                cg.emit_add_sub_imm(W::W64, true, true, 16u32, 16u32, 1u32, false);
                                let jb = cg.emit_bcond_placeholder(A64CondX::Ne);
                                cg.patch_bcond(jb, A64CondX::Ne, top);
                            }
                        }
                        MirOpX::Make(_, discr) => {
                            let Option::Some(rty) = orig_res_ty(cb, k) else {
                                return Result::Err(String::from_str("constructor without a result"));
                            };
                            if let Option::Some(TyShape::Arr(_, _)) = core_fun.spec.types.get(rty.index() as usize) {
                                // Elements are written inline, at `elem_bytes` stride.
                                if args.len() != dst.arr_n as usize { cg.fail("array literal length mismatch"); }
                                let eb = dst.elem_bytes;
                                let el = match elem_shape(core_fun, dst.ty) {
                                    Option::Some(e) => e,
                                    Option::None => plain_slot(1u32),
                                };
                                for ai in 0usize..args.len() {
                                    let at = dst.off + u32::truncate(ai) * eb;
                                    if eb >= 8u32 {
                                        let mut e = el;
                                        e.off = at;
                                        emit_store_val(&mut cg, e, &args[ai], p.as_slice(), r_slots.as_slice());
                                    } else {
                                        let ew = if eb == 1u32 { W::W8 } else if eb == 2u32 { W::W16 } else { W::W32 };
                                        emit_load_mir_word(&mut cg, &args[ai], 9u32, p.as_slice(), r_slots.as_slice());
                                        cg.emit_addr_sp(14u32, at);
                                        cg.emit_ldst_uoff(ew, false, 9u32, 14u32, 0u32);
                                    }
                                }
                            } else {
                                // Zero first so narrower enum payloads leave no garbage behind.
                                for wi in 0u32..dst.n_words {
                                    cg.emit_str_sp(31u32, dst.off + wi * 8u32);
                                }
                                if args.len() == 0usize && discr > 0u64 {
                                    cg.emit_imm64(9u32, discr);
                                    cg.emit_str_sp(9u32, dst.off);
                                }
                                for ai in 0usize..args.len() {
                                    let Option::Some((woff, mut fsh)) = agg_field_shape(core_fun, rty, ai) else {
                                        return Result::Err(String::from_str("constructor does not match its type"));
                                    };
                                    if woff + fsh.n_words > dst.n_words {
                                        return Result::Err(String::from_str("constructor does not match its type"));
                                    }
                                    fsh.off = dst.off + woff * 8u32;
                                    emit_store_val(&mut cg, fsh, &args[ai], p.as_slice(), r_slots.as_slice());
                                }
                            }
                        }
                        MirOpX::Get(fidx) | MirOpX::Take(fidx) => {
                            let src = if args.len() >= 1usize {
                                lookup_mir_opnd_slot(&args[0usize], p.as_slice(), r_slots.as_slice())
                            } else {
                                Option::None
                            };
                            let field = match orig_arg_ty(cb, k, 0usize) {
                                Option::Some(bty) => agg_field_shape(core_fun, bty, fidx as usize),
                                Option::None => Option::None,
                            };
                            match (src, field) {
                                (Option::Some(ss), Option::Some((woff, fsh)))
                                    if fsh.is_slice == dst.is_slice && dst.n_words <= fsh.n_words && woff + dst.n_words <= ss.n_words =>
                                {
                                    cg.emit_copy_words_sp(dst.off, ss.off + woff * 8u32, dst.n_words);
                                }
                                _ => cg.fail("field access does not match the value's layout"),
                            }
                        }
                        MirOpX::SetField(fidx) => {
                            let field = match orig_res_ty(cb, k) {
                                Option::Some(rty) => agg_field_shape(core_fun, rty, fidx as usize),
                                Option::None => Option::None,
                            };
                            match field {
                                Option::Some((woff, mut fsh)) if args.len() >= 2usize && woff + fsh.n_words <= dst.n_words => {
                                    emit_store_val(&mut cg, dst, &args[0usize], p.as_slice(), r_slots.as_slice());
                                    fsh.off = dst.off + woff * 8u32;
                                    emit_store_val(&mut cg, fsh, &args[1usize], p.as_slice(), r_slots.as_slice());
                                }
                                _ => cg.fail("field update does not match the value's layout"),
                            }
                        }
                        MirOpX::Tag => {
                            if args.len() >= 1usize {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, p.as_slice(), r_slots.as_slice());
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                        // Ghost token operations have no runtime value.
                        MirOpX::TokOp(_) => cg.emit_str_sp(31u32, dst.off),
                        _ => cg.fail("unsupported operation in the A64 backend"),
                    }
                }
                Inst::Call(callee, args) => {
                    let linked = match call_target(core_out, lf.fid, callee, declared_externs)? {
                        CallTarget::Linked => true,
                        CallTarget::Unlinked => false,
                        CallTarget::Trap => {
                            cg.emit_imm64(9u32, 0u64);
                            cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 9u32);
                            cg.emit_trap_cond(A64CondX::Eq, TrapKind::Unreachable);
                            continue;
                        }
                    };
                    let p = &all_p_slots[di];
                    let Inst::Call(_, cargs) = &cb.body[k].0 else {
                        return Result::Err(String::from_str("MIR call does not mirror its Core call"));
                    };
                    let callee_mp_idx = match callee {
                        Callee::Direct(cfid) => lookup_fn_mut_params(core_out, *cfid),
                        Callee::Extern(_) => Option::None,
                    };
                    if let Callee::Extern(_) = callee {
                        if n_outs > 1usize { cg.fail("external `&mut` parameters are unsupported"); }
                    }
                    // Stage every argument in the layout the callee expects before loading registers.
                    // `&mut` arguments are staged into the result slot the callee writes back into.
                    let mut staged: Vec<MirSlot> = Vec::with_capacity(args.len());
                    for ai in 0usize..args.len() {
                        let want = call_arg_shape(core_out, core_fun, cb, callee, &cargs[ai], ai);
                        if let Option::Some(mk) = find_mut_param_pos(core_out, callee_mp_idx, ai) {
                            if 1usize + mk >= n_outs {
                                return Result::Err(String::from_str("missing `&mut` result slot"));
                            }
                            let out = r_slots[res_base + 1usize + mk];
                            emit_store_val(&mut cg, out, &args[ai], p.as_slice(), r_slots.as_slice());
                            if want.is_slice && out.is_arr {
                                // `&mut` array passed as `&mut [T]`: the callee writes through a slice of it.
                                let mut d = want;
                                d.off = cg.alloc_stack(16u32);
                                emit_store_slot(&mut cg, d, out);
                                staged.push(d);
                            } else {
                                if want.n_words != out.n_words || want.is_slice != out.is_slice {
                                    cg.fail("`&mut` argument layout mismatch");
                                }
                                staged.push(out);
                            }
                        } else {
                            let mut d = want;
                            d.off = cg.alloc_stack(d.n_words * 8u32);
                            emit_store_val(&mut cg, d, &args[ai], p.as_slice(), r_slots.as_slice());
                            staged.push(d);
                        }
                    }
                    let mut arg_reg: u32 = 0u32;
                    for ai in 0usize..args.len() {
                        let s = staged[ai];
                        if find_mut_param_pos(core_out, callee_mp_idx, ai).is_some() || s.n_words > 2u32 {
                            if arg_reg < 8u32 {
                                cg.emit_addr_sp(arg_reg, s.off);
                            } else {
                                cg.emit_addr_sp(16u32, s.off);
                                cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                            }
                            arg_reg += 1u32;
                        } else {
                            for wi in 0u32..s.n_words {
                                if arg_reg < 8u32 {
                                    cg.emit_ldr_sp(arg_reg, s.off + wi * 8u32);
                                } else {
                                    cg.emit_ldr_sp(16u32, s.off + wi * 8u32);
                                    cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                                }
                                arg_reg += 1u32;
                            }
                        }
                    }
                    let eff_ret_nw: u32 = match callee {
                        Callee::Direct(cfid) => match (lookup_core_fun(core_out, *cfid), lookup_fn_ret_ty(core_out, *cfid)) {
                            (Option::Some(cfi), Option::Some(rt)) => core_ty_slot_shape(&core_out.prog.funs.entries[cfi].1, rt).n_words,
                            _ => dst.n_words,
                        },
                        Callee::Extern(_) => dst.n_words,
                    };
                    if eff_ret_nw > 2u32 {
                        cg.emit_addr_sp(8u32, dst.off);
                    }
                    match callee {
                        Callee::Direct(cfid) => {
                            let call_off = u32::truncate(cg.words.len()) * 4u32;
                            cg.relocs.push(RelocRequest {
                                pc_off: call_off,
                                kind: A64RelocKind::Bl26,
                                target: Callee::Direct(*cfid),
                                addend: 0i32,
                            });
                            cg.emit_bl_placeholder();
                        }
                        Callee::Extern(eid) => {
                            let ext_idx = intern_extern_sym_name(core_out, lf.fid, *eid, linked, ext_sym_names);
                            let call_off = u32::truncate(cg.words.len()) * 4u32;
                            cg.relocs.push(RelocRequest {
                                pc_off: call_off,
                                kind: A64RelocKind::Bl26,
                                target: Callee::Extern(ExternId::from_raw(ext_idx)),
                                addend: 0i32,
                            });
                            cg.emit_bl_placeholder();
                        }
                    }
                    if eff_ret_nw == 1u32 {
                        if let Callee::Extern(_) = callee {
                            if n_outs > 0usize {
                                if let Option::Some(w) = narrow_scalar_width(core_fun, cb.body[k].1[0usize]) {
                                    cg.emit_extend(w, false, 0u32, 0u32);
                                }
                            }
                        }
                        cg.emit_str_sp(0u32, dst.off);
                    } else if eff_ret_nw == 2u32 {
                        cg.emit_str_sp(0u32, dst.off);
                        cg.emit_str_sp(1u32, dst.off + 8u32);
                    }
                }
                Inst::CallInd(_, _) => {
                    return Result::Err(String::from_str("unsupported Inst::CallInd in A64 backend"));
                }
            }
        }

        // Emit block terminator.
        let p = &all_p_slots[di];
        match &mblk.term {
            Term::Jump(edge) => {
                if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), edge.to) {
                    emit_copy_edge_args(&mut cg, edge.args.as_slice(), p.as_slice(), r_slots.as_slice(), all_p_slots[tdi].as_slice(), tdi == di);
                    let b_idx = cg.emit_b_placeholder();
                    b_patches.push((b_idx, tdi));
                }
            }
            Term::Branch(cond, te, fe) => {
                emit_load_mir_word(&mut cg, cond, 9u32, p.as_slice(), r_slots.as_slice());
                let cbz_idx = cg.emit_cbz_placeholder(false, 9u32);
                if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), te.to) {
                    emit_copy_edge_args(&mut cg, te.args.as_slice(), p.as_slice(), r_slots.as_slice(), all_p_slots[tdi].as_slice(), tdi == di);
                    let tb = cg.emit_b_placeholder();
                    b_patches.push((tb, tdi));
                }
                let else_pos = cg.words.len();
                cg.patch_cbz(cbz_idx, false, 9u32, else_pos);
                if let Option::Some(fdi) = find_mir_blk_dense(id_map.as_slice(), fe.to) {
                    emit_copy_edge_args(&mut cg, fe.args.as_slice(), p.as_slice(), r_slots.as_slice(), all_p_slots[fdi].as_slice(), fdi == di);
                    let fb = cg.emit_b_placeholder();
                    b_patches.push((fb, fdi));
                }
            }
            Term::Switch(scrut, cases, def_edge) => {
                emit_load_mir_word(&mut cg, scrut, 9u32, p.as_slice(), r_slots.as_slice());
                for ci in 0usize..cases.entries.len() {
                    let cval = cases.entries[ci].0;
                    let ce = &cases.entries[ci].1;
                    cg.emit_imm64(10u32, cval);
                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 10u32);
                    let skip_b = cg.emit_bcond_placeholder(A64CondX::Ne);
                    if let Option::Some(cdi) = find_mir_blk_dense(id_map.as_slice(), ce.to) {
                        emit_copy_edge_args(&mut cg, ce.args.as_slice(), p.as_slice(), r_slots.as_slice(), all_p_slots[cdi].as_slice(), cdi == di);
                        let cbr = cg.emit_b_placeholder();
                        b_patches.push((cbr, cdi));
                    }
                    let next_pos = cg.words.len();
                    cg.patch_bcond(skip_b, A64CondX::Ne, next_pos);
                    // The edge copies clobber `x9`.
                    emit_load_mir_word(&mut cg, scrut, 9u32, p.as_slice(), r_slots.as_slice());
                }
                if let Option::Some(ddi) = find_mir_blk_dense(id_map.as_slice(), def_edge.to) {
                    emit_copy_edge_args(&mut cg, def_edge.args.as_slice(), p.as_slice(), r_slots.as_slice(), all_p_slots[ddi].as_slice(), ddi == di);
                    let db = cg.emit_b_placeholder();
                    b_patches.push((db, ddi));
                }
            }
            Term::Return(rvs) => {
                // Copy-out updated `&mut` parameter values through their saved incoming pointers BEFORE
                // loading `x0`/`x1`/`x8` return registers.
                for mi in 0usize..mut_ptr_slots.len() {
                    if 1usize + mi < rvs.len() {
                        let mut tmp = all_p_slots[0usize][mut_ptr_slots[mi].0];
                        tmp.off = cg.alloc_stack(tmp.n_words * 8u32);
                        emit_store_val(&mut cg, tmp, &rvs[1usize + mi], p.as_slice(), r_slots.as_slice());
                        cg.emit_ldr_sp(15u32, mut_ptr_slots[mi].1);
                        cg.emit_copy_from_sp_to_ptr(15u32, tmp.off, tmp.n_words);
                    }
                }
                if rvs.len() >= 1usize {
                    let mut tmp = ret_shape;
                    tmp.off = cg.alloc_stack(tmp.n_words * 8u32);
                    emit_store_val(&mut cg, tmp, &rvs[0usize], p.as_slice(), r_slots.as_slice());
                    if tmp.n_words <= 2u32 {
                        cg.emit_ldr_sp(0u32, tmp.off);
                        if tmp.n_words == 2u32 { cg.emit_ldr_sp(1u32, tmp.off + 8u32); }
                    } else if let Option::Some(rps) = ret_ptr_slot {
                        cg.emit_ldr_sp(8u32, rps);
                        cg.emit_copy_from_sp_to_ptr(8u32, tmp.off, tmp.n_words);
                    }
                } else {
                    cg.emit_mov_reg(W::W64, 0u32, 31u32);
                }
                let rb = cg.emit_b_placeholder();
                cg.ret_patches.push(rb);
            }
            Term::Trap(code) => {
                cg.emit_imm64(9u32, 0u64);
                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 9u32);
                cg.emit_trap_cond(A64CondX::Eq, code.kind);
            }
            Term::TailCall(_, _) => {
                return Result::Err(String::from_str("unsupported Term::TailCall in A64 backend"));
            }
        }
        if cg.frame_off > max_frame_off {
            max_frame_off = cg.frame_off;
        }
    }

    for pi in 0usize..b_patches.len() {
        let (from_w, tgt_blk) = b_patches[pi];
        if tgt_blk < blk_starts.len() {
            cg.patch_b(from_w, blk_starts[tgt_blk]);
        }
    }

    cg.finish(max_frame_off, body_start)
}

// ---- Front-End Stand-In Values ------------------------------------------------------------------------

/// `lower_hir` stands in `true` and `core_build` stands in `()` for values they cannot produce (a
/// string literal, an unresolved item, an unsupported construct).
fn is_stand_in(v: &Opnd<CoreDX>) -> bool {
    match v {
        Opnd::Lit(Val::Unit) | Opnd::Lit(Val::Bool(_)) => true,
        _ => false,
    }
}

/// Whether literal `v` can be a value of type `t`.
fn lit_fits(core_fun: &FunArena<CoreDX>, v: &Opnd<CoreDX>, t: TyIx) -> bool {
    let shape = core_fun.spec.types.get(t.index() as usize);
    match v {
        Opnd::Lit(Val::Unit) => match shape {
            Option::Some(TyShape::Unit) | Option::Some(TyShape::Tok) | Option::Some(TyShape::Param(_)) => true,
            Option::Some(TyShape::Agg(r)) => r.len() == 0usize,
            _ => false,
        },
        Opnd::Lit(Val::Bool(_)) => match shape {
            Option::Some(TyShape::Bool) | Option::Some(TyShape::Param(_)) => true,
            _ => false,
        },
        _ => true,
    }
}

/// Whether literal argument `a` of instruction `k` of `cb` fits where the instruction puts it. Operator
/// operands (not stored as values) may be `true`/`false` but never `()`.
fn lit_arg_ok(core_fun: &FunArena<CoreDX>, cb: &Block<CoreDX>, k: usize, a: usize) -> bool with div {
    let Inst::Op(t, args) = &cb.body[k].0 else { return false; };
    let Option::Some(rty) = orig_res_ty(cb, k) else { return false; };
    let v = &args[a];
    let operator = match v {
        Opnd::Lit(Val::Unit) => false,
        _ => true,
    };
    let elem = match core_fun.spec.types.get(rty.index() as usize) {
        Option::Some(TyShape::Arr(el, _)) => Option::Some(*el),
        _ => Option::None,
    };
    let field = |i: usize| match agg_field_ty(core_fun, rty, i) {
        Option::Some(ft) => lit_fits(core_fun, v, ft),
        Option::None => false,
    };
    match t.op {
        CoreOp::TokOp(_) => true,
        CoreOp::Make(_, discr) => match elem {
            Option::Some(el) => lit_fits(core_fun, v, el),
            // An enum payload is stored in a slot typed by the widest variant (`Err(())`).
            Option::None => (a >= 1usize && match &args[0usize] {
                Opnd::Lit(Val::Word(W::W64, tag)) => *tag == discr,
                _ => false,
            }) || field(a),
        },
        CoreOp::ArrSplat(_) => match elem {
            Option::Some(el) => lit_fits(core_fun, v, el),
            Option::None => false,
        },
        CoreOp::SetField(f) => if a == 1usize { field(f as usize) } else { lit_fits(core_fun, v, rty) },
        CoreOp::Select => if a >= 1usize { lit_fits(core_fun, v, rty) } else { operator },
        CoreOp::Update | CoreOp::UpdateU(_) => {
            if a != 2usize { return operator; }
            let Option::Some(bt) = lookup_core_blk_opnd_ty(cb, &args[0usize]) else { return false; };
            match core_fun.spec.types.get(bt.index() as usize) {
                Option::Some(TyShape::Arr(el, _)) | Option::Some(TyShape::Slice(el)) => lit_fits(core_fun, v, *el),
                _ => false,
            }
        }
        _ => operator,
    }
}

fn agg_field_ty(core_fun: &FunArena<CoreDX>, agg_ty: TyIx, fidx: usize) -> Option<TyIx> {
    match core_fun.spec.types.get(agg_ty.index() as usize) {
        Option::Some(TyShape::Agg(r)) => match r.get(fidx) {
            Option::Some(ft) => Option::Some(*ft),
            Option::None => Option::None,
        },
        _ => Option::None,
    }
}

/// Used as a value of another type a stand-in would silently compile to 0 or 1, so refuse it.
fn check_stand_in_values(core_out: &CoreElabOutput, cfi: usize, fid: FunId) -> Result<(), String> with Alloc + div {
    let core_fun: &FunArena<CoreDX> = &core_out.prog.funs.entries[cfi].1;
    let blks = &core_fun.blocks.entries;
    let live = core_live_params(core_fun);
    let entry = find_core_blk_idx(core_fun, core_fun.entry);
    let mut ok = true;
    for bi in 0usize..blks.len() {
        let cb = &blks[bi].1;
        for k in 0usize..cb.body.len() {
            match &cb.body[k].0 {
                Inst::Op(_, args) => {
                    for a in 0usize..args.len() {
                        if is_stand_in(&args[a]) && !lit_arg_ok(core_fun, cb, k, a) { ok = false; }
                    }
                }
                Inst::Call(callee, args) => {
                    for a in 0usize..args.len() {
                        if let Option::Some((pf, pty)) = callee_param_ty(core_out, callee, a) {
                            if !lit_fits(&core_out.prog.funs.entries[pf].1, &args[a], pty) { ok = false; }
                        }
                    }
                }
                Inst::CallInd(_, _) => {}
            }
        }
        let (uses, edges) = core_term_parts(&cb.term);
        for v in 0usize..uses.len() {
            if !is_stand_in(&uses[v]) { continue; }
            let want = match &cb.term {
                Term::Return(_) => if v == 0usize {
                    lookup_fn_ret_ty(core_out, fid)
                } else {
                    match lookup_fn_mut_params(core_out, fid) {
                        Option::Some(mi) => {
                            let mps = &core_out.fn_mut_params[mi].1;
                            if v <= mps.len() && entry < blks.len() && mps[v - 1usize] < blks[entry].1.params.len() {
                                Option::Some(blks[entry].1.params[mps[v - 1usize]])
                            } else {
                                Option::None
                            }
                        }
                        Option::None => Option::None,
                    }
                },
                _ => {
                    if let Opnd::Lit(Val::Unit) = &uses[v] { ok = false; }
                    Option::None
                }
            };
            if let Option::Some(t) = want {
                if !lit_fits(core_fun, &uses[v], t) { ok = false; }
            }
        }
        for ei in 0usize..edges.len() {
            let tdi = find_core_blk_idx(core_fun, edges[ei].0);
            if tdi >= blks.len() { continue; }
            let eargs = &edges[ei].1;
            for a in 0usize..eargs.len() {
                if a < live[tdi].len() && live[tdi][a] && !lit_fits(core_fun, &eargs[a], blks[tdi].1.params[a]) {
                    ok = false;
                }
            }
        }
    }
    if ok {
        Result::Ok(())
    } else {
        Result::Err(String::from_str("A64 backend: a stand-in `()`/`true` is used as a value (the front end could not produce it)"))
    }
}

/// Whether a value of type `ty` is a single scalar word, so comparing that word compares it all.
fn is_one_word_value(core_fun: &FunArena<CoreDX>, ty: TyIx) -> bool with div {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Word(_)) | Option::Some(TyShape::Bool) => true,
        Option::Some(TyShape::Agg(r)) => r.len() == 1usize && match r.get(0usize) {
            Option::Some(ft) => is_one_word_value(core_fun, *ft),
            Option::None => false,
        },
        _ => false,
    }
}

/// Core₀ lowers `==`/`!=` on a struct, tuple or enum to a comparison of their `Tag`s, which read
/// the first word. That is equality only for a one-word value, or against a variant that carries
/// no payload (`x == Option::None`).
fn check_tag_equality(core_fun: &FunArena<CoreDX>) -> Result<(), String> with Alloc + div {
    let blks = &core_fun.blocks.entries;
    for bi in 0usize..blks.len() {
        let cb = &blks[bi].1;
        for k in 0usize..cb.body.len() {
            let Inst::Op(t, args) = &cb.body[k].0 else { continue; };
            let CoreOp::Cmp(rel, _, _) = t.op else { continue; };
            if (rel != CmpRel::Eq && rel != CmpRel::Ne) || args.len() != 2usize { continue; }
            let mut partial = false;
            let mut payloadless = false;
            for a in 0usize..2usize {
                let Opnd::Res(r) = args[a] else { continue; };
                let Option::Some(j) = def_inst(cb, r) else { continue; };
                let Inst::Op(tag, targs) = &cb.body[j].0 else { continue; };
                if tag.op != CoreOp::Tag || targs.len() != 1usize { continue; }
                match lookup_core_blk_opnd_ty(cb, &targs[0usize]) {
                    Option::Some(ty) => if !is_one_word_value(core_fun, ty) { partial = true; },
                    Option::None => partial = true,
                }
                if let Opnd::Res(src) = targs[0usize] {
                    if is_payloadless_variant(cb, src) { payloadless = true; }
                }
            }
            if partial && !payloadless {
                return Result::Err(String::from_str("A64 backend: `==`/`!=` on a struct, tuple or data-carrying enum would compare only its first word"));
            }
        }
    }
    Result::Ok(())
}

/// Whether result `r` is an enum variant built from its discriminant alone.
fn is_payloadless_variant(cb: &Block<CoreDX>, r: u32) -> bool {
    let Option::Some(m) = def_inst(cb, r) else { return false; };
    let Inst::Op(make, args) = &cb.body[m].0 else { return false; };
    let CoreOp::Make(_, discr) = make.op else { return false; };
    args.len() == 1usize && match &args[0usize] {
        Opnd::Lit(Val::Word(W::W64, n)) => *n == discr,
        _ => false,
    }
}

fn orig_res_ty(cb: &Block<CoreDX>, k: usize) -> Option<TyIx> {
    if k < cb.body.len() && cb.body[k].1.len() > 0usize { Option::Some(cb.body[k].1[0usize]) } else { Option::None }
}

fn orig_arg_ty(cb: &Block<CoreDX>, k: usize, a: usize) -> Option<TyIx> {
    if k >= cb.body.len() { return Option::None; }
    match &cb.body[k].0 {
        Inst::Op(_, args) => if a < args.len() { lookup_core_blk_opnd_ty(cb, &args[a]) } else { Option::None },
        _ => Option::None,
    }
}


fn find_mir_rewrite_idx(
    rewrites: &[(String, FunArena<MirD<DefaultOracle, EmptyExts>>)],
    sym: &str,
    short_nm: &str,
) -> Option<usize> {
    for i in 0usize..rewrites.len() {
        if rewrites[i].0.as_str() == sym || rewrites[i].0.as_str() == short_nm {
            return Option::Some(i);
        }
    }
    Option::None
}

/// Extracts real `lower_core_fun`-lowered `FunArena<MirDX>` functions directly from `core_out`
/// for external `[pipeline] mir` userland compiler passes (`Pass<MirD, MirD>`).
pub fn extract_crate_mir_arenas(
    core_out: &CoreElabOutput,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
) -> Vec<(String, FunArena<MirD<DefaultOracle, EmptyExts>>)> with Alloc + div + trap {
    let mir_res = run_real_core_to_mir_lowering(core_out, site_notrap_hashes);
    let mut out: Vec<(String, FunArena<MirD<DefaultOracle, EmptyExts>>)> =
        Vec::with_capacity(mir_res.funs.len());
    for i in 0usize..mir_res.funs.len() {
        out.push((mir_res.funs[i].sym_name.clone(), mir_res.funs[i].mir_fun.clone()));
    }
    out
}

/// Computes reachability from `main` over `Callee::Direct` edges for `kind = "bin"` object emission
/// (strictly AFTER 100% of `core_out.prog.funs` have been proved in `core_safety.tl`).
fn compute_main_reachable_mask(funs: &[LoweredMirFun]) -> Option<Vec<bool>> with Alloc {
    let mut main_idx: Option<usize> = Option::None;
    for i in 0usize..funs.len() {
        if funs[i].sym_name.as_str() == "main" || funs[i].short_name.as_str() == "main" {
            main_idx = Option::Some(i);
            break;
        }
    }
    let Option::Some(mi) = main_idx else { return Option::None; };
    let n = funs.len();
    let mut reach: Vec<bool> = Vec::with_capacity(n);
    for _ in 0usize..n { reach.push(false); }
    reach.update(mi, |r| *r = true);
    let mut work: Vec<usize> = Vec::with_capacity(n);
    work.push(mi);
    let mut wi: usize = 0usize;
    while wi < work.len() decreases n.saturating_sub(wi) {
        let cur = work[wi];
        wi += 1usize;
        let blks = &funs[cur].mir_fun.blocks.entries;
        for bi in 0usize..blks.len() {
            let insts = &blks[bi].1.body;
            for ii in 0usize..insts.len() {
                if let Inst::Call(callee, _) = &insts[ii].0 {
                    if let Callee::Direct(cfid) = callee {
                        for fi in 0usize..n {
                            if funs[fi].fid == *cfid && !reach[fi] {
                                reach.update(fi, |r| *r = true);
                                work.push(fi);
                            }
                        }
                    }
                }
            }
        }
    }
    Option::Some(reach)
}

fn failed_compile(mir_res: &CoreMirLoweringResult, kbinds: Vec<KernelFnBinding>, err: String) -> BackendCompileResult with Alloc {
    BackendCompileResult {
        obj_bytes: Vec::new(),
        fun_count: 0usize,
        total_insns: 0usize,
        total_brks: 0usize,
        mir_funs_ok: mir_res.mir_funs_ok,
        mir_core_funs: mir_res.core_funs,
        notrap_facts_cited: mir_res.notrap_facts_cited,
        pcc_artifacts: Vec::new(),
        kernel_bindings: kbinds,
        err,
    }
}

/// The first Core0 function lowering lost. A dropped function is skipped by every check below, and
/// any may run: a generic body is reached through trait dispatch with no call that names it.
fn first_unlowered_fun(core_out: &CoreElabOutput, lowered: &[LoweredMirFun]) -> Option<usize> with Alloc {
    let funs = &core_out.prog.funs.entries;
    let mut present: Vec<bool> = Vec::with_capacity(funs.len());
    for _ in 0usize..funs.len() {
        present.push(false);
    }
    for li in 0usize..lowered.len() {
        let fi = lowered[li].core_fun_idx;
        if fi >= funs.len() { continue; }
        present.update(fi, |x| *x = true);
    }
    for fi in 0usize..funs.len() {
        if !present[fi] { return Option::Some(fi); }
    }
    Option::None
}

/// Compiles `core_out` strictly through `Core0 -> lower_core_fun -> FunArena<MirDX> -> A64`
/// (with optional external `[pipeline] mir` rewrites) into a 64-bit ARM64 Mach-O `.o` and 4-stage PCC.
pub fn compile_core_to_a64_macho_with_rewrites(
    core_out: &CoreElabOutput,
    kbinds: Vec<KernelFnBinding>,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    mir_rewrites: &[(String, FunArena<MirD<DefaultOracle, EmptyExts>>)],
    declared_externs: &[ExternId],
    prune_to_main: bool,
    strict_borrows: bool,
) -> BackendCompileResult with Alloc + div + trap {
    let mir_res = run_real_core_to_mir_lowering(core_out, site_notrap_hashes);
    let reach_opt = if prune_to_main { compute_main_reachable_mask(mir_res.funs.as_slice()) } else { Option::None };
    // A function that failed to lower would be missing from the object.
    let missing = if mir_res.funs.len() == mir_res.core_funs {
        Option::None
    } else {
        first_unlowered_fun(core_out, mir_res.funs.as_slice())
    };
    if let Option::Some(fi) = missing {
        let mut msg = String::from_str("MIR lowering dropped a function");
        let fid = core_out.prog.funs.entries[fi].0;
        for ni in 0usize..core_out.names.entries.len() {
            if core_out.names.entries[ni].0 == fid {
                if let Option::Some(h) = &core_out.names.entries[ni].1.fn_header {
                    msg.push_str(" `");
                    msg.push_str(h.as_str());
                    msg.push_str("`");
                }
                break;
            }
        }
        if !mir_res.first_err.is_empty() {
            msg.push_str(" (");
            msg.push_str(mir_res.first_err.as_str());
            msg.push_str(")");
        }
        return failed_compile(&mir_res, kbinds, msg);
    }
    let mut emitted_funs: Vec<EmittedFun> = Vec::with_capacity(mir_res.funs.len());
    let mut sym_names: Vec<String> = Vec::with_capacity(mir_res.funs.len());
    let mut ext_sym_names: Vec<String> = Vec::new();
    let mut pcc_arts: Vec<PccFunArtifact> = Vec::with_capacity(mir_res.funs.len());
    let mut total_insns: usize = 0usize;
    let mut total_brks: usize = 0usize;
    let mut total_notrap_facts: usize = mir_res.notrap_facts_cited;

    // Pruning decides only what goes into the object. Every function was verified, so each one is
    // compiled and checked, and a refusal applies whether or not its code is kept.
    let mut pruned_syms: Vec<String> = Vec::new();
    for i in 0usize..mir_res.funs.len() {
        let keep = match &reach_opt {
            Option::Some(rm) => rm[i],
            Option::None => true,
        };
        let lf = &mir_res.funs[i];
        let mir_rw_ref: Option<&FunArena<MirD<DefaultOracle, EmptyExts>>> =
            match find_mir_rewrite_idx(mir_rewrites, lf.sym_name.as_str(), lf.short_name.as_str()) {
                Option::Some(ri) => Option::Some(&mir_rewrites[ri].1),
                Option::None => Option::None,
            };
        if let Result::Err(msg) = check_stand_in_values(core_out, lf.core_fun_idx, lf.fid) {
            return failed_compile(&mir_res, kbinds, msg);
        }
        if let Result::Err(msg) = check_tag_equality(&core_out.prog.funs.entries[lf.core_fun_idx].1) {
            return failed_compile(&mir_res, kbinds, msg);
        }
        let pcc_nm = sanitize_pcc_fn_name(lf.sym_name.as_str(), pcc_arts.as_slice(), lf.fid);
        let mut emitted_opt = try_emit_certified_a64_from_core_mir(
            core_out,
            lf,
            pcc_nm.as_str(),
            site_notrap_hashes,
            mir_rw_ref,
            kbinds.as_slice(),
        );
        if emitted_opt.is_none() {
            let compiled = if keep {
                compile_general_mir_fun(core_out, lf, mir_rw_ref, &mut ext_sym_names, declared_externs, strict_borrows)
            } else {
                compile_general_mir_fun(core_out, lf, mir_rw_ref, &mut pruned_syms, declared_externs, strict_borrows)
            };
            match compiled {
                Result::Ok(pair) => { emitted_opt = Option::Some(pair); }
                Result::Err(emsg) => return failed_compile(&mir_res, kbinds, emsg),
            }
        }
        if !keep { continue; }
        if let Option::Some((em, art_opt)) = emitted_opt {
            total_insns += em.code.len() / 4usize;
            total_brks += count_brks_in_code(em.code.as_slice());
            emitted_funs.push(em);
            sym_names.push(lf.sym_name.clone());
            if let Option::Some(art) = art_opt {
                total_notrap_facts += art.facts.len();
                if is_asmfn_certified_artifact(&art) {
                    pcc_arts.push(art);
                }
            }
        }
    }

    if emitted_funs.len() == 0usize {
        let mut msg = String::from_str("no executable functions emitted");
        if !mir_res.first_err.is_empty() {
            msg.push_str(" (");
            msg.push_str(mir_res.first_err.as_str());
            msg.push_str(")");
        }
        return failed_compile(&mir_res, kbinds, msg);
    }

    let (obj_bytes, err) = match build_a64_macho_object_full(
        emitted_funs.as_slice(),
        sym_names.as_slice(),
        ext_sym_names.as_slice(),
        &[],
        "",
        Option::None,
        Vec::new(),
    ) {
        Result::Ok(o) => match write_macho64_object(&o) {
            Result::Ok(b) => (b, String::new()),
            Result::Err(_) => (Vec::new(), String::from_str("write_macho64_object failed")),
        },
        Result::Err(_) => (Vec::new(), String::from_str("build_a64_macho_object_full failed")),
    };

    BackendCompileResult {
        obj_bytes,
        fun_count: emitted_funs.len(),
        total_insns,
        total_brks,
        mir_funs_ok: mir_res.mir_funs_ok,
        mir_core_funs: mir_res.core_funs,
        notrap_facts_cited: total_notrap_facts,
        pcc_artifacts: pcc_arts,
        kernel_bindings: kbinds,
        err,
    }
}

pub fn compile_core_to_a64_macho(
    core_out: &CoreElabOutput,
    kbinds: Vec<KernelFnBinding>,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    declared_externs: &[ExternId],
    strict_borrows: bool,
) -> BackendCompileResult with Alloc + div + trap {
    let empty_rw: Vec<(String, FunArena<MirD<DefaultOracle, EmptyExts>>)> = Vec::new();
    compile_core_to_a64_macho_with_rewrites(
        core_out,
        kbinds,
        site_notrap_hashes,
        empty_rw.as_slice(),
        declared_externs,
        false,
        strict_borrows,
    )
}
