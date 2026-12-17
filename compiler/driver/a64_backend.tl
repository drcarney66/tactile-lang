//! Unified `Core0 -> FunArena<MirDX> -> A64` Native Backend & Mach-O Emitter
//! (`compiler/driver/a64_backend.tl`).
//!
//! ZERO surface-AST readers: consumes ONLY `CoreElabOutput` (`FunArena<CoreDX>`) and the real
//! `compiler/lower/lower.tl::lower_core_fun` output (`LoweredMirFun` / `FunArena<MirDX>`),
//! dispatching pure leaf functions through `a64_opt_cert.tl` and general framed functions through
//! `compile_general_mir_fun`, assembling Apple Silicon 64-bit Mach-O `.o` via `compiler/obj/macho.tl`
//! and emitting 4-stage `PccFunArtifact`s (`cert_*_end_to_end`).

use crate::a64_opt_cert::{
    LoweredMirFun, run_real_core_to_mir_lowering, try_emit_certified_a64_from_core_mir,
};
use crate::pcc_emit::{PccFunArtifact, is_asmfn_certified_artifact};
use crate::prove_synth::KernelFnBinding;
use compiler::elab::core_build::CoreElabOutput;
use compiler::obj::macho::{build_a64_macho_object_full, write_macho64_object};
use door::types::DeclHash;
use ir::dialect::{
    Bin, BitSet, CmpRel, CoreDX, DefaultOracle, ExternId, FunId, PrimKey, Radix, Sg, TyIx,
    TyShape, W,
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
use machine::mir::dialect::{MirD, MirOpX, MirRegTyX, MirValX};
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
    elide_proved_checks: bool,
    emit_err: bool,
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
            elide_proved_checks: _,
            emit_err: _,
        } = self;
        let _ = (words, relocs, pending_traps, trap_patches, ret_patches);
    }
}

impl FnCodegen {
    fn new(fid: FunId, elide_proved_checks: bool, outgoing_arg_bytes: u32) -> FnCodegen {
        FnCodegen {
            fid,
            words: Vec::new(),
            relocs: Vec::new(),
            pending_traps: Vec::new(),
            trap_patches: Vec::new(),
            ret_patches: Vec::new(),
            frame_off: outgoing_arg_bytes,
            outgoing_arg_bytes,
            elide_proved_checks,
            emit_err: false,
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
        let aligned = ((total_frame_bytes + 15u32) / 16u32) * 16u32;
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
            local_bytes: aligned - self.outgoing_arg_bytes,
            spill_bytes: 0u32,
            callee_save_bytes: 16u32,
            outgoing_arg_bytes: self.outgoing_arg_bytes,
            frame_bytes: aligned + 16u32,
            needs_probe: probed,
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

#[derive(Copy, Clone)]
struct MirSlot {
    off: u32,
    n_words: u32,
    is_slice: bool,
    elem_bytes: u8,
}

fn emit_load_slice_ptr_len(
    cg: &mut FnCodegen,
    opnd: &Opnd<MirDX>,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) -> u8 with Alloc {
    if let Option::Some(ss) = lookup_mir_opnd_slot(opnd, p_slots, r_slots) {
        cg.emit_ldr_sp(9u32, ss.off);
        if ss.n_words >= 2u32 { cg.emit_ldr_sp(10u32, ss.off + 8u32); }
        else { cg.emit_mov_reg(W::W64, 10u32, 31u32); }
        ss.elem_bytes
    } else {
        cg.emit_mov_reg(W::W64, 9u32, 31u32);
        cg.emit_mov_reg(W::W64, 10u32, 31u32);
        8u8
    }
}

fn emit_ldst_elem_reg(cg: &mut FnCodegen, eb: u8, is_load: bool) with Alloc {
    if eb == 1u8 { cg.emit_ldst_reg(W::W8, is_load, 12u32, 9u32, 11u32, false); }
    else if eb == 2u8 { cg.emit_ldst_reg(W::W16, is_load, 12u32, 9u32, 11u32, true); }
    else if eb == 4u8 { cg.emit_ldst_reg(W::W32, is_load, 12u32, 9u32, 11u32, true); }
    else { cg.emit_ldst_reg(W::W64, is_load, 12u32, 9u32, 11u32, true); }
}

fn find_or_alloc_arr_buf(
    cg: &mut FnCodegen,
    arr_buf_offs: &[(usize, usize, u32)],
    di: usize,
    ii: usize,
    total_bytes: u32,
) -> u32 {
    for abi in 0usize..arr_buf_offs.len() {
        if arr_buf_offs[abi].0 == di && arr_buf_offs[abi].1 == ii {
            return arr_buf_offs[abi].2;
        }
    }
    cg.alloc_stack(if total_bytes == 0u32 { 8u32 } else { total_bytes })
}

fn core_ty_slot_shape(core_fun: &FunArena<CoreDX>, ty: TyIx) -> (u32, bool, u8) with div {
    match core_fun.spec.types.get(ty.index() as usize) {
        Option::Some(TyShape::Slice(el)) | Option::Some(TyShape::Arr(el, _)) => {
            let eb: u8 = match core_fun.spec.types.get(el.index() as usize) {
                Option::Some(TyShape::Word(W::W8)) | Option::Some(TyShape::Bool) => 1u8,
                Option::Some(TyShape::Word(W::W16)) => 2u8,
                Option::Some(TyShape::Word(W::W32)) => 4u8,
                _ => {
                    let (ew, _, _) = core_ty_slot_shape(core_fun, *el);
                    if ew <= 1u32 { 8u8 } else { u8::truncate(ew * 8u32) }
                }
            };
            (2u32, true, eb)
        }
        Option::Some(TyShape::Agg(r)) => {
            let rlen = r.len();
            if rlen <= 1usize {
                if rlen == 1usize {
                    if let Option::Some(ft) = r.get(0usize) {
                        return core_ty_slot_shape(core_fun, *ft);
                    }
                }
                (1u32, false, 8u8)
            } else {
                let mut nw: u32 = 0u32;
                for fi in 0usize..rlen {
                    match r.get(fi) {
                        Option::Some(ft) => {
                            let (fw, _, _) = core_ty_slot_shape(core_fun, *ft);
                            nw += fw;
                        }
                        Option::None => { nw += 1u32; }
                    }
                }
                if nw == 0u32 { nw = 1u32; }
                (nw, false, 8u8)
            }
        }
        _ => (1u32, false, 8u8),
    }
}

fn agg_field_word_off(core_fun: &FunArena<CoreDX>, agg_ty: TyIx, fidx: usize) -> (u32, u32, bool, u8) with div {
    if let Option::Some(TyShape::Agg(r)) = core_fun.spec.types.get(agg_ty.index() as usize) {
        let mut woff: u32 = 0u32;
        for i in 0usize..r.len() {
            let (fw, fsl, feb) = match r.get(i) {
                Option::Some(ft) => core_ty_slot_shape(core_fun, *ft),
                Option::None => (1u32, false, 8u8),
            };
            if i == fidx {
                return (woff, fw, fsl, feb);
            }
            woff += fw;
        }
    }
    (u32::truncate(fidx), 1u32, false, 8u8)
}

fn mir_reg_ty_words(rty: &MirRegTyX) -> (u32, bool, u8) {
    match rty {
        MirRegTyX::Slice => (2u32, true, 8u8),
        MirRegTyX::AggSlot(sz) => {
            let nw = if *sz == 0u32 { 1u32 } else { (*sz + 7u32) / 8u32 };
            (nw, false, 8u8)
        }
        _ => (1u32, false, 8u8),
    }
}

fn lookup_fn_ret_words(core_out: &CoreElabOutput, fid: FunId) -> Option<u32> with div {
    for mi in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[mi].0 == fid {
            for cfi in 0usize..core_out.prog.funs.entries.len() {
                if core_out.prog.funs.entries[cfi].0 == fid {
                    let (rw, _, _) = core_ty_slot_shape(&core_out.prog.funs.entries[cfi].1, core_out.fn_ret_meta[mi].2);
                    return Option::Some(rw);
                }
            }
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

fn emit_load_mir_word(
    cg: &mut FnCodegen,
    opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>,
    reg: u32,
    p_slots: &[MirSlot],
    r_slots: &[MirSlot],
) with Alloc {
    match opnd {
        Opnd::Param(p) => {
            let i = *p as usize;
            if i < p_slots.len() {
                cg.emit_ldr_sp(reg, p_slots[i].off);
            } else {
                cg.emit_mov_reg(W::W64, reg, 31u32);
            }
        }
        Opnd::Res(r) => {
            let i = *r as usize;
            if i < r_slots.len() {
                cg.emit_ldr_sp(reg, r_slots[i].off);
            } else {
                cg.emit_mov_reg(W::W64, reg, 31u32);
            }
        }
        Opnd::Lit(MirValX::Word64(_, v)) => {
            cg.emit_imm64(reg, *v);
        }
        Opnd::Lit(MirValX::Bool(b)) => {
            cg.emit_imm64(reg, if *b { 1u64 } else { 0u64 });
        }
        Opnd::Lit(MirValX::Unit) => {
            cg.emit_mov_reg(W::W64, reg, 31u32);
        }
        _ => {
            cg.emit_mov_reg(W::W64, reg, 31u32);
        }
    }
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
    if n == 0usize { return; }
    if !is_self_edge {
        // Distinct blocks have disjoint parameter slots (`all_p_slots[di]` != `all_p_slots[tdi]`):
        // copy live parameters directly in 1 pass with ZERO temp stack slots!
        for i in 0usize..n {
            let dw = dst_p_slots[i].n_words;
            if dw == 0u32 { continue; }
            let doff = dst_p_slots[i].off;
            match lookup_mir_opnd_slot(&edge_args[i], src_p_slots, src_r_slots) {
                Option::Some(ss) => {
                    let cw = if ss.n_words < dw { ss.n_words } else { dw };
                    if ss.off != doff {
                        cg.emit_copy_words_sp(doff, ss.off, cw);
                    }
                    for wi in cw..dw {
                        cg.emit_str_sp(31u32, doff + wi * 8u32);
                    }
                }
                Option::None => {
                    emit_load_mir_word(cg, &edge_args[i], 9u32, src_p_slots, src_r_slots);
                    cg.emit_str_sp(9u32, doff);
                    for wi in 1u32..dw {
                        cg.emit_str_sp(31u32, doff + wi * 8u32);
                    }
                }
            }
        }
        return;
    }
    // Self-edge (`di == tdi`): stage live edge values through fresh scratch slots first so cyclic swaps never clobber!
    let mut tmp_offs: Vec<u32> = Vec::with_capacity(n);
    for i in 0usize..n {
        let dw = dst_p_slots[i].n_words;
        if dw == 0u32 {
            tmp_offs.push(0u32);
            continue;
        }
        let toff = cg.alloc_stack(dw * 8u32);
        tmp_offs.push(toff);
        match lookup_mir_opnd_slot(&edge_args[i], src_p_slots, src_r_slots) {
            Option::Some(ss) => {
                let cw = if ss.n_words < dw { ss.n_words } else { dw };
                cg.emit_copy_words_sp(toff, ss.off, cw);
                for wi in cw..dw {
                    cg.emit_str_sp(31u32, toff + wi * 8u32);
                }
            }
            Option::None => {
                emit_load_mir_word(cg, &edge_args[i], 9u32, src_p_slots, src_r_slots);
                cg.emit_str_sp(9u32, toff);
                for wi in 1u32..dw {
                    cg.emit_str_sp(31u32, toff + wi * 8u32);
                }
            }
        }
    }
    for i in 0usize..n {
        let dw = dst_p_slots[i].n_words;
        if dw == 0u32 { continue; }
        cg.emit_copy_words_sp(dst_p_slots[i].off, tmp_offs[i], dw);
    }
}

fn mark_mir_opnd_param_live(opnd: &Opnd<MirD<DefaultOracle, EmptyExts>>, live: &mut Vec<bool>) -> bool {
    if let Opnd::Param(p) = *opnd {
        let pi = p as usize;
        if pi < live.len() && !live[pi] {
            live.update(pi, |x| *x = true);
            return true;
        }
    }
    false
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

/// Compiles any general framed `LoweredMirFun` (`Core0` + `FunArena<MirDX>`) into AAPCS64 ARM64
/// machine code with ZERO surface-AST reads and ZERO backwards-reconstructed fake PCC certs.
fn intern_extern_sym_name(
    core_out: &CoreElabOutput,
    fid: FunId,
    eid: ExternId,
    ext_sym_names: &mut Vec<String>,
) -> u64 with Alloc {
    let mut raw_name = String::new();
    for ni in 0usize..core_out.names.entries.len() {
        if core_out.names.entries[ni].0 == fid {
            let eps = &core_out.names.entries[ni].1.extern_paths.entries;
            for ei in 0usize..eps.len() {
                if eps[ei].0.raw() == eid.raw() {
                    raw_name = eps[ei].1.clone();
                    break;
                }
            }
            break;
        }
    }
    let mut sym = String::new();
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
    for i in 0usize..ext_sym_names.len() {
        if ext_sym_names[i].as_str() == sym.as_str() {
            return i as u64;
        }
    }
    let idx = ext_sym_names.len() as u64;
    ext_sym_names.push(sym);
    idx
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
) -> Result<(EmittedFun, Option<PccFunArtifact>), String> with Alloc + div {
    match rewritten_mir {
        Option::Some(rw) => compile_general_mir_fun_inner(core_out, lf, rw, ext_sym_names),
        Option::None => compile_general_mir_fun_inner(core_out, lf, &lf.mir_fun, ext_sym_names),
    }
}

fn compile_general_mir_fun_inner(
    core_out: &CoreElabOutput,
    lf: &LoweredMirFun,
    mir_fun: &FunArena<MirD<DefaultOracle, EmptyExts>>,
    ext_sym_names: &mut Vec<String>,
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
    for di in 0usize..nblks {
        id_map.push((mir_fun.blocks.entries[orig_order[di]].0, di));
    }

    // Pre-scan all `Inst::Call` sites to reserve outgoing AAPCS64 stack-arg area at `[sp, #0..]`
    // for calls with `> 8` argument words (`x0..x7` in registers, args `8..` at `[sp, #(k-8)*8]`).
    let mut max_out_stack_words: u32 = 0u32;
    for di in 0usize..nblks {
        let orig_idx = orig_order[di];
        let orig_blk_id = mir_fun.blocks.entries[orig_idx].0;
        let mblk = &mir_fun.blocks.entries[orig_idx].1;
        let cblk_idx = find_core_blk_idx(core_fun, orig_blk_id);
        for ii in 0usize..mblk.body.len() {
            if let Inst::Call(_, args) = &mblk.body[ii].0 {
                let mut aw: u32 = 0u32;
                for ai in 0usize..args.len() {
                    let nw: u32 = match &args[ai] {
                        Opnd::Param(p) => {
                            let pi = *p as usize;
                            if cblk_idx < core_fun.blocks.entries.len()
                                && pi < core_fun.blocks.entries[cblk_idx].1.params.len()
                            {
                                let (cnw, _, _) = core_ty_slot_shape(core_fun, core_fun.blocks.entries[cblk_idx].1.params[pi]);
                                if cnw > 2u32 { 1u32 } else { cnw }
                            } else if pi < mblk.params.len() {
                                let (mnw, _, _) = mir_reg_ty_words(&mblk.params[pi]);
                                if mnw > 2u32 { 1u32 } else { mnw }
                            } else {
                                1u32
                            }
                        }
                        Opnd::Res(r) => {
                            let target = *r as usize;
                            let mut found_w: Option<u32> = Option::None;
                            if cblk_idx < core_fun.blocks.entries.len() {
                                if let Option::Some(cty) = lookup_core_blk_opnd_ty(&core_fun.blocks.entries[cblk_idx].1, &Opnd::Res(*r)) {
                                    let (cnw, _, _) = core_ty_slot_shape(core_fun, cty);
                                    found_w = Option::Some(if cnw > 2u32 { 1u32 } else { cnw });
                                }
                            }
                            match found_w {
                                Option::Some(w) => w,
                                Option::None => {
                                    let mut cur_r: usize = 0usize;
                                    let mut mw: u32 = 1u32;
                                    for mi in 0usize..mblk.body.len() {
                                        let n = mblk.body[mi].1.len();
                                        if target < cur_r + n {
                                            let (mnw, _, _) = mir_reg_ty_words(&mblk.body[mi].1[target - cur_r]);
                                            mw = if mnw > 2u32 { 1u32 } else { mnw };
                                            break;
                                        }
                                        cur_r += n;
                                    }
                                    mw
                                }
                            }
                        }
                        Opnd::Lit(_) => 1u32,
                    };
                    aw += nw;
                }
                if aw > 8u32 {
                    let extra = aw - 8u32;
                    if extra > max_out_stack_words {
                        max_out_stack_words = extra;
                    }
                }
            }
        }
    }
    let outgoing_arg_bytes = ((max_out_stack_words * 8u32 + 15u32) / 16u32) * 16u32;

    let mut cg = FnCodegen::new(lf.fid, lf.is_proved, outgoing_arg_bytes);

    // Prologue: `stp x29, x30, [sp, #-16]!; add x29, sp, #0; sub sp, sp, #0` (patched in `finish`)
    cg.emit_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32);
    cg.emit_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false);
    cg.emit_add_sub_imm(W::W64, true, false, 31u32, 31u32, 0u32, false);
    let body_start = cg.words.len();

    // Determine return word count from `core_out.fn_ret_meta`.
    let mut ret_words: u32 = 1u32;
    for mi in 0usize..core_out.fn_ret_meta.len() {
        if core_out.fn_ret_meta[mi].0 == lf.fid {
            let (rw, _, _) = core_ty_slot_shape(core_fun, core_out.fn_ret_meta[mi].2);
            ret_words = rw;
            break;
        }
    }
    let mut ret_ptr_slot: Option<u32> = Option::None;
    if ret_words > 2u32 {
        let rps = cg.alloc_stack(8u32);
        cg.emit_str_sp(8u32, rps);
        ret_ptr_slot = Option::Some(rps);
    }

    // Backward liveness on non-entry block parameters so dead carried locals allocate 0 stack slots
    // and emit 0 edge-copy instructions across `if`/`else`/`&&`/`||`/`while`/`for` blocks!
    let mut live_params: Vec<Vec<bool>> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        let mblk = &mir_fun.blocks.entries[orig_order[di]].1;
        let mut lv: Vec<bool> = Vec::with_capacity(mblk.params.len());
        for _ in 0usize..mblk.params.len() {
            lv.push(di == 0usize);
        }
        live_params.push(lv);
    }
    let mut lp_changed = true;
    let mut lp_iter: usize = 0usize;
    while lp_changed && lp_iter < 64usize
        decreases 64usize - lp_iter
    {
        lp_changed = false;
        lp_iter += 1usize;
        for di in 1usize..nblks {
            let mblk = &mir_fun.blocks.entries[orig_order[di]].1;
            let mut my_live = live_params[di].clone();
            let mut chg = false;
            for ii in 0usize..mblk.body.len() {
                match &mblk.body[ii].0 {
                    Inst::Op(_, args) | Inst::Call(_, args) => {
                        for ai in 0usize..args.len() {
                            if mark_mir_opnd_param_live(&args[ai], &mut my_live) { chg = true; }
                        }
                    }
                    Inst::CallInd(callee, args) => {
                        if mark_mir_opnd_param_live(callee, &mut my_live) { chg = true; }
                        for ai in 0usize..args.len() {
                            if mark_mir_opnd_param_live(&args[ai], &mut my_live) { chg = true; }
                        }
                    }
                }
            }
            match &mblk.term {
                Term::Jump(edge) => {
                    if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), edge.to) {
                        for ai in 0usize..edge.args.len() {
                            if ai < live_params[tdi].len() && live_params[tdi][ai] {
                                if mark_mir_opnd_param_live(&edge.args[ai], &mut my_live) { chg = true; }
                            }
                        }
                    }
                }
                Term::Branch(cond, te, fe) => {
                    if mark_mir_opnd_param_live(cond, &mut my_live) { chg = true; }
                    if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), te.to) {
                        for ai in 0usize..te.args.len() {
                            if ai < live_params[tdi].len() && live_params[tdi][ai] {
                                if mark_mir_opnd_param_live(&te.args[ai], &mut my_live) { chg = true; }
                            }
                        }
                    }
                    if let Option::Some(fdi) = find_mir_blk_dense(id_map.as_slice(), fe.to) {
                        for ai in 0usize..fe.args.len() {
                            if ai < live_params[fdi].len() && live_params[fdi][ai] {
                                if mark_mir_opnd_param_live(&fe.args[ai], &mut my_live) { chg = true; }
                            }
                        }
                    }
                }
                Term::Switch(scrut, cases, def_e) => {
                    if mark_mir_opnd_param_live(scrut, &mut my_live) { chg = true; }
                    for ci in 0usize..cases.entries.len() {
                        let ce = &cases.entries[ci].1;
                        if let Option::Some(cdi) = find_mir_blk_dense(id_map.as_slice(), ce.to) {
                            for ai in 0usize..ce.args.len() {
                                if ai < live_params[cdi].len() && live_params[cdi][ai] {
                                    if mark_mir_opnd_param_live(&ce.args[ai], &mut my_live) { chg = true; }
                                }
                            }
                        }
                    }
                    if let Option::Some(ddi) = find_mir_blk_dense(id_map.as_slice(), def_e.to) {
                        for ai in 0usize..def_e.args.len() {
                            if ai < live_params[ddi].len() && live_params[ddi][ai] {
                                if mark_mir_opnd_param_live(&def_e.args[ai], &mut my_live) { chg = true; }
                            }
                        }
                    }
                }
                Term::Return(rvs) | Term::TailCall(_, rvs) => {
                    for ai in 0usize..rvs.len() {
                        if mark_mir_opnd_param_live(&rvs[ai], &mut my_live) { chg = true; }
                    }
                }
                Term::Trap(_) => {}
            }
            if chg {
                live_params.update(di, |x| *x = my_live);
                lp_changed = true;
            }
        }
    }

    // Pre-allocate stack slots for every block's LIVE parameters only.
    let mut all_p_slots: Vec<Vec<MirSlot>> = Vec::with_capacity(nblks);
    for di in 0usize..nblks {
        let orig_idx = orig_order[di];
        let orig_blk_id = mir_fun.blocks.entries[orig_idx].0;
        let mblk = &mir_fun.blocks.entries[orig_idx].1;
        let cblk_idx = find_core_blk_idx(core_fun, orig_blk_id);
        let mut pslots: Vec<MirSlot> = Vec::with_capacity(mblk.params.len());
        for pi in 0usize..mblk.params.len() {
            if !live_params[di][pi] {
                pslots.push(MirSlot { off: 0u32, n_words: 0u32, is_slice: false, elem_bytes: 8u8 });
                continue;
            }
            let (nw, is_sl, eb) = if cblk_idx < core_fun.blocks.entries.len()
                && pi < core_fun.blocks.entries[cblk_idx].1.params.len()
            {
                core_ty_slot_shape(core_fun, core_fun.blocks.entries[cblk_idx].1.params[pi])
            } else {
                mir_reg_ty_words(&mblk.params[pi])
            };
            let off = cg.alloc_stack(nw * 8u32);
            pslots.push(MirSlot { off, n_words: nw, is_slice: is_sl, elem_bytes: eb });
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
        if find_mut_param_pos(core_out, my_mp_idx, pi).is_some() {
            let pslot = cg.alloc_stack(8u32);
            if reg < 8u32 {
                cg.emit_str_sp(reg, pslot);
                cg.emit_copy_from_ptr_to_sp(ps.off, reg, ps.n_words);
            } else {
                cg.emit_ldr_base(16u32, 29u32, 16u32 + (reg - 8u32) * 8u32);
                cg.emit_str_sp(16u32, pslot);
                cg.emit_copy_from_ptr_to_sp(ps.off, 16u32, ps.n_words);
            }
            mut_ptr_slots.push((pi, pslot));
            reg += 1u32;
        } else if ps.n_words > 2u32 {
            if reg < 8u32 {
                cg.emit_copy_from_ptr_to_sp(ps.off, reg, ps.n_words);
            } else {
                cg.emit_ldr_base(16u32, 29u32, 16u32 + (reg - 8u32) * 8u32);
                cg.emit_copy_from_ptr_to_sp(ps.off, 16u32, ps.n_words);
            }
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

    // Pre-allocate stack buffers for any `Make` of `TyShape::Arr` so their pointers remain valid
    // across block boundaries while closed-block temporary `r_slots` reuse `block_temp_base`!
    let mut arr_buf_offs: Vec<(usize, usize, u32)> = Vec::new();
    for di in 0usize..nblks {
        let orig_idx = orig_order[di];
        let orig_blk_id = mir_fun.blocks.entries[orig_idx].0;
        let mblk = &mir_fun.blocks.entries[orig_idx].1;
        let cblk_idx = find_core_blk_idx(core_fun, orig_blk_id);
        if cblk_idx >= core_fun.blocks.entries.len() { continue; }
        let cblk = &core_fun.blocks.entries[cblk_idx].1;
        for ii in 0usize..mblk.body.len() {
            if ii < cblk.body.len() && cblk.body[ii].1.len() > 0usize {
                match &mblk.body[ii].0 {
                    Inst::Op(MirOpX::Make(_, _), args) => {
                        let cty = cblk.body[ii].1[0usize];
                        if let Option::Some(TyShape::Arr(_, arr_n)) = core_fun.spec.types.get(cty.index() as usize) {
                            let (_, _, eb) = core_ty_slot_shape(core_fun, cty);
                            let cnt = if *arr_n > 0u64 { u32::truncate(*arr_n) } else { u32::truncate(args.len()) };
                            let total_bytes = cnt * (eb as u32);
                            let boff = cg.alloc_stack(if total_bytes == 0u32 { 8u32 } else { total_bytes });
                            arr_buf_offs.push((di, ii, boff));
                        }
                    }
                    Inst::Op(MirOpX::ArrSplat(n), _) => {
                        let cty = cblk.body[ii].1[0usize];
                        let (_, _, eb) = core_ty_slot_shape(core_fun, cty);
                        let total_bytes = (*n) * (eb as u32);
                        let boff = cg.alloc_stack(if total_bytes == 0u32 { 8u32 } else { total_bytes });
                        arr_buf_offs.push((di, ii, boff));
                    }
                    _ => {}
                }
            }
        }
    }
    let block_temp_base = cg.frame_off;
    let mut max_frame_off = block_temp_base;

    // Emit each basic block in dense order, recording branch patches to target blocks.
    let mut blk_starts: Vec<usize> = Vec::with_capacity(nblks);
    for _ in 0usize..nblks { blk_starts.push(0usize); }
    let mut b_patches: Vec<(usize, usize)> = Vec::new();

    for di in 0usize..nblks {
        cg.frame_off = block_temp_base;
        blk_starts.update(di, |x| *x = cg.words.len());
        let orig_idx = orig_order[di];
        let orig_blk_id = mir_fun.blocks.entries[orig_idx].0;
        let mblk = &mir_fun.blocks.entries[orig_idx].1;
        let cblk_idx = find_core_blk_idx(core_fun, orig_blk_id);

        // Allocate stack slots for every flattened instruction result (`Opnd::Res(r)`) in this block.
        let mut r_slots: Vec<MirSlot> = Vec::with_capacity(mblk.body.len());
        let mut inst_res_base: Vec<usize> = Vec::with_capacity(mblk.body.len());
        for ii in 0usize..mblk.body.len() {
            inst_res_base.push(r_slots.len());
            let rtys = &mblk.body[ii].1;
            let has_cinst = cblk_idx < core_fun.blocks.entries.len()
                && ii < core_fun.blocks.entries[cblk_idx].1.body.len();
            let c_n_outs = if has_cinst { core_fun.blocks.entries[cblk_idx].1.body[ii].1.len() } else { 0usize };
            let n_outs = if c_n_outs > rtys.len() { c_n_outs } else if rtys.len() > 0usize { rtys.len() } else { 1usize };
            for oi in 0usize..n_outs {
                let mut nw: u32 = 1u32;
                let mut is_sl = false;
                let mut eb: u8 = 8u8;
                if has_cinst && oi < c_n_outs {
                    let (cnw, csl, ceb) = core_ty_slot_shape(core_fun, core_fun.blocks.entries[cblk_idx].1.body[ii].1[oi]);
                    nw = cnw;
                    is_sl = csl;
                    eb = ceb;
                } else if oi < rtys.len() {
                    let (mnw, msl, meb) = mir_reg_ty_words(&rtys[oi]);
                    nw = mnw;
                    is_sl = msl;
                    eb = meb;
                }
                if oi == 0usize {
                    if let Inst::Call(call_callee, _) = &mblk.body[ii].0 {
                        if let Callee::Direct(cfid) = call_callee {
                            if let Option::Some(crw) = lookup_fn_ret_words(core_out, *cfid) {
                                if crw > nw { nw = crw; }
                            }
                        }
                    }
                }
                let off = cg.alloc_stack(nw * 8u32);
                r_slots.push(MirSlot { off, n_words: nw, is_slice: is_sl, elem_bytes: eb });
            }
        }

        // Emit each instruction in `mblk.body`.
        for ii in 0usize..mblk.body.len() {
            let inst = &mblk.body[ii].0;
            let res_base = inst_res_base[ii];
            let dst = r_slots[res_base];
            let mut orig_core_ty_opt: Option<TyIx> = Option::None;
            if cblk_idx < core_fun.blocks.entries.len()
                && ii < core_fun.blocks.entries[cblk_idx].1.body.len()
            {
                let cb_inst = &core_fun.blocks.entries[cblk_idx].1.body[ii];
                if cb_inst.1.len() > 0usize {
                    orig_core_ty_opt = Option::Some(cb_inst.1[0usize]);
                }
            }

            match inst {
                Inst::Op(mop, args) => match *mop {
                    MirOpX::Wrap(bin, w, pk) => {
                        if args.len() >= 2usize {
                            let is_signed = prim_key_is_signed(pk);
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if bin == Bin::Shl {
                                if let Opnd::Lit(MirValX::Word64(_, sh)) = &args[1usize] {
                                    if *sh > 0u64 && *sh < 64u64 && w == W::W64 {
                                        cg.emit_lsl_imm(W::W64, 9u32, 9u32, u32::truncate(*sh));
                                        cg.emit_str_sp(9u32, dst.off);
                                        continue;
                                    }
                                }
                            }
                            emit_load_mir_word(&mut cg, &args[1usize], 10u32, all_p_slots[di].as_slice(), r_slots.as_slice());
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
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            emit_load_mir_word(&mut cg, &args[1usize], 10u32, all_p_slots[di].as_slice(), r_slots.as_slice());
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
                                cg.emit_trap_cond(A64CondX::Cs, TrapKind::ShiftOverflow);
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
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            emit_load_mir_word(&mut cg, &args[1usize], 10u32, all_p_slots[di].as_slice(), r_slots.as_slice());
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
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            cg.emit_movz(W::W64, 10u32, 1u16, 0u32);
                            cg.emit_alu_reg(W::W64, Bin::Xor, false, 9u32, 9u32, 10u32);
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    MirOpX::Not(w) => {
                        if args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            cg.emit_imm64(10u32, u64::MAX);
                            cg.emit_alu_reg(W::W64, Bin::Xor, false, 9u32, 9u32, 10u32);
                            if w != W::W64 { cg.emit_extend(w, false, 9u32, 9u32); }
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    MirOpX::Widen(sg, w_from, _) => {
                        if args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if w_from != W::W64 {
                                cg.emit_extend(w_from, sg == Sg::S, 9u32, 9u32);
                            }
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    MirOpX::Trunc(_, w_to) => {
                        if args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if w_to != W::W64 {
                                cg.emit_extend(w_to, false, 9u32, 9u32);
                            }
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    MirOpX::Narrow(_, _, sg, w_to) => {
                        if args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if !cg.elide_proved_checks && w_to != W::W64 {
                                cg.emit_extend(w_to, sg == Sg::S, 10u32, 9u32);
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 10u32);
                                cg.emit_trap_cond(A64CondX::Ne, TrapKind::NarrowOverflow);
                            }
                            if w_to != W::W64 {
                                cg.emit_extend(w_to, false, 9u32, 9u32);
                            }
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    MirOpX::Select => {
                        if args.len() >= 3usize {
                            let mut copied_multi = false;
                            if let Opnd::Lit(MirValX::Bool(true)) = &args[0usize] {
                                if let Option::Some(ss) = lookup_mir_opnd_slot(&args[1usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                    if ss.n_words >= 2u32 && dst.n_words >= 2u32 {
                                        let cw = if ss.n_words < dst.n_words { ss.n_words } else { dst.n_words };
                                        cg.emit_copy_words_sp(dst.off, ss.off, cw);
                                        copied_multi = true;
                                    }
                                }
                            }
                            if !copied_multi {
                                emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[1usize], 10u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                emit_load_mir_word(&mut cg, &args[2usize], 11u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                cg.emit_add_sub_imm(W::W64, true, true, 31u32, 9u32, 0u32, false);
                                cg.emit_cond_sel(W::W64, false, A64CondX::Ne, 9u32, 10u32, 11u32);
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                    }
                    MirOpX::Len => {
                        if args.len() >= 1usize {
                            if let Option::Some(ss) = lookup_mir_opnd_slot(&args[0usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                if ss.n_words >= 2u32 {
                                    cg.emit_ldr_sp(9u32, ss.off + 8u32);
                                } else {
                                    cg.emit_mov_reg(W::W64, 9u32, 31u32);
                                }
                                cg.emit_str_sp(9u32, dst.off);
                            }
                        }
                    }
                    MirOpX::Index | MirOpX::IndexU => {
                        if args.len() >= 2usize {
                            let is_checked = *mop == MirOpX::Index;
                            let eb = emit_load_slice_ptr_len(&mut cg, &args[0usize], all_p_slots[di].as_slice(), r_slots.as_slice());
                            emit_load_mir_word(&mut cg, &args[1usize], 11u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if is_checked {
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 11u32, 10u32);
                                cg.emit_trap_cond(A64CondX::Cs, TrapKind::OutOfBounds);
                            }
                            if eb > 8u8 {
                                cg.emit_imm64(13u32, eb as u64);
                                cg.emit_alu_reg(W::W64, Bin::Mul, false, 13u32, 11u32, 13u32);
                                cg.emit_alu_reg(W::W64, Bin::Add, false, 14u32, 9u32, 13u32);
                                let ncopy = if dst.n_words > 0u32 { dst.n_words } else { (eb as u32) / 8u32 };
                                for wi in 0u32..ncopy {
                                    cg.emit_ldst_uoff(W::W64, true, 12u32, 14u32, wi * 8u32);
                                    cg.emit_str_sp(12u32, dst.off + wi * 8u32);
                                }
                            } else {
                                emit_ldst_elem_reg(&mut cg, eb, true);
                                cg.emit_str_sp(12u32, dst.off);
                            }
                        }
                    }
                    MirOpX::Update | MirOpX::UpdateU => {
                        if args.len() >= 3usize {
                            let is_checked = *mop == MirOpX::Update;
                            let eb = emit_load_slice_ptr_len(&mut cg, &args[0usize], all_p_slots[di].as_slice(), r_slots.as_slice());
                            emit_load_mir_word(&mut cg, &args[1usize], 11u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            emit_load_mir_word(&mut cg, &args[2usize], 12u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            if is_checked {
                                cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 11u32, 10u32);
                                cg.emit_trap_cond(A64CondX::Cs, TrapKind::OutOfBounds);
                            }
                            emit_ldst_elem_reg(&mut cg, eb, false);
                            cg.emit_str_sp(9u32, dst.off);
                            if dst.n_words >= 2u32 {
                                cg.emit_str_sp(10u32, dst.off + 8u32);
                            }
                        }
                    }
                    MirOpX::ArrSplat(count) => {
                        let eb: u32 = dst.elem_bytes as u32;
                        let buf_off = find_or_alloc_arr_buf(&mut cg, arr_buf_offs.as_slice(), di, ii, count * eb);
                        cg.emit_addr_sp(12u32, buf_off);
                        if count > 0u32 && args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            cg.emit_mov_reg(W::W64, 14u32, 12u32);
                            cg.emit_imm64(16u32, count as u64);
                            let top = cg.words.len();
                            if eb == 1u32 { cg.emit_ldst_uoff(W::W8, false, 9u32, 14u32, 0u32); }
                            else if eb == 2u32 { cg.emit_ldst_uoff(W::W16, false, 9u32, 14u32, 0u32); }
                            else if eb == 4u32 { cg.emit_ldst_uoff(W::W32, false, 9u32, 14u32, 0u32); }
                            else { cg.emit_ldst_uoff(W::W64, false, 9u32, 14u32, 0u32); }
                            cg.emit_add_sub_imm(W::W64, false, false, 14u32, 14u32, eb, false);
                            cg.emit_add_sub_imm(W::W64, true, true, 16u32, 16u32, 1u32, false);
                            let jb = cg.emit_bcond_placeholder(A64CondX::Ne);
                            cg.patch_bcond(jb, A64CondX::Ne, top);
                        }
                        cg.emit_str_sp(12u32, dst.off);
                        cg.emit_imm64(10u32, count as u64);
                        cg.emit_str_sp(10u32, dst.off + 8u32);
                    }
                    MirOpX::Make(_, discr) => {
                        let is_arr = match orig_core_ty_opt {
                            Option::Some(cty) => match core_fun.spec.types.get(cty.index() as usize) {
                                Option::Some(TyShape::Arr(_, _)) => true,
                                _ => false,
                            },
                            Option::None => false,
                        };
                        if is_arr {
                            // Materialize contiguous fixed array `[T; N]` on stack and store `(ptr, len)` descriptor!
                            let eb: u32 = dst.elem_bytes as u32;
                            let buf_off = find_or_alloc_arr_buf(&mut cg, arr_buf_offs.as_slice(), di, ii, u32::truncate(args.len()) * eb);
                            cg.emit_addr_sp(12u32, buf_off);
                            for ai in 0usize..args.len() {
                                let boff = u32::truncate(ai) * eb;
                                if eb > 8u32 {
                                    let ew = eb / 8u32;
                                    match lookup_mir_opnd_slot(&args[ai], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                        Option::Some(aslot) => {
                                            for wi in 0u32..ew {
                                                if wi < aslot.n_words {
                                                    cg.emit_ldr_sp(9u32, aslot.off + wi * 8u32);
                                                } else {
                                                    cg.emit_mov_reg(W::W64, 9u32, 31u32);
                                                }
                                                cg.emit_ldst_uoff(W::W64, false, 9u32, 12u32, boff + wi * 8u32);
                                            }
                                        }
                                        Option::None => {
                                            emit_load_mir_word(&mut cg, &args[ai], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                            cg.emit_ldst_uoff(W::W64, false, 9u32, 12u32, boff);
                                            for wi in 1u32..ew {
                                                cg.emit_ldst_uoff(W::W64, false, 31u32, 12u32, boff + wi * 8u32);
                                            }
                                        }
                                    }
                                } else {
                                    emit_load_mir_word(&mut cg, &args[ai], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                    if eb == 1u32 { cg.emit_ldst_uoff(W::W8, false, 9u32, 12u32, boff); }
                                    else if eb == 2u32 { cg.emit_ldst_uoff(W::W16, false, 9u32, 12u32, boff); }
                                    else if eb == 4u32 { cg.emit_ldst_uoff(W::W32, false, 9u32, 12u32, boff); }
                                    else { cg.emit_ldst_uoff(W::W64, false, 9u32, 12u32, boff); }
                                }
                            }
                            cg.emit_str_sp(12u32, dst.off);
                            cg.emit_imm64(10u32, args.len() as u64);
                            cg.emit_str_sp(10u32, dst.off + 8u32);
                        } else {
                            // Zero-initialize all aggregate words first, then write each field at its exact
                            // `agg_field_word_off(cty, ai)` so multi-payload/mixed-width enum & struct fields
                            // agree 1-for-1 with `MirOpX::Get(fidx)`!
                            for wi in 0u32..dst.n_words {
                                cg.emit_str_sp(31u32, dst.off + wi * 8u32);
                            }
                            if args.len() == 0usize && discr > 0u64 {
                                cg.emit_imm64(9u32, discr);
                                cg.emit_str_sp(9u32, dst.off);
                            } else {
                                let is_agg_ty = match orig_core_ty_opt {
                                    Option::Some(cty) => match core_fun.spec.types.get(cty.index() as usize) {
                                        Option::Some(TyShape::Agg(_)) => true,
                                        _ => false,
                                    },
                                    Option::None => false,
                                };
                                let mut wcur: u32 = 0u32;
                                for ai in 0usize..args.len() {
                                    let field_off = if is_agg_ty {
                                        match orig_core_ty_opt {
                                            Option::Some(cty) => agg_field_word_off(core_fun, cty, ai).0,
                                            Option::None => wcur,
                                        }
                                    } else {
                                        wcur
                                    };
                                    if field_off >= dst.n_words { break; }
                                    match lookup_mir_opnd_slot(&args[ai], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                        Option::Some(ss) => {
                                            let rem = dst.n_words - field_off;
                                            let cw = if ss.n_words < rem { ss.n_words } else { rem };
                                            cg.emit_copy_words_sp(dst.off + field_off * 8u32, ss.off, cw);
                                            wcur = field_off + cw;
                                        }
                                        Option::None => {
                                            emit_load_mir_word(&mut cg, &args[ai], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                            cg.emit_str_sp(9u32, dst.off + field_off * 8u32);
                                            wcur = field_off + 1u32;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    MirOpX::Get(fidx) | MirOpX::Take(fidx) => {
                        if args.len() >= 1usize {
                            if let Option::Some(ss) = lookup_mir_opnd_slot(&args[0usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                let mut woff = fidx;
                                if cblk_idx < core_fun.blocks.entries.len()
                                    && ii < core_fun.blocks.entries[cblk_idx].1.body.len()
                                {
                                    let cb = &core_fun.blocks.entries[cblk_idx].1;
                                    if let Inst::Op(_, cargs) = &cb.body[ii].0 {
                                        if cargs.len() >= 1usize {
                                            if let Option::Some(bty) = lookup_core_blk_opnd_ty(cb, &cargs[0usize]) {
                                                let (fw_off, _, _, _) = agg_field_word_off(core_fun, bty, fidx as usize);
                                                woff = fw_off;
                                            }
                                        }
                                    }
                                }
                                if woff + dst.n_words <= ss.n_words {
                                    cg.emit_copy_words_sp(dst.off, ss.off + woff * 8u32, dst.n_words);
                                } else {
                                    cg.emit_ldr_sp(9u32, ss.off);
                                    cg.emit_str_sp(9u32, dst.off);
                                }
                            }
                        }
                    }
                    MirOpX::SetField(fidx) => {
                        if args.len() >= 2usize {
                            if let Option::Some(ss) = lookup_mir_opnd_slot(&args[0usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                let cw = if ss.n_words < dst.n_words { ss.n_words } else { dst.n_words };
                                cg.emit_copy_words_sp(dst.off, ss.off, cw);
                            }
                            let mut woff = fidx;
                            let mut fw: u32 = 1u32;
                            if let Option::Some(dty) = orig_core_ty_opt {
                                let (fw_off, fw_len, _, _) = agg_field_word_off(core_fun, dty, fidx as usize);
                                woff = fw_off;
                                fw = fw_len;
                            }
                            if woff < dst.n_words {
                                let rem = dst.n_words - woff;
                                let copy_max = if fw < rem { fw } else { rem };
                                match lookup_mir_opnd_slot(&args[1usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                    Option::Some(vs) => {
                                        let cw = if vs.n_words < copy_max { vs.n_words } else { copy_max };
                                        cg.emit_copy_words_sp(dst.off + woff * 8u32, vs.off, cw);
                                    }
                                    Option::None => {
                                        emit_load_mir_word(&mut cg, &args[1usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                        cg.emit_str_sp(9u32, dst.off + woff * 8u32);
                                    }
                                }
                            }
                        }
                    }
                    MirOpX::Tag => {
                        if args.len() >= 1usize {
                            emit_load_mir_word(&mut cg, &args[0usize], 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                            cg.emit_str_sp(9u32, dst.off);
                        }
                    }
                    _ => {
                        cg.emit_str_sp(31u32, dst.off);
                    }
                },
                Inst::Call(callee, args) => {
                    let mut callee_entry_opt: Option<&FunArena<CoreDX>> = Option::None;
                    let mut callee_mp_idx: Option<usize> = Option::None;
                    if let Callee::Direct(cfid) = callee {
                        callee_mp_idx = lookup_fn_mut_params(core_out, *cfid);
                        for cfi in 0usize..core_out.prog.funs.entries.len() {
                            if core_out.prog.funs.entries[cfi].0 == *cfid {
                                callee_entry_opt = Option::Some(&core_out.prog.funs.entries[cfi].1);
                                break;
                            }
                        }
                    }
                    // Pre-stage `&mut` arguments into their copy-out result slots (`r_slots[res_base + 1 + k]`)
                    // BEFORE loading `x0..x7` so scratch registers (`x14..x16`) never clobber argument registers.
                    for ai in 0usize..args.len() {
                        if let Option::Some(mk) = find_mut_param_pos(core_out, callee_mp_idx, ai) {
                            let out_idx = res_base + 1usize + mk;
                            if out_idx < r_slots.len() {
                                let os = r_slots[out_idx];
                                match lookup_mir_opnd_slot(&args[ai], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                                    Option::Some(ss) => {
                                        let cw = if ss.n_words < os.n_words { ss.n_words } else { os.n_words };
                                        cg.emit_copy_words_sp(os.off, ss.off, cw);
                                        for wi in cw..os.n_words {
                                            cg.emit_str_sp(31u32, os.off + wi * 8u32);
                                        }
                                    }
                                    Option::None => {
                                        emit_load_mir_word(&mut cg, &args[ai], 16u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                        cg.emit_str_sp(16u32, os.off);
                                        for wi in 1u32..os.n_words {
                                            cg.emit_str_sp(31u32, os.off + wi * 8u32);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let mut arg_reg: u32 = 0u32;
                    for ai in 0usize..args.len() {
                        if let Option::Some(mk) = find_mut_param_pos(core_out, callee_mp_idx, ai) {
                            let out_idx = res_base + 1usize + mk;
                            let ptr_off = if out_idx < r_slots.len() { r_slots[out_idx].off } else { 0u32 };
                            if arg_reg < 8u32 {
                                cg.emit_addr_sp(arg_reg, ptr_off);
                            } else {
                                cg.emit_addr_sp(16u32, ptr_off);
                                cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                            }
                            arg_reg += 1u32;
                            continue;
                        }
                        let exp_nw: u32 = match callee_entry_opt {
                            Option::Some(cf) => {
                                let eb_idx = find_core_blk_idx(cf, cf.entry);
                                if eb_idx < cf.blocks.entries.len() && ai < cf.blocks.entries[eb_idx].1.params.len() {
                                    core_ty_slot_shape(cf, cf.blocks.entries[eb_idx].1.params[ai]).0
                                } else { 0u32 }
                            }
                            Option::None => 0u32,
                        };
                        match lookup_mir_opnd_slot(&args[ai], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                            Option::Some(ss) => {
                                let eff_nw = if exp_nw > ss.n_words { exp_nw } else { ss.n_words };
                                if eff_nw > 2u32 {
                                    let ptr_off = if ss.n_words >= eff_nw {
                                        ss.off
                                    } else {
                                        let toff = cg.alloc_stack(eff_nw * 8u32);
                                        for wi in 0u32..eff_nw {
                                            if wi < ss.n_words {
                                                cg.emit_ldr_sp(16u32, ss.off + wi * 8u32);
                                                cg.emit_str_sp(16u32, toff + wi * 8u32);
                                            } else {
                                                cg.emit_str_sp(31u32, toff + wi * 8u32);
                                            }
                                        }
                                        toff
                                    };
                                    if arg_reg < 8u32 {
                                        cg.emit_addr_sp(arg_reg, ptr_off);
                                    } else {
                                        cg.emit_addr_sp(16u32, ptr_off);
                                        cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                                    }
                                    arg_reg += 1u32;
                                } else {
                                    for wi in 0u32..eff_nw {
                                        if wi < ss.n_words {
                                            if arg_reg < 8u32 {
                                                cg.emit_ldr_sp(arg_reg, ss.off + wi * 8u32);
                                            } else {
                                                cg.emit_ldr_sp(16u32, ss.off + wi * 8u32);
                                                cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                                            }
                                        } else if arg_reg < 8u32 {
                                            cg.emit_mov_reg(W::W64, arg_reg, 31u32);
                                        } else {
                                            cg.emit_str_sp(31u32, (arg_reg - 8u32) * 8u32);
                                        }
                                        arg_reg += 1u32;
                                    }
                                }
                            }
                            Option::None => {
                                if arg_reg < 8u32 {
                                    emit_load_mir_word(&mut cg, &args[ai], arg_reg, all_p_slots[di].as_slice(), r_slots.as_slice());
                                } else {
                                    emit_load_mir_word(&mut cg, &args[ai], 16u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                    cg.emit_str_sp(16u32, (arg_reg - 8u32) * 8u32);
                                }
                                arg_reg += 1u32;
                            }
                        }
                    }
                    let eff_ret_nw: u32 = match callee {
                        Callee::Direct(cfid) => match lookup_fn_ret_words(core_out, *cfid) {
                            Option::Some(crw) => crw,
                            Option::None => dst.n_words,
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
                            let ext_idx = intern_extern_sym_name(core_out, lf.fid, *eid, ext_sym_names);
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
        match &mblk.term {
            Term::Jump(edge) => {
                if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), edge.to) {
                    emit_copy_edge_args(&mut cg, edge.args.as_slice(), all_p_slots[di].as_slice(), r_slots.as_slice(), all_p_slots[tdi].as_slice(), tdi == di);
                    let b_idx = cg.emit_b_placeholder();
                    b_patches.push((b_idx, tdi));
                }
            }
            Term::Branch(cond, te, fe) => {
                emit_load_mir_word(&mut cg, cond, 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                let cbz_idx = cg.emit_cbz_placeholder(false, 9u32);
                if let Option::Some(tdi) = find_mir_blk_dense(id_map.as_slice(), te.to) {
                    emit_copy_edge_args(&mut cg, te.args.as_slice(), all_p_slots[di].as_slice(), r_slots.as_slice(), all_p_slots[tdi].as_slice(), tdi == di);
                    let tb = cg.emit_b_placeholder();
                    b_patches.push((tb, tdi));
                }
                let else_pos = cg.words.len();
                cg.patch_cbz(cbz_idx, false, 9u32, else_pos);
                if let Option::Some(fdi) = find_mir_blk_dense(id_map.as_slice(), fe.to) {
                    emit_copy_edge_args(&mut cg, fe.args.as_slice(), all_p_slots[di].as_slice(), r_slots.as_slice(), all_p_slots[fdi].as_slice(), fdi == di);
                    let fb = cg.emit_b_placeholder();
                    b_patches.push((fb, fdi));
                }
            }
            Term::Switch(scrut, cases, def_edge) => {
                emit_load_mir_word(&mut cg, scrut, 9u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                for ci in 0usize..cases.entries.len() {
                    let cval = cases.entries[ci].0;
                    let ce = &cases.entries[ci].1;
                    cg.emit_imm64(10u32, cval);
                    cg.emit_alu_reg(W::W64, Bin::Sub, true, 31u32, 9u32, 10u32);
                    cg.emit_movz(W::W64, 11u32, 1u16, 0u32);
                    cg.emit_cond_sel(W::W64, false, A64CondX::Eq, 12u32, 11u32, 31u32);
                    let skip_b = cg.emit_cbz_placeholder(false, 12u32);
                    if let Option::Some(cdi) = find_mir_blk_dense(id_map.as_slice(), ce.to) {
                        emit_copy_edge_args(&mut cg, ce.args.as_slice(), all_p_slots[di].as_slice(), r_slots.as_slice(), all_p_slots[cdi].as_slice(), cdi == di);
                        let cb = cg.emit_b_placeholder();
                        b_patches.push((cb, cdi));
                    }
                    let next_pos = cg.words.len();
                    cg.patch_cbz(skip_b, false, 12u32, next_pos);
                }
                if let Option::Some(ddi) = find_mir_blk_dense(id_map.as_slice(), def_edge.to) {
                    emit_copy_edge_args(&mut cg, def_edge.args.as_slice(), all_p_slots[di].as_slice(), r_slots.as_slice(), all_p_slots[ddi].as_slice(), ddi == di);
                    let db = cg.emit_b_placeholder();
                    b_patches.push((db, ddi));
                }
            }
            Term::Return(rvs) => {
                // Copy-out updated `&mut` parameter values through their saved incoming pointers BEFORE
                // loading `x0`/`x1`/`x8` return registers.
                for mi in 0usize..mut_ptr_slots.len() {
                    let rv_idx = 1usize + mi;
                    if rv_idx < rvs.len() {
                        let pi = mut_ptr_slots[mi].0;
                        let nw = all_p_slots[0usize][pi].n_words;
                        cg.emit_ldr_sp(15u32, mut_ptr_slots[mi].1);
                        match lookup_mir_opnd_slot(&rvs[rv_idx], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                            Option::Some(ms) => {
                                let cw = if ms.n_words < nw { ms.n_words } else { nw };
                                cg.emit_copy_from_sp_to_ptr(15u32, ms.off, cw);
                                for wi in cw..nw {
                                    cg.emit_ldst_uoff(W::W64, false, 31u32, 15u32, wi * 8u32);
                                }
                            }
                            Option::None => {
                                emit_load_mir_word(&mut cg, &rvs[rv_idx], 16u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                                cg.emit_ldst_uoff(W::W64, false, 16u32, 15u32, 0u32);
                                for wi in 1u32..nw {
                                    cg.emit_ldst_uoff(W::W64, false, 31u32, 15u32, wi * 8u32);
                                }
                            }
                        }
                    }
                }
                if rvs.len() >= 1usize {
                    match lookup_mir_opnd_slot(&rvs[0usize], all_p_slots[di].as_slice(), r_slots.as_slice()) {
                        Option::Some(rs) => {
                            if ret_words == 1u32 {
                                cg.emit_ldr_sp(0u32, rs.off);
                            } else if ret_words == 2u32 {
                                cg.emit_ldr_sp(0u32, rs.off);
                                if rs.n_words >= 2u32 {
                                    cg.emit_ldr_sp(1u32, rs.off + 8u32);
                                } else {
                                    cg.emit_mov_reg(W::W64, 1u32, 31u32);
                                }
                            } else if let Option::Some(rps) = ret_ptr_slot {
                                cg.emit_ldr_sp(8u32, rps);
                                let cw = if rs.n_words < ret_words { rs.n_words } else { ret_words };
                                cg.emit_copy_from_sp_to_ptr(8u32, rs.off, cw);
                                for wi in cw..ret_words {
                                    cg.emit_ldst_uoff(W::W64, false, 31u32, 8u32, wi * 8u32);
                                }
                            }
                        }
                        Option::None => {
                            emit_load_mir_word(&mut cg, &rvs[0usize], 0u32, all_p_slots[di].as_slice(), r_slots.as_slice());
                        }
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

    let total_frame = max_frame_off;
    cg.finish(total_frame, body_start)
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

/// Compiles `core_out` strictly through `Core0 -> lower_core_fun -> FunArena<MirDX> -> A64`
/// (with optional external `[pipeline] mir` rewrites) into a 64-bit ARM64 Mach-O `.o` and 4-stage PCC.
pub fn compile_core_to_a64_macho_with_rewrites(
    core_out: &CoreElabOutput,
    kbinds: Vec<KernelFnBinding>,
    site_notrap_hashes: &[(FunId, u32, DeclHash)],
    mir_rewrites: &[(String, FunArena<MirD<DefaultOracle, EmptyExts>>)],
    prune_to_main: bool,
) -> BackendCompileResult with Alloc + div + trap {
    let mir_res = run_real_core_to_mir_lowering(core_out, site_notrap_hashes);
    let reach_opt = if prune_to_main { compute_main_reachable_mask(mir_res.funs.as_slice()) } else { Option::None };
    let mut emitted_funs: Vec<EmittedFun> = Vec::with_capacity(mir_res.funs.len());
    let mut sym_names: Vec<String> = Vec::with_capacity(mir_res.funs.len());
    let mut ext_sym_names: Vec<String> = Vec::new();
    let mut pcc_arts: Vec<PccFunArtifact> = Vec::with_capacity(mir_res.funs.len());
    let mut total_insns: usize = 0usize;
    let mut total_brks: usize = 0usize;
    let mut total_notrap_facts: usize = mir_res.notrap_facts_cited;

    for i in 0usize..mir_res.funs.len() {
        if let Option::Some(rm) = &reach_opt {
            if !rm[i] { continue; }
        }
        let lf = &mir_res.funs[i];
        let mir_rw_ref: Option<&FunArena<MirD<DefaultOracle, EmptyExts>>> =
            match find_mir_rewrite_idx(mir_rewrites, lf.sym_name.as_str(), lf.short_name.as_str()) {
                Option::Some(ri) => Option::Some(&mir_rewrites[ri].1),
                Option::None => Option::None,
            };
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
            match compile_general_mir_fun(core_out, lf, mir_rw_ref, &mut ext_sym_names) {
                Result::Ok(pair) => { emitted_opt = Option::Some(pair); }
                Result::Err(emsg) => {
                    return BackendCompileResult {
                        obj_bytes: Vec::new(),
                        fun_count: 0usize,
                        total_insns: 0usize,
                        total_brks: 0usize,
                        mir_funs_ok: mir_res.mir_funs_ok,
                        mir_core_funs: mir_res.core_funs,
                        notrap_facts_cited: mir_res.notrap_facts_cited,
                        pcc_artifacts: Vec::new(),
                        kernel_bindings: kbinds,
                        err: emsg,
                    };
                }
            }
        }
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
        return BackendCompileResult {
            obj_bytes: Vec::new(),
            fun_count: 0usize,
            total_insns: 0usize,
            total_brks: 0usize,
            mir_funs_ok: mir_res.mir_funs_ok,
            mir_core_funs: mir_res.core_funs,
            notrap_facts_cited: mir_res.notrap_facts_cited,
            pcc_artifacts: pcc_arts,
            kernel_bindings: kbinds,
            err: msg,
        };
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
) -> BackendCompileResult with Alloc + div + trap {
    let empty_rw: Vec<(String, FunArena<MirD<DefaultOracle, EmptyExts>>)> = Vec::new();
    compile_core_to_a64_macho_with_rewrites(core_out, kbinds, site_notrap_hashes, empty_rw.as_slice(), false)
}
