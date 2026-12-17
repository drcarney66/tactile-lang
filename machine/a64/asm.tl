//! AArch64 (A64) `#[target(a64)] asm fn` parser, encoder, and lifter helper feeding
//! `door::certify_asm::<A64Isa>` (`machine/a64/asm.tl`).
//!
//! - Restricted exclusively to system code with no pure Core value operation (`std::os::rt::_start`,
//!   reading/writing architectural system registers such as `mrs {t:x}, cntvct_el0`, and barriers);
//! - Refuses any instruction outside the verified A64 decoder/lifter (`tcb::spec::isa::a64::{decode, lift}`);
//! - Produces encoded A64 machine words and lifts them through `tcb::spec::isa::a64::lift::lift`
//!   so a `bv` or `decide` proof discharges the `asm fn`'s contract directly and admits the
//!   certificate via `door::certify_asm::<A64Isa>` (with zero simulation checker involved).

use crate::a64::dialect::A64CondX;
use crate::a64::emit::{
    EmitErr, append_word_le, encode_add_sub_imm, encode_alu_reg, encode_b, encode_b_cond,
    encode_bit_data1, encode_bl, encode_blr, encode_brk, encode_crc32, encode_ldst_uoff,
    encode_madd_msub, encode_movz, encode_mrs_cntvct, encode_nop, encode_ret, encode_svc,
};
use crate::a64::isa::A64Isa;
use derive::copy::derive;
use door::door::certify_asm;
use door::types::{Cert, CertErr, ObjHash, SymId, Thm};
use ir::dialect::{Bin, W};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::Nat;
use lang::int::{i32, i64, u8, u16, u32, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::Hash;
use tcb::spec::isa::a64::decode::{A64Insn as TcbA64Insn, decode_word as tcb_decode_word};
use tcb::spec::isa::a64::lift::lift as tcb_lift;
use tcb::spec::machine::rtl::Rtl as TcbRtl;

// ---- System-Register Vocabulary & Parsed `#[target(a64)] asm fn` AST --------------------------------

/// Architectural A64 system registers modeled by `tcb/spec/isa/a64/conv.tl`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum AsmSysReg {
    /// Virtual timer counter register `CNTVCT_EL0` (`mrs x_t, cntvct_el0`).
    CntvctEl0,
}

/// Operand in a parsed `#[target(a64)] asm fn` instruction line.
#[derive(Clone, Eq)]
pub enum AsmOperand {
    /// Architectural general-purpose register `x0..x30` or `sp` (`31`).
    Gpr(u32),
    /// Named output binding placeholder `{name:x}` mapped to its allocated return register.
    OutBind {
        /// Binding name from `{name:x}`.
        name: String,
        /// Architectural register index assigned by the `asm fn` ABI (e.g. `x0` for return value).
        reg: u32,
    },
    /// Named input binding placeholder `{name:x}` mapped to its parameter register.
    InBind {
        /// Binding name from `{name:x}`.
        name: String,
        /// Architectural register index assigned by the `asm fn` ABI.
        reg: u32,
    },
    /// Signed integer immediate `#imm`.
    Imm(i64),
    /// Architectural system register modeled by (e.g. `cntvct_el0`).
    SysReg(AsmSysReg),
    /// Local numeric or named branch label reference (e.g. `1f`, `1b`).
    LabelRef(String),
    /// External symbol reference (e.g. `__tl_requested_stack`, `__tl_rt_run_main`).
    SymRef(String),
    /// Base-plus-offset memory operand `[rn, #off]`.
    MemOff {
        /// Base register index (`0..=31`).
        base: u32,
        /// Signed byte offset.
        offset: i64,
    },
}

impl Drop for AsmOperand {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            AsmOperand::OutBind { name, reg: _ } => {
                let _ = name;
            }
            AsmOperand::InBind { name, reg: _ } => {
                let _ = name;
            }
            AsmOperand::LabelRef(s) => {
                let _ = s;
            }
            AsmOperand::SymRef(s) => {
                let _ = s;
            }
            _ => {}
        }
    }
}

/// One parsed line of a `#[target(a64)] asm fn` block.
#[derive(Clone, Eq)]
pub enum AsmLine {
    /// Local label definition (`1:`).
    Label {
        /// Label text without trailing `:`.
        name: String,
        /// 1-based source line inside the `asm fn` body.
        line_no: u32,
    },
    /// One A64 assembly instruction.
    Insn {
        /// Lowercase mnemonic (e.g. `"mrs"`, `"mov"`, `"svc"`, `"bl"`, `"adrp"`, `"ldr"`).
        mnemonic: String,
        /// Parsed instruction operands in A64 assembly order.
        operands: Vec<AsmOperand>,
        /// 1-based source line inside the `asm fn` body.
        line_no: u32,
    },
}

impl Drop for AsmLine {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            AsmLine::Label { name, line_no: _ } => {
                let _ = name;
            }
            AsmLine::Insn {
                mnemonic,
                operands,
                line_no: _,
            } => {
                let _ = (mnemonic, operands);
            }
        }
    }
}

/// Errors reported while parsing, encoding, or lifting a `#[target(a64)] asm fn`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum AsmParseErr {
    /// Unrecognized A64 mnemonic at source line `line_no`.
    UnknownMnemonic(u32),
    /// System register is not modeled by `tcb/spec/isa/a64/decode.tl`.
    UnsupportedSysReg(u32),
    /// Instruction decoded outside the verified A64 subset (must be rejected).
    OutsideDecoderSubset(u32),
    /// Malformed or mismatched operand list at source line `line_no`.
    BadOperand(u32),
    /// Branch referenced an undefined local label.
    UnresolvedLabel(u32),
    /// Underlying 32-bit A64 word encoder rejected an immediate or register.
    EncodeFailed(EmitErr),
}

/// Parsed and encoded `#[target(a64)] asm fn` ready for RTL lifting and `door::certify_asm`.
#[derive(Clone, Eq)]
pub struct ParsedAsmFn {
    /// Symbol-table identifier of this `asm fn` inside its object file.
    pub sym: SymId,
    /// Parsed assembly lines.
    pub lines: Vec<AsmLine>,
    /// Encoded 32-bit A64 machine words.
    pub words: Vec<u32>,
    /// Little-endian encoded machine bytes (`bytes.len() == words.len() * 4`).
    pub bytes: Vec<u8>,
}

impl Drop for ParsedAsmFn {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ParsedAsmFn {
            sym: _,
            lines,
            words,
            bytes,
        } = self;
        let _ = (lines, words, bytes);
    }
}

// ---- Ghost Decoder & Lifter Specification over Encoded `asm fn` Words ----------------------------

/// Ghost word-sequence decoder: decodes every 32-bit word of an `asm fn` through
/// `tcb::spec::isa::a64::decode::decode_word`, returning `Option::None` if any word lies outside
/// the verified A64 subset.
pub open(pub) ghost fn decode_a64_asm_words(words: Seq<u32>) -> (out: Option<Seq<TcbA64Insn>>)
    ensures match out {
        Option::Some(insns) => insns.len() == words.len(),
        Option::None => true,
    }
    decreases words.len()
{
    if words.len() == 0 {
        Option::Some(Seq::empty())
    } else {
        match tcb_decode_word(words.index_at(0)) {
            Option::None => Option::None,
            Option::Some(insn) => match decode_a64_asm_words(words.subrange(1, words.len())) {
                Option::None => Option::None,
                Option::Some(rest) => Option::Some(Seq::cons(insn, rest)),
            },
        }
    }
}

/// Ghost RTL lifter over an `asm fn`'s encoded words: decodes each word via and lifts it
/// into simultaneous-effect `TcbRtl`, forming the proof target for `door::certify_asm`.
pub open(pub) ghost fn lift_a64_asm_words(words: Seq<u32>) -> (out: Option<Seq<TcbRtl>>)
    ensures match out {
        Option::Some(rtls) => rtls.len() == words.len(),
        Option::None => true,
    }
    decreases words.len()
{
    if words.len() == 0 {
        Option::Some(Seq::empty())
    } else {
        match tcb_decode_word(words.index_at(0)) {
            Option::None => Option::None,
            Option::Some(insn) => match lift_a64_asm_words(words.subrange(1, words.len())) {
                Option::None => Option::None,
                Option::Some(rest) => Option::Some(Seq::cons(tcb_lift(insn), rest)),
            },
        }
    }
}

/// Every `mrs x_rt, cntvct_el0` word (`0xd53b_e040 | rt`, `rt < 32`) decodes in to
/// `TcbA64Insn::MrsCntvct(rt as Nat)`.
pub law mrs_cntvct_decodes(rt: u32)
    requires rt < 32u32
    ensures tcb_decode_word(0xd53b_e040u32 | rt) == Option::Some(TcbA64Insn::MrsCntvct(rt as Nat))
    by decide;

// ---- Executable Parser, Encoder & `door::certify_asm::<A64Isa>` Driver ------------------------------

/// Whether ASCII byte `b` is whitespace (` `, `\t`, `\r`, `\n`).
fn is_ascii_ws(b: u8) -> bool {
    b == b' ' || b == b'\t' || b == b'\r' || b == b'\n'
}

/// Converts an ASCII byte to lowercase.
fn ascii_lower(b: u8) -> u8 {
    if b >= b'A' && b <= b'Z' {
        b + (b'a' - b'A')
    } else {
        b
    }
}

/// Trims leading and trailing ASCII whitespace from byte slice `bs` into `(lo, hi)`.
fn trim_bounds(bs: &[u8], start: usize, end: usize) -> (r: (usize, usize))
    requires start <= end && end <= bs.len()
    ensures r.0 <= r.1 && r.1 <= bs.len()
{
    let mut lo = start;
    let mut hi = end;
    while lo < hi && is_ascii_ws(bs[lo])
        invariant lo <= hi && hi <= bs.len()
        decreases hi - lo
    {
        lo += 1usize;
    }
    while hi > lo && is_ascii_ws(bs[hi - 1usize])
        invariant lo <= hi && hi <= bs.len()
        decreases hi - lo
    {
        hi -= 1usize;
    }
    (lo, hi)
}

/// Converts ASCII byte slice `bs[lo..hi]` into a lowercase `String`.
fn slice_to_lower_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc
    requires lo <= hi && hi <= bs.len()
{
    let mut bytes: Vec<u8> = Vec::with_capacity(hi - lo);
    for i in lo..hi {
        bytes.push(ascii_lower(bs[i]));
    }
    match String::from_utf8(bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

/// Converts ASCII byte slice `bs[lo..hi]` into a `String` preserving original case.
fn slice_to_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc
    requires lo <= hi && hi <= bs.len()
{
    let mut bytes: Vec<u8> = Vec::with_capacity(hi - lo);
    for i in lo..hi {
        bytes.push(bs[i]);
    }
    match String::from_utf8(bytes) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

/// Parses an unsigned decimal or `0x`-prefixed hexadecimal integer from `bs[lo..hi]`.
fn parse_signed_int(bs: &[u8], lo: usize, hi: usize) -> Option<i64>
    requires lo <= hi && hi <= bs.len()
{
    if lo >= hi {
        return Option::None;
    }
    let mut pos = lo;
    let mut neg = false;
    if bs[pos] == b'-' {
        neg = true;
        pos += 1usize;
    } else if bs[pos] == b'+' {
        pos += 1usize;
    }
    if pos >= hi {
        return Option::None;
    }
    let mut acc: i64 = 0i64;
    if pos + 2usize <= hi && bs[pos] == b'0' && (bs[pos + 1usize] == b'x' || bs[pos + 1usize] == b'X')
    {
        pos += 2usize;
        if pos >= hi {
            return Option::None;
        }
        while pos < hi
            invariant pos <= hi && hi <= bs.len()
            decreases hi - pos
        {
            let b = bs[pos];
            let d: i64 = if b >= b'0' && b <= b'9' {
                (b - b'0') as i64
            } else if b >= b'a' && b <= b'f' {
                ((b - b'a') + 10u8) as i64
            } else if b >= b'A' && b <= b'F' {
                ((b - b'A') + 10u8) as i64
            } else if b == b'_' {
                pos += 1usize;
                continue;
            } else {
                return Option::None;
            };
            acc = acc.wrapping_mul(16i64).wrapping_add(d);
            pos += 1usize;
        }
    } else {
        while pos < hi
            invariant pos <= hi && hi <= bs.len()
            decreases hi - pos
        {
            let b = bs[pos];
            if b == b'_' {
                pos += 1usize;
                continue;
            }
            if b < b'0' || b > b'9' {
                return Option::None;
            }
            let d = (b - b'0') as i64;
            acc = acc.wrapping_mul(10i64).wrapping_add(d);
            pos += 1usize;
        }
    }
    Option::Some(if neg { acc.wrapping_neg() } else { acc })
}

/// Parses an A64 GPR spelling (`x0..x30`, `w0..w30`, `sp`, `xzr`, `wzr`, `fp`, `lr`).
fn parse_gpr_name(s: &str) -> Option<u32> {
    if s == "sp" || s == "xzr" || s == "wzr" {
        return Option::Some(31u32);
    }
    if s == "fp" {
        return Option::Some(29u32);
    }
    if s == "lr" {
        return Option::Some(30u32);
    }
    let bs = s.as_bytes();
    if bs.len() >= 2usize && (bs[0usize] == b'x' || bs[0usize] == b'w') {
        if let Option::Some(n) = parse_signed_int(bs, 1usize, bs.len()) {
            if n >= 0i64 && n <= 30i64 {
                return Option::Some(u32::narrow(n));
            }
        }
    }
    Option::None
}

/// Parses a single A64 assembly operand token at position `op_idx` on `line_no`.
fn parse_asm_operand(
    bs: &[u8],
    start: usize,
    end: usize,
    op_idx: usize,
    line_no: u32,
) -> Result<AsmOperand, AsmParseErr> with Alloc {
    let (lo, hi) = trim_bounds(bs, start, end);
    if lo >= hi {
        return Result::Err(AsmParseErr::BadOperand(line_no));
    }

    // Memory operand `[base]` or `[base, #off]`.
    if bs[lo] == b'[' {
        if bs[hi - 1usize] != b']' {
            return Result::Err(AsmParseErr::BadOperand(line_no));
        }
        let inner_lo = lo + 1usize;
        let inner_hi = hi - 1usize;
        let mut comma_pos = inner_hi;
        for i in inner_lo..inner_hi {
            if bs[i] == b',' {
                comma_pos = i;
                break;
            }
        }
        let (b_lo, b_hi) = trim_bounds(bs, inner_lo, comma_pos);
        let base_str = slice_to_lower_string(bs, b_lo, b_hi);
        let base = match parse_gpr_name(base_str.as_str()) {
            Option::Some(r) => r,
            Option::None => return Result::Err(AsmParseErr::BadOperand(line_no)),
        };
        let offset: i64 = if comma_pos < inner_hi {
            let (o_lo, o_hi) = trim_bounds(bs, comma_pos + 1usize, inner_hi);
            let imm_lo = if o_lo < o_hi && bs[o_lo] == b'#' { o_lo + 1usize } else { o_lo };
            match parse_signed_int(bs, imm_lo, o_hi) {
                Option::Some(v) => v,
                Option::None => return Result::Err(AsmParseErr::BadOperand(line_no)),
            }
        } else {
            0i64
        };
        return Result::Ok(AsmOperand::MemOff { base, offset });
    }

    // Named `asm fn` placeholder `{name:x}` / `{name}`.
    if bs[lo] == b'{' {
        if bs[hi - 1usize] != b'}' {
            return Result::Err(AsmParseErr::BadOperand(line_no));
        }
        let mut colon_pos = hi - 1usize;
        for i in (lo + 1usize)..(hi - 1usize) {
            if bs[i] == b':' {
                colon_pos = i;
                break;
            }
        }
        let (n_lo, n_hi) = trim_bounds(bs, lo + 1usize, colon_pos);
        if n_lo >= n_hi {
            return Result::Err(AsmParseErr::BadOperand(line_no));
        }
        let name = slice_to_string(bs, n_lo, n_hi);
        if op_idx == 0usize {
            return Result::Ok(AsmOperand::OutBind { name, reg: 0u32 });
        } else {
            return Result::Ok(AsmOperand::InBind {
                name,
                reg: u32::truncate(op_idx - 1usize),
            });
        }
    }

    // Immediate `#imm`.
    if bs[lo] == b'#' {
        return match parse_signed_int(bs, lo + 1usize, hi) {
            Option::Some(v) => Result::Ok(AsmOperand::Imm(v)),
            Option::None => Result::Err(AsmParseErr::BadOperand(line_no)),
        };
    }

    let lower = slice_to_lower_string(bs, lo, hi);
    let s = lower.as_str();
    if let Option::Some(r) = parse_gpr_name(s) {
        return Result::Ok(AsmOperand::Gpr(r));
    }
    if s == "cntvct_el0" {
        return Result::Ok(AsmOperand::SysReg(AsmSysReg::CntvctEl0));
    }
    // Reject unrecognized `_el0`/`_el1` system registers explicitly.
    let l_bs = s.as_bytes();
    if l_bs.len() >= 4usize
        && l_bs[l_bs.len() - 4usize] == b'_'
        && l_bs[l_bs.len() - 3usize] == b'e'
        && l_bs[l_bs.len() - 2usize] == b'l'
    {
        return Result::Err(AsmParseErr::UnsupportedSysReg(line_no));
    }
    // Numeric directional label reference (`1f`, `1b`).
    if l_bs.len() >= 2usize
        && l_bs[0usize] >= b'0'
        && l_bs[0usize] <= b'9'
        && (l_bs[l_bs.len() - 1usize] == b'f' || l_bs[l_bs.len() - 1usize] == b'b')
    {
        return Result::Ok(AsmOperand::LabelRef(lower));
    }
    if let Option::Some(v) = parse_signed_int(bs, lo, hi) {
        return Result::Ok(AsmOperand::Imm(v));
    }
    Result::Ok(AsmOperand::SymRef(slice_to_string(bs, lo, hi)))
}

/// Checks whether `mnemonic` is in the supported A64 assembly mnemonic vocabulary.
fn is_known_a64_mnemonic(m: &str) -> bool {
    m == "nop"
        || m == "ret"
        || m == "svc"
        || m == "brk"
        || m == "mrs"
        || m == "mov"
        || m == "movz"
        || m == "add"
        || m == "adds"
        || m == "sub"
        || m == "subs"
        || m == "and"
        || m == "ands"
        || m == "orr"
        || m == "eor"
        || m == "ldr"
        || m == "str"
        || m == "b"
        || m == "bl"
        || m == "blr"
        || m == "adrp"
        || m == "clz"
        || m == "rbit"
        || m == "madd"
        || m == "msub"
        || m == "crc32b"
        || m == "crc32h"
        || m == "crc32w"
        || m == "crc32x"
        || m == "crc32cb"
        || m == "crc32ch"
        || m == "crc32cw"
        || m == "crc32cx"
        || parse_b_cond_mnemonic(m).is_some()
}

/// Parses `b.<cond>` mnemonic into its architectural `A64CondX`.
fn parse_b_cond_mnemonic(m: &str) -> Option<A64CondX> {
    if m == "b.eq" {
        Option::Some(A64CondX::Eq)
    } else if m == "b.ne" {
        Option::Some(A64CondX::Ne)
    } else if m == "b.cs" || m == "b.hs" {
        Option::Some(A64CondX::Cs)
    } else if m == "b.cc" || m == "b.lo" {
        Option::Some(A64CondX::Cc)
    } else if m == "b.mi" {
        Option::Some(A64CondX::Mi)
    } else if m == "b.pl" {
        Option::Some(A64CondX::Pl)
    } else if m == "b.vs" {
        Option::Some(A64CondX::Vs)
    } else if m == "b.vc" {
        Option::Some(A64CondX::Vc)
    } else if m == "b.hi" {
        Option::Some(A64CondX::Hi)
    } else if m == "b.ls" {
        Option::Some(A64CondX::Ls)
    } else if m == "b.ge" {
        Option::Some(A64CondX::Ge)
    } else if m == "b.lt" {
        Option::Some(A64CondX::Lt)
    } else if m == "b.gt" {
        Option::Some(A64CondX::Gt)
    } else if m == "b.le" {
        Option::Some(A64CondX::Le)
    } else if m == "b.al" {
        Option::Some(A64CondX::Al)
    } else {
        Option::None
    }
}

/// Extracts a register index from a `Gpr`, `OutBind`, or `InBind` operand.
fn operand_reg(op: &AsmOperand, line_no: u32) -> Result<u32, AsmParseErr> {
    match op {
        AsmOperand::Gpr(r) => Result::Ok(*r),
        AsmOperand::OutBind { name: _, reg } => Result::Ok(*reg),
        AsmOperand::InBind { name: _, reg } => Result::Ok(*reg),
        _ => Result::Err(AsmParseErr::BadOperand(line_no)),
    }
}

/// Resolves a local label reference (`1f`, `1b`, or exact label name) to a signed word displacement.
fn resolve_label_offset(
    labels: &[(String, u32)],
    target: &str,
    cur_word: u32,
    line_no: u32,
) -> Result<i32, AsmParseErr> with Alloc {
    let tbs = target.as_bytes();
    if tbs.len() >= 2usize
        && tbs[0usize] >= b'0'
        && tbs[0usize] <= b'9'
        && (tbs[tbs.len() - 1usize] == b'f' || tbs[tbs.len() - 1usize] == b'b')
    {
        let forward = tbs[tbs.len() - 1usize] == b'f';
        let stem = slice_to_string(tbs, 0usize, tbs.len() - 1usize);
        let mut best: Option<u32> = Option::None;
        for i in 0usize..labels.len() {
            if labels[i].0 == stem {
                let pos = labels[i].1;
                if forward && pos > cur_word {
                    best = match best {
                        Option::None => Option::Some(pos),
                        Option::Some(prev) => Option::Some(if pos < prev { pos } else { prev }),
                    };
                } else if !forward && pos <= cur_word {
                    best = match best {
                        Option::None => Option::Some(pos),
                        Option::Some(prev) => Option::Some(if pos > prev { pos } else { prev }),
                    };
                }
            }
        }
        return match best {
            Option::Some(pos) => {
                let diff = (pos as i64) - (cur_word as i64);
                if diff < (i32::MIN as i64) || diff > (i32::MAX as i64) {
                    Result::Err(AsmParseErr::EncodeFailed(EmitErr::BranchOutOfRange(
                        i32::truncate(diff),
                    )))
                } else {
                    Result::Ok(i32::narrow(diff))
                }
            }
            Option::None => Result::Err(AsmParseErr::UnresolvedLabel(line_no)),
        };
    }
    for i in 0usize..labels.len() {
        if labels[i].0.as_str() == target {
            let pos = labels[i].1;
            let diff = (pos as i64) - (cur_word as i64);
            if diff < (i32::MIN as i64) || diff > (i32::MAX as i64) {
                return Result::Err(AsmParseErr::EncodeFailed(EmitErr::BranchOutOfRange(
                    i32::truncate(diff),
                )));
            }
            return Result::Ok(i32::narrow(diff));
        }
    }
    Result::Err(AsmParseErr::UnresolvedLabel(line_no))
}

/// Parses raw string literal lines from a `#[target(a64)] asm fn` body (such as `_start` or
/// `read_cntvct`) into structured `AsmLine` items.
pub fn parse_a64_asm_lines(raw_lines: &[&str]) -> (r: Result<Vec<AsmLine>, AsmParseErr>)
    with Alloc
    ensures match r {
        Result::Ok(lines) => lines.len() <= raw_lines.len(),
        Result::Err(_) => true,
    }
{
    let mut lines: Vec<AsmLine> = Vec::with_capacity(raw_lines.len());
    for i in 0usize..raw_lines.len()
        invariant lines.len() <= i
    {
        let line_no = u32::truncate(i + 1usize);
        let bs = raw_lines[i].as_bytes();
        // Strip `//` or `;` comment suffix.
        let mut content_end = bs.len();
        for ci in 0usize..bs.len() {
            if bs[ci] == b';' || (ci + 1usize < bs.len() && bs[ci] == b'/' && bs[ci + 1usize] == b'/')
            {
                content_end = ci;
                break;
            }
        }
        let (lo, hi) = trim_bounds(bs, 0usize, content_end);
        if lo >= hi {
            continue;
        }
        // Label definition ending with `:`.
        if bs[hi - 1usize] == b':' {
            let (l_lo, l_hi) = trim_bounds(bs, lo, hi - 1usize);
            if l_lo >= l_hi {
                return Result::Err(AsmParseErr::BadOperand(line_no));
            }
            lines.push(AsmLine::Label {
                name: slice_to_string(bs, l_lo, l_hi),
                line_no,
            });
            continue;
        }
        // Split mnemonic from operand tail.
        let mut mn_end = lo;
        while mn_end < hi && !is_ascii_ws(bs[mn_end])
            invariant mn_end <= hi && hi <= bs.len()
            decreases hi - mn_end
        {
            mn_end += 1usize;
        }
        let mnemonic = slice_to_lower_string(bs, lo, mn_end);
        if !is_known_a64_mnemonic(mnemonic.as_str()) {
            return Result::Err(AsmParseErr::UnknownMnemonic(line_no));
        }

        let mut operands: Vec<AsmOperand> = Vec::new();
        let (ops_lo, ops_hi) = trim_bounds(bs, mn_end, hi);
        if ops_lo < ops_hi {
            let mut seg_start = ops_lo;
            let mut bracket_depth: u32 = 0u32;
            let mut cur = ops_lo;
            while cur <= ops_hi
                invariant seg_start <= cur && cur <= ops_hi + 1usize && ops_hi <= bs.len()
                decreases (ops_hi + 1usize) - cur
            {
                let at_end = cur == ops_hi;
                if !at_end {
                    if bs[cur] == b'[' {
                        bracket_depth = bracket_depth.wrapping_add(1u32);
                    } else if bs[cur] == b']' && bracket_depth > 0u32 {
                        bracket_depth -= 1u32;
                    }
                }
                if at_end || (bs[cur] == b',' && bracket_depth == 0u32) {
                    let op = parse_asm_operand(bs, seg_start, cur, operands.len(), line_no)?;
                    operands.push(op);
                    seg_start = cur + 1usize;
                }
                cur += 1usize;
            }
        }
        lines.push(AsmLine::Insn {
            mnemonic,
            operands,
            line_no,
        });
    }
    Result::Ok(lines)
}

/// Parses, resolves local labels, and encodes a `#[target(a64)] asm fn` for symbol `sym`,
/// rejecting any instruction outside the verified A64 subset.
pub fn assemble_a64_asm_fn(
    sym: SymId,
    raw_lines: &[&str],
) -> (r: Result<ParsedAsmFn, AsmParseErr>) with Alloc
    ensures match r {
        Result::Ok(parsed) => parsed.sym == sym
            && parsed.bytes.len() == parsed.words.len() * 4usize,
        Result::Err(_) => true,
    }
{
    let lines = parse_a64_asm_lines(raw_lines)?;

    // Pass 1: map every label name to its word index.
    let mut labels: Vec<(String, u32)> = Vec::new();
    let mut word_count: u32 = 0u32;
    for i in 0usize..lines.len() {
        match &lines[i] {
            AsmLine::Label { name, line_no: _ } => {
                labels.push((name.clone(), word_count));
            }
            AsmLine::Insn {
                mnemonic: _,
                operands: _,
                line_no: _,
            } => {
                word_count = word_count.wrapping_add(1u32);
            }
        }
    }

    // Pass 2: encode every instruction within the verified A64 subset.
    let mut words: Vec<u32> = Vec::with_capacity(word_count as usize);
    let mut cur_word: u32 = 0u32;
    for i in 0usize..lines.len() {
        if let AsmLine::Insn {
            mnemonic,
            operands,
            line_no,
        } = &lines[i]
        {
            let m = mnemonic.as_str();
            let ops = operands.as_slice();
            let ln = *line_no;
            let encoded: u32 = if m == "nop" {
                encode_nop()
            } else if m == "ret" {
                encode_ret()
            } else if m == "svc" {
                if ops.len() != 1usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                match &ops[0usize] {
                    AsmOperand::Imm(v) => {
                        // `decode.tl` models `svc #0` (`SvcZero`) exclusively.
                        if *v != 0i64 {
                            return Result::Err(AsmParseErr::OutsideDecoderSubset(ln));
                        }
                        encode_svc(0u16)
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                }
            } else if m == "brk" {
                if ops.len() != 1usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                match &ops[0usize] {
                    AsmOperand::Imm(v) => {
                        if *v < 0i64 || *v > (u16::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::ImmOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        encode_brk(u16::narrow(*v))
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                }
            } else if m == "mrs" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rt = operand_reg(&ops[0usize], ln)?;
                match &ops[1usize] {
                    AsmOperand::SysReg(AsmSysReg::CntvctEl0) => match encode_mrs_cntvct(rt) {
                        Result::Ok(w) => w,
                        Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                    },
                    _ => return Result::Err(AsmParseErr::UnsupportedSysReg(ln)),
                }
            } else if m == "mov" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                match &ops[1usize] {
                    AsmOperand::Imm(v) => {
                        if *v < 0i64 || *v > (u16::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::ImmOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        match encode_movz(W::W64, rd, u16::narrow(*v), 0u32) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                    _ => {
                        let rm = operand_reg(&ops[1usize], ln)?;
                        match encode_alu_reg(W::W64, Bin::Or, false, rd, 31u32, rm) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                }
            } else if m == "movz" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                match &ops[1usize] {
                    AsmOperand::Imm(v) => {
                        if *v < 0i64 || *v > (u16::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::ImmOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        match encode_movz(W::W64, rd, u16::narrow(*v), 0u32) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                }
            } else if m == "add" || m == "adds" || m == "sub" || m == "subs" {
                if ops.len() != 3usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                let rn = operand_reg(&ops[1usize], ln)?;
                let is_sub = m == "sub" || m == "subs";
                let set_flags = m == "adds" || m == "subs";
                match &ops[2usize] {
                    AsmOperand::Imm(v) => {
                        if *v < 0i64 || *v >= 4096i64 {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::ImmOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        match encode_add_sub_imm(
                            W::W64,
                            is_sub,
                            set_flags,
                            rd,
                            rn,
                            u32::narrow(*v),
                            false,
                        ) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                    _ => {
                        let rm = operand_reg(&ops[2usize], ln)?;
                        let bin = if is_sub { Bin::Sub } else { Bin::Add };
                        match encode_alu_reg(W::W64, bin, set_flags, rd, rn, rm) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                }
            } else if m == "and" || m == "ands" || m == "orr" || m == "eor" {
                if ops.len() != 3usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                let rn = operand_reg(&ops[1usize], ln)?;
                let rm = operand_reg(&ops[2usize], ln)?;
                let (bin, sf_flag) = if m == "and" {
                    (Bin::And, false)
                } else if m == "ands" {
                    (Bin::And, true)
                } else if m == "orr" {
                    (Bin::Or, false)
                } else {
                    (Bin::Xor, false)
                };
                match encode_alu_reg(W::W64, bin, sf_flag, rd, rn, rm) {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if m == "ldr" || m == "str" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rt = operand_reg(&ops[0usize], ln)?;
                let is_load = m == "ldr";
                match &ops[1usize] {
                    AsmOperand::MemOff { base, offset } => {
                        if *offset < 0i64 || *offset > (u32::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::ImmOutOfRange(i32::truncate(*offset)),
                            ));
                        }
                        match encode_ldst_uoff(W::W64, is_load, rt, *base, u32::narrow(*offset)) {
                            Result::Ok(w) => w,
                            Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                        }
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                }
            } else if m == "b" || m == "bl" {
                if ops.len() != 1usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rel: i32 = match &ops[0usize] {
                    AsmOperand::LabelRef(lbl) => {
                        resolve_label_offset(labels.as_slice(), lbl.as_str(), cur_word, ln)?
                    }
                    AsmOperand::SymRef(sym_name) => {
                        match resolve_label_offset(labels.as_slice(), sym_name.as_str(), cur_word, ln)
                        {
                            Result::Ok(r) => r,
                            Result::Err(_) => 0i32,
                        }
                    }
                    AsmOperand::Imm(v) => {
                        if *v < (i32::MIN as i64) || *v > (i32::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::BranchOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        i32::narrow(*v)
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                };
                let res = if m == "bl" { encode_bl(rel) } else { encode_b(rel) };
                match res {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if m == "blr" {
                if ops.len() != 1usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rn = operand_reg(&ops[0usize], ln)?;
                match encode_blr(rn) {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if m == "adrp" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                if rd >= 32u32 {
                    return Result::Err(AsmParseErr::EncodeFailed(EmitErr::InvalidRegister(rd)));
                }
                0x9000_0000u32 | rd
            } else if m == "clz" || m == "rbit" {
                if ops.len() != 2usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                let rn = operand_reg(&ops[1usize], ln)?;
                match encode_bit_data1(W::W64, m == "clz", rd, rn) {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if m == "madd" || m == "msub" {
                if ops.len() != 4usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                let rn = operand_reg(&ops[1usize], ln)?;
                let rm = operand_reg(&ops[2usize], ln)?;
                let ra = operand_reg(&ops[3usize], ln)?;
                match encode_madd_msub(W::W64, m == "msub", rd, rn, rm, ra) {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if m == "crc32b" || m == "crc32h" || m == "crc32w" || m == "crc32x"
                || m == "crc32cb" || m == "crc32ch" || m == "crc32cw" || m == "crc32cx"
            {
                if ops.len() != 3usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rd = operand_reg(&ops[0usize], ln)?;
                let rn = operand_reg(&ops[1usize], ln)?;
                let rm = operand_reg(&ops[2usize], ln)?;
                let (w, castagnoli) = if m == "crc32b" {
                    (W::W8, false)
                } else if m == "crc32h" {
                    (W::W16, false)
                } else if m == "crc32w" {
                    (W::W32, false)
                } else if m == "crc32x" {
                    (W::W64, false)
                } else if m == "crc32cb" {
                    (W::W8, true)
                } else if m == "crc32ch" {
                    (W::W16, true)
                } else if m == "crc32cw" {
                    (W::W32, true)
                } else {
                    (W::W64, true)
                };
                match encode_crc32(w, castagnoli, rd, rn, rm) {
                    Result::Ok(word) => word,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else if let Option::Some(cond) = parse_b_cond_mnemonic(m) {
                if ops.len() != 1usize {
                    return Result::Err(AsmParseErr::BadOperand(ln));
                }
                let rel: i32 = match &ops[0usize] {
                    AsmOperand::LabelRef(lbl) => {
                        resolve_label_offset(labels.as_slice(), lbl.as_str(), cur_word, ln)?
                    }
                    AsmOperand::SymRef(lbl) => {
                        resolve_label_offset(labels.as_slice(), lbl.as_str(), cur_word, ln)?
                    }
                    AsmOperand::Imm(v) => {
                        if *v < (i32::MIN as i64) || *v > (i32::MAX as i64) {
                            return Result::Err(AsmParseErr::EncodeFailed(
                                EmitErr::BranchOutOfRange(i32::truncate(*v)),
                            ));
                        }
                        i32::narrow(*v)
                    }
                    _ => return Result::Err(AsmParseErr::BadOperand(ln)),
                };
                match encode_b_cond(cond, rel) {
                    Result::Ok(w) => w,
                    Result::Err(e) => return Result::Err(AsmParseErr::EncodeFailed(e)),
                }
            } else {
                return Result::Err(AsmParseErr::OutsideDecoderSubset(ln));
            };
            words.push(encoded);
            cur_word = cur_word.wrapping_add(1u32);
        }
    }

    let mut bytes: Vec<u8> = Vec::with_capacity(words.len() * 4usize);
    for wi in 0usize..words.len()
        invariant bytes.len() == wi * 4usize
    {
        append_word_le(&mut bytes, words[wi]);
    }
    Result::Ok(ParsedAsmFn {
        sym,
        lines,
        words,
        bytes,
    })
}

/// Admits a verified `#[target(a64)] asm fn` certificate through the trusted door
/// `door::certify_asm::<A64Isa<Wo, X>>` from object digest `obj`, symbol `sym`, and lift
/// refinement proof `lift: &Thm`.
pub fn certify_a64_asm<Wo: Oracle, X: Exts>(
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
    certify_asm::<A64Isa<Wo, X>>(obj, sym, lift)
}
