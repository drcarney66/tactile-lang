//! Closed `(SurfTag, OperandTy) -> Option<PrimKey>` resolution table (`tcb/spec/tags.tl`).
//! Guarantees that implicit surface operators (`+`, `-`, `*`, `/`, `%`, `<<`, `>>`, unary `-`,
//! `==`, `!=`, `<`, `<=`, `[]`, `[] =`, `&[a..b]`, and `as`) resolve ONLY to checked or
//! lossless-widening/total `PrimKey`s, while explicit wrapping, truncating, sign-reinterpreting,
//! and unchecked surface methods (`wrapping_*`, `truncate`, `cast_signed`, `cast_unsigned`,
//! `get_unchecked`, `update_unchecked`, `sub_slice_unchecked`) carry their explicit
//! wrapping/unchecked `PrimKey`s.
//!
//! Evaluated directly by `pcb::wf` (O(1) constructor `match`, zero list scans, obeying the kernel data rules).

use crate::spec::prims::{PrimKey, PrimSafety, prim_entry, prim_safety, prim_safety_eq, pin_row};

/// Operand or conversion-target type family at the surface-to-Core boundary.
#[derive(Copy)]
pub enum OperandTy {
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
    Bool,
    Char,
    Slice,
    Array,
    Str,
}

/// Surface syntactic form recorded on every Core `Tagged { op, tag }` instruction.
#[derive(Copy)]
pub enum SurfTag {
    // Implicit checked arithmetic & shift operators (8):
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    Neg,
    // Total bitwise & logical operators (4):
    BitAnd,
    BitOr,
    BitXor,
    Not,
    // Total comparison operators (4):
    Eq,
    Ne,
    Lt,
    Le,
    // Implicit checked indexing & slicing operators (3):
    Index,
    IndexUpdate,
    SubSlice,
    // Lossless widening `as` cast:
    As(OperandTy),
    // Explicit checked target-first narrowing `T::narrow(x)`:
    Narrow(OperandTy),
    // Explicit wrapping, truncating, sign-reinterpreting, and unchecked methods (14):
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    WrappingDiv,
    WrappingRem,
    WrappingShl,
    WrappingShr,
    WrappingNeg,
    Truncate(OperandTy),
    CastSigned,
    CastUnsigned,
    GetUnchecked,
    UpdateUnchecked,
    SubSliceUnchecked,
}

/// Equality on `OperandTy`.
pub open(pub) fn operand_ty_eq(a: &OperandTy, b: &OperandTy) -> (eq: bool)
    ensures eq <==> (*a == *b)
{
    match (a, b) {
        (OperandTy::U8, OperandTy::U8) | (OperandTy::U16, OperandTy::U16)
        | (OperandTy::U32, OperandTy::U32) | (OperandTy::U64, OperandTy::U64)
        | (OperandTy::Usize, OperandTy::Usize) | (OperandTy::I8, OperandTy::I8)
        | (OperandTy::I16, OperandTy::I16) | (OperandTy::I32, OperandTy::I32)
        | (OperandTy::I64, OperandTy::I64) | (OperandTy::Isize, OperandTy::Isize)
        | (OperandTy::Bool, OperandTy::Bool) | (OperandTy::Char, OperandTy::Char)
        | (OperandTy::Slice, OperandTy::Slice) | (OperandTy::Array, OperandTy::Array)
        | (OperandTy::Str, OperandTy::Str) => true,
        _ => false,
    }
}

/// Whether `ty` is one of the 5 signed two's-complement machine integer types.
pub open(pub) fn is_signed_int_ty(ty: &OperandTy) -> (sg: bool)
    ensures sg ==> int_bit_width(ty) != None
{
    match ty {
        OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize => true,
        _ => false,
    }
}

/// Bit width of a machine integer `OperandTy` (`64` for `usize`/`isize` on 64-bit targets).
pub open(pub) fn int_bit_width(ty: &OperandTy) -> (w: Option<u64>)
    ensures match w { Some(b) => b == 8u64 || b == 16u64 || b == 32u64 || b == 64u64, None => true }
{
    match ty {
        OperandTy::U8 | OperandTy::I8 => Some(8u64),
        OperandTy::U16 | OperandTy::I16 => Some(16u64),
        OperandTy::U32 | OperandTy::I32 => Some(32u64),
        OperandTy::U64 | OperandTy::Usize | OperandTy::I64 | OperandTy::Isize => Some(64u64),
        _ => None,
    }
}

/// Unsigned bitmask `(1 << w) - 1` of a machine integer `OperandTy` (equals `-1` for signed `ty`).
pub open(pub) fn word_mask(ty: &OperandTy) -> (m: u64)
    ensures (int_bit_width(ty) != None) <==> (m != 0u64)
{
    match ty {
        OperandTy::U8 | OperandTy::I8 => 0xffu64,
        OperandTy::U16 | OperandTy::I16 => 0xffffu64,
        OperandTy::U32 | OperandTy::I32 => 0xffff_ffffu64,
        OperandTy::U64 | OperandTy::Usize | OperandTy::I64 | OperandTy::Isize => 0xffff_ffff_ffff_ffffu64,
        _ => 0u64,
    }
}

/// Whether `tag` is an implicit surface operator or `as` cast carrying Tactile's no-silent-wrap promise.
pub open(pub) fn is_implicit_surface_tag(tag: &SurfTag) -> (imp: bool)
    ensures imp ==> !is_explicit_wrapping_or_unchecked_tag(tag)
{
    match tag {
        SurfTag::Add | SurfTag::Sub | SurfTag::Mul | SurfTag::Div | SurfTag::Rem
        | SurfTag::Shl | SurfTag::Shr | SurfTag::Neg | SurfTag::BitAnd | SurfTag::BitOr
        | SurfTag::BitXor | SurfTag::Not | SurfTag::Eq | SurfTag::Ne | SurfTag::Lt | SurfTag::Le
        | SurfTag::Index | SurfTag::IndexUpdate | SurfTag::SubSlice | SurfTag::As(_) => true,
        _ => false,
    }
}

/// Whether `tag` explicitly opts into wrapping, truncation, sign reinterpretation, or unchecked access.
pub open(pub) fn is_explicit_wrapping_or_unchecked_tag(tag: &SurfTag) -> (exp: bool)
    ensures exp ==> (match tag { SurfTag::Narrow(_) => false, _ => true })
{
    match tag {
        SurfTag::WrappingAdd | SurfTag::WrappingSub | SurfTag::WrappingMul
        | SurfTag::WrappingDiv | SurfTag::WrappingRem | SurfTag::WrappingShl
        | SurfTag::WrappingShr | SurfTag::WrappingNeg | SurfTag::Truncate(_)
        | SurfTag::CastSigned | SurfTag::CastUnsigned | SurfTag::GetUnchecked
        | SurfTag::UpdateUnchecked | SurfTag::SubSliceUnchecked => true,
        _ => false,
    }
}

/// Exact lossless `src as dst` machine-type pairs permitted by the syntax rules (`47` cross-type
/// widening pairs + `11` integer/`char` identity casts; every narrowing, truncating, sign-flipping,
/// or non-widening pair is `false`).
pub open(pub) fn is_lossless_as_pair(src: &OperandTy, dst: &OperandTy) -> (ok: bool)
    ensures ok ==> (match dst {
        OperandTy::Bool | OperandTy::Slice | OperandTy::Array | OperandTy::Str => false,
        _ => true,
    })
{
    if operand_ty_eq(src, dst) {
        return match src {
            OperandTy::Bool | OperandTy::Slice | OperandTy::Array | OperandTy::Str => false,
            _ => true,
        };
    }
    match (src, dst) {
        (OperandTy::U8, OperandTy::U16 | OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
            | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize | OperandTy::Char) => true,
        (OperandTy::U16, OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
            | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::U32, OperandTy::U64 | OperandTy::Usize | OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::U64, OperandTy::Usize) | (OperandTy::Usize, OperandTy::U64) => true,
        (OperandTy::I8, OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::I16, OperandTy::I32 | OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::I32, OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::I64, OperandTy::Isize) | (OperandTy::Isize, OperandTy::I64) => true,
        (OperandTy::Bool, OperandTy::U8 | OperandTy::U16 | OperandTy::U32 | OperandTy::U64
            | OperandTy::Usize | OperandTy::I8 | OperandTy::I16 | OperandTy::I32
            | OperandTy::I64 | OperandTy::Isize) => true,
        (OperandTy::Char, OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
            | OperandTy::I64 | OperandTy::Isize) => true,
        _ => false,
    }
}

/// Unique lossless-widening `PrimKey` for conversion target `dst` (`None` for non-scalar targets).
pub open(pub) fn widen_key_for_target(dst: &OperandTy) -> (res: Option<PrimKey>)
    ensures match &res {
        Some(k) => prim_safety_eq(&prim_safety(k), &PrimSafety::Total),
        None => true,
    }
{
    match dst {
        OperandTy::U8 => Some(PrimKey::U8Widen),
        OperandTy::U16 => Some(PrimKey::U16Widen),
        OperandTy::U32 => Some(PrimKey::U32Widen),
        OperandTy::U64 => Some(PrimKey::U64Widen),
        OperandTy::Usize => Some(PrimKey::UsizeWiden),
        OperandTy::I8 => Some(PrimKey::I8Widen),
        OperandTy::I16 => Some(PrimKey::I16Widen),
        OperandTy::I32 => Some(PrimKey::I32Widen),
        OperandTy::I64 => Some(PrimKey::I64Widen),
        OperandTy::Isize => Some(PrimKey::IsizeWiden),
        OperandTy::Char => Some(PrimKey::CharWiden),
        _ => None,
    }
}

/// Unique checked-narrowing `PrimKey` for `dst::narrow(src)` (`char::narrow` accepts `u32` only).
pub open(pub) fn narrow_key_for_target(src: &OperandTy, dst: &OperandTy) -> (res: Option<PrimKey>)
    ensures match &res {
        Some(k) => prim_safety_eq(&prim_safety(k), &PrimSafety::Checked),
        None => true,
    }
{
    match src {
        OperandTy::U8 | OperandTy::U16 | OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
        | OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize
        | OperandTy::Char => {}
        _ => return None,
    }
    match dst {
        OperandTy::U8 => Some(PrimKey::U8Narrow),
        OperandTy::U16 => Some(PrimKey::U16Narrow),
        OperandTy::U32 => Some(PrimKey::U32Narrow),
        OperandTy::U64 => Some(PrimKey::U64Narrow),
        OperandTy::Usize => Some(PrimKey::UsizeNarrow),
        OperandTy::I8 => Some(PrimKey::I8Narrow),
        OperandTy::I16 => Some(PrimKey::I16Narrow),
        OperandTy::I32 => Some(PrimKey::I32Narrow),
        OperandTy::I64 => Some(PrimKey::I64Narrow),
        OperandTy::Isize => Some(PrimKey::IsizeNarrow),
        OperandTy::Char => match src { OperandTy::U32 => Some(PrimKey::CharNarrow), _ => None }
        _ => None,
    }
}

/// Unique explicit bit-truncation `PrimKey` for `dst::truncate(src)` over machine integer types.
pub open(pub) fn truncate_key_for_target(src: &OperandTy, dst: &OperandTy) -> (res: Option<PrimKey>)
    ensures match &res {
        Some(k) => prim_safety_eq(&prim_safety(k), &PrimSafety::WrappingOrTrunc),
        None => true,
    }
{
    match src {
        OperandTy::U8 | OperandTy::U16 | OperandTy::U32 | OperandTy::U64 | OperandTy::Usize
        | OperandTy::I8 | OperandTy::I16 | OperandTy::I32 | OperandTy::I64 | OperandTy::Isize => {}
        _ => return None,
    }
    match dst {
        OperandTy::U8 => Some(PrimKey::U8Truncate),
        OperandTy::U16 => Some(PrimKey::U16Truncate),
        OperandTy::U32 => Some(PrimKey::U32Truncate),
        OperandTy::U64 => Some(PrimKey::U64Truncate),
        OperandTy::Usize => Some(PrimKey::UsizeTruncate),
        OperandTy::I8 => Some(PrimKey::I8Truncate),
        OperandTy::I16 => Some(PrimKey::I16Truncate),
        OperandTy::I32 => Some(PrimKey::I32Truncate),
        OperandTy::I64 => Some(PrimKey::I64Truncate),
        OperandTy::Isize => Some(PrimKey::IsizeTruncate),
        _ => None,
    }
}

/// Selects the `PrimKey` for one of the 10 machine integer types from a dense 10-slot table in O(1).
pub open(pub) fn pick_int10(ty: &OperandTy, row: [PrimKey; 10]) -> Option<PrimKey> {
    match ty {
        OperandTy::U8 => Some(row[0]), OperandTy::U16 => Some(row[1]),
        OperandTy::U32 => Some(row[2]), OperandTy::U64 => Some(row[3]),
        OperandTy::Usize => Some(row[4]), OperandTy::I8 => Some(row[5]),
        OperandTy::I16 => Some(row[6]), OperandTy::I32 => Some(row[7]),
        OperandTy::I64 => Some(row[8]), OperandTy::Isize => Some(row[9]),
        _ => None,
    }
}

/// Closed resolution table mapping `(SurfTag, OperandTy)` to its unique `PrimKey`.
/// `pcb::wf` checks every `Tagged` Core instruction against `resolve_tag` and refuses mismatches.
pub open(pub) fn resolve_tag(tag: &SurfTag, ty: &OperandTy) -> (res: Option<PrimKey>)
    ensures is_implicit_surface_tag(tag) ==> (match &res {
        Some(k) => prim_safety_eq(&prim_safety(k), &PrimSafety::Checked)
            || prim_safety_eq(&prim_safety(k), &PrimSafety::Total),
        None => true,
    })
{
    match tag {
        // 1. Implicit checked binary arithmetic & shifts (70 entries):
        SurfTag::Add => pick_int10(ty, [PrimKey::U8AddChk, PrimKey::U16AddChk, PrimKey::U32AddChk, PrimKey::U64AddChk, PrimKey::UsizeAddChk, PrimKey::I8AddChk, PrimKey::I16AddChk, PrimKey::I32AddChk, PrimKey::I64AddChk, PrimKey::IsizeAddChk]),
        SurfTag::Sub => pick_int10(ty, [PrimKey::U8SubChk, PrimKey::U16SubChk, PrimKey::U32SubChk, PrimKey::U64SubChk, PrimKey::UsizeSubChk, PrimKey::I8SubChk, PrimKey::I16SubChk, PrimKey::I32SubChk, PrimKey::I64SubChk, PrimKey::IsizeSubChk]),
        SurfTag::Mul => pick_int10(ty, [PrimKey::U8MulChk, PrimKey::U16MulChk, PrimKey::U32MulChk, PrimKey::U64MulChk, PrimKey::UsizeMulChk, PrimKey::I8MulChk, PrimKey::I16MulChk, PrimKey::I32MulChk, PrimKey::I64MulChk, PrimKey::IsizeMulChk]),
        SurfTag::Div => pick_int10(ty, [PrimKey::U8DivChk, PrimKey::U16DivChk, PrimKey::U32DivChk, PrimKey::U64DivChk, PrimKey::UsizeDivChk, PrimKey::I8DivChk, PrimKey::I16DivChk, PrimKey::I32DivChk, PrimKey::I64DivChk, PrimKey::IsizeDivChk]),
        SurfTag::Rem => pick_int10(ty, [PrimKey::U8RemChk, PrimKey::U16RemChk, PrimKey::U32RemChk, PrimKey::U64RemChk, PrimKey::UsizeRemChk, PrimKey::I8RemChk, PrimKey::I16RemChk, PrimKey::I32RemChk, PrimKey::I64RemChk, PrimKey::IsizeRemChk]),
        SurfTag::Shl => pick_int10(ty, [PrimKey::U8ShlChk, PrimKey::U16ShlChk, PrimKey::U32ShlChk, PrimKey::U64ShlChk, PrimKey::UsizeShlChk, PrimKey::I8ShlChk, PrimKey::I16ShlChk, PrimKey::I32ShlChk, PrimKey::I64ShlChk, PrimKey::IsizeShlChk]),
        SurfTag::Shr => pick_int10(ty, [PrimKey::U8ShrChk, PrimKey::U16ShrChk, PrimKey::U32ShrChk, PrimKey::U64ShrChk, PrimKey::UsizeShrChk, PrimKey::I8ShrChk, PrimKey::I16ShrChk, PrimKey::I32ShrChk, PrimKey::I64ShrChk, PrimKey::IsizeShrChk]),
        // 2. Implicit checked unary negation (signed types only, 5 entries):
        SurfTag::Neg => match ty {
            OperandTy::I8 => Some(PrimKey::I8NegChk), OperandTy::I16 => Some(PrimKey::I16NegChk),
            OperandTy::I32 => Some(PrimKey::I32NegChk), OperandTy::I64 => Some(PrimKey::I64NegChk),
            OperandTy::Isize => Some(PrimKey::IsizeNegChk),
            _ => None,
        }
        // 3. Total bitwise & logical operators (44 entries):
        SurfTag::BitAnd => match ty {
            OperandTy::Bool => Some(PrimKey::BoolBitAnd),
            _ => pick_int10(ty, [PrimKey::U8BitAnd, PrimKey::U16BitAnd, PrimKey::U32BitAnd, PrimKey::U64BitAnd, PrimKey::UsizeBitAnd, PrimKey::I8BitAnd, PrimKey::I16BitAnd, PrimKey::I32BitAnd, PrimKey::I64BitAnd, PrimKey::IsizeBitAnd]),
        }
        SurfTag::BitOr => match ty {
            OperandTy::Bool => Some(PrimKey::BoolBitOr),
            _ => pick_int10(ty, [PrimKey::U8BitOr, PrimKey::U16BitOr, PrimKey::U32BitOr, PrimKey::U64BitOr, PrimKey::UsizeBitOr, PrimKey::I8BitOr, PrimKey::I16BitOr, PrimKey::I32BitOr, PrimKey::I64BitOr, PrimKey::IsizeBitOr]),
        }
        SurfTag::BitXor => match ty {
            OperandTy::Bool => Some(PrimKey::BoolBitXor),
            _ => pick_int10(ty, [PrimKey::U8BitXor, PrimKey::U16BitXor, PrimKey::U32BitXor, PrimKey::U64BitXor, PrimKey::UsizeBitXor, PrimKey::I8BitXor, PrimKey::I16BitXor, PrimKey::I32BitXor, PrimKey::I64BitXor, PrimKey::IsizeBitXor]),
        }
        SurfTag::Not => match ty {
            OperandTy::Bool => Some(PrimKey::BoolNot),
            _ => pick_int10(ty, [PrimKey::U8BitNot, PrimKey::U16BitNot, PrimKey::U32BitNot, PrimKey::U64BitNot, PrimKey::UsizeBitNot, PrimKey::I8BitNot, PrimKey::I16BitNot, PrimKey::I32BitNot, PrimKey::I64BitNot, PrimKey::IsizeBitNot]),
        }
        // 4. Total comparisons (48 entries):
        SurfTag::Eq => match ty {
            OperandTy::Bool => Some(PrimKey::BoolEq), OperandTy::Char => Some(PrimKey::CharEq),
            _ => pick_int10(ty, [PrimKey::U8Eq, PrimKey::U16Eq, PrimKey::U32Eq, PrimKey::U64Eq, PrimKey::UsizeEq, PrimKey::I8Eq, PrimKey::I16Eq, PrimKey::I32Eq, PrimKey::I64Eq, PrimKey::IsizeEq]),
        }
        SurfTag::Ne => match ty {
            OperandTy::Bool => Some(PrimKey::BoolNe), OperandTy::Char => Some(PrimKey::CharNe),
            _ => pick_int10(ty, [PrimKey::U8Ne, PrimKey::U16Ne, PrimKey::U32Ne, PrimKey::U64Ne, PrimKey::UsizeNe, PrimKey::I8Ne, PrimKey::I16Ne, PrimKey::I32Ne, PrimKey::I64Ne, PrimKey::IsizeNe]),
        }
        SurfTag::Lt => match ty {
            OperandTy::Bool => Some(PrimKey::BoolLt), OperandTy::Char => Some(PrimKey::CharLt),
            _ => pick_int10(ty, [PrimKey::U8Lt, PrimKey::U16Lt, PrimKey::U32Lt, PrimKey::U64Lt, PrimKey::UsizeLt, PrimKey::I8Lt, PrimKey::I16Lt, PrimKey::I32Lt, PrimKey::I64Lt, PrimKey::IsizeLt]),
        }
        SurfTag::Le => match ty {
            OperandTy::Bool => Some(PrimKey::BoolLe), OperandTy::Char => Some(PrimKey::CharLe),
            _ => pick_int10(ty, [PrimKey::U8Le, PrimKey::U16Le, PrimKey::U32Le, PrimKey::U64Le, PrimKey::UsizeLe, PrimKey::I8Le, PrimKey::I16Le, PrimKey::I32Le, PrimKey::I64Le, PrimKey::IsizeLe]),
        }
        // 5. Implicit checked indexing & sub-slicing (6 entries):
        SurfTag::Index => match ty {
            OperandTy::Slice => Some(PrimKey::SliceIndexChk),
            OperandTy::Array => Some(PrimKey::ArrayIndexChk),
            _ => None,
        }
        SurfTag::IndexUpdate => match ty {
            OperandTy::Slice => Some(PrimKey::SliceUpdateChk),
            OperandTy::Array => Some(PrimKey::ArrayUpdateChk),
            _ => None,
        }
        SurfTag::SubSlice => match ty {
            OperandTy::Slice => Some(PrimKey::SliceSubSliceChk),
            OperandTy::Str => Some(PrimKey::StrSubSliceChk),
            _ => None,
        }
        // 6. Lossless `as` widening casts (strictly gated by `is_lossless_as_pair`):
        SurfTag::As(dst) => {
            if is_lossless_as_pair(ty, dst) { widen_key_for_target(dst) } else { None }
        }
        // 7. Explicit checked narrowing `T::narrow(x)`:
        SurfTag::Narrow(dst) => narrow_key_for_target(ty, dst),
        // 8. Explicit wrapping arithmetic & shifts (80 entries):
        SurfTag::WrappingAdd => pick_int10(ty, [PrimKey::U8WrappingAdd, PrimKey::U16WrappingAdd, PrimKey::U32WrappingAdd, PrimKey::U64WrappingAdd, PrimKey::UsizeWrappingAdd, PrimKey::I8WrappingAdd, PrimKey::I16WrappingAdd, PrimKey::I32WrappingAdd, PrimKey::I64WrappingAdd, PrimKey::IsizeWrappingAdd]),
        SurfTag::WrappingSub => pick_int10(ty, [PrimKey::U8WrappingSub, PrimKey::U16WrappingSub, PrimKey::U32WrappingSub, PrimKey::U64WrappingSub, PrimKey::UsizeWrappingSub, PrimKey::I8WrappingSub, PrimKey::I16WrappingSub, PrimKey::I32WrappingSub, PrimKey::I64WrappingSub, PrimKey::IsizeWrappingSub]),
        SurfTag::WrappingMul => pick_int10(ty, [PrimKey::U8WrappingMul, PrimKey::U16WrappingMul, PrimKey::U32WrappingMul, PrimKey::U64WrappingMul, PrimKey::UsizeWrappingMul, PrimKey::I8WrappingMul, PrimKey::I16WrappingMul, PrimKey::I32WrappingMul, PrimKey::I64WrappingMul, PrimKey::IsizeWrappingMul]),
        SurfTag::WrappingDiv => pick_int10(ty, [PrimKey::U8WrappingDiv, PrimKey::U16WrappingDiv, PrimKey::U32WrappingDiv, PrimKey::U64WrappingDiv, PrimKey::UsizeWrappingDiv, PrimKey::I8WrappingDiv, PrimKey::I16WrappingDiv, PrimKey::I32WrappingDiv, PrimKey::I64WrappingDiv, PrimKey::IsizeWrappingDiv]),
        SurfTag::WrappingRem => pick_int10(ty, [PrimKey::U8WrappingRem, PrimKey::U16WrappingRem, PrimKey::U32WrappingRem, PrimKey::U64WrappingRem, PrimKey::UsizeWrappingRem, PrimKey::I8WrappingRem, PrimKey::I16WrappingRem, PrimKey::I32WrappingRem, PrimKey::I64WrappingRem, PrimKey::IsizeWrappingRem]),
        SurfTag::WrappingShl => pick_int10(ty, [PrimKey::U8WrappingShl, PrimKey::U16WrappingShl, PrimKey::U32WrappingShl, PrimKey::U64WrappingShl, PrimKey::UsizeWrappingShl, PrimKey::I8WrappingShl, PrimKey::I16WrappingShl, PrimKey::I32WrappingShl, PrimKey::I64WrappingShl, PrimKey::IsizeWrappingShl]),
        SurfTag::WrappingShr => pick_int10(ty, [PrimKey::U8WrappingShr, PrimKey::U16WrappingShr, PrimKey::U32WrappingShr, PrimKey::U64WrappingShr, PrimKey::UsizeWrappingShr, PrimKey::I8WrappingShr, PrimKey::I16WrappingShr, PrimKey::I32WrappingShr, PrimKey::I64WrappingShr, PrimKey::IsizeWrappingShr]),
        SurfTag::WrappingNeg => pick_int10(ty, [PrimKey::U8WrappingNeg, PrimKey::U16WrappingNeg, PrimKey::U32WrappingNeg, PrimKey::U64WrappingNeg, PrimKey::UsizeWrappingNeg, PrimKey::I8WrappingNeg, PrimKey::I16WrappingNeg, PrimKey::I32WrappingNeg, PrimKey::I64WrappingNeg, PrimKey::IsizeWrappingNeg]),
        // 9. Explicit bit truncation, same-width sign casts, and unchecked slice accesses:
        SurfTag::Truncate(dst) => truncate_key_for_target(ty, dst),
        SurfTag::CastSigned => match ty {
            OperandTy::U8 => Some(PrimKey::U8CastSigned), OperandTy::U16 => Some(PrimKey::U16CastSigned),
            OperandTy::U32 => Some(PrimKey::U32CastSigned), OperandTy::U64 => Some(PrimKey::U64CastSigned),
            OperandTy::Usize => Some(PrimKey::UsizeCastSigned),
            _ => None,
        }
        SurfTag::CastUnsigned => match ty {
            OperandTy::I8 => Some(PrimKey::I8CastUnsigned), OperandTy::I16 => Some(PrimKey::I16CastUnsigned),
            OperandTy::I32 => Some(PrimKey::I32CastUnsigned), OperandTy::I64 => Some(PrimKey::I64CastUnsigned),
            OperandTy::Isize => Some(PrimKey::IsizeCastUnsigned),
            _ => None,
        }
        SurfTag::GetUnchecked => match ty { OperandTy::Slice => Some(PrimKey::SliceGetUnchecked), _ => None }
        SurfTag::UpdateUnchecked => match ty { OperandTy::Slice => Some(PrimKey::SliceUpdateUnchecked), _ => None }
        SurfTag::SubSliceUnchecked => match ty { OperandTy::Slice => Some(PrimKey::SliceSubSliceUnchecked), _ => None }
    }
}

/// Re-verifies constant-folded `Wrap(Div|Rem|Shl|Shr)` literals in `pcb::wf`:
/// divisor must be in-range, non-zero, and not `-1` on signed widths (`MIN / -1` overflows);
/// shift count must be strictly below the operand's bit width (`0 <= k < BITS`).
pub open(pub) fn wf_const_fold_ok(tag: &SurfTag, ty: &OperandTy, rhs_lit: u64) -> (ok: bool)
    ensures ok ==> (int_bit_width(ty) != None && rhs_lit <= word_mask(ty))
{
    let Some(bits) = int_bit_width(ty) else { return false; };
    let mask: u64 = word_mask(ty);
    if rhs_lit > mask { return false; }
    match tag {
        SurfTag::Div | SurfTag::Rem => rhs_lit != 0u64 && (!is_signed_int_ty(ty) || rhs_lit != mask),
        SurfTag::Shl | SurfTag::Shr => rhs_lit < bits,
        _ => false,
    }
}

/// Every implicit surface operator (`+ - * / % << >> - [] as & | ^ ! == != < <=`) resolves exclusively
/// to a `Checked` or `Total` `PrimKey` — never to `WrappingOrTrunc` or `UncheckedIndex`.
pub law implicit_surface_never_wrapping_or_unchecked(tag: SurfTag, ty: OperandTy, k: PrimKey)
    requires is_implicit_surface_tag(&tag)
    requires resolve_tag(&tag, &ty) == Some(k)
    ensures prim_safety(&k) == PrimSafety::Checked || prim_safety(&k) == PrimSafety::Total
    by crush([is_implicit_surface_tag, resolve_tag, pick_int10, widen_key_for_target, prim_safety, prim_entry, pin_row]);

/// `src as dst` resolves to a `PrimKey` only when `(src, dst)` is a lossless pair, and always
/// yields a `Total` key.
pub law as_cast_resolves_only_to_total_widen(src: OperandTy, dst: OperandTy, k: PrimKey)
    requires resolve_tag(&SurfTag::As(dst), &src) == Some(k)
    ensures is_lossless_as_pair(&src, &dst) && prim_safety(&k) == PrimSafety::Total
    by crush([resolve_tag, is_lossless_as_pair, widen_key_for_target, prim_safety, prim_entry, pin_row]);

/// Every `WrappingOrTrunc` or `UncheckedIndex` key produced by `resolve_tag` originates from an
/// explicit `wrapping_*`, `truncate`, `cast_signed`, `cast_unsigned`, or `*_unchecked` tag.
pub law wrapping_and_unchecked_keys_require_explicit_tag(tag: SurfTag, ty: OperandTy, k: PrimKey)
    requires resolve_tag(&tag, &ty) == Some(k)
    requires prim_safety(&k) == PrimSafety::WrappingOrTrunc || prim_safety(&k) == PrimSafety::UncheckedIndex
    ensures is_explicit_wrapping_or_unchecked_tag(&tag)
    by crush([resolve_tag, pick_int10, is_explicit_wrapping_or_unchecked_tag, widen_key_for_target, narrow_key_for_target, truncate_key_for_target, prim_safety, prim_entry, pin_row]);

/// A constant-folded signed division or remainder never admits divisor `0` or two's-complement `-1`.
pub law folded_signed_div_excludes_zero_and_neg_one(ty: OperandTy, rhs_lit: u64)
    requires is_signed_int_ty(&ty) && wf_const_fold_ok(&SurfTag::Div, &ty, rhs_lit)
    ensures rhs_lit != 0u64 && rhs_lit != word_mask(&ty)
    by crush([is_signed_int_ty, wf_const_fold_ok, int_bit_width, word_mask]);
