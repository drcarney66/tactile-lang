//! Program-wide structural type table for the x86_64 back end (`compiler/driver/x64_types.tl`).
//!
//! Every `FunArena<CoreDX>` carries its own `TyShape` table, so types are interned here into one
//! table where equal shapes get equal ids. Sizes are in 8-byte words.

use compiler::elab::core_build::ty_is_type_list;
use derive::copy::derive;
use ir::dialect::{CoreDX, TyIx, TyShape, W};
use ir::fun::FunArena;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Upper bound on one value, in words; larger values saturate here and fail the frame limit.
pub const X64_MAX_TY_WORDS: u64 = 1048576u64;

#[derive(Copy, Clone, Eq)]
pub enum XShape {
    /// `()` and erased ghost tokens.
    Zero,
    Bool,
    Word(W),
    Ptr,
    Fn,
    /// `(ptr, len)` over elements of the given type id.
    Slice(u32),
    /// Inline array of `n` elements.
    Arr(u32, u64),
    /// Struct, tuple or enum: fields laid out in order, each rounded up to whole words.
    Agg,
    /// The types an enum's union payload slots also hold (`ty_is_type_list`): no bytes, but their
    /// references count.
    TypeList,
    /// Unmonomorphized generic parameter; no value of this type can be compiled.
    Param,
}

pub struct XTy {
    pub shape: XShape,
    pub fields: Vec<u32>,
    pub words: u64,
    pub has_ref: bool,
    /// Set when some `make` or `tag` shows the aggregate is used as an enum.
    pub is_enum: bool,
}

impl Drop for XTy {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let XTy { shape: _, fields, words: _, has_ref: _, is_enum: _ } = self;
        let _ = fields;
    }
}

pub struct XTypes {
    pub tys: Vec<XTy>,
}

impl Drop for XTypes {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let XTypes { tys } = self;
        let _ = tys;
    }
}

fn x64_sat_words(a: u64, b: u64) -> u64 {
    if a >= X64_MAX_TY_WORDS || b >= X64_MAX_TY_WORDS {
        X64_MAX_TY_WORDS
    } else if a + b >= X64_MAX_TY_WORDS {
        X64_MAX_TY_WORDS
    } else {
        a + b
    }
}

impl XTypes {
    pub fn new() -> XTypes {
        XTypes { tys: Vec::new() }
    }

    pub fn shape(&self, t: u32) -> XShape with trap {
        self.tys[t as usize].shape
    }

    pub fn words(&self, t: u32) -> u64 with trap {
        self.tys[t as usize].words
    }

    pub fn has_ref(&self, t: u32) -> bool with trap {
        self.tys[t as usize].has_ref
    }

    /// Words an aggregate field of type `t` occupies. At least one: the elaborator may give an enum
    /// payload slot a zero-sized type although another variant stores a scalar in it. A type list
    /// is no slot and occupies none.
    pub fn slot_words(&self, t: u32) -> u64 with trap {
        if self.shape(t) == XShape::TypeList {
            return 0u64;
        }
        let w = self.words(t);
        if w == 0u64 { 1u64 } else { w }
    }

    /// Byte distance between consecutive array or slice elements of type `t`.
    pub fn stride(&self, t: u32) -> u64 with trap {
        match self.shape(t) {
            XShape::Zero => 0u64,
            XShape::Bool => 1u64,
            XShape::Word(W::W8) => 1u64,
            XShape::Word(W::W16) => 2u64,
            XShape::Word(W::W32) => 4u64,
            _ => self.words(t) * 8u64,
        }
    }

    /// Whether `t` is a one-word scalar.
    pub fn is_scalar(&self, t: u32) -> bool with trap {
        match self.shape(t) {
            XShape::Bool | XShape::Word(_) | XShape::Ptr | XShape::Fn => true,
            _ => false,
        }
    }

    pub fn intern(&mut self, shape: XShape, fields: Vec<u32>) -> u32 with Alloc + div + trap {
        for i in 0usize..self.tys.len() {
            if self.tys[i].shape == shape && self.tys[i].fields.len() == fields.len() {
                let mut same = true;
                for k in 0usize..fields.len() {
                    if self.tys[i].fields[k] != fields[k] {
                        same = false;
                    }
                }
                if same {
                    return u32::truncate(i);
                }
            }
        }
        let mut words: u64 = 0u64;
        let mut has_ref = false;
        match shape {
            XShape::Zero => {}
            XShape::Bool | XShape::Word(_) | XShape::Fn => {
                words = 1u64;
            }
            XShape::Ptr => {
                words = 1u64;
                has_ref = true;
            }
            XShape::Slice(_) => {
                words = 2u64;
                has_ref = true;
            }
            XShape::Arr(el, n) => {
                let s = self.stride(el);
                let cap = X64_MAX_TY_WORDS * 8u64;
                let bytes = if s == 0u64 {
                    0u64
                } else if n >= cap / s {
                    cap
                } else {
                    s * n
                };
                words = (bytes + 7u64) / 8u64;
                has_ref = self.has_ref(el);
            }
            XShape::Agg => {
                for k in 0usize..fields.len() {
                    words = x64_sat_words(words, self.slot_words(fields[k]));
                    if self.has_ref(fields[k]) {
                        has_ref = true;
                    }
                }
            }
            XShape::Param => {
                has_ref = true;
            }
            XShape::TypeList => {
                for k in 0usize..fields.len() {
                    if self.has_ref(fields[k]) {
                        has_ref = true;
                    }
                }
            }
        }
        let id = u32::truncate(self.tys.len());
        self.tys.push(XTy { shape, fields, words, has_ref, is_enum: false });
        id
    }

    pub fn word(&mut self, w: W) -> u32 with Alloc + div + trap {
        self.intern(XShape::Word(w), Vec::new())
    }

    pub fn boolean(&mut self) -> u32 with Alloc + div + trap {
        self.intern(XShape::Bool, Vec::new())
    }

    /// Byte-free word offset of field `i` inside aggregate `t`.
    pub fn field_off(&self, t: u32, i: usize) -> u64 with div + trap {
        let mut off: u64 = 0u64;
        for k in 0usize..i {
            off = x64_sat_words(off, self.slot_words(self.tys[t as usize].fields[k]));
        }
        off
    }

    /// Maps each `TyIx` of `fun.spec.types` to its program-wide id.
    pub fn intern_fun(&mut self, fun: &FunArena<CoreDX>) -> Result<Vec<u32>, String>
        with Alloc + div + trap
    {
        let n = fun.spec.types.len();
        let mut map: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n {
            let Option::Some(sh) = fun.spec.types.get(i) else {
                return Result::Err(String::from_str("type table has a hole"));
            };
            let mut fields: Vec<u32> = Vec::new();
            let shape = match sh {
                TyShape::Unit | TyShape::Tok => XShape::Zero,
                TyShape::Bool => XShape::Bool,
                TyShape::Word(w) => XShape::Word(*w),
                TyShape::Ptr => XShape::Ptr,
                TyShape::Fn => XShape::Fn,
                TyShape::Slice(el) => {
                    let e = el.index() as usize;
                    if e >= i {
                        return Result::Err(String::from_str("type table is not topologically ordered"));
                    }
                    XShape::Slice(map[e])
                }
                TyShape::Arr(el, len) => {
                    let e = el.index() as usize;
                    if e >= i {
                        return Result::Err(String::from_str("type table is not topologically ordered"));
                    }
                    XShape::Arr(map[e], *len)
                }
                TyShape::Agg(r) => {
                    for k in 0usize..r.len() {
                        let Option::Some(ft) = r.get(k) else {
                            return Result::Err(String::from_str("aggregate type has a hole"));
                        };
                        let e = ft.index() as usize;
                        if e >= i {
                            return Result::Err(String::from_str("type table is not topologically ordered"));
                        }
                        fields.push(map[e]);
                    }
                    if ty_is_type_list(fun.spec.types.as_slice(), TyIx::new(u32::truncate(i))) {
                        XShape::TypeList
                    } else {
                        XShape::Agg
                    }
                }
                TyShape::Param(_) => XShape::Param,
            };
            map.push(self.intern(shape, fields));
        }
        Result::Ok(map)
    }
}
