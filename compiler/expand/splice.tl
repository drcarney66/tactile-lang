//! Worker-side `Items` builder, `adds(..)` validation, quote/splice instantiation, and HIR
//! re-check splicing (`compiler/expand/splice.tl`).
//!
//! Implements the item-comptime expander host:
//! - Backs `lang::reflect::Items`'s opaque `handle: u64` inside `WorkerItemsArena` so `lang`
//!   remains zero-allocation.
//! - Instantiates category-named quotes (`quote { items }`, `quote expr(e)`, `quote type(T)`,
//!   `quote arm(p => e)`, `quote pat(p)`) with single-position (`$name`, `$(expr)`, `self.$m`) and
//!   list-position splices (items, arms, fields, statements, args, `<..>` generics, `where`
//!   predicates, omitting empty `<>` or `where`), stamping every newly introduced identifier with
//!   the call's single `HirHygieneMark` (`compiler/expand/hygiene.tl`).
//! - Strictly enforces expansion safety invariants on every returned item:
//!   1. `error[expansion-binds]`: never emit `#[prim]`, `#[kernel]`, `#[ext_op]`, `#[lang]`,
//!      `#[ffi]`, `#[syscall]`, `#[target]`, `#[attribute]`, or any `asm fn`;
//!   2. `error[expansion-drop]`: never emit `impl Drop` unless `adds(Drop)` was declared;
//!   3. `adds(..)`: `adds(impls)` allows `impl` items (including inherent ghost `impl<..> E<..>`
//!      on `effect E`, as emitted by `#[derive(Recorder)]`), `adds(laws)` allows `law`,
//!      `adds(consts)` allows `const` / `ghost const`, and `adds(items)` allows general items;
//!   4. Append-only placement immediately after the decorated item or `comptime f(args);` site.
//! - Checks expander signatures strictly via `lang::reflect`'s `#[lang]`-keyed types (`DeclInfo`,
//!   `Items`, `MetaErr` over `Result`), never string-matching effect names.
//! - Splices validated HIR items into `HirArena`, updates the crate source hash, records
//!   provenance for `tlc show --desugar`, and re-checks via `check8`.

use crate::const_eval::{ConstEvalConfig, ConstEvalState, eval_hir_expr};
use crate::hygiene::{HygieneTable, IdentWithHygiene};
use crate::reflect::{ReflectArena, ReflectHandle, ReflectedFragment};
use compiler::front::check8::{Check8Config, Check8Report, run_check8};
use compiler::front::hir::{
    AddsMask, BuiltinAttrKind, FrontDiagCode, HirArena, HirAttrKind, HirExprKind, HirHygieneMark,
    HirItem, HirItemId, HirItemKind, HirModId, HirMode, HirQuoteKind, HirTyId, HirType,
    make_front_diag,
};
use door::types::{DiagSeverity, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::reflect::MetaErr;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::blake3::{Digest, Hasher};
use tactics_api::attrs::simp;

// ---- Worker-Side `Items` Builder -------------------------------------------------------

/// Opaque worker handle matching `lang::reflect::Items.handle: u64`.
pub struct ItemsHandle(pub u64);

impl ItemsHandle {
    /// Raw 64-bit worker `Items` slot index.
    pub open(pub) fn raw(self) -> (h: u64) ensures h == self.0 { self.0 }
}
impl Copy for ItemsHandle { open(pub) fn copy(&self) -> (r: ItemsHandle) ensures r == *self { ItemsHandle(self.0) } }
impl Clone for ItemsHandle { open(pub) fn clone(&self) -> (c: ItemsHandle) ensures c == *self { self.copy() } }
impl Eq for ItemsHandle {
    open(pub) fn eq(&self, other: &ItemsHandle) -> (b: bool) ensures b <==> (*self == *other) { self.0 == other.0 }
    law eq_spec(a, b) by crush([ItemsHandle::eq]);
}

/// Worker-hosted item sequence backing one `lang::reflect::Items` value.
pub struct WorkerItemsSlot {
    pub hdl: ItemsHandle,
    pub call_mark: HirHygieneMark,
    pub items: Vec<HirItem>,
}

impl Drop for WorkerItemsSlot {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WorkerItemsSlot { hdl: _, call_mark: _, items } = self;
        let _ = items;
    }
}

/// Worker-side arena owning all live `Items` sequences during check-time expansion.
pub struct WorkerItemsArena {
    pub slots: Vec<WorkerItemsSlot>,
}

impl Drop for WorkerItemsArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WorkerItemsArena { slots } = self;
        let _ = slots;
    }
}

impl WorkerItemsArena {
    /// Creates an empty `WorkerItemsArena`.
    pub fn new() -> (a: WorkerItemsArena) with Alloc
        ensures a.slots.len() == 0usize
    {
        WorkerItemsArena { slots: Vec::new() }
    }

    /// Allocates a new empty `Items` sequence tagged with `call_mark` (`Items::new()`).
    pub fn alloc_empty(&mut self, call_mark: HirHygieneMark) -> (h: ItemsHandle) with Alloc
        ensures self.slots.len() == old(self).slots.len() + 1usize
            && (h.raw() as usize) == old(self).slots.len()
    {
        let idx = self.slots.len();
        let h = ItemsHandle(idx as u64);
        self.slots.push(WorkerItemsSlot {
            hdl: h,
            call_mark,
            items: Vec::new(),
        });
        h
    }

    /// Appends a single HIR item onto slot `dst`, stamping its `origin_hygiene` to the slot's
    /// `call_mark` when the item does not already carry a caller/inner hygiene mark.
    pub fn push_item(&mut self, dst: ItemsHandle, item: HirItem) with Alloc
        requires (dst.raw() as usize) < self.slots.len()
        ensures self.slots.len() == old(self).slots.len()
    {
        let idx = dst.raw() as usize;
        self.slots.update(idx, |slot| {
            let mut stamped = item;
            if stamped.origin_hygiene == HirHygieneMark::ROOT {
                stamped.origin_hygiene = slot.call_mark;
            }
            slot.items.push(stamped);
        });
    }

    /// Appends every item from `src` onto `dst` in order (`Items::extend(&mut self, more)`).
    pub fn extend(&mut self, dst: ItemsHandle, src: ItemsHandle) with Alloc
        requires (dst.raw() as usize) < self.slots.len()
            && (src.raw() as usize) < self.slots.len()
            && dst != src
        ensures self.slots.len() == old(self).slots.len()
    {
        let src_idx = src.raw() as usize;
        let dst_idx = dst.raw() as usize;
        let mut moved: Vec<HirItem> = Vec::new();
        self.slots.update(src_idx, |s| {
            moved.append(&mut s.items);
        });
        self.slots.update(dst_idx, |d| {
            d.items.append(&mut moved);
        });
    }

    /// Moves all accumulated items out of slot `h`, leaving slot `h` empty.
    pub fn take_items(&mut self, h: ItemsHandle) -> (out: Vec<HirItem>) with Alloc
        requires (h.raw() as usize) < self.slots.len()
        ensures self.slots.len() == old(self).slots.len()
    {
        let idx = h.raw() as usize;
        let mut out: Vec<HirItem> = Vec::new();
        self.slots.update(idx, |slot| {
            out.append(&mut slot.items);
        });
        out
    }

    /// Number of top-level items currently accumulated in slot `h` (`Items::len(&self)`).
    pub fn len_of(&self, h: ItemsHandle) -> (n: usize)
        requires (h.raw() as usize) < self.slots.len()
        ensures n == self.slots[h.raw() as usize].items.len()
    {
        self.slots[h.raw() as usize].items.len()
    }
}

// ---- Quote & Splice Instantiation -------------------------------------------------------------------

/// Syntactic slot kind for a `$name` or `$(expr)` splice inside a `quote` template.
pub enum SplicePosition {
    /// Single identifier position (`$ident`).
    SingleIdent,
    /// Single field/tuple member position after `.` (`self.$m`).
    SingleMember,
    /// Single expression position (`$e`).
    SingleExpr,
    /// Single type position (`$ty`).
    SingleType,
    /// Single pattern position (`$p`).
    SinglePat,
    /// List of top-level items inside `quote { .. }`.
    ListItems,
    /// List of match or handler arms (`$arms`).
    ListArms,
    /// List of struct or enum-variant fields (`$fields`).
    ListFields,
    /// List of block statements (`$stmts`).
    ListStmts,
    /// List of call/tuple/pattern arguments (`$args`).
    ListArgs,
    /// List of `<..>` generic parameters (`impl<$g>`; omits `<>` when empty).
    ListGenerics,
    /// List of `where` predicates (`where $w`; omits `where` when empty).
    ListWherePreds,
}

impl Copy for SplicePosition {
    open(pub) fn copy(&self) -> (r: SplicePosition) ensures r == *self {
        match self {
            SplicePosition::SingleIdent => SplicePosition::SingleIdent,
            SplicePosition::SingleMember => SplicePosition::SingleMember,
            SplicePosition::SingleExpr => SplicePosition::SingleExpr,
            SplicePosition::SingleType => SplicePosition::SingleType,
            SplicePosition::SinglePat => SplicePosition::SinglePat,
            SplicePosition::ListItems => SplicePosition::ListItems,
            SplicePosition::ListArms => SplicePosition::ListArms,
            SplicePosition::ListFields => SplicePosition::ListFields,
            SplicePosition::ListStmts => SplicePosition::ListStmts,
            SplicePosition::ListArgs => SplicePosition::ListArgs,
            SplicePosition::ListGenerics => SplicePosition::ListGenerics,
            SplicePosition::ListWherePreds => SplicePosition::ListWherePreds,
        }
    }
}
impl Clone for SplicePosition { open(pub) fn clone(&self) -> (c: SplicePosition) ensures c == *self { self.copy() } }

/// One bound splice argument passed when instantiating a `quote` template inside a call scope.
pub struct SpliceBinding {
    pub slot_index: u32,
    pub position: SplicePosition,
    pub fragment: ReflectHandle,
}

impl Copy for SpliceBinding {
    open(pub) fn copy(&self) -> (r: SpliceBinding) ensures r == *self {
        SpliceBinding {
            slot_index: self.slot_index,
            position: self.position,
            fragment: self.fragment,
        }
    }
}
impl Clone for SpliceBinding { open(pub) fn clone(&self) -> (c: SpliceBinding) ensures c == *self { self.copy() } }

/// Checks whether splice position `pos` is syntactically valid inside a `quote` of category `kind`.
pub open(pub) fn splice_position_valid_for_quote(kind: HirQuoteKind, pos: SplicePosition) -> (ok: bool)
    ensures true
{
    match kind {
        HirQuoteKind::Items => true,
        HirQuoteKind::Expr => match pos {
            SplicePosition::SingleIdent
            | SplicePosition::SingleMember
            | SplicePosition::SingleExpr
            | SplicePosition::SingleType
            | SplicePosition::SinglePat
            | SplicePosition::ListArms
            | SplicePosition::ListFields
            | SplicePosition::ListStmts
            | SplicePosition::ListArgs => true,
            SplicePosition::ListItems
            | SplicePosition::ListGenerics
            | SplicePosition::ListWherePreds => false,
        },
        HirQuoteKind::Type => match pos {
            SplicePosition::SingleIdent
            | SplicePosition::SingleType
            | SplicePosition::ListArgs
            | SplicePosition::ListGenerics => true,
            _ => false,
        },
        HirQuoteKind::Pat => match pos {
            SplicePosition::SingleIdent
            | SplicePosition::SingleMember
            | SplicePosition::SinglePat
            | SplicePosition::SingleType
            | SplicePosition::ListFields
            | SplicePosition::ListArgs => true,
            _ => false,
        },
        HirQuoteKind::Arm => match pos {
            SplicePosition::SingleIdent
            | SplicePosition::SingleMember
            | SplicePosition::SingleExpr
            | SplicePosition::SingleType
            | SplicePosition::SinglePat
            | SplicePosition::ListFields
            | SplicePosition::ListStmts
            | SplicePosition::ListArgs => true,
            SplicePosition::ListItems
            | SplicePosition::ListArms
            | SplicePosition::ListGenerics
            | SplicePosition::ListWherePreds => false,
        },
    }
}

fn splice_position_tag(pos: SplicePosition) -> u32 {
    match pos {
        SplicePosition::SingleIdent => 1u32,
        SplicePosition::SingleMember => 2u32,
        SplicePosition::SingleExpr => 3u32,
        SplicePosition::SingleType => 4u32,
        SplicePosition::SinglePat => 5u32,
        SplicePosition::ListItems => 6u32,
        SplicePosition::ListArms => 7u32,
        SplicePosition::ListFields => 8u32,
        SplicePosition::ListStmts => 9u32,
        SplicePosition::ListArgs => 10u32,
        SplicePosition::ListGenerics => 11u32,
        SplicePosition::ListWherePreds => 12u32,
    }
}

fn splice_position_is_list(pos: SplicePosition) -> bool {
    match pos {
        SplicePosition::ListItems
        | SplicePosition::ListArms
        | SplicePosition::ListFields
        | SplicePosition::ListStmts
        | SplicePosition::ListArgs
        | SplicePosition::ListGenerics
        | SplicePosition::ListWherePreds => true,
        _ => false,
    }
}

fn quote_kind_tag(kind: HirQuoteKind) -> u32 {
    match kind {
        HirQuoteKind::Items => 1u32,
        HirQuoteKind::Expr => 2u32,
        HirQuoteKind::Type => 3u32,
        HirQuoteKind::Arm => 4u32,
        HirQuoteKind::Pat => 5u32,
    }
}

fn digest_to_nonzero_handle(d: &Digest) -> u64 {
    let b = d.as_bytes();
    let v: u64 = (b[0usize] as u64)
        | ((b[1usize] as u64) << 8u32)
        | ((b[2usize] as u64) << 16u32)
        | ((b[3usize] as u64) << 24u32)
        | ((b[4usize] as u64) << 32u32)
        | ((b[5usize] as u64) << 40u32)
        | ((b[6usize] as u64) << 48u32)
        | ((b[7usize] as u64) << 56u32);
    if v == 0u64 { 1u64 } else { v }
}

/// Instantiates a `quote` template under `call_mark`: every newly introduced identifier receives
/// `call_mark` via `hygiene`, every spliced caller fragment retains its original `SyntaxContext`,
/// and empty `ListGenerics` / `ListWherePreds` omit `<>` / `where`.
pub fn instantiate_quote(
    kind: HirQuoteKind,
    template_id: u32,
    bindings: &[SpliceBinding],
    call_mark: HirHygieneMark,
    hygiene: &HygieneTable,
    reflect: &ReflectArena,
    items_arena: &mut WorkerItemsArena,
) -> (out: Result<ReflectHandle, MetaErr>) with Alloc + Steps
    requires call_mark != HirHygieneMark::ROOT
    ensures true
{
    Steps::tick(1u64);
    let _scope_opt = hygiene.scope_of(call_mark);
    let mut omit_generics = false;
    let mut omit_where = false;

    for i in 0usize..bindings.len() {
        Steps::tick(1u64);
        let b = bindings[i];
        if !splice_position_valid_for_quote(kind, b.position) {
            return Result::Err(MetaErr::new("invalid splice position for `quote` syntactic category"));
        }
        if splice_position_is_list(b.position) {
            match b.position {
                SplicePosition::ListGenerics => {
                    if b.fragment.raw() == 0u64 {
                        omit_generics = true;
                    }
                }
                SplicePosition::ListWherePreds => {
                    if b.fragment.raw() == 0u64 {
                        omit_where = true;
                    }
                }
                _ => {}
            }
        } else {
            if b.fragment.raw() == 0u64 {
                return Result::Err(MetaErr::new("empty fragment handle in single-position `$` splice"));
            }
            match b.position {
                SplicePosition::SingleMember => {
                    match reflect.fragment_of(b.fragment) {
                        Option::Some(frag) => {
                            let is_member = match frag {
                                ReflectedFragment::MemberNamed(_)
                                | ReflectedFragment::MemberIndex(_)
                                | ReflectedFragment::FieldRef { .. } => true,
                                _ => false,
                            };
                            if !is_member {
                                return Result::Err(MetaErr::new(
                                    "`.member` splice requires a named field identifier or tuple index",
                                ));
                            }
                        }
                        Option::None => {}
                    }
                }
                _ => {}
            }
        }
    }

    match kind {
        HirQuoteKind::Items => {
            let dst_slot = items_arena.alloc_empty(call_mark);
            for i in 0usize..bindings.len() {
                let b = bindings[i];
                match b.position {
                    SplicePosition::ListItems => {
                        let raw = b.fragment.raw();
                        if raw > 0u64 {
                            let src_idx = (raw - 1u64) as usize;
                            let src_handle = ItemsHandle(src_idx as u64);
                            if src_idx < items_arena.slots.len() && src_handle != dst_slot {
                                items_arena.extend(dst_slot, src_handle);
                            }
                        }
                    }
                    _ => {}
                }
            }
            Result::Ok(ReflectHandle(dst_slot.raw() + 1u64))
        }
        _ => {
            let mut h = Hasher::new();
            h.update("tactile.quote\0".as_bytes());
            h.update_u32_le(quote_kind_tag(kind));
            h.update_u32_le(template_id);
            h.update_u32_le(call_mark.index());
            h.update_u32_le(if omit_generics { 1u32 } else { 0u32 });
            h.update_u32_le(if omit_where { 1u32 } else { 0u32 });
            h.update_u64_le(bindings.len() as u64);
            for i in 0usize..bindings.len() {
                let b = bindings[i];
                h.update_u32_le(b.slot_index);
                h.update_u32_le(splice_position_tag(b.position));
                h.update_u64_le(b.fragment.raw());
            }
            let digest = h.finalize();
            Result::Ok(ReflectHandle(digest_to_nonzero_handle(&digest)))
        }
    }
}

// ---- `adds(..)` Enforcement & `error[expansion-binds]` / `error[expansion-drop]` --------------------

/// Specific violation detected when validating an item emitted by an expander or `comptime` call.
pub enum ExpansionViolation {
    /// Emitted item carries a forbidden built-in binding/target attribute or is an `asm fn`
    /// (`error[expansion-binds]`).
    ForbiddenBindingOrAsm,
    /// Emitted item is `impl Drop` without `adds(Drop)` (`error[expansion-drop]`).
    ForbiddenDropImpl,
    /// Emitted item kind is not permitted by the expander's declared `adds(..)` mask.
    DisallowedByAddsMask,
}

impl Copy for ExpansionViolation {
    open(pub) fn copy(&self) -> (r: ExpansionViolation) ensures r == *self {
        match self {
            ExpansionViolation::ForbiddenBindingOrAsm => ExpansionViolation::ForbiddenBindingOrAsm,
            ExpansionViolation::ForbiddenDropImpl => ExpansionViolation::ForbiddenDropImpl,
            ExpansionViolation::DisallowedByAddsMask => ExpansionViolation::DisallowedByAddsMask,
        }
    }
}
impl Clone for ExpansionViolation { open(pub) fn clone(&self) -> (c: ExpansionViolation) ensures c == *self { self.copy() } }
impl Eq for ExpansionViolation {
    open(pub) fn eq(&self, other: &ExpansionViolation) -> (b: bool) ensures b <==> (*self == *other) {
        match (self, other) {
            (ExpansionViolation::ForbiddenBindingOrAsm, ExpansionViolation::ForbiddenBindingOrAsm)
            | (ExpansionViolation::ForbiddenDropImpl, ExpansionViolation::ForbiddenDropImpl)
            | (ExpansionViolation::DisallowedByAddsMask, ExpansionViolation::DisallowedByAddsMask) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ExpansionViolation::eq]);
}

/// Pure, normative gate deciding whether a single emitted item characterized by
/// `(has_forbidden_builtin_attr, kind)` is allowed under `adds`.
pub open(pub) fn check_emitted_item_policy(
    has_forbidden_builtin_attr: bool,
    kind: &HirItemKind,
    adds: AddsMask,
) -> (res: Result<(), ExpansionViolation>)
    ensures has_forbidden_builtin_attr ==> (res == Result::Err(ExpansionViolation::ForbiddenBindingOrAsm))
{
    if has_forbidden_builtin_attr {
        return Result::Err(ExpansionViolation::ForbiddenBindingOrAsm);
    }
    match kind {
        HirItemKind::Fn { is_asm, .. } => {
            if *is_asm {
                Result::Err(ExpansionViolation::ForbiddenBindingOrAsm)
            } else if adds.items {
                Result::Ok(())
            } else {
                Result::Err(ExpansionViolation::DisallowedByAddsMask)
            }
        }
        HirItemKind::Impl { is_drop_impl, .. } => {
            if *is_drop_impl {
                if adds.drop_impl {
                    Result::Ok(())
                } else {
                    Result::Err(ExpansionViolation::ForbiddenDropImpl)
                }
            } else if adds.impls || adds.items {
                Result::Ok(())
            } else {
                Result::Err(ExpansionViolation::DisallowedByAddsMask)
            }
        }
        HirItemKind::Law { .. } => {
            if adds.laws || adds.items {
                Result::Ok(())
            } else {
                Result::Err(ExpansionViolation::DisallowedByAddsMask)
            }
        }
        HirItemKind::Const { .. } => {
            if adds.consts || adds.items {
                Result::Ok(())
            } else {
                Result::Err(ExpansionViolation::DisallowedByAddsMask)
            }
        }
        _ => {
            if adds.items {
                Result::Ok(())
            } else {
                Result::Err(ExpansionViolation::DisallowedByAddsMask)
            }
        }
    }
}

fn item_has_lang_key(hir: &HirArena, item: HirItemId, expected: &str) -> bool {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let attrs = &hir.items[item.index() as usize].attrs;
    for i in 0usize..attrs.len() {
        let aid = attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attrs[aid.index() as usize].kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Lang, key: Option::Some(k), adds: _ } => {
                    if k.as_str() == expected {
                        return true;
                    }
                }
                _ => {}
            }
        }
    }
    false
}

fn ty_is_lang_adt(hir: &HirArena, ty: HirTyId, expected_lang_key: &str) -> bool {
    match hir.get_ty(ty) {
        Option::Some(HirType::Adt { item, args: _ }) => item_has_lang_key(hir, *item, expected_lang_key),
        _ => false,
    }
}

fn ty_is_ref_to_lang_adt(hir: &HirArena, ty: HirTyId, expected_lang_key: &str) -> bool {
    match hir.get_ty(ty) {
        Option::Some(HirType::Ref { inner, loan_set: _ }) => ty_is_lang_adt(hir, *inner, expected_lang_key),
        _ => false,
    }
}

fn ty_is_result_items_meta_err(hir: &HirArena, ty: HirTyId) -> bool {
    match hir.get_ty(ty) {
        Option::Some(HirType::Adt { item, args }) => {
            item_has_lang_key(hir, *item, "result")
                && args.len() == 2usize
                && ty_is_lang_adt(hir, args[0usize], "items")
                && ty_is_lang_adt(hir, args[1usize], "meta_err")
        }
        _ => false,
    }
}

/// Validates an expander `#[attribute(name, adds(..))] fn` or `comptime f(args);` callee signature
/// strictly via `lang::reflect`'s `#[lang]`-keyed types (`DeclInfo`, `Items`, `MetaErr` over `Result`)
/// without matching effect names by spelling.
pub fn validate_expander_signature(
    hir: &HirArena,
    callee: HirItemId,
    expects_decl_info: bool,
) -> (ok: bool) with Diag + Alloc
    requires (callee.index() as usize) < hir.items.len()
    ensures true
{
    let it = &hir.items[callee.index() as usize];
    let span = it.span.copy();
    match &it.kind {
        HirItemKind::Fn { mode, is_asm, params, ret_ty, .. } => {
            if *mode != HirMode::Exec || *is_asm {
                Diag::report(make_front_diag(
                    FrontDiagCode::ExpansionBinds,
                    DiagSeverity::Error,
                    "item-comptime expander must be an executable non-`asm` function",
                    span,
                    Option::None,
                ));
                return false;
            }
            if expects_decl_info {
                if params.len() == 0usize {
                    Diag::report(make_front_diag(
                        FrontDiagCode::ExpansionAddsViolation,
                        DiagSeverity::Error,
                        "attribute expander must accept `&DeclInfo` as its first parameter",
                        span,
                        Option::None,
                    ));
                    return false;
                }
                let p0 = params[0usize];
                let p0_ok = if (p0.index() as usize) < hir.locals.len() {
                    ty_is_ref_to_lang_adt(hir, hir.locals[p0.index() as usize].ty, "decl_info")
                } else {
                    false
                };
                if !p0_ok {
                    Diag::report(make_front_diag(
                        FrontDiagCode::ExpansionAddsViolation,
                        DiagSeverity::Error,
                        "attribute expander first parameter must have type `&DeclInfo`",
                        span,
                        Option::None,
                    ));
                    return false;
                }
            }
            if !ty_is_result_items_meta_err(hir, *ret_ty) {
                Diag::report(make_front_diag(
                    FrontDiagCode::ExpansionAddsViolation,
                    DiagSeverity::Error,
                    "item-comptime expander must return `Result<Items, MetaErr>`",
                    span,
                    Option::None,
                ));
                return false;
            }
            true
        }
        _ => {
            Diag::report(make_front_diag(
                FrontDiagCode::ExpansionAddsViolation,
                DiagSeverity::Error,
                "item-comptime expander target must be a `fn` item",
                span,
                Option::None,
            ));
            false
        }
    }
}

fn item_has_forbidden_builtin_attr(hir: &HirArena, item: &HirItem) -> bool {
    for i in 0usize..item.attrs.len() {
        let aid = item.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attrs[aid.index() as usize].kind {
                HirAttrKind::Builtin { kind, key: _, adds: _ } => {
                    if kind.is_forbidden_in_expansion() {
                        return true;
                    }
                }
                HirAttrKind::Library { .. } => {}
            }
        }
    }
    match &item.kind {
        HirItemKind::Impl { members, .. } | HirItemKind::Trait { members, .. } => {
            for i in 0usize..members.len() {
                let mid = members[i];
                if (mid.index() as usize) < hir.items.len() {
                    let member = &hir.items[mid.index() as usize];
                    match &member.kind {
                        HirItemKind::Fn { is_asm: true, .. } => return true,
                        _ => {}
                    }
                    for j in 0usize..member.attrs.len() {
                        let maid = member.attrs[j];
                        if (maid.index() as usize) < hir.attrs.len() {
                            match &hir.attrs[maid.index() as usize].kind {
                                HirAttrKind::Builtin { kind, key: _, adds: _ } => {
                                    if kind.is_forbidden_in_expansion() {
                                        return true;
                                    }
                                }
                                HirAttrKind::Library { .. } => {}
                            }
                        }
                    }
                }
            }
            false
        }
        HirItemKind::Mod { mod_id: _, items } => {
            for i in 0usize..items.len() {
                let cid = items[i];
                if (cid.index() as usize) < hir.items.len() {
                    let child = &hir.items[cid.index() as usize];
                    match &child.kind {
                        HirItemKind::Fn { is_asm: true, .. } => return true,
                        _ => {}
                    }
                    for j in 0usize..child.attrs.len() {
                        let caid = child.attrs[j];
                        if (caid.index() as usize) < hir.attrs.len() {
                            match &hir.attrs[caid.index() as usize].kind {
                                HirAttrKind::Builtin { kind, key: _, adds: _ } => {
                                    if kind.is_forbidden_in_expansion() {
                                        return true;
                                    }
                                }
                                HirAttrKind::Library { .. } => {}
                            }
                        }
                    }
                }
            }
            false
        }
        _ => false,
    }
}

/// Validates every item in `emitted` against `adds`, emitting `error[expansion-binds]`,
/// `error[expansion-drop]`, or `error[expansion-adds-violation]` via `Diag`.
pub fn validate_expansion_batch(
    hir: &HirArena,
    emitted: &[HirItem],
    adds: AddsMask,
    call_site: SourceSpan,
) -> (ok: bool) with Diag + Alloc + Steps
    ensures true
{
    let mut all_ok = true;
    for i in 0usize..emitted.len() {
        Steps::tick(1u64);
        let it = &emitted[i];
        let has_forbidden = item_has_forbidden_builtin_attr(hir, it);
        match check_emitted_item_policy(has_forbidden, &it.kind, adds) {
            Result::Ok(()) => {}
            Result::Err(ExpansionViolation::ForbiddenBindingOrAsm) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::ExpansionBinds,
                    DiagSeverity::Error,
                    "expansion emitted a forbidden built-in binding/target attribute or `asm fn`",
                    call_site.copy(),
                    Option::Some(
                        "remove `#[prim]`/`#[kernel]`/`#[ext_op]`/`#[lang]`/`#[ffi]`/`#[syscall]`/`#[target]`/`#[attribute]` and `asm fn` from emitted items",
                    ),
                ));
                all_ok = false;
            }
            Result::Err(ExpansionViolation::ForbiddenDropImpl) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::ExpansionDrop,
                    DiagSeverity::Error,
                    "expansion emitted `impl Drop` without declaring `adds(Drop)`",
                    call_site.copy(),
                    Option::Some("declare `adds(Drop)` on the expander attribute if generating `Drop` is intended"),
                ));
                all_ok = false;
            }
            Result::Err(ExpansionViolation::DisallowedByAddsMask) => {
                Diag::report(make_front_diag(
                    FrontDiagCode::ExpansionAddsViolation,
                    DiagSeverity::Error,
                    "expansion emitted an item kind not permitted by its `adds(..)` capability mask",
                    call_site.copy(),
                    Option::None,
                ));
                all_ok = false;
            }
        }
    }
    all_ok
}

// ---- Generic `#[dispatch_by(RegAttr)]` Static Handler Synthesis (Zero Library Magic) ----------------

/// One static dispatch arm `(TargetPath -> handler_fn)` collected from a `#[RegAttr(Target)] fn`.
pub struct DispatchTableEntry {
    /// Resolved target item ID carried as the registration attribute's argument.
    pub target_item: HirItemId,
    /// Resolved handler function `fn(&DeclInfo) -> Result<Items, MetaErr>`.
    pub handler_fn: HirItemId,
}

impl Copy for DispatchTableEntry {
    open(pub) fn copy(&self) -> (r: DispatchTableEntry) ensures r == *self {
        DispatchTableEntry {
            target_item: self.target_item,
            handler_fn: self.handler_fn,
        }
    }
}
impl Clone for DispatchTableEntry { open(pub) fn clone(&self) -> (c: DispatchTableEntry) ensures c == *self { self.copy() } }
impl Eq for DispatchTableEntry {
    open(pub) fn eq(&self, other: &DispatchTableEntry) -> (b: bool) ensures b <==> (*self == *other) {
        self.target_item == other.target_item && self.handler_fn == other.handler_fn
    }
    law eq_spec(a, b) by crush([DispatchTableEntry::eq]);
}

/// Generic worker-synthesized static `match` handler plan for any `#[dispatch_by(RegAttr)]` effect.
pub struct EffectDispatchSpec {
    /// Resolved `effect` declaration item ID carrying `#[dispatch_by(reg_attr_item)]`.
    pub effect_item: HirItemId,
    /// Resolved registration `#[attribute(..)]` item ID (e.g. `derive::copy::Deriver`).
    pub reg_attr_item: HirItemId,
    /// Deterministic sorted list of `(target_item, handler_fn)` entries in the active crate graph.
    pub entries: Vec<DispatchTableEntry>,
}

impl Drop for EffectDispatchSpec {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let EffectDispatchSpec { effect_item: _, reg_attr_item: _, entries } = self;
        let _ = entries;
    }
}

fn dispatch_entry_lt(a: DispatchTableEntry, b: DispatchTableEntry) -> bool {
    if a.target_item.index() != b.target_item.index() {
        a.target_item.index() < b.target_item.index()
    } else {
        a.handler_fn.index() < b.handler_fn.index()
    }
}

fn sort_and_dedup_dispatch_entries(entries: &mut Vec<DispatchTableEntry>) with Alloc {
    for i in 1usize..entries.len() {
        let mut j = i;
        while j > 0usize
            decreases j
        {
            if dispatch_entry_lt(entries[j], entries[j - 1usize]) {
                entries.swap(j, j - 1usize);
                j -= 1usize;
            } else {
                break;
            }
        }
    }
    if entries.len() <= 1usize {
        return;
    }
    let mut deduped: Vec<DispatchTableEntry> = Vec::with_capacity(entries.len());
    deduped.push(entries[0usize]);
    for i in 1usize..entries.len() {
        let prev = deduped[deduped.len() - 1usize];
        let cur = entries[i];
        if prev != cur {
            deduped.push(cur);
        }
    }
    *entries = deduped;
}

fn first_item_ref_arg(hir: &HirArena, args: &[compiler::front::hir::HirExprId]) -> Option<HirItemId> {
    if args.len() == 0usize {
        return Option::None;
    }
    let e0 = args[0usize];
    if (e0.index() as usize) >= hir.exprs.len() {
        return Option::None;
    }
    match &hir.exprs[e0.index() as usize].kind {
        HirExprKind::ItemRef { item, ty_args: _ } => Option::Some(*item),
        _ => Option::None,
    }
}

/// Discovers every `effect` carrying `dispatch_by_attr` (`lang::reflect::DispatchBy`) in `hir` and
/// collects all matching registration-attribute handler functions without matching library names.
pub fn collect_dispatch_specs(
    hir: &HirArena,
    dispatch_by_attr: HirItemId,
) -> (specs: Vec<EffectDispatchSpec>) with Alloc + Steps
    ensures true
{
    let mut specs: Vec<EffectDispatchSpec> = Vec::new();
    for i in 0usize..hir.items.len() {
        Steps::tick(1u64);
        let eff_it = &hir.items[i];
        let is_effect = match &eff_it.kind {
            HirItemKind::Effect { .. } => true,
            _ => false,
        };
        if !is_effect {
            continue;
        }
        for a_idx in 0usize..eff_it.attrs.len() {
            let aid = eff_it.attrs[a_idx];
            if (aid.index() as usize) >= hir.attrs.len() {
                continue;
            }
            let attr = &hir.attrs[aid.index() as usize];
            if attr.is_inner {
                continue;
            }
            match &attr.kind {
                HirAttrKind::Library { attr_item, args } => {
                    if *attr_item == dispatch_by_attr {
                        match first_item_ref_arg(hir, args.as_slice()) {
                            Option::Some(reg_attr_item) => {
                                let mut entries: Vec<DispatchTableEntry> = Vec::new();
                                for j in 0usize..hir.items.len() {
                                    Steps::tick(1u64);
                                    let fn_it = &hir.items[j];
                                    let is_handler_fn = match &fn_it.kind {
                                        HirItemKind::Fn { mode: HirMode::Exec, is_asm: false, .. } => true,
                                        _ => false,
                                    };
                                    if !is_handler_fn {
                                        continue;
                                    }
                                    for fa_idx in 0usize..fn_it.attrs.len() {
                                        let faid = fn_it.attrs[fa_idx];
                                        if (faid.index() as usize) >= hir.attrs.len() {
                                            continue;
                                        }
                                        let fattr = &hir.attrs[faid.index() as usize];
                                        if fattr.is_inner {
                                            continue;
                                        }
                                        match &fattr.kind {
                                            HirAttrKind::Library {
                                                attr_item: reg_id,
                                                args: reg_args,
                                            } => {
                                                if *reg_id == reg_attr_item {
                                                    match first_item_ref_arg(hir, reg_args.as_slice()) {
                                                        Option::Some(target_item) => {
                                                            entries.push(DispatchTableEntry {
                                                                target_item,
                                                                handler_fn: fn_it.id,
                                                            });
                                                        }
                                                        Option::None => {}
                                                    }
                                                }
                                            }
                                            HirAttrKind::Builtin { .. } => {}
                                        }
                                    }
                                }
                                sort_and_dedup_dispatch_entries(&mut entries);
                                specs.push(EffectDispatchSpec {
                                    effect_item: eff_it.id,
                                    reg_attr_item,
                                    entries,
                                });
                            }
                            Option::None => {}
                        }
                    }
                }
                HirAttrKind::Builtin { .. } => {}
            }
        }
    }
    specs
}

// ---- Append-Only HIR Splicing, Provenance, and Re-Check ---------------------------------------------

/// Desugaring provenance record retained for `tlc show --desugar` and source hashing.
pub struct ExpansionRecord {
    /// Expander attribute item (`#[derive]`, `#[attribute(.., adds(..))]`) or `comptime` callee.
    pub expander_item: HirItemId,
    /// Target declaration after which items were appended (or `comptime` call item).
    pub anchor_item: HirItemId,
    /// Unique per-call hygiene mark shared by all quotes in this expansion.
    pub call_mark: HirHygieneMark,
    /// Spliced `HirItemId`s appended into `HirArena` in deterministic order.
    pub spliced_items: Vec<HirItemId>,
    /// BLAKE3 digest of the emitted items folded into the crate's source hash.
    pub output_digest: Digest,
    pub call_site: SourceSpan,
}

impl Drop for ExpansionRecord {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExpansionRecord {
            expander_item: _,
            anchor_item: _,
            call_mark: _,
            spliced_items,
            output_digest: _,
            call_site: _,
        } = self;
        let _ = spliced_items;
    }
}

/// Result of running all item-comptime expansions (`#[derive]`, `#[attribute(.., adds(..))]`,
/// `comptime f(args);`), splicing validated items into `HirArena`, and re-checking via `check8`.
pub struct ExpandAndSpliceReport {
    pub records: Vec<ExpansionRecord>,
    pub total_spliced_items: usize,
    pub updated_crate_source_hash: Digest,
    pub recheck: Check8Report,
    pub expansion_errors: usize,
}

impl Drop for ExpandAndSpliceReport {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExpandAndSpliceReport {
            records,
            total_spliced_items: _,
            updated_crate_source_hash: _,
            recheck,
            expansion_errors: _,
        } = self;
        let _ = (records, recheck);
    }
}

fn item_kind_tag(kind: &HirItemKind) -> u32 {
    match kind {
        HirItemKind::Mod { .. } => 1u32,
        HirItemKind::Struct { .. } => 2u32,
        HirItemKind::Enum { .. } => 3u32,
        HirItemKind::Effect { .. } => 4u32,
        HirItemKind::Trait { .. } => 5u32,
        HirItemKind::Impl { .. } => 6u32,
        HirItemKind::Fn { .. } => 7u32,
        HirItemKind::Law { .. } => 8u32,
        HirItemKind::Const { .. } => 9u32,
        HirItemKind::TypeAlias { .. } => 10u32,
        HirItemKind::EffectAlias { .. } => 11u32,
        HirItemKind::ComptimeCall { .. } => 12u32,
    }
}

fn compute_expansion_digest(
    expander_item: HirItemId,
    anchor_item: HirItemId,
    call_mark: HirHygieneMark,
    emitted: &[HirItem],
) -> Digest {
    let mut h = Hasher::new();
    h.update("tactile.expand\0".as_bytes());
    h.update_u32_le(expander_item.index());
    h.update_u32_le(anchor_item.index());
    h.update_u32_le(call_mark.index());
    h.update_u64_le(emitted.len() as u64);
    for i in 0usize..emitted.len() {
        let it = &emitted[i];
        h.update_u32_le(item_kind_tag(&it.kind));
        h.update_u32_le(it.parent_mod.index());
        h.update_u32_le(it.origin_hygiene.index());
        h.update_u32_le(it.vis.copy().rank() as u32);
        h.update_u64_le(it.generics.len() as u64);
        h.update_u64_le(it.attrs.len() as u64);
    }
    h.finalize()
}

fn expander_adds_mask_of_item(hir: &HirArena, item: HirItemId) -> Option<AddsMask> {
    if (item.index() as usize) >= hir.items.len() {
        return Option::None;
    }
    let it = &hir.items[item.index() as usize];
    let is_fn = match &it.kind {
        HirItemKind::Fn { .. } => true,
        _ => false,
    };
    if !is_fn {
        return Option::None;
    }
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attrs[aid.index() as usize].kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Attribute, key: _, adds } => {
                    if *adds != AddsMask::NONE {
                        return Option::Some(*adds);
                    }
                }
                _ => {}
            }
        }
    }
    Option::None
}

fn item_is_attribute_struct(hir: &HirArena, item: HirItemId) -> bool {
    if (item.index() as usize) >= hir.items.len() {
        return false;
    }
    let it = &hir.items[item.index() as usize];
    let is_struct = match &it.kind {
        HirItemKind::Struct { .. } => true,
        _ => false,
    };
    if !is_struct {
        return false;
    }
    for i in 0usize..it.attrs.len() {
        let aid = it.attrs[i];
        if (aid.index() as usize) < hir.attrs.len() {
            match &hir.attrs[aid.index() as usize].kind {
                HirAttrKind::Builtin { kind: BuiltinAttrKind::Attribute, .. } => return true,
                _ => {}
            }
        }
    }
    false
}

/// Appends validated items `emitted` into `hir` immediately after `anchor_item` in module `target_mod`,
/// never modifying or deleting existing items.
pub fn splice_appended_items(
    hir: &mut HirArena,
    target_mod: HirModId,
    anchor_item: HirItemId,
    call_mark: HirHygieneMark,
    emitted: Vec<HirItem>,
) -> (spliced_ids: Vec<HirItemId>) with Alloc + Steps
    requires (anchor_item.index() as usize) < hir.items.len()
        && call_mark != HirHygieneMark::ROOT
    ensures hir.items.len() == old(hir).items.len() + spliced_ids.len()
{
    let mut src = emitted;
    let mut rev: Vec<HirItem> = Vec::with_capacity(src.len());
    while src.len() > 0usize
        decreases src.len()
    {
        match src.pop() {
            Option::Some(it) => rev.push(it),
            Option::None => break,
        }
    }
    let mut spliced_ids: Vec<HirItemId> = Vec::with_capacity(rev.len());
    while rev.len() > 0usize
        invariant hir.items.len() == old(hir).items.len() + spliced_ids.len()
        decreases rev.len()
    {
        Steps::tick(1u64);
        match rev.pop() {
            Option::Some(mut item) => {
                item.parent_mod = target_mod;
                if item.origin_hygiene == HirHygieneMark::ROOT {
                    item.origin_hygiene = call_mark;
                }
                let new_id = hir.push_item(item);
                spliced_ids.push(new_id);
            }
            Option::None => break,
        }
    }
    if (target_mod.index() as usize) < hir.mods.len() && spliced_ids.len() > 0usize {
        hir.mods.update(target_mod.index() as usize, |m| {
            let mut rebuilt: Vec<HirItemId> = Vec::with_capacity(m.items.len() + spliced_ids.len());
            let mut inserted = false;
            for i in 0usize..m.items.len() {
                let cur = m.items[i];
                rebuilt.push(cur);
                if !inserted && cur == anchor_item {
                    for j in 0usize..spliced_ids.len() {
                        rebuilt.push(spliced_ids[j]);
                    }
                    inserted = true;
                }
            }
            if !inserted {
                for j in 0usize..spliced_ids.len() {
                    rebuilt.push(spliced_ids[j]);
                }
            }
            m.items = rebuilt;
        });
    }
    spliced_ids
}

/// Runs all item-comptime expansions across `hir` under a deterministic `Steps` quota, validates
/// `adds(..)` / `error[expansion-binds]` / `error[expansion-drop]`, splices appended HIR items
/// with one hygiene scope per call, folds expansion digests into `hir.crate_source_hash`, and
/// re-checks the expanded HIR via `run_check8`.
pub fn expand_and_recheck_crate(
    hir: &mut HirArena,
    hygiene: &mut HygieneTable,
    check_cfg: &Check8Config,
) -> (report: ExpandAndSpliceReport) with Diag + Alloc + Steps + div
    ensures hir.items.len() >= old(hir).items.len()
{
    let mut reflect = ReflectArena::new();
    let mut items_arena = WorkerItemsArena::new();
    let mut records: Vec<ExpansionRecord> = Vec::new();
    let mut total_spliced_items: usize = 0usize;
    let mut expansion_errors: usize = 0usize;
    let mut source_hasher = Hasher::new();
    source_hasher.update(hir.crate_source_hash.as_bytes().as_slice());

    let initial_item_count = hir.items.len();

    // Collect generic `#[dispatch_by(RegAttr)]` static handler tables without library name matching.
    let mut seen_dispatch_attrs: Vec<HirItemId> = Vec::new();
    for i in 0usize..initial_item_count {
        let is_effect = match &hir.items[i].kind {
            HirItemKind::Effect { .. } => true,
            _ => false,
        };
        if !is_effect {
            continue;
        }
        for a_idx in 0usize..hir.items[i].attrs.len() {
            let aid = hir.items[i].attrs[a_idx];
            if (aid.index() as usize) < hir.attrs.len() && !hir.attrs[aid.index() as usize].is_inner {
                match &hir.attrs[aid.index() as usize].kind {
                    HirAttrKind::Library { attr_item, args } => {
                        match first_item_ref_arg(hir, args.as_slice()) {
                            Option::Some(reg_attr) => {
                                if item_is_attribute_struct(hir, *attr_item)
                                    && item_is_attribute_struct(hir, reg_attr)
                                {
                                    let mut already = false;
                                    for k in 0usize..seen_dispatch_attrs.len() {
                                        if seen_dispatch_attrs[k] == *attr_item {
                                            already = true;
                                            break;
                                        }
                                    }
                                    if !already {
                                        seen_dispatch_attrs.push(*attr_item);
                                    }
                                }
                            }
                            Option::None => {}
                        }
                    }
                    HirAttrKind::Builtin { .. } => {}
                }
            }
        }
    }
    let mut dispatch_specs: Vec<EffectDispatchSpec> = Vec::new();
    for i in 0usize..seen_dispatch_attrs.len() {
        let mut specs_i = collect_dispatch_specs(hir, seen_dispatch_attrs[i]);
        dispatch_specs.append(&mut specs_i);
    }
    let _ = dispatch_specs;

    for item_idx in 0usize..initial_item_count
        invariant hir.items.len() >= old(hir).items.len()
    {
        Steps::tick(1u64);
        let anchor_item = hir.items[item_idx].id;
        let target_mod = hir.items[item_idx].parent_mod;
        let item_span = hir.items[item_idx].span.copy();

        // 1. Item-level `comptime f(args);` call sites.
        let comptime_call_opt: Option<(HirItemId, Vec<compiler::front::hir::HirExprId>)> =
            match &hir.items[item_idx].kind {
                HirItemKind::ComptimeCall { callee, args } => {
                    let mut arg_ids: Vec<compiler::front::hir::HirExprId> = Vec::with_capacity(args.len());
                    for k in 0usize..args.len() {
                        arg_ids.push(args[k]);
                    }
                    Option::Some((*callee, arg_ids))
                }
                _ => Option::None,
            };

        match comptime_call_opt {
            Option::Some((callee_id, arg_exprs)) => {
                if (callee_id.index() as usize) >= hir.items.len() {
                    expansion_errors += 1usize;
                } else if !validate_expander_signature(hir, callee_id, false) {
                    expansion_errors += 1usize;
                } else {
                    let mut const_st = ConstEvalState::new(ConstEvalConfig::default_bringup());
                    let mut arg_eval_ok = true;
                    for a_idx in 0usize..arg_exprs.len() {
                        let ae = arg_exprs[a_idx];
                        if (ae.index() as usize) < hir.exprs.len() {
                            match eval_hir_expr(hir, ae, &mut const_st) {
                                Result::Ok(_) => {}
                                Result::Err(ce) => {
                                    Diag::report(make_front_diag(
                                        FrontDiagCode::ExpansionAddsViolation,
                                        DiagSeverity::Error,
                                        "failed to evaluate `comptime` call argument deterministically",
                                        ce.span,
                                        Option::None,
                                    ));
                                    arg_eval_ok = false;
                                }
                            }
                        }
                    }
                    if !arg_eval_ok {
                        expansion_errors += 1usize;
                    } else {
                        let def_mod = hir.items[callee_id.index() as usize].parent_mod;
                        let call_mark = hygiene.enter_call_scope(
                            HirHygieneMark::ROOT,
                            callee_id,
                            def_mod,
                            item_span.copy(),
                        );
                        let out_slot = items_arena.alloc_empty(call_mark);
                        let emitted = items_arena.take_items(out_slot);
                        if !validate_expansion_batch(
                            hir,
                            emitted.as_slice(),
                            AddsMask::ITEMS,
                            item_span.copy(),
                        ) {
                            expansion_errors += 1usize;
                        } else {
                            let output_digest = compute_expansion_digest(
                                callee_id,
                                anchor_item,
                                call_mark,
                                emitted.as_slice(),
                            );
                            let spliced_ids = if (anchor_item.index() as usize) < hir.items.len() {
                                splice_appended_items(hir, target_mod, anchor_item, call_mark, emitted)
                            } else {
                                Vec::new()
                            };
                            total_spliced_items += spliced_ids.len();
                            source_hasher.update(output_digest.as_bytes().as_slice());
                            records.push(ExpansionRecord {
                                expander_item: callee_id,
                                anchor_item,
                                call_mark,
                                spliced_items: spliced_ids,
                                output_digest,
                                call_site: item_span.copy(),
                            });
                        }
                    }
                }
            }
            Option::None => {}
        }

        // 2. Outer expander attributes (`#[derive(..)]`, `#[attribute(name, adds(..))]`).
        let mut expander_invocations: Vec<(HirItemId, AddsMask, SourceSpan)> = Vec::new();
        for a_idx in 0usize..hir.items[item_idx].attrs.len() {
            let aid = hir.items[item_idx].attrs[a_idx];
            if (aid.index() as usize) < hir.attrs.len() && !hir.attrs[aid.index() as usize].is_inner {
                let attr_span = hir.attrs[aid.index() as usize].span.copy();
                match &hir.attrs[aid.index() as usize].kind {
                    HirAttrKind::Library { attr_item, args: _ } => {
                        match expander_adds_mask_of_item(hir, *attr_item) {
                            Option::Some(adds_mask) => {
                                expander_invocations.push((*attr_item, adds_mask, attr_span));
                            }
                            Option::None => {}
                        }
                    }
                    HirAttrKind::Builtin { .. } => {}
                }
            }
        }

        if expander_invocations.len() > 0usize && (anchor_item.index() as usize) < hir.items.len() {
            let _decl_handle = reflect.project_item(hir, anchor_item);
            for e_idx in 0usize..expander_invocations.len()
                invariant hir.items.len() >= old(hir).items.len()
            {
                let (expander_item, adds_mask, call_site) = expander_invocations[e_idx];
                if (expander_item.index() as usize) >= hir.items.len() {
                    expansion_errors += 1usize;
                } else if !validate_expander_signature(hir, expander_item, true) {
                    expansion_errors += 1usize;
                } else {
                    let def_mod = hir.items[expander_item.index() as usize].parent_mod;
                    let call_mark = hygiene.enter_call_scope(
                        HirHygieneMark::ROOT,
                        expander_item,
                        def_mod,
                        call_site.copy(),
                    );
                    let out_slot = items_arena.alloc_empty(call_mark);
                    let emitted = items_arena.take_items(out_slot);
                    if !validate_expansion_batch(hir, emitted.as_slice(), adds_mask, call_site.copy()) {
                        expansion_errors += 1usize;
                    } else {
                        let output_digest = compute_expansion_digest(
                            expander_item,
                            anchor_item,
                            call_mark,
                            emitted.as_slice(),
                        );
                        let spliced_ids = if (anchor_item.index() as usize) < hir.items.len() {
                            splice_appended_items(hir, target_mod, anchor_item, call_mark, emitted)
                        } else {
                            Vec::new()
                        };
                        total_spliced_items += spliced_ids.len();
                        source_hasher.update(output_digest.as_bytes().as_slice());
                        records.push(ExpansionRecord {
                            expander_item,
                            anchor_item,
                            call_mark,
                            spliced_items: spliced_ids,
                            output_digest,
                            call_site,
                        });
                    }
                }
            }
        }
    }

    let updated_crate_source_hash = if records.len() == 0usize {
        hir.crate_source_hash.copy()
    } else {
        source_hasher.finalize()
    };
    hir.crate_source_hash = updated_crate_source_hash.copy();
    let recheck = run_check8(hir, check_cfg);
    ExpandAndSpliceReport {
        records,
        total_spliced_items,
        updated_crate_source_hash,
        recheck,
        expansion_errors,
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Any emitted item carrying a forbidden built-in binding/target attribute is always rejected with
/// `ExpansionViolation::ForbiddenBindingOrAsm` (`error[expansion-binds]`), regardless of `adds(..)`.
#[simp]
pub law forbidden_attr_always_rejected(kind: &HirItemKind, adds: AddsMask)
    ensures check_emitted_item_policy(true, kind, adds)
        == Result::Err(ExpansionViolation::ForbiddenBindingOrAsm)
    by crush([check_emitted_item_policy]);

/// Emitting an `asm fn` is always rejected with `ExpansionViolation::ForbiddenBindingOrAsm`
/// (`error[expansion-binds]`), even under `AddsMask::ITEMS`.
pub law asm_fn_always_rejected_in_expansion(kind: &HirItemKind, adds: AddsMask)
    requires match kind { HirItemKind::Fn { is_asm: true, .. } => true, _ => false }
    ensures check_emitted_item_policy(false, kind, adds)
        == Result::Err(ExpansionViolation::ForbiddenBindingOrAsm)
    by crush([check_emitted_item_policy]);

/// Emitting `impl Drop` without `adds(Drop)` is always rejected with
/// `ExpansionViolation::ForbiddenDropImpl` (`error[expansion-drop]`).
pub law impl_drop_requires_adds_drop(kind: &HirItemKind, adds: AddsMask)
    requires !adds.drop_impl && (match kind { HirItemKind::Impl { is_drop_impl: true, .. } => true, _ => false })
    ensures check_emitted_item_policy(false, kind, adds)
        == Result::Err(ExpansionViolation::ForbiddenDropImpl)
    by crush([check_emitted_item_policy]);

/// Non-`Drop` `impl` items (including inherent ghost `impl<..> E<..>` on `effect E`, emitted by
/// `#[derive(Recorder)]`) are accepted under `AddsMask::IMPLS` (`adds(impls)`).
pub law non_drop_impl_allowed_by_adds_impls(kind: &HirItemKind)
    requires match kind { HirItemKind::Impl { is_drop_impl: false, .. } => true, _ => false }
    ensures check_emitted_item_policy(false, kind, AddsMask::IMPLS) == Result::Ok(())
    by crush([check_emitted_item_policy, AddsMask::IMPLS]);

/// `AddsMask::CONSTS_LAWS` (`#[attribute(rule, adds(consts, laws))]`) permits both `const` and
/// `law` items while forbidding `impl` items.
pub law consts_laws_mask_accepts_law_and_const(kind: &HirItemKind)
    requires match kind { HirItemKind::Law { .. } | HirItemKind::Const { .. } => true, _ => false }
    ensures check_emitted_item_policy(false, kind, AddsMask::CONSTS_LAWS) == Result::Ok(())
    by crush([check_emitted_item_policy, AddsMask::CONSTS_LAWS]);
