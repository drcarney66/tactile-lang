//! Kernel-evaluable `LayoutTable` well-formedness (`tcb/spec/abi/layout_wf.tl`).
//! Checks natural packing, `#[repr(C)]`, `#[repr(u8)]`,
//! `#[repr(align(N))]`, non-overlapping struct fields, and enum niche validity over trees.

use crate::spec::obj::image::ranges_disjoint;

/// Topological type identifier in a `LayoutTable` (`child.0 < parent_id` guarantees acyclicity).
#[derive(Copy)] pub struct LayoutId(pub u32);
impl Eq for LayoutId { open(pub) fn eq(&self, o: &LayoutId) -> bool { self.0 == o.0 } law eq_spec(a, b) by crush([Self::eq]); }
/// Representation attribute governing field ordering, tag width, and alignment.
#[derive(Copy)] pub enum ReprAttr { Natural(u64), ReprC(u64), ReprU8(u64) }
impl Eq for ReprAttr { open(pub) fn eq(&self, o: &ReprAttr) -> bool { match (self, o) { (ReprAttr::Natural(a), ReprAttr::Natural(b)) | (ReprAttr::ReprC(a), ReprAttr::ReprC(b)) | (ReprAttr::ReprU8(a), ReprAttr::ReprU8(b)) => *a == *b, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Primitive machine scalar layout class.
#[derive(Copy)] pub enum ScalarKind { Unit, Bool, U8, U16, U32, U64, I8, I16, I32, I64, Char, Ptr }
impl Eq for ScalarKind { open(pub) fn eq(&self, o: &ScalarKind) -> bool { match (self, o) { (ScalarKind::Unit, ScalarKind::Unit) | (ScalarKind::Bool, ScalarKind::Bool) | (ScalarKind::U8, ScalarKind::U8) | (ScalarKind::U16, ScalarKind::U16) | (ScalarKind::U32, ScalarKind::U32) | (ScalarKind::U64, ScalarKind::U64) | (ScalarKind::I8, ScalarKind::I8) | (ScalarKind::I16, ScalarKind::I16) | (ScalarKind::I32, ScalarKind::I32) | (ScalarKind::I64, ScalarKind::I64) | (ScalarKind::Char, ScalarKind::Char) | (ScalarKind::Ptr, ScalarKind::Ptr) => true, _ => false } } law eq_spec(a, b) by crush([Self::eq]); }
/// Placement of logical field `field_ix` inside a `Struct` layout.
pub ghost struct FieldLayout { pub field_ix: u32, pub offset: u64, pub ty: LayoutId }
/// Direct `numNested = 0` linked list node of `FieldLayout` entries.
pub ghost enum FieldListNode { Nil, Cons(FieldLayout, FieldList) }
/// Length-indexed list of struct fields (`numNested = 0`).
pub ghost struct FieldList { pub len: Nat, pub node: FieldListNode }
/// Invalid bit-pattern window `[invalid_lo, invalid_hi]` of `width` bytes at `offset` inside a payload variant.
pub ghost struct NicheSpec { pub offset: u64, pub width: u8, pub invalid_lo: u64, pub invalid_hi: u64 }
/// Placement of one variant inside an `Enum` layout.
pub ghost struct VariantLayout { pub discr: u64, pub payload: Option<LayoutId>, pub payload_offset: u64, pub uses_niche: bool }
/// Direct `numNested = 0` linked list node of `VariantLayout` entries.
pub ghost enum VariantListNode { Nil, Cons(VariantLayout, VariantList) }
/// Length-indexed list of enum variants (`numNested = 0`).
pub ghost struct VariantList { pub len: Nat, pub node: VariantListNode }
/// Kind-specific structure of a `TypeLayout`.
pub ghost enum TypeLayoutKind { Scalar(ScalarKind), Array { elem: LayoutId, count: u64, stride: u64 }, Slice { elem: LayoutId }, Struct { repr: ReprAttr, fields: FieldList }, Enum { repr: ReprAttr, tag_offset: u64, tag_width: u8, niche: Option<NicheSpec>, variants: VariantList } }
/// Complete byte size, alignment, and internal layout of one type in `LayoutTable`.
pub ghost struct TypeLayout { pub size: u64, pub align: u64, pub kind: TypeLayoutKind }
/// Binary search tree node mapping `u32` `LayoutId` keys to `TypeLayout` entries (`numNested = 0`).
pub ghost enum LayoutTreeNode { Leaf, Branch { id: u32, val: TypeLayout, left: LayoutTree, right: LayoutTree } }
/// Height-indexed binary search tree of `TypeLayout` entries.
pub ghost struct LayoutTree { pub depth: Nat, pub node: LayoutTreeNode }
/// Untrusted compiler-emitted layout table validated in the kernel by `wf_layout`.
pub ghost struct LayoutTable { pub root: LayoutTree }
/// O(log N) lookup of `key` in `LayoutTree`.
pub open(pub) ghost fn layout_get_tree(t: &LayoutTree, key: u32) -> (res: Option<TypeLayout>) ensures t.depth == 0 ==> (match &t.node { LayoutTreeNode::Leaf => res.is_none(), _ => true }) decreases t.depth {
    match &t.node { LayoutTreeNode::Leaf => None, LayoutTreeNode::Branch { id, val, left, right } => if key == *id { Some(*val) } else if key < *id { if left.depth < t.depth { layout_get_tree(left, key) } else { None } } else if right.depth < t.depth { layout_get_tree(right, key) } else { None } }
}
/// Looks up `id` in `table` in O(log N) tree steps.
pub open(pub) ghost fn layout_get(table: &LayoutTable, id: LayoutId) -> (res: Option<TypeLayout>) ensures res == layout_get_tree(&table.root, id.0) { layout_get_tree(&table.root, id.0) }
/// Whether `x` is a non-zero power of two.
pub open(pub) fn is_pow2_u64(x: u64) -> (ok: bool) ensures ok ==> x > 0u64 { x > 0u64 && ((x & (x - 1u64)) == 0u64) }
/// Rounds `off` up to the next multiple of `align` in exact `Nat` arithmetic.
pub open(pub) ghost fn align_up_nat(off: Nat, align: Nat) -> (aligned: Nat) requires align > 0 ensures aligned >= off && ((aligned % align) == 0) { let rem = off % align; if rem == 0 { off } else { off + ((align - rem) as Nat) } }
/// Minimum alignment floor requested by `repr` (`1` when no `align(N)` was written).
pub open(pub) fn repr_align_floor(repr: ReprAttr) -> (fl: u64) ensures fl >= 1u64 { match repr { ReprAttr::Natural(a) | ReprAttr::ReprC(a) | ReprAttr::ReprU8(a) => if a == 0u64 { 1u64 } else { a } } }
/// Natural `(size, align)` in bytes of `ScalarKind` on 64-bit targets.
pub open(pub) fn scalar_size_align(sk: ScalarKind) -> (sa: (u64, u64)) ensures sa.1 >= 1u64 { match sk { ScalarKind::Unit => (0u64, 1u64), ScalarKind::Bool | ScalarKind::U8 | ScalarKind::I8 => (1u64, 1u64), ScalarKind::U16 | ScalarKind::I16 => (2u64, 2u64), ScalarKind::U32 | ScalarKind::I32 | ScalarKind::Char => (4u64, 4u64), ScalarKind::U64 | ScalarKind::I64 | ScalarKind::Ptr => (8u64, 8u64) } }
/// Checks whether scalar `sk` leaves `[lo, hi]` uninhabited at offset `0` of width `w` bytes.
pub open(pub) fn scalar_has_niche(sk: ScalarKind, w: u8, lo: u64, hi: u64) -> (ok: bool) ensures ok ==> lo <= hi { lo <= hi && match sk { ScalarKind::Bool => w == 1u8 && 2u64 <= lo && hi <= 255u64, ScalarKind::Char => w == 4u8 && ((0xd800u64 <= lo && hi <= 0xdfffu64) || (0x11_0000u64 <= lo && hi <= 0xffff_ffffu64)), _ => false } }
/// Recursively confirms that `ty_id` owns an uninhabited scalar niche `ns`.
pub open(pub) ghost fn type_owns_niche(root: &LayoutTree, ty_id: u32, ns: NicheSpec) -> (ok: bool) ensures ok ==> ns.invalid_lo <= ns.invalid_hi decreases (ty_id as Nat, 1 as Nat, 0 as Nat) {
    let Some(e) = layout_get_tree(root, ty_id) else { return false; };
    match e.kind { TypeLayoutKind::Scalar(sk) => ns.offset == 0u64 && scalar_has_niche(sk, ns.width, ns.invalid_lo, ns.invalid_hi), TypeLayoutKind::Struct { fields, .. } => fields_own_niche(root, &fields, ty_id, ns), _ => false }
}
/// Searches `fs` for a child field `< parent_id` owning `ns`.
pub open(pub) ghost fn fields_own_niche(root: &LayoutTree, fs: &FieldList, parent_id: u32, ns: NicheSpec) -> (ok: bool) ensures ok ==> ns.invalid_lo <= ns.invalid_hi decreases (parent_id as Nat, 0 as Nat, fs.len) {
    match &fs.node { FieldListNode::Nil => false, FieldListNode::Cons(f, tail) => (f.ty.0 < parent_id && f.offset <= ns.offset && type_owns_niche(root, f.ty.0, NicheSpec { offset: u64::narrow(ns.offset - f.offset), ..ns })) || (tail.len < fs.len && fields_own_niche(root, tail, parent_id, ns)) }
}
/// Checks that `f` has distinct `field_ix` and non-overlapping bytes against every field in `rest`.
pub open(pub) ghost fn field_disjoint_rest(root: &LayoutTree, f: &FieldLayout, f_sz: Nat, rest: &FieldList) -> (ok: bool) ensures (match &rest.node { FieldListNode::Nil => ok == (rest.len == 0), _ => true }) decreases rest.len {
    match &rest.node { FieldListNode::Nil => rest.len == 0, FieldListNode::Cons(g, tail) => tail.len < rest.len && f.field_ix != g.field_ix && match layout_get_tree(root, g.ty.0) { Some(ge) => ranges_disjoint(f.offset as Nat, f_sz, g.offset as Nat, ge.size as Nat) && field_disjoint_rest(root, f, f_sz, tail), None => false } }
}
/// Checks alignment, bounds, acyclicity, and pairwise disjointness of `fs`.
pub open(pub) ghost fn wf_struct_fields(root: &LayoutTree, fs: &FieldList, total: Nat, parent_id: u32, sz: u64, al: u64) -> (ok: bool) ensures (match &fs.node { FieldListNode::Nil => ok == (fs.len == 0), _ => true }) decreases fs.len {
    match &fs.node { FieldListNode::Nil => fs.len == 0, FieldListNode::Cons(f, tail) => tail.len + 1 == fs.len && (f.field_ix as Nat) < total && f.ty.0 < parent_id && match layout_get_tree(root, f.ty.0) { None => false, Some(ce) => ce.align > 0u64 && al >= ce.align && ((f.offset % ce.align) == 0u64) && (f.offset as Nat) + (ce.size as Nat) <= (sz as Nat) && field_disjoint_rest(root, f, ce.size as Nat, tail) && wf_struct_fields(root, tail, total, parent_id, sz, al) } }
}
/// Verifies `#[repr(C)]` monotonic C ABI field offsets starting from `cursor`.
pub open(pub) ghost fn wf_repr_c_fields(root: &LayoutTree, fs: &FieldList, idx: Nat, cursor: Nat, parent_id: u32) -> (res: Option<Nat>) ensures (match &fs.node { FieldListNode::Nil => fs.len == 0 ==> res == Some(cursor), _ => true }) decreases fs.len {
    match &fs.node {
        FieldListNode::Nil => if fs.len == 0 { Some(cursor) } else { None },
        FieldListNode::Cons(f, tail) => if tail.len + 1 != fs.len || (f.field_ix as Nat) != idx || f.ty.0 >= parent_id { None } else { match layout_get_tree(root, f.ty.0) { None => None, Some(ce) => if ce.align == 0u64 || (f.offset as Nat) != align_up_nat(cursor, ce.align as Nat) { None } else { wf_repr_c_fields(root, tail, idx + 1, align_up_nat(cursor, ce.align as Nat) + (ce.size as Nat), parent_id) } } },
    }
}
/// Checks that discriminant `d` does not collide with any variant in `rest`.
pub open(pub) ghost fn discr_fresh_in(d: u64, rest: &VariantList) -> (ok: bool) ensures (match &rest.node { VariantListNode::Nil => ok == (rest.len == 0), _ => true }) decreases rest.len { match &rest.node { VariantListNode::Nil => rest.len == 0, VariantListNode::Cons(w, tail) => tail.len < rest.len && d != w.discr && discr_fresh_in(d, tail) } }
/// Validates discriminant bounds, payload alignment/disjointness, and niche ownership across `vs`.
pub open(pub) ghost fn wf_enum_variants(root: &LayoutTree, vs: &VariantList, parent_id: u32, sz: u64, al: u64, tag_off: u64, tag_w: u8, niche: Option<NicheSpec>, at_most_one: bool) -> (ok: bool) ensures (match &vs.node { VariantListNode::Nil => ok == (vs.len == 0), _ => true }) decreases vs.len {
    match &vs.node {
        VariantListNode::Nil => vs.len == 0,
        VariantListNode::Cons(v, tail) => if tail.len + 1 != vs.len || !discr_fresh_in(v.discr, tail) { false } else {
            let discr_fits = tag_w == 8u8 || tag_w == 0u8 || (v.discr as Nat) < 2.pow((tag_w as Nat) * 8);
            let pay_ok = match v.payload {
                None => if v.uses_niche { match niche { Some(ns) => ns.invalid_lo <= v.discr && v.discr <= ns.invalid_hi, None => false } } else { tag_w > 0u8 || at_most_one },
                Some(pty) => pty.0 < parent_id && !v.uses_niche && match layout_get_tree(root, pty.0) { None => false, Some(pe) => pe.align > 0u64 && al >= pe.align && ((v.payload_offset % pe.align) == 0u64) && (v.payload_offset as Nat) + (pe.size as Nat) <= (sz as Nat) && (niche.is_some() || ranges_disjoint(tag_off as Nat, tag_w as Nat, v.payload_offset as Nat, pe.size as Nat)) },
            };
            let niche_ok = match niche { None => true, Some(ns) => match v.payload { None => v.uses_niche, Some(pty) => ns.offset >= v.payload_offset && type_owns_niche(root, pty.0, NicheSpec { offset: u64::narrow(ns.offset - v.payload_offset), ..ns }) } };
            discr_fits && pay_ok && niche_ok && wf_enum_variants(root, tail, parent_id, sz, al, tag_off, tag_w, niche, at_most_one)
        },
    }
}
/// Validates one `(id, e)` entry of `root` assuming lower-numbered child entries are valid.
pub open(pub) ghost fn wf_layout_entry(root: &LayoutTree, id: u32, e: &TypeLayout) -> (ok: bool) ensures ok ==> is_pow2_u64(e.align) {
    if !is_pow2_u64(e.align) || ((e.size % e.align) != 0u64) { return false; }
    match &e.kind {
        TypeLayoutKind::Scalar(sk) => { let (sz, al) = scalar_size_align(*sk); e.size == sz && e.align >= al }
        TypeLayoutKind::Array { elem, count, stride } => elem.0 < id && match layout_get_tree(root, elem.0) { Some(ce) => *stride == ce.size && e.align >= ce.align && (e.size as Nat) == (*count as Nat) * (*stride as Nat), None => false },
        TypeLayoutKind::Slice { elem } => elem.0 < id && e.size == 16u64 && e.align >= 8u64 && layout_get_tree(root, elem.0).is_some(),
        TypeLayoutKind::Struct { repr, fields } => {
            let floor = repr_align_floor(*repr);
            is_pow2_u64(floor) && e.align >= floor && (match repr { ReprAttr::ReprU8(_) => false, _ => true }) && wf_struct_fields(root, fields, fields.len, id, e.size, e.align)
                && match repr { ReprAttr::ReprC(_) => match wf_repr_c_fields(root, fields, 0, 0, id) { Some(end_cur) => align_up_nat(end_cur, e.align as Nat) == (e.size as Nat), None => false }, _ => true }
        }
        TypeLayoutKind::Enum { repr, tag_offset, tag_width, niche, variants } => {
            let (floor, tw) = (repr_align_floor(*repr), *tag_width);
            is_pow2_u64(floor) && e.align >= floor && (tw == 0u8 || tw == 1u8 || tw == 2u8 || tw == 4u8 || tw == 8u8) && (match repr { ReprAttr::ReprU8(_) => tw == 1u8 && niche.is_none(), _ => true })
                && (match niche { None => true, Some(ns) => tw == 0u8 && (ns.offset as Nat) + (ns.width as Nat) <= (e.size as Nat) })
                && (tw == 0u8 || (((*tag_offset % (tw as u64)) == 0u64) && (*tag_offset as Nat) + (tw as Nat) <= (e.size as Nat)))
                && wf_enum_variants(root, variants, id, e.size, e.align, *tag_offset, tw, *niche, variants.len <= 1)
        }
    }
}
/// Validates BST key ordering `(lo, hi)` and `wf_layout_entry` across every node of `t`.
pub open(pub) ghost fn wf_bst_range(t: &LayoutTree, lo: Option<u32>, hi: Option<u32>, root: &LayoutTree) -> (ok: bool) ensures (match &t.node { LayoutTreeNode::Leaf => ok == (t.depth == 0), _ => true }) decreases t.depth {
    match &t.node { LayoutTreeNode::Leaf => t.depth == 0, LayoutTreeNode::Branch { id, val, left, right } => left.depth < t.depth && right.depth < t.depth && (match lo { Some(l) => l < *id, None => true }) && (match hi { Some(h) => *id < h, None => true }) && wf_layout_entry(root, *id, val) && wf_bst_range(left, lo, Some(*id), root) && wf_bst_range(right, Some(*id), hi, root) }
}
/// Kernel-evaluable `LayoutTable` well-formedness check.
pub open(pub) ghost fn wf_layout(table: &LayoutTable) -> (ok: bool) ensures ok == wf_bst_range(&table.root, None, None, &table.root) { wf_bst_range(&table.root, None, None, &table.root) }
/// Every validated `TypeLayout` entry has a non-zero power-of-two byte alignment.
pub law wf_layout_entry_align_is_pow2(root: LayoutTree, id: u32, e: TypeLayout) requires wf_layout_entry(&root, id, &e) ensures e.align > 0u64 && ((e.align & (e.align - 1u64)) == 0u64) by crush([wf_layout_entry, is_pow2_u64]);
