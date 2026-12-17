//! Closed primitive and well-known kernel constant table (`tcb/spec/prims.tl`).
//! Maps every `#[prim("..")]` key in `lang` (`342` primitive types, checked arithmetic/shifts,
//! wrapping arithmetic/shifts, bitwise/logical ops, comparisons, lossless widenings, checked
//! narrowings, truncations, sign casts, slice/str/array ops, pointer/token ops, and trap/control
//! ops) and every well-known kernel constant (`53` constants: `Nat`, `Nat.zero`, `Nat.succ`,
//! `Nat.rec`, the 14 accelerated `Nat` operations, `Bool`, `String`, `Char`, `List`, `Eq`, `Quot`,
//! `propext`, `True`, `False`, `UInt8..UInt64`, `BitVec`, and `Int` operations — `395` total
//! entries) to its structured Lean 4.35.0 kernel `Name` and pinned 256-bit `encodeConstantInfo`
//! SHA-256 definition hash.
//!
//! Zero external crate imports (`lang` imports `tcb/spec/prims` directly).
//! Every lookup is an O(1) constructor `match` (zero list scans, obeying the kernel data rules).

/// Number of well-known kernel constants verified against the pinned `Init` base before replay.
pub const WELL_KNOWN_COUNT: usize = 53;
/// Number of `Nat` operations accelerated by name in Lean 4.35, `learn-lean`, and `nanoda`.
pub const ACCELERATED_NAT_OP_COUNT: usize = 14;
/// Number of closed `#[prim("..")]` keys in `PrimKey`.
pub const PRIM_KEY_COUNT: usize = 342;
/// Total closed entries in `PRIM_KEY_COUNT + WELL_KNOWN_COUNT`.
pub const PIN_TOTAL_ENTRIES: usize = 395;

/// A 256-bit SHA-256 digest stored as four big-endian 64-bit words (packed state).
pub struct Digest256 {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

/// Constructs a packed 256-bit digest from four big-endian 64-bit words.
pub open(pub) fn d256(w0: u64, w1: u64, w2: u64, w3: u64) -> (d: Digest256)
    ensures d.w0 == w0 && d.w1 == w1 && d.w2 == w2 && d.w3 == w3
{
    Digest256 { w0, w1, w2, w3 }
}

/// Exact 256-bit equality over two `Digest256` values.
pub open(pub) fn digest256_eq(a: &Digest256, b: &Digest256) -> (eq: bool)
    ensures eq <==> (a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3)
{
    a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3
}

/// Whether at least one bit of `d` is non-zero.
pub open(pub) fn digest256_is_nonzero(d: &Digest256) -> (nz: bool)
    ensures nz <==> (d.w0 != 0u64 || d.w1 != 0u64 || d.w2 != 0u64 || d.w3 != 0u64)
{
    d.w0 != 0u64 || d.w1 != 0u64 || d.w2 != 0u64 || d.w3 != 0u64
}

/// Byte-slice equality without external `lang` or `std` dependencies.
pub open(pub) fn bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures eq ==> a.len() == b.len()
{
    if a.len() != b.len() { return false; }
    let mut i: usize = 0usize;
    while i < a.len()
        invariant i <= a.len() && a.len() == b.len()
        decreases a.len() - i
    {
        if a[i] != b[i] { return false; }
        i += 1usize;
    }
    true
}

/// One segment of a structured Lean kernel `Name` (`Name.str` vs `Name.num` kept disjoint).
pub enum NameSeg {
    Str(&'static [u8]),
    Num(u64),
}

/// Equality on one structured kernel `Name` segment (`Str("1")` and `Num(1)` never collide).
pub open(pub) fn name_seg_eq(a: &NameSeg, b: &NameSeg) -> (eq: bool)
    ensures (match (a, b) { (NameSeg::Str(_), NameSeg::Num(_)) | (NameSeg::Num(_), NameSeg::Str(_)) => true, _ => false }) ==> !eq
{
    match (a, b) {
        (NameSeg::Str(sa), NameSeg::Str(sb)) => bytes_eq(*sa, *sb),
        (NameSeg::Num(na), NameSeg::Num(nb)) => *na == *nb,
        _ => false,
    }
}

/// Hierarchical Lean kernel constant name (`1..=4` segments).
/// Keeps `["Quot", "sound"]` (`len == 2`) distinct from `["Quot.sound"]` (`len == 1`, `«Quot.sound»`).
pub struct KernelName {
    pub segs: [NameSeg; 4],
    pub len: u8,
}

/// Constructs a 1-component structured kernel name `[a]`.
pub open(pub) fn kname1(a: &'static [u8]) -> (n: KernelName)
    ensures n.len == 1u8
{
    KernelName { segs: [NameSeg::Str(a), NameSeg::Num(0u64), NameSeg::Num(0u64), NameSeg::Num(0u64)], len: 1u8 }
}

/// Constructs a 2-component structured kernel name `[a, b]`.
pub open(pub) fn kname2(a: &'static [u8], b: &'static [u8]) -> (n: KernelName)
    ensures n.len == 2u8
{
    KernelName { segs: [NameSeg::Str(a), NameSeg::Str(b), NameSeg::Num(0u64), NameSeg::Num(0u64)], len: 2u8 }
}

/// Constructs a 3-component structured kernel name `[a, b, c]`.
pub open(pub) fn kname3(a: &'static [u8], b: &'static [u8], c: &'static [u8]) -> (n: KernelName)
    ensures n.len == 3u8
{
    KernelName { segs: [NameSeg::Str(a), NameSeg::Str(b), NameSeg::Str(c), NameSeg::Num(0u64)], len: 3u8 }
}

/// Component-wise structured kernel name equality (never flattens with `.`).
pub open(pub) fn kernel_name_eq(a: &KernelName, b: &KernelName) -> (eq: bool)
    ensures eq ==> (a.len == b.len && 1u8 <= a.len && a.len <= 4u8)
{
    if a.len != b.len || a.len == 0u8 || a.len > 4u8 { return false; }
    let n: usize = a.len as usize;
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n && n <= 4
        decreases n - i
    {
        if !name_seg_eq(&a.segs[i], &b.segs[i]) { return false; }
        i += 1usize;
    }
    true
}

/// Strict two-axiom allowlist predicate over structured kernel names (`[["propext"], ["Quot", "sound"]]`).
pub open(pub) fn is_allowed_axiom_name(n: &KernelName) -> (ok: bool)
    ensures ok ==> (n.len == 1u8 || n.len == 2u8)
{
    let p: KernelName = kname1(b"propext");
    let q: KernelName = kname2(b"Quot", b"sound");
    kernel_name_eq(n, &p) || kernel_name_eq(n, &q)
}

/// Safety and operational class of a entry, checked by `pcb::wf` and `tcb/spec/tags`.
pub enum PrimSafety {
    /// Primitive scalar, universe, spec, or linear ghost permission token type.
    TypeDecl,
    /// Total pure value, bitwise, comparison, or lossless widening operation.
    Total,
    /// Checked operation (`NoTrap` obligation, or run-time trap in `with trap` functions).
    Checked,
    /// Explicit wrapping arithmetic/shift, truncation, or sign cast (`CoreOp::Wrap` / `Trunc`).
    WrappingOrTrunc,
    /// Explicit unchecked slice indexing (`CoreOp::IndexU` / `UpdateU`).
    UncheckedIndex,
    /// Raw pointer + linear token memory/permission operation.
    TokenMem,
    /// Explicit `trap` or checked `unreachable` site.
    ControlTrap,
    /// Pinned well-known kernel constant in Lean 4.35.0 `Init`.
    KernelWellKnown,
}

/// Equality over `PrimSafety` tags.
pub open(pub) fn prim_safety_eq(a: &PrimSafety, b: &PrimSafety) -> (eq: bool)
    ensures eq <==> (*a == *b)
{
    match (a, b) {
        (PrimSafety::TypeDecl, PrimSafety::TypeDecl)
        | (PrimSafety::Total, PrimSafety::Total)
        | (PrimSafety::Checked, PrimSafety::Checked)
        | (PrimSafety::WrappingOrTrunc, PrimSafety::WrappingOrTrunc)
        | (PrimSafety::UncheckedIndex, PrimSafety::UncheckedIndex)
        | (PrimSafety::TokenMem, PrimSafety::TokenMem)
        | (PrimSafety::ControlTrap, PrimSafety::ControlTrap)
        | (PrimSafety::KernelWellKnown, PrimSafety::KernelWellKnown) => true,
        _ => false,
    }
}

/// One row of the closed table: `#[prim("..")]` key spelling, structured kernel constant,
/// operational safety class, and pinned 256-bit `encodeConstantInfo` definition hash.
pub struct PinEntry {
    pub key: &'static [u8],
    pub kernel_name: KernelName,
    pub safety: PrimSafety,
    pub def_hash: Digest256,
}

/// Constructs one `PinEntry` row (`pub open(pub)` so `open(pub)` tables satisfy the syntax rules).
pub open(pub) fn pin_row(key: &'static [u8], kernel_name: KernelName, safety: PrimSafety, def_hash: Digest256) -> (e: PinEntry)
    ensures e.key == key && e.kernel_name == kernel_name && e.safety == safety && e.def_hash == def_hash
{
    PinEntry { key, kernel_name, safety, def_hash }
}

/// Closed enumeration of `53` well-known kernel constants verified by definition hash in `precheck`.
pub enum WellKnown {
    Nat, NatZero, NatSucc, NatRec,
    // The 14 kernel-accelerated `Nat` operations (`NatOK` / `Head.natBin`):
    NatAdd, NatSub, NatMul, NatDiv, NatMod, NatPow, NatGcd,
    NatBeq, NatBle, NatLand, NatLor, NatXor, NatShiftLeft, NatShiftRight,
    // Booleans, strings, chars, lists, equality, quotients, allowed axioms, props, words, and `Int`:
    Bool, BoolTrue, BoolFalse,
    String, StringOfList, StringMk,
    Char, CharOfNat,
    List, ListNil, ListCons,
    Eq, EqRefl, EqRec,
    Quot, QuotMk, QuotLift, QuotInd, QuotSound,
    Propext,
    True, TrueIntro, False,
    UInt8, UInt16, UInt32, UInt64, BitVec,
    Int, IntOfNat, IntNegSucc, IntTdiv, IntTmod, IntEdiv, IntEmod,
}

/// Whether `w` is one of the 14 kernel-accelerated `Nat` literal operations.
pub open(pub) fn is_accelerated_nat_op(w: &WellKnown) -> (acc: bool)
    ensures acc ==> well_known_entry(w).kernel_name.len == 2u8
{
    match w {
        WellKnown::NatAdd | WellKnown::NatSub | WellKnown::NatMul | WellKnown::NatDiv
        | WellKnown::NatMod | WellKnown::NatPow | WellKnown::NatGcd | WellKnown::NatBeq
        | WellKnown::NatBle | WellKnown::NatLand | WellKnown::NatLor | WellKnown::NatXor
        | WellKnown::NatShiftLeft | WellKnown::NatShiftRight => true,
        _ => false,
    }
}

/// Dense enumeration `0..WELL_KNOWN_COUNT` of every well-known kernel constant (zero `lang::Option` dependency).
pub open(pub) fn well_known_at(idx: usize) -> (w: WellKnown)
    requires idx < WELL_KNOWN_COUNT
    ensures idx == 0usize ==> w == WellKnown::Nat
{
    match idx {
        0usize => WellKnown::Nat, 1usize => WellKnown::NatZero, 2usize => WellKnown::NatSucc, 3usize => WellKnown::NatRec,
        4usize => WellKnown::NatAdd, 5usize => WellKnown::NatSub, 6usize => WellKnown::NatMul, 7usize => WellKnown::NatDiv,
        8usize => WellKnown::NatMod, 9usize => WellKnown::NatPow, 10usize => WellKnown::NatGcd, 11usize => WellKnown::NatBeq,
        12usize => WellKnown::NatBle, 13usize => WellKnown::NatLand, 14usize => WellKnown::NatLor, 15usize => WellKnown::NatXor,
        16usize => WellKnown::NatShiftLeft, 17usize => WellKnown::NatShiftRight, 18usize => WellKnown::Bool, 19usize => WellKnown::BoolTrue,
        20usize => WellKnown::BoolFalse, 21usize => WellKnown::String, 22usize => WellKnown::StringOfList, 23usize => WellKnown::StringMk,
        24usize => WellKnown::Char, 25usize => WellKnown::CharOfNat, 26usize => WellKnown::List, 27usize => WellKnown::ListNil,
        28usize => WellKnown::ListCons, 29usize => WellKnown::Eq, 30usize => WellKnown::EqRefl, 31usize => WellKnown::EqRec,
        32usize => WellKnown::Quot, 33usize => WellKnown::QuotMk, 34usize => WellKnown::QuotLift, 35usize => WellKnown::QuotInd,
        36usize => WellKnown::QuotSound, 37usize => WellKnown::Propext, 38usize => WellKnown::True, 39usize => WellKnown::TrueIntro,
        40usize => WellKnown::False, 41usize => WellKnown::UInt8, 42usize => WellKnown::UInt16, 43usize => WellKnown::UInt32,
        44usize => WellKnown::UInt64, 45usize => WellKnown::BitVec, 46usize => WellKnown::Int, 47usize => WellKnown::IntOfNat,
        48usize => WellKnown::IntNegSucc, 49usize => WellKnown::IntTdiv, 50usize => WellKnown::IntTmod, 51usize => WellKnown::IntEdiv,
        _ => WellKnown::IntEmod,
    }
}

/// Pinned structured name and Lean 4.35.0 `Init` `encodeConstantInfo` SHA-256 for each well-known constant.
pub open(pub) fn well_known_entry(w: &WellKnown) -> (e: PinEntry)
    ensures 1u8 <= e.kernel_name.len && e.kernel_name.len <= 2u8
    ensures digest256_is_nonzero(&e.def_hash)
{
    match w {
        WellKnown::Nat => pin_row(b"wk.Nat", kname1(b"Nat"), PrimSafety::KernelWellKnown, d256(0x820f1ab295bdc151u64, 0x9d9ff6814ad27eeeu64, 0x555140a325d15a2cu64, 0x596372f59420dd0fu64)),
        WellKnown::NatZero => pin_row(b"wk.Nat.zero", kname2(b"Nat", b"zero"), PrimSafety::KernelWellKnown, d256(0xd0c172c02f9a6286u64, 0xeb6819a3db2dacdcu64, 0x9fa418f33cc7833cu64, 0xe498994382e13737u64)),
        WellKnown::NatSucc => pin_row(b"wk.Nat.succ", kname2(b"Nat", b"succ"), PrimSafety::KernelWellKnown, d256(0x711972993d023a4fu64, 0x873845f016007714u64, 0x1f5e9c6d23512705u64, 0x6b0fb9f542f75990u64)),
        WellKnown::NatRec => pin_row(b"wk.Nat.rec", kname2(b"Nat", b"rec"), PrimSafety::KernelWellKnown, d256(0x7626531779144f69u64, 0xe7212812814eebbbu64, 0x69ec397c53302641u64, 0xebc194fce8181fe6u64)),
        WellKnown::NatAdd => pin_row(b"wk.Nat.add", kname2(b"Nat", b"add"), PrimSafety::KernelWellKnown, d256(0x6aa80c960c7f459cu64, 0x0148440ef500145eu64, 0xbd8eb842c8fcfb8du64, 0x5b5fd3fc2bd93a53u64)),
        WellKnown::NatSub => pin_row(b"wk.Nat.sub", kname2(b"Nat", b"sub"), PrimSafety::KernelWellKnown, d256(0x32f342cc659f92c0u64, 0x6d8e8762ef37090du64, 0x0af780c929cdfcd0u64, 0xd2837e564d39a41fu64)),
        WellKnown::NatMul => pin_row(b"wk.Nat.mul", kname2(b"Nat", b"mul"), PrimSafety::KernelWellKnown, d256(0x00031aeeba478610u64, 0x901811894cd72290u64, 0x4121b1f6a1b1049fu64, 0x5aefa7c796ef2f0cu64)),
        WellKnown::NatDiv => pin_row(b"wk.Nat.div", kname2(b"Nat", b"div"), PrimSafety::KernelWellKnown, d256(0xb65cf8c599b83e69u64, 0x1a6267ff055a0080u64, 0xf561c3e7ea1cf6c4u64, 0xa1391a90c1586edcu64)),
        WellKnown::NatMod => pin_row(b"wk.Nat.mod", kname2(b"Nat", b"mod"), PrimSafety::KernelWellKnown, d256(0xb657c57513202ed9u64, 0xa1b281faf42fd594u64, 0x16cbac91fd6b7755u64, 0xc3dfd6d304c9b9e7u64)),
        WellKnown::NatPow => pin_row(b"wk.Nat.pow", kname2(b"Nat", b"pow"), PrimSafety::KernelWellKnown, d256(0x1bf963eb51bcbd98u64, 0xe55250faa045aa14u64, 0x2c7bd0c8ad9c852eu64, 0xf7ace52b3e86765fu64)),
        WellKnown::NatGcd => pin_row(b"wk.Nat.gcd", kname2(b"Nat", b"gcd"), PrimSafety::KernelWellKnown, d256(0x91cb6f25e69e0f86u64, 0x321a7ace69e642ecu64, 0x4db63cee37ed5c2eu64, 0xd8673d58514ab13fu64)),
        WellKnown::NatBeq => pin_row(b"wk.Nat.beq", kname2(b"Nat", b"beq"), PrimSafety::KernelWellKnown, d256(0x284ef77664ab4e7du64, 0x4a35cc0245f55581u64, 0xf121f81685cbad74u64, 0x7ea4bc5332ff48b2u64)),
        WellKnown::NatBle => pin_row(b"wk.Nat.ble", kname2(b"Nat", b"ble"), PrimSafety::KernelWellKnown, d256(0xd8fec8e0d1943da0u64, 0xfbef84a3e306a3a2u64, 0xa1e536bd8212f1e1u64, 0x5a563f0207362b24u64)),
        WellKnown::NatLand => pin_row(b"wk.Nat.land", kname2(b"Nat", b"land"), PrimSafety::KernelWellKnown, d256(0xcba465a6f68d7a13u64, 0x8f85655a00b3fcf9u64, 0xce4068bceb347ce0u64, 0x3798a8a4f5dbdf18u64)),
        WellKnown::NatLor => pin_row(b"wk.Nat.lor", kname2(b"Nat", b"lor"), PrimSafety::KernelWellKnown, d256(0xaebb0e5320618e66u64, 0x915bd99119f306f9u64, 0xbe14bec3aadcc086u64, 0x1f7534e7f25bf38eu64)),
        WellKnown::NatXor => pin_row(b"wk.Nat.xor", kname2(b"Nat", b"xor"), PrimSafety::KernelWellKnown, d256(0xd75eddf70fd294e7u64, 0x340b448575a36d55u64, 0xf6c8e98fe7756ad0u64, 0xd6f364f81eebbb5du64)),
        WellKnown::NatShiftLeft => pin_row(b"wk.Nat.shiftLeft", kname2(b"Nat", b"shiftLeft"), PrimSafety::KernelWellKnown, d256(0xc8576accea6bea1cu64, 0x554db9036e1d6ebcu64, 0xdb6dc01c03a0806bu64, 0xb9b3ce2a21e6bce9u64)),
        WellKnown::NatShiftRight => pin_row(b"wk.Nat.shiftRight", kname2(b"Nat", b"shiftRight"), PrimSafety::KernelWellKnown, d256(0x7d3718351b63b7e8u64, 0xab3d7e6b74589ba4u64, 0xabcb2bc222d728fau64, 0x39e9ffb7b2cdfa96u64)),
        WellKnown::Bool => pin_row(b"wk.Bool", kname1(b"Bool"), PrimSafety::KernelWellKnown, d256(0x9be318e412b1b215u64, 0xaa0a025e8a137eebu64, 0x3c0079c4b639ef99u64, 0x36c77fdea1d96c34u64)),
        WellKnown::BoolTrue => pin_row(b"wk.Bool.true", kname2(b"Bool", b"true"), PrimSafety::KernelWellKnown, d256(0x88b53fa2fc720750u64, 0x5d1c8ce44aa6b800u64, 0x3e40ae4b3c470f50u64, 0x57ef12460a384410u64)),
        WellKnown::BoolFalse => pin_row(b"wk.Bool.false", kname2(b"Bool", b"false"), PrimSafety::KernelWellKnown, d256(0x75618ffcf486bb8cu64, 0x457152e476d95c27u64, 0x1bc588210c97e18du64, 0x07dbc73fd0e7b47du64)),
        WellKnown::String => pin_row(b"wk.String", kname1(b"String"), PrimSafety::KernelWellKnown, d256(0x3e3797b3d52b91aau64, 0x08819b7834216d06u64, 0x86b2c70b3593bcddu64, 0xa17de854c7e05c37u64)),
        WellKnown::StringOfList => pin_row(b"wk.String.ofList", kname2(b"String", b"ofList"), PrimSafety::KernelWellKnown, d256(0xbbd8b4f3231e2292u64, 0x330472533975baa8u64, 0x94b2146c1de6edeau64, 0x8c7a9fca3b81fc9du64)),
        WellKnown::StringMk => pin_row(b"wk.String.mk", kname2(b"String", b"mk"), PrimSafety::KernelWellKnown, d256(0x80125d2dbf28956fu64, 0x3d237a6a03031110u64, 0xb60c5d023b62b3eau64, 0x2bf92d261de47669u64)),
        WellKnown::Char => pin_row(b"wk.Char", kname1(b"Char"), PrimSafety::KernelWellKnown, d256(0xd7ec125c6a212605u64, 0x7b93d75a00ac1596u64, 0x6faa95f8ed70ead9u64, 0xab132592d5249be9u64)),
        WellKnown::CharOfNat => pin_row(b"wk.Char.ofNat", kname2(b"Char", b"ofNat"), PrimSafety::KernelWellKnown, d256(0x7e103a81540b1c5eu64, 0xc77b00120aa9b47eu64, 0x1a0410ca7331464du64, 0x45c1d14f6226298au64)),
        WellKnown::List => pin_row(b"wk.List", kname1(b"List"), PrimSafety::KernelWellKnown, d256(0xf0d4cd968eff2314u64, 0x8dc7d8e77f6a2067u64, 0x3fb7e9b5300c44b1u64, 0x1babdebd99a0c172u64)),
        WellKnown::ListNil => pin_row(b"wk.List.nil", kname2(b"List", b"nil"), PrimSafety::KernelWellKnown, d256(0xd9fa992570770f37u64, 0xfbd9f6bb4e0f4aaeu64, 0xc8407c4a8b788213u64, 0x764e5b9c5bce7e64u64)),
        WellKnown::ListCons => pin_row(b"wk.List.cons", kname2(b"List", b"cons"), PrimSafety::KernelWellKnown, d256(0x352963cc2e79c50au64, 0x272de8d685f36d78u64, 0x9b5402a94b3c2050u64, 0x799ad56c4debceecu64)),
        WellKnown::Eq => pin_row(b"wk.Eq", kname1(b"Eq"), PrimSafety::KernelWellKnown, d256(0x344714dfc20df378u64, 0xc31d3369b7b1ef7cu64, 0x2e75bd0d5ce74bf2u64, 0xfc3faa30b7d11bdbu64)),
        WellKnown::EqRefl => pin_row(b"wk.Eq.refl", kname2(b"Eq", b"refl"), PrimSafety::KernelWellKnown, d256(0xaa708fcc0fe3b469u64, 0x2a90486d92d9a4dcu64, 0xa56578e0c92a0be1u64, 0x8a37cfa6635b8b83u64)),
        WellKnown::EqRec => pin_row(b"wk.Eq.rec", kname2(b"Eq", b"rec"), PrimSafety::KernelWellKnown, d256(0x3ccdb0328d79f45cu64, 0x74f43b9394d14526u64, 0x72b322ff7c1d28deu64, 0x6ced8fb6371f5e64u64)),
        WellKnown::Quot => pin_row(b"wk.Quot", kname1(b"Quot"), PrimSafety::KernelWellKnown, d256(0xb28c50d793f9203bu64, 0x1e8489ca1838a9afu64, 0x4827f79be00df3adu64, 0x42fc0dc524755b50u64)),
        WellKnown::QuotMk => pin_row(b"wk.Quot.mk", kname2(b"Quot", b"mk"), PrimSafety::KernelWellKnown, d256(0x2494c6130b726629u64, 0xcfb79cffe8bc9759u64, 0xdaac395fa328a543u64, 0xf6a7f98b759e1677u64)),
        WellKnown::QuotLift => pin_row(b"wk.Quot.lift", kname2(b"Quot", b"lift"), PrimSafety::KernelWellKnown, d256(0x37cadb39b2270e9cu64, 0xa74849406c3ee29fu64, 0xba107fa326d4c905u64, 0xf1412617fe99d97cu64)),
        WellKnown::QuotInd => pin_row(b"wk.Quot.ind", kname2(b"Quot", b"ind"), PrimSafety::KernelWellKnown, d256(0xe23437a77c564f3du64, 0x13cc1f947dc91112u64, 0x6bfc6c876eca4f5bu64, 0xf947a731e74c142bu64)),
        WellKnown::QuotSound => pin_row(b"wk.Quot.sound", kname2(b"Quot", b"sound"), PrimSafety::KernelWellKnown, d256(0x1a901dedb6210840u64, 0x31efe786ef1831cdu64, 0x36bc1cd904b2a7dfu64, 0xd87a397bc24b5289u64)),
        WellKnown::Propext => pin_row(b"wk.propext", kname1(b"propext"), PrimSafety::KernelWellKnown, d256(0x5401bd4be1630041u64, 0xc549663e86e28a38u64, 0x9b462a7bfb77694fu64, 0xdb1a59842e69f155u64)),
        WellKnown::True => pin_row(b"wk.True", kname1(b"True"), PrimSafety::KernelWellKnown, d256(0x8a0847ba6c172914u64, 0x69ee9372bb10192au64, 0xac87f77c17ba4847u64, 0x6a6d431833c69c6au64)),
        WellKnown::TrueIntro => pin_row(b"wk.True.intro", kname2(b"True", b"intro"), PrimSafety::KernelWellKnown, d256(0x15d3be13b0e4b2d7u64, 0x8e79558ca26efa11u64, 0xfb792dfc47c629d4u64, 0xd33ed512b4c7ec4bu64)),
        WellKnown::False => pin_row(b"wk.False", kname1(b"False"), PrimSafety::KernelWellKnown, d256(0x486c1f08f558e2b9u64, 0x5eb2de8d2be0a651u64, 0x53ec3dbd1397fc95u64, 0xc336eeec87150703u64)),
        WellKnown::UInt8 => pin_row(b"wk.UInt8", kname1(b"UInt8"), PrimSafety::KernelWellKnown, d256(0xa19e68fcac786c2fu64, 0x56f957bba7a2f452u64, 0x8d14e24bc9bf12e4u64, 0x23ac94c8621a26a2u64)),
        WellKnown::UInt16 => pin_row(b"wk.UInt16", kname1(b"UInt16"), PrimSafety::KernelWellKnown, d256(0x4d9fe08b9ec011b0u64, 0xe1a9113287d36441u64, 0x241cbf6ebb06516au64, 0x0f6fe20750343740u64)),
        WellKnown::UInt32 => pin_row(b"wk.UInt32", kname1(b"UInt32"), PrimSafety::KernelWellKnown, d256(0xd03b663b7774981bu64, 0xc1d24e867545d120u64, 0x369a44b0ddaea75fu64, 0x8538b656e01977c6u64)),
        WellKnown::UInt64 => pin_row(b"wk.UInt64", kname1(b"UInt64"), PrimSafety::KernelWellKnown, d256(0x04cefa4c251ca324u64, 0xfa0f90fb4d1b9106u64, 0x66d27e42941c1aa4u64, 0x35ed84e6e1863027u64)),
        WellKnown::BitVec => pin_row(b"wk.BitVec", kname1(b"BitVec"), PrimSafety::KernelWellKnown, d256(0x0575f053841aad50u64, 0x10c0c3791ba30725u64, 0x674c914537634752u64, 0xf6c84955cff75499u64)),
        WellKnown::Int => pin_row(b"wk.Int", kname1(b"Int"), PrimSafety::KernelWellKnown, d256(0x63edcfd06a8943a9u64, 0xe9e6c771b1d0d3eau64, 0x67e7fb6239402306u64, 0x705f61a1b9a8ff54u64)),
        WellKnown::IntOfNat => pin_row(b"wk.Int.ofNat", kname2(b"Int", b"ofNat"), PrimSafety::KernelWellKnown, d256(0x6f313dc26f0ff07fu64, 0x09000411e11e306fu64, 0x4cd2d76aa6961b59u64, 0xc1731c344c93d0f3u64)),
        WellKnown::IntNegSucc => pin_row(b"wk.Int.negSucc", kname2(b"Int", b"negSucc"), PrimSafety::KernelWellKnown, d256(0x3fd84079de468af3u64, 0x362e7c10a8fbe7ceu64, 0x2688db506b0894e1u64, 0x47ee92d037ff50fau64)),
        WellKnown::IntTdiv => pin_row(b"wk.Int.tdiv", kname2(b"Int", b"tdiv"), PrimSafety::KernelWellKnown, d256(0x7b15d99ec4c087b5u64, 0x178e43fbc25415d2u64, 0x9acb59724c72bed7u64, 0x79678545e10a0d2bu64)),
        WellKnown::IntTmod => pin_row(b"wk.Int.tmod", kname2(b"Int", b"tmod"), PrimSafety::KernelWellKnown, d256(0x9f62d4134d81c76au64, 0x8220a770d2acffc0u64, 0xf992454a00745953u64, 0xd63f7fcd198e8affu64)),
        WellKnown::IntEdiv => pin_row(b"wk.Int.ediv", kname2(b"Int", b"ediv"), PrimSafety::KernelWellKnown, d256(0x1f6f24fff060a302u64, 0xcc65c52b4c19306bu64, 0x5934cca3994d3e4du64, 0xb5fb60aee295616eu64)),
        WellKnown::IntEmod => pin_row(b"wk.Int.emod", kname2(b"Int", b"emod"), PrimSafety::KernelWellKnown, d256(0x6fc244cf225e2b19u64, 0xd024a8d840df2654u64, 0xe9d5c9a2f1edfb23u64, 0xc638fcbacef0c145u64)),
    }
}

/// Closed enumeration of all `340` `#[prim("..")]` keys in Tactile.
#[derive(Copy)] pub enum PrimKey {
    // 1. Primitive, ghost universe/spec, and linear ghost permission token types (23):
    TyU8, TyU16, TyU32, TyU64, TyUsize,
    TyI8, TyI16, TyI32, TyI64, TyIsize,
    TyBool, TyChar, TyStr, TyUnit, TyNever,
    TyProp, TyProof, TyNat, TyInt, TySeq,
    TokCell, TokCells, TokBytes,

    // 2. Checked binary arithmetic & shifts (`7` ops x `10` integer types = 70):
    U8AddChk, U8SubChk, U8MulChk, U8DivChk, U8RemChk, U8ShlChk, U8ShrChk,
    U16AddChk, U16SubChk, U16MulChk, U16DivChk, U16RemChk, U16ShlChk, U16ShrChk,
    U32AddChk, U32SubChk, U32MulChk, U32DivChk, U32RemChk, U32ShlChk, U32ShrChk,
    U64AddChk, U64SubChk, U64MulChk, U64DivChk, U64RemChk, U64ShlChk, U64ShrChk,
    UsizeAddChk, UsizeSubChk, UsizeMulChk, UsizeDivChk, UsizeRemChk, UsizeShlChk, UsizeShrChk,
    I8AddChk, I8SubChk, I8MulChk, I8DivChk, I8RemChk, I8ShlChk, I8ShrChk,
    I16AddChk, I16SubChk, I16MulChk, I16DivChk, I16RemChk, I16ShlChk, I16ShrChk,
    I32AddChk, I32SubChk, I32MulChk, I32DivChk, I32RemChk, I32ShlChk, I32ShrChk,
    I64AddChk, I64SubChk, I64MulChk, I64DivChk, I64RemChk, I64ShlChk, I64ShrChk,
    IsizeAddChk, IsizeSubChk, IsizeMulChk, IsizeDivChk, IsizeRemChk, IsizeShlChk, IsizeShrChk,

    // 3. Checked signed unary negation (`5`):
    I8NegChk, I16NegChk, I32NegChk, I64NegChk, IsizeNegChk,

    // 4. Explicit wrapping arithmetic & shifts (`8` ops x `10` integer types = 80):
    U8WrappingAdd, U8WrappingSub, U8WrappingMul, U8WrappingDiv, U8WrappingRem, U8WrappingShl, U8WrappingShr, U8WrappingNeg,
    U16WrappingAdd, U16WrappingSub, U16WrappingMul, U16WrappingDiv, U16WrappingRem, U16WrappingShl, U16WrappingShr, U16WrappingNeg,
    U32WrappingAdd, U32WrappingSub, U32WrappingMul, U32WrappingDiv, U32WrappingRem, U32WrappingShl, U32WrappingShr, U32WrappingNeg,
    U64WrappingAdd, U64WrappingSub, U64WrappingMul, U64WrappingDiv, U64WrappingRem, U64WrappingShl, U64WrappingShr, U64WrappingNeg,
    UsizeWrappingAdd, UsizeWrappingSub, UsizeWrappingMul, UsizeWrappingDiv, UsizeWrappingRem, UsizeWrappingShl, UsizeWrappingShr, UsizeWrappingNeg,
    I8WrappingAdd, I8WrappingSub, I8WrappingMul, I8WrappingDiv, I8WrappingRem, I8WrappingShl, I8WrappingShr, I8WrappingNeg,
    I16WrappingAdd, I16WrappingSub, I16WrappingMul, I16WrappingDiv, I16WrappingRem, I16WrappingShl, I16WrappingShr, I16WrappingNeg,
    I32WrappingAdd, I32WrappingSub, I32WrappingMul, I32WrappingDiv, I32WrappingRem, I32WrappingShl, I32WrappingShr, I32WrappingNeg,
    I64WrappingAdd, I64WrappingSub, I64WrappingMul, I64WrappingDiv, I64WrappingRem, I64WrappingShl, I64WrappingShr, I64WrappingNeg,
    IsizeWrappingAdd, IsizeWrappingSub, IsizeWrappingMul, IsizeWrappingDiv, IsizeWrappingRem, IsizeWrappingShl, IsizeWrappingShr, IsizeWrappingNeg,

    // 5. Total bitwise & logical operations (`4` ops x `10` int types + `4` bool = 44):
    U8BitAnd, U8BitOr, U8BitXor, U8BitNot,
    U16BitAnd, U16BitOr, U16BitXor, U16BitNot,
    U32BitAnd, U32BitOr, U32BitXor, U32BitNot,
    U64BitAnd, U64BitOr, U64BitXor, U64BitNot,
    UsizeBitAnd, UsizeBitOr, UsizeBitXor, UsizeBitNot,
    I8BitAnd, I8BitOr, I8BitXor, I8BitNot,
    I16BitAnd, I16BitOr, I16BitXor, I16BitNot,
    I32BitAnd, I32BitOr, I32BitXor, I32BitNot,
    I64BitAnd, I64BitOr, I64BitXor, I64BitNot,
    IsizeBitAnd, IsizeBitOr, IsizeBitXor, IsizeBitNot,
    BoolNot, BoolBitAnd, BoolBitOr, BoolBitXor,

    // 6. Total comparisons (`eq`, `ne`, `lt`, `le` x `12` scalar types = 48):
    U8Eq, U8Ne, U8Lt, U8Le,
    U16Eq, U16Ne, U16Lt, U16Le,
    U32Eq, U32Ne, U32Lt, U32Le,
    U64Eq, U64Ne, U64Lt, U64Le,
    UsizeEq, UsizeNe, UsizeLt, UsizeLe,
    I8Eq, I8Ne, I8Lt, I8Le,
    I16Eq, I16Ne, I16Lt, I16Le,
    I32Eq, I32Ne, I32Lt, I32Le,
    I64Eq, I64Ne, I64Lt, I64Le,
    IsizeEq, IsizeNe, IsizeLt, IsizeLe,
    BoolEq, BoolNe, BoolLt, BoolLe,
    CharEq, CharNe, CharLt, CharLe,

    // 7. Conversions: lossless `widen` (11), checked `narrow` (11), explicit `truncate` (10), sign casts (10) = 42:
    U8Widen, U16Widen, U32Widen, U64Widen, UsizeWiden,
    I8Widen, I16Widen, I32Widen, I64Widen, IsizeWiden, CharWiden,
    U8Narrow, U16Narrow, U32Narrow, U64Narrow, UsizeNarrow,
    I8Narrow, I16Narrow, I32Narrow, I64Narrow, IsizeNarrow, CharNarrow,
    U8Truncate, U16Truncate, U32Truncate, U64Truncate, UsizeTruncate,
    I8Truncate, I16Truncate, I32Truncate, I64Truncate, IsizeTruncate,
    U8CastSigned, U16CastSigned, U32CastSigned, U64CastSigned, UsizeCastSigned,
    I8CastUnsigned, I16CastUnsigned, I32CastUnsigned, I64CastUnsigned, IsizeCastUnsigned,

    // 8. Slice, `str`, fixed-array, raw-pointer, linear-token, and control primitives (28):
    SliceLen, SliceIndexChk, SliceUpdateChk, SliceSubSliceChk,
    SliceGetUnchecked, SliceUpdateUnchecked, SliceSubSliceUnchecked,
    StrLen, StrAsBytes, StrSubSliceChk,
    ArrayLen, ArrayIndexChk, ArrayUpdateChk, ArraySplat,
    PtrLoad, PtrStore, PtrAdd, PtrAddr,
    TokCellsSplit, TokCellsJoin, TokBytesSplit, TokBytesJoin, TokTake, TokPut, TokFreeze, TokThaw, TokSliceOf,
    Select, Trap, Unreachable,
}

/// Closed master mapping from every `PrimKey` to its `#[prim("..")]` spelling, structured
/// Lean 4.35.0 / `Pcb` kernel constant name, operational safety class, and definition hash.
pub open(pub) fn prim_entry(k: &PrimKey) -> (e: PinEntry)
    ensures 1u8 <= e.kernel_name.len && e.kernel_name.len <= 3u8
    ensures digest256_is_nonzero(&e.def_hash)
{
    match k {
        PrimKey::TyU8 => pin_row(b"u8", kname1(b"UInt8"), PrimSafety::TypeDecl, d256(0xa19e68fcac786c2fu64, 0x56f957bba7a2f452u64, 0x8d14e24bc9bf12e4u64, 0x23ac94c8621a26a2u64)),
        PrimKey::TyU16 => pin_row(b"u16", kname1(b"UInt16"), PrimSafety::TypeDecl, d256(0x4d9fe08b9ec011b0u64, 0xe1a9113287d36441u64, 0x241cbf6ebb06516au64, 0x0f6fe20750343740u64)),
        PrimKey::TyU32 => pin_row(b"u32", kname1(b"UInt32"), PrimSafety::TypeDecl, d256(0xd03b663b7774981bu64, 0xc1d24e867545d120u64, 0x369a44b0ddaea75fu64, 0x8538b656e01977c6u64)),
        PrimKey::TyU64 => pin_row(b"u64", kname1(b"UInt64"), PrimSafety::TypeDecl, d256(0x04cefa4c251ca324u64, 0xfa0f90fb4d1b9106u64, 0x66d27e42941c1aa4u64, 0x35ed84e6e1863027u64)),
        PrimKey::TyUsize => pin_row(b"usize", kname1(b"USize"), PrimSafety::TypeDecl, d256(0xfd7e696d79c4fccbu64, 0xf34cbc24060ac551u64, 0x604341bf6039f0bdu64, 0x16b7ad8db4f56a35u64)),
        PrimKey::TyI8 => pin_row(b"i8", kname1(b"Int8"), PrimSafety::TypeDecl, d256(0xd8d9528a7e9191e9u64, 0xe06af3a643041019u64, 0xd7613d603a158b04u64, 0xec90bc53438f8b19u64)),
        PrimKey::TyI16 => pin_row(b"i16", kname1(b"Int16"), PrimSafety::TypeDecl, d256(0xa23f3a6ced30adfeu64, 0x368699fd70f10ef8u64, 0xeafaa853207173bcu64, 0x2d2094505518263au64)),
        PrimKey::TyI32 => pin_row(b"i32", kname1(b"Int32"), PrimSafety::TypeDecl, d256(0x04d992c532c3aea1u64, 0xb6beb937a3374ff9u64, 0xd7784edeae337760u64, 0x53399a957120ac5au64)),
        PrimKey::TyI64 => pin_row(b"i64", kname1(b"Int64"), PrimSafety::TypeDecl, d256(0x95cfcae220fee2c4u64, 0xdba23a8fc7352306u64, 0xe514aaf2eab53a9eu64, 0x7d54aba72a311051u64)),
        PrimKey::TyIsize => pin_row(b"isize", kname1(b"ISize"), PrimSafety::TypeDecl, d256(0x9d48b13c4d63ac82u64, 0x4de7aba71ed93326u64, 0x8dd37374cbe25c3bu64, 0x2400d5d7e069b378u64)),
        PrimKey::TyBool => pin_row(b"bool", kname1(b"Bool"), PrimSafety::TypeDecl, d256(0x9be318e412b1b215u64, 0xaa0a025e8a137eebu64, 0x3c0079c4b639ef99u64, 0x36c77fdea1d96c34u64)),
        PrimKey::TyChar => pin_row(b"char", kname1(b"Char"), PrimSafety::TypeDecl, d256(0xd7ec125c6a212605u64, 0x7b93d75a00ac1596u64, 0x6faa95f8ed70ead9u64, 0xab132592d5249be9u64)),
        PrimKey::TyStr => pin_row(b"str", kname1(b"String"), PrimSafety::TypeDecl, d256(0x3e3797b3d52b91aau64, 0x08819b7834216d06u64, 0x86b2c70b3593bcddu64, 0xa17de854c7e05c37u64)),
        PrimKey::TyUnit => pin_row(b"unit", kname1(b"Unit"), PrimSafety::TypeDecl, d256(0x76d33bf0feaf45c0u64, 0x8156f03f85b9eab9u64, 0xeca16e03521e9f0bu64, 0x933687d297c691e8u64)),
        PrimKey::TyNever => pin_row(b"never", kname1(b"Empty"), PrimSafety::TypeDecl, d256(0x922b3145639dfc51u64, 0x67ca28af686050b6u64, 0x01003afd6bbcf24au64, 0xf48cd102cdfb7b3eu64)),
        PrimKey::TyProp => pin_row(b"prop", kname1(b"Prop"), PrimSafety::TypeDecl, d256(0x20abbdcd726718c1u64, 0x4b9cb61561ca597fu64, 0xecc8c3ab03a2147du64, 0x1329ee54a204953au64)),
        PrimKey::TyProof => pin_row(b"proof", kname1(b"Proof"), PrimSafety::TypeDecl, d256(0x4c0953617111a818u64, 0x05704f61860fd11du64, 0xf11243a6c52a9eb9u64, 0x636ec9ac4aa5cbe7u64)),
        PrimKey::TyNat => pin_row(b"nat", kname1(b"Nat"), PrimSafety::TypeDecl, d256(0x820f1ab295bdc151u64, 0x9d9ff6814ad27eeeu64, 0x555140a325d15a2cu64, 0x596372f59420dd0fu64)),
        PrimKey::TyInt => pin_row(b"int", kname1(b"Int"), PrimSafety::TypeDecl, d256(0x63edcfd06a8943a9u64, 0xe9e6c771b1d0d3eau64, 0x67e7fb6239402306u64, 0x705f61a1b9a8ff54u64)),
        PrimKey::TySeq => pin_row(b"seq", kname1(b"List"), PrimSafety::TypeDecl, d256(0xf0d4cd968eff2314u64, 0x8dc7d8e77f6a2067u64, 0x3fb7e9b5300c44b1u64, 0x1babdebd99a0c172u64)),
        PrimKey::TokCell => pin_row(b"tok.cell", kname3(b"Pcb", b"Tok", b"Cells"), PrimSafety::TypeDecl, d256(0xb2cbb099113fe444u64, 0xc71dd44fa3bcb267u64, 0x0a40e43ddd984cc3u64, 0x7fb3cf87244068edu64)),
        PrimKey::TokCells => pin_row(b"tok.cells", kname3(b"Pcb", b"Tok", b"Cells"), PrimSafety::TypeDecl, d256(0xb2cbb099113fe444u64, 0xc71dd44fa3bcb267u64, 0x0a40e43ddd984cc3u64, 0x7fb3cf87244068edu64)),
        PrimKey::TokBytes => pin_row(b"tok.bytes", kname3(b"Pcb", b"Tok", b"Bytes"), PrimSafety::TypeDecl, d256(0xaccdf09ac7437511u64, 0xac38738ba7fbd77bu64, 0x9cca1144a2d27e9du64, 0xfeaa0d450bae131du64)),
        PrimKey::U8AddChk => pin_row(b"u8.add_chk", kname2(b"UInt8", b"add"), PrimSafety::Checked, d256(0xcd29a5730ffd5a3fu64, 0xd6825d8e82fe897du64, 0xc1a0252640a5820au64, 0x7eac56c12486c499u64)),
        PrimKey::U8SubChk => pin_row(b"u8.sub_chk", kname2(b"UInt8", b"sub"), PrimSafety::Checked, d256(0xcc3a3be470304fceu64, 0x8d135de1bf6e310bu64, 0x31b883aab957ae9eu64, 0x0b26768240d6c238u64)),
        PrimKey::U8MulChk => pin_row(b"u8.mul_chk", kname2(b"UInt8", b"mul"), PrimSafety::Checked, d256(0xf06adaf277f2b37du64, 0xc2e8184eedefa0a1u64, 0x2edc9fc5a6c10731u64, 0x93124c4944057e32u64)),
        PrimKey::U8DivChk => pin_row(b"u8.div_chk", kname2(b"UInt8", b"div"), PrimSafety::Checked, d256(0xa41f913ffea45d52u64, 0x58b1e621c7248b81u64, 0xdb0885690f404cd7u64, 0xd7b30ced4ec9d940u64)),
        PrimKey::U8RemChk => pin_row(b"u8.rem_chk", kname2(b"UInt8", b"mod"), PrimSafety::Checked, d256(0xb8dc7c6b895ed8f4u64, 0xfbde875d20c8881cu64, 0x74b9e666be57703cu64, 0xeedab7b72744b29au64)),
        PrimKey::U8ShlChk => pin_row(b"u8.shl_chk", kname2(b"UInt8", b"shiftLeft"), PrimSafety::Checked, d256(0x9c521a894c5cbf3du64, 0x4e2c8fad3f1c56d1u64, 0x13650061138acdf2u64, 0x545db3ec7adf9b41u64)),
        PrimKey::U8ShrChk => pin_row(b"u8.shr_chk", kname2(b"UInt8", b"shiftRight"), PrimSafety::Checked, d256(0xe0fd435f61ec5f99u64, 0x99fa4ce046b2b9bfu64, 0x7e65149fcf7d2f1cu64, 0x0102e3003fd7943au64)),
        PrimKey::U16AddChk => pin_row(b"u16.add_chk", kname2(b"UInt16", b"add"), PrimSafety::Checked, d256(0x1ef68c2e186bb01bu64, 0x33b5b4914ae6153fu64, 0x93330a4588c715e2u64, 0xeecdb88973a2a8b5u64)),
        PrimKey::U16SubChk => pin_row(b"u16.sub_chk", kname2(b"UInt16", b"sub"), PrimSafety::Checked, d256(0x8fec29867df6087cu64, 0xc06dde0a0831df58u64, 0x242a2ea47f8b5870u64, 0xe99f05f5b02c01a8u64)),
        PrimKey::U16MulChk => pin_row(b"u16.mul_chk", kname2(b"UInt16", b"mul"), PrimSafety::Checked, d256(0xc5754df0b2ae6d02u64, 0x6a384525f61fcebau64, 0xb72db02a6e4058a7u64, 0x76f347cb2f65c9ffu64)),
        PrimKey::U16DivChk => pin_row(b"u16.div_chk", kname2(b"UInt16", b"div"), PrimSafety::Checked, d256(0x55f5e9356def5a3du64, 0x2c5f3b3660782cd8u64, 0x882e5d71b4ce3e63u64, 0x648ede5ebde76e97u64)),
        PrimKey::U16RemChk => pin_row(b"u16.rem_chk", kname2(b"UInt16", b"mod"), PrimSafety::Checked, d256(0xe64b4f03ad95ac82u64, 0x9e5902d0c98b321fu64, 0xf267d13ad23b11a3u64, 0xc393000deb7d6c7bu64)),
        PrimKey::U16ShlChk => pin_row(b"u16.shl_chk", kname2(b"UInt16", b"shiftLeft"), PrimSafety::Checked, d256(0x28289c2cee761c19u64, 0x69f7744f157c6b88u64, 0xa064f1e7f741a868u64, 0x366a1a75d019e237u64)),
        PrimKey::U16ShrChk => pin_row(b"u16.shr_chk", kname2(b"UInt16", b"shiftRight"), PrimSafety::Checked, d256(0xd418702df46f8a90u64, 0xa782f94dd389b9a5u64, 0xd2c5966f8c6d05cbu64, 0xa42bfae94e2adb5cu64)),
        PrimKey::U32AddChk => pin_row(b"u32.add_chk", kname2(b"UInt32", b"add"), PrimSafety::Checked, d256(0x69c2b927d3400280u64, 0x7086d9eb7c77692cu64, 0xea7454e3c84d4ab6u64, 0x74a7f54058ca54e8u64)),
        PrimKey::U32SubChk => pin_row(b"u32.sub_chk", kname2(b"UInt32", b"sub"), PrimSafety::Checked, d256(0xf024bb82daa9b374u64, 0x370d25bb0bfc7db8u64, 0xd010d4a4e43d3b0du64, 0x7f3184dfa8a3e68du64)),
        PrimKey::U32MulChk => pin_row(b"u32.mul_chk", kname2(b"UInt32", b"mul"), PrimSafety::Checked, d256(0x7e0db64d5437aea2u64, 0xfb4c64ca76106ccdu64, 0xd7e9d5f2422408c6u64, 0x4321e5e0b2d228afu64)),
        PrimKey::U32DivChk => pin_row(b"u32.div_chk", kname2(b"UInt32", b"div"), PrimSafety::Checked, d256(0x559547e02e3d7f6bu64, 0xf86d4c8f8e78ae02u64, 0x5a1961cd845d4bb1u64, 0xde2807c3df65723au64)),
        PrimKey::U32RemChk => pin_row(b"u32.rem_chk", kname2(b"UInt32", b"mod"), PrimSafety::Checked, d256(0xf3e1ee3de755fbdau64, 0x6f784c52c2a96c1eu64, 0xb02bc1a4392f5158u64, 0x4ac43a792c325894u64)),
        PrimKey::U32ShlChk => pin_row(b"u32.shl_chk", kname2(b"UInt32", b"shiftLeft"), PrimSafety::Checked, d256(0x8d6e87dd3e0eff65u64, 0x5f874642e96a925bu64, 0x81d6ffe5b07ea52bu64, 0x95fa4fc3d9268f12u64)),
        PrimKey::U32ShrChk => pin_row(b"u32.shr_chk", kname2(b"UInt32", b"shiftRight"), PrimSafety::Checked, d256(0x571eabca89f5368fu64, 0x0ceaba738ece6470u64, 0xc3817b8590d31a50u64, 0x157a97f3c18c20c8u64)),
        PrimKey::U64AddChk => pin_row(b"u64.add_chk", kname2(b"UInt64", b"add"), PrimSafety::Checked, d256(0x1d0fb22ec8b53474u64, 0x05f804dd8e4ae05au64, 0x1cc5ef8c6a0388beu64, 0x842fff6a5abf8656u64)),
        PrimKey::U64SubChk => pin_row(b"u64.sub_chk", kname2(b"UInt64", b"sub"), PrimSafety::Checked, d256(0x2bdd22609ce00851u64, 0x7d1c76251ea2196fu64, 0xf7a9f4f5ad124effu64, 0xddb75470bfc61a17u64)),
        PrimKey::U64MulChk => pin_row(b"u64.mul_chk", kname2(b"UInt64", b"mul"), PrimSafety::Checked, d256(0x9d3b8c7ed32b2badu64, 0x39d9284e9fd06aceu64, 0x77a959df9e75a113u64, 0x204b473e540b6cb1u64)),
        PrimKey::U64DivChk => pin_row(b"u64.div_chk", kname2(b"UInt64", b"div"), PrimSafety::Checked, d256(0x065e19c146c2e7ccu64, 0xc157706ca9745fa6u64, 0xb22edb51fd15e398u64, 0xfd6e6d9082855be4u64)),
        PrimKey::U64RemChk => pin_row(b"u64.rem_chk", kname2(b"UInt64", b"mod"), PrimSafety::Checked, d256(0xb900cf4ac48c619fu64, 0xfda1cc335901bdb3u64, 0x05db780be21ed1edu64, 0xcd3f7370dea7e7b3u64)),
        PrimKey::U64ShlChk => pin_row(b"u64.shl_chk", kname2(b"UInt64", b"shiftLeft"), PrimSafety::Checked, d256(0x61f8056a79460f0fu64, 0xa051ec467e377ceau64, 0xa4a0ac95e2e493d4u64, 0x9e1c0c968a49482fu64)),
        PrimKey::U64ShrChk => pin_row(b"u64.shr_chk", kname2(b"UInt64", b"shiftRight"), PrimSafety::Checked, d256(0x003f52939e57cbe2u64, 0x0ff7244b59350618u64, 0x9099266dad77d675u64, 0x8c97e365bca3acd6u64)),
        PrimKey::UsizeAddChk => pin_row(b"usize.add_chk", kname2(b"USize", b"add"), PrimSafety::Checked, d256(0x627e29fa0fc1a7cfu64, 0xc335d8ee9fdef7c6u64, 0x8627d46b8f397fecu64, 0x5006fb1c9bf7c0feu64)),
        PrimKey::UsizeSubChk => pin_row(b"usize.sub_chk", kname2(b"USize", b"sub"), PrimSafety::Checked, d256(0x8f2a9a5e9779d13cu64, 0x7584844c1299942au64, 0x725196f90d0e85f3u64, 0x104f94fbb641d67cu64)),
        PrimKey::UsizeMulChk => pin_row(b"usize.mul_chk", kname2(b"USize", b"mul"), PrimSafety::Checked, d256(0x92493d68031da474u64, 0x9f2c964c92f50c44u64, 0x93e457018cc9cd2eu64, 0xdb42edfd7864813bu64)),
        PrimKey::UsizeDivChk => pin_row(b"usize.div_chk", kname2(b"USize", b"div"), PrimSafety::Checked, d256(0x8c566a74b26113ddu64, 0x6658b7e1dc951977u64, 0xf3f24364ddd65cf4u64, 0xbe02058011c905a9u64)),
        PrimKey::UsizeRemChk => pin_row(b"usize.rem_chk", kname2(b"USize", b"mod"), PrimSafety::Checked, d256(0x606810def27a45a4u64, 0x54377f329f6f278bu64, 0x64b6b23078dc70aeu64, 0x40e2d10610f4cfb8u64)),
        PrimKey::UsizeShlChk => pin_row(b"usize.shl_chk", kname2(b"USize", b"shiftLeft"), PrimSafety::Checked, d256(0x6984c6c3a1259422u64, 0x8e8b40d5def0da76u64, 0x5ecfbd255a2b4e5fu64, 0xf560116e8895a68au64)),
        PrimKey::UsizeShrChk => pin_row(b"usize.shr_chk", kname2(b"USize", b"shiftRight"), PrimSafety::Checked, d256(0xfff0f95e1af65e39u64, 0x3a18d9780b8fea78u64, 0x20c026c4c800baa2u64, 0x8f41875d82e63fb4u64)),
        PrimKey::I8AddChk => pin_row(b"i8.add_chk", kname2(b"Int8", b"add"), PrimSafety::Checked, d256(0xd07c67f0b91b22c6u64, 0xb08952d159285efeu64, 0x9176cd5a35c07e68u64, 0x37cb3f9e31b47a3bu64)),
        PrimKey::I8SubChk => pin_row(b"i8.sub_chk", kname2(b"Int8", b"sub"), PrimSafety::Checked, d256(0x224920a40efd4810u64, 0x4a3ee394efefc97cu64, 0x79c5f7fe513c257cu64, 0x25d9716769135746u64)),
        PrimKey::I8MulChk => pin_row(b"i8.mul_chk", kname2(b"Int8", b"mul"), PrimSafety::Checked, d256(0x363af29f3ee8bb53u64, 0x093f15abaf2b740au64, 0x5c474ffed7c4c94fu64, 0xb7284ed080857a42u64)),
        PrimKey::I8DivChk => pin_row(b"i8.div_chk", kname2(b"Int8", b"div"), PrimSafety::Checked, d256(0xe46b8b5760932648u64, 0x5817781c6d57d29au64, 0xd98a93949334d6bbu64, 0x3af5737e826d0c3eu64)),
        PrimKey::I8RemChk => pin_row(b"i8.rem_chk", kname2(b"Int8", b"mod"), PrimSafety::Checked, d256(0x82ed2d06ac891ad6u64, 0x0aa4b9f27d827fc3u64, 0xb22dba7adc30f0c7u64, 0x2685f7ced2cad5d8u64)),
        PrimKey::I8ShlChk => pin_row(b"i8.shl_chk", kname2(b"Int8", b"shiftLeft"), PrimSafety::Checked, d256(0x34ce7323e6c2d809u64, 0xb9bccf658503dc93u64, 0x963a701809474491u64, 0x1665b1435cbbfe9bu64)),
        PrimKey::I8ShrChk => pin_row(b"i8.shr_chk", kname2(b"Int8", b"shiftRight"), PrimSafety::Checked, d256(0x004a647fe0ded02bu64, 0x30a4b6e5130013d0u64, 0xe8be59bb084ee3d5u64, 0x70ce4c1227b23c7bu64)),
        PrimKey::I16AddChk => pin_row(b"i16.add_chk", kname2(b"Int16", b"add"), PrimSafety::Checked, d256(0xf2f08cd37159f952u64, 0x6c65c831525570a7u64, 0x0d5eeb01130bf34fu64, 0xdad6219142fefcdcu64)),
        PrimKey::I16SubChk => pin_row(b"i16.sub_chk", kname2(b"Int16", b"sub"), PrimSafety::Checked, d256(0x418c3ff9d988b666u64, 0x0882c94317d4d87eu64, 0x2200974e83a07015u64, 0x13dc33e1688aab30u64)),
        PrimKey::I16MulChk => pin_row(b"i16.mul_chk", kname2(b"Int16", b"mul"), PrimSafety::Checked, d256(0x1303a792ce883076u64, 0x2eb87599ab14cb95u64, 0x1a94e41995c6ef47u64, 0x140a854640c6504eu64)),
        PrimKey::I16DivChk => pin_row(b"i16.div_chk", kname2(b"Int16", b"div"), PrimSafety::Checked, d256(0x09ed0edaeb8db270u64, 0x10172e79565aa5c7u64, 0x5ddc8fec6853cc6cu64, 0xe64eca42d9d3986au64)),
        PrimKey::I16RemChk => pin_row(b"i16.rem_chk", kname2(b"Int16", b"mod"), PrimSafety::Checked, d256(0xaa10760b823fbde7u64, 0x25924d23ee3b4efau64, 0x3bcb0f63d439d52du64, 0xc632364b0c21022bu64)),
        PrimKey::I16ShlChk => pin_row(b"i16.shl_chk", kname2(b"Int16", b"shiftLeft"), PrimSafety::Checked, d256(0x0e6a633de1da717bu64, 0x5583fa4d9911be11u64, 0x00dfbf0c6b38a58du64, 0x3e955953dddfd64eu64)),
        PrimKey::I16ShrChk => pin_row(b"i16.shr_chk", kname2(b"Int16", b"shiftRight"), PrimSafety::Checked, d256(0x4fea840af6e7eb73u64, 0x276a824103e257a3u64, 0x3b06d046f6aa64d2u64, 0xaa21bda5f9108b54u64)),
        PrimKey::I32AddChk => pin_row(b"i32.add_chk", kname2(b"Int32", b"add"), PrimSafety::Checked, d256(0x44fe8fe1b96df84du64, 0xd523140a1b02884bu64, 0x5e71e5f3c4ff91b1u64, 0x8e8c4e0b991eb58au64)),
        PrimKey::I32SubChk => pin_row(b"i32.sub_chk", kname2(b"Int32", b"sub"), PrimSafety::Checked, d256(0x8fc68fe65f0ebe7du64, 0x6f68ff1a119ded26u64, 0x2b27e70b575fa041u64, 0xc2d69a283e8169c8u64)),
        PrimKey::I32MulChk => pin_row(b"i32.mul_chk", kname2(b"Int32", b"mul"), PrimSafety::Checked, d256(0x2f6b2f799d7c1957u64, 0xb6366921bf4370aeu64, 0xfc1e1066f3246fb4u64, 0x74f0dfbd7c17ac15u64)),
        PrimKey::I32DivChk => pin_row(b"i32.div_chk", kname2(b"Int32", b"div"), PrimSafety::Checked, d256(0x9f9c6b8317dab68bu64, 0xe18a226f6c82e170u64, 0xda00afa7cd3d1136u64, 0x86df7e1155b67d6fu64)),
        PrimKey::I32RemChk => pin_row(b"i32.rem_chk", kname2(b"Int32", b"mod"), PrimSafety::Checked, d256(0x31671f5aa4a7d46fu64, 0xa356cb971e8255e8u64, 0x439a84c130079397u64, 0x033bfb7d3a548b5cu64)),
        PrimKey::I32ShlChk => pin_row(b"i32.shl_chk", kname2(b"Int32", b"shiftLeft"), PrimSafety::Checked, d256(0xe9c993c9b2136915u64, 0xca698d469a18c20cu64, 0x7aa6c7081444ed00u64, 0x7d774c86c24b510bu64)),
        PrimKey::I32ShrChk => pin_row(b"i32.shr_chk", kname2(b"Int32", b"shiftRight"), PrimSafety::Checked, d256(0x5359780cc765b935u64, 0x29a3a29b9304432au64, 0xab8bfa41b4bedf15u64, 0x43c5d5496a395a5cu64)),
        PrimKey::I64AddChk => pin_row(b"i64.add_chk", kname2(b"Int64", b"add"), PrimSafety::Checked, d256(0x6aa2460c37382413u64, 0xf8154fe7805be7f8u64, 0xa5f9802632cfce80u64, 0x3c40ec09abb5a4d3u64)),
        PrimKey::I64SubChk => pin_row(b"i64.sub_chk", kname2(b"Int64", b"sub"), PrimSafety::Checked, d256(0x18e9d7402c999265u64, 0x289a9a53a5502afeu64, 0x1fee5dd377f7053fu64, 0xbb5c95e557211463u64)),
        PrimKey::I64MulChk => pin_row(b"i64.mul_chk", kname2(b"Int64", b"mul"), PrimSafety::Checked, d256(0x9d0ee87166bd7379u64, 0x8a4002f71dc1412eu64, 0x0e7fe621961e737cu64, 0x793ee754965eeff9u64)),
        PrimKey::I64DivChk => pin_row(b"i64.div_chk", kname2(b"Int64", b"div"), PrimSafety::Checked, d256(0x82ad6b01d3e608d3u64, 0x66b2039a7f45627bu64, 0xf9796d9a155caf1du64, 0xb5be23b46469b953u64)),
        PrimKey::I64RemChk => pin_row(b"i64.rem_chk", kname2(b"Int64", b"mod"), PrimSafety::Checked, d256(0x40350bc1e9c7f70au64, 0xa31f8536d6af7577u64, 0xbec1b09c9fc5b6f9u64, 0x1db1bb7dae1436e6u64)),
        PrimKey::I64ShlChk => pin_row(b"i64.shl_chk", kname2(b"Int64", b"shiftLeft"), PrimSafety::Checked, d256(0x09ea64d7e57ab76bu64, 0x45b85927b819d3d0u64, 0x3aa98b8db99885b2u64, 0x09263d434d183d6du64)),
        PrimKey::I64ShrChk => pin_row(b"i64.shr_chk", kname2(b"Int64", b"shiftRight"), PrimSafety::Checked, d256(0xabb74fe125643e32u64, 0x8d14736cb59652f2u64, 0x195d130e075dc87eu64, 0x779dd2dbde2aa9a5u64)),
        PrimKey::IsizeAddChk => pin_row(b"isize.add_chk", kname2(b"ISize", b"add"), PrimSafety::Checked, d256(0x04d326f69b417681u64, 0xaf0868e046e4cf49u64, 0x67c97fc05db72556u64, 0x24c8cde9c4c78026u64)),
        PrimKey::IsizeSubChk => pin_row(b"isize.sub_chk", kname2(b"ISize", b"sub"), PrimSafety::Checked, d256(0x60b2cc3ac4735bb3u64, 0xc2d5e7d16e95c4e2u64, 0xa689c945e080fcb8u64, 0xfea8035976cc085au64)),
        PrimKey::IsizeMulChk => pin_row(b"isize.mul_chk", kname2(b"ISize", b"mul"), PrimSafety::Checked, d256(0x3121102a43d76bf7u64, 0xdaa06ebe029b7a22u64, 0x34dea6a6014865bau64, 0x4945aecccbe17032u64)),
        PrimKey::IsizeDivChk => pin_row(b"isize.div_chk", kname2(b"ISize", b"div"), PrimSafety::Checked, d256(0x00c5da264d964d33u64, 0xfcef80c2a074da5cu64, 0x92ca3a380497076fu64, 0x788c0df69fde375au64)),
        PrimKey::IsizeRemChk => pin_row(b"isize.rem_chk", kname2(b"ISize", b"mod"), PrimSafety::Checked, d256(0x424d98f7b6c564a1u64, 0x673106c2390d663cu64, 0x5f8adee333f79d1cu64, 0xcba4fffd826f0394u64)),
        PrimKey::IsizeShlChk => pin_row(b"isize.shl_chk", kname2(b"ISize", b"shiftLeft"), PrimSafety::Checked, d256(0x64bf36156545111cu64, 0x6c3731b466621e46u64, 0x39f8a140a3647d7fu64, 0xe88c48ea5b713709u64)),
        PrimKey::IsizeShrChk => pin_row(b"isize.shr_chk", kname2(b"ISize", b"shiftRight"), PrimSafety::Checked, d256(0x4249d50583fe7d02u64, 0x84c5d43663b654b5u64, 0x47219a9b73147b31u64, 0x542e476342ba388fu64)),
        PrimKey::I8NegChk => pin_row(b"i8.neg_chk", kname2(b"Int8", b"neg"), PrimSafety::Checked, d256(0xa0960443619d213au64, 0x02783e9fb8f73a53u64, 0x98e3082d57dec823u64, 0x813a4c9f9d23a811u64)),
        PrimKey::I16NegChk => pin_row(b"i16.neg_chk", kname2(b"Int16", b"neg"), PrimSafety::Checked, d256(0x0b8ffb6351ebbbb8u64, 0x90307ef7a958f3dfu64, 0xd1ddf7a7936e7e5eu64, 0x01cff40cba5f6d55u64)),
        PrimKey::I32NegChk => pin_row(b"i32.neg_chk", kname2(b"Int32", b"neg"), PrimSafety::Checked, d256(0xeb1debc3c2ef39efu64, 0x3627aa9dcadd8ed3u64, 0xd205ce656008cfaau64, 0xd7e4fb8c65773da8u64)),
        PrimKey::I64NegChk => pin_row(b"i64.neg_chk", kname2(b"Int64", b"neg"), PrimSafety::Checked, d256(0x9ba689948fe5e113u64, 0x52330df063ab7db3u64, 0x4d498631955e9a70u64, 0x79720ebcd95a5629u64)),
        PrimKey::IsizeNegChk => pin_row(b"isize.neg_chk", kname2(b"ISize", b"neg"), PrimSafety::Checked, d256(0xa1c6a4c7bf9ad766u64, 0x217a8618607467b1u64, 0x019adedfa04f3d07u64, 0xb7c80076f88e7ce7u64)),
        PrimKey::U8WrappingAdd => pin_row(b"u8.wrapping_add", kname2(b"UInt8", b"add"), PrimSafety::WrappingOrTrunc, d256(0xcd29a5730ffd5a3fu64, 0xd6825d8e82fe897du64, 0xc1a0252640a5820au64, 0x7eac56c12486c499u64)),
        PrimKey::U8WrappingSub => pin_row(b"u8.wrapping_sub", kname2(b"UInt8", b"sub"), PrimSafety::WrappingOrTrunc, d256(0xcc3a3be470304fceu64, 0x8d135de1bf6e310bu64, 0x31b883aab957ae9eu64, 0x0b26768240d6c238u64)),
        PrimKey::U8WrappingMul => pin_row(b"u8.wrapping_mul", kname2(b"UInt8", b"mul"), PrimSafety::WrappingOrTrunc, d256(0xf06adaf277f2b37du64, 0xc2e8184eedefa0a1u64, 0x2edc9fc5a6c10731u64, 0x93124c4944057e32u64)),
        PrimKey::U8WrappingDiv => pin_row(b"u8.wrapping_div", kname2(b"UInt8", b"div"), PrimSafety::WrappingOrTrunc, d256(0xa41f913ffea45d52u64, 0x58b1e621c7248b81u64, 0xdb0885690f404cd7u64, 0xd7b30ced4ec9d940u64)),
        PrimKey::U8WrappingRem => pin_row(b"u8.wrapping_rem", kname2(b"UInt8", b"mod"), PrimSafety::WrappingOrTrunc, d256(0xb8dc7c6b895ed8f4u64, 0xfbde875d20c8881cu64, 0x74b9e666be57703cu64, 0xeedab7b72744b29au64)),
        PrimKey::U8WrappingShl => pin_row(b"u8.wrapping_shl", kname2(b"UInt8", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x9c521a894c5cbf3du64, 0x4e2c8fad3f1c56d1u64, 0x13650061138acdf2u64, 0x545db3ec7adf9b41u64)),
        PrimKey::U8WrappingShr => pin_row(b"u8.wrapping_shr", kname2(b"UInt8", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0xe0fd435f61ec5f99u64, 0x99fa4ce046b2b9bfu64, 0x7e65149fcf7d2f1cu64, 0x0102e3003fd7943au64)),
        PrimKey::U8WrappingNeg => pin_row(b"u8.wrapping_neg", kname2(b"UInt8", b"complement"), PrimSafety::WrappingOrTrunc, d256(0x22f6687fae8b6a9eu64, 0xe0940cf3b42eab49u64, 0x054f1921d93145dau64, 0xbbaa557a12a53cdau64)),
        PrimKey::U16WrappingAdd => pin_row(b"u16.wrapping_add", kname2(b"UInt16", b"add"), PrimSafety::WrappingOrTrunc, d256(0x1ef68c2e186bb01bu64, 0x33b5b4914ae6153fu64, 0x93330a4588c715e2u64, 0xeecdb88973a2a8b5u64)),
        PrimKey::U16WrappingSub => pin_row(b"u16.wrapping_sub", kname2(b"UInt16", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x8fec29867df6087cu64, 0xc06dde0a0831df58u64, 0x242a2ea47f8b5870u64, 0xe99f05f5b02c01a8u64)),
        PrimKey::U16WrappingMul => pin_row(b"u16.wrapping_mul", kname2(b"UInt16", b"mul"), PrimSafety::WrappingOrTrunc, d256(0xc5754df0b2ae6d02u64, 0x6a384525f61fcebau64, 0xb72db02a6e4058a7u64, 0x76f347cb2f65c9ffu64)),
        PrimKey::U16WrappingDiv => pin_row(b"u16.wrapping_div", kname2(b"UInt16", b"div"), PrimSafety::WrappingOrTrunc, d256(0x55f5e9356def5a3du64, 0x2c5f3b3660782cd8u64, 0x882e5d71b4ce3e63u64, 0x648ede5ebde76e97u64)),
        PrimKey::U16WrappingRem => pin_row(b"u16.wrapping_rem", kname2(b"UInt16", b"mod"), PrimSafety::WrappingOrTrunc, d256(0xe64b4f03ad95ac82u64, 0x9e5902d0c98b321fu64, 0xf267d13ad23b11a3u64, 0xc393000deb7d6c7bu64)),
        PrimKey::U16WrappingShl => pin_row(b"u16.wrapping_shl", kname2(b"UInt16", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x28289c2cee761c19u64, 0x69f7744f157c6b88u64, 0xa064f1e7f741a868u64, 0x366a1a75d019e237u64)),
        PrimKey::U16WrappingShr => pin_row(b"u16.wrapping_shr", kname2(b"UInt16", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0xd418702df46f8a90u64, 0xa782f94dd389b9a5u64, 0xd2c5966f8c6d05cbu64, 0xa42bfae94e2adb5cu64)),
        PrimKey::U16WrappingNeg => pin_row(b"u16.wrapping_neg", kname2(b"UInt16", b"complement"), PrimSafety::WrappingOrTrunc, d256(0x80fba7323a473474u64, 0xfe0fd97cfe64b932u64, 0x372c2e433ccf9eb5u64, 0x76d7e78b4331f195u64)),
        PrimKey::U32WrappingAdd => pin_row(b"u32.wrapping_add", kname2(b"UInt32", b"add"), PrimSafety::WrappingOrTrunc, d256(0x69c2b927d3400280u64, 0x7086d9eb7c77692cu64, 0xea7454e3c84d4ab6u64, 0x74a7f54058ca54e8u64)),
        PrimKey::U32WrappingSub => pin_row(b"u32.wrapping_sub", kname2(b"UInt32", b"sub"), PrimSafety::WrappingOrTrunc, d256(0xf024bb82daa9b374u64, 0x370d25bb0bfc7db8u64, 0xd010d4a4e43d3b0du64, 0x7f3184dfa8a3e68du64)),
        PrimKey::U32WrappingMul => pin_row(b"u32.wrapping_mul", kname2(b"UInt32", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x7e0db64d5437aea2u64, 0xfb4c64ca76106ccdu64, 0xd7e9d5f2422408c6u64, 0x4321e5e0b2d228afu64)),
        PrimKey::U32WrappingDiv => pin_row(b"u32.wrapping_div", kname2(b"UInt32", b"div"), PrimSafety::WrappingOrTrunc, d256(0x559547e02e3d7f6bu64, 0xf86d4c8f8e78ae02u64, 0x5a1961cd845d4bb1u64, 0xde2807c3df65723au64)),
        PrimKey::U32WrappingRem => pin_row(b"u32.wrapping_rem", kname2(b"UInt32", b"mod"), PrimSafety::WrappingOrTrunc, d256(0xf3e1ee3de755fbdau64, 0x6f784c52c2a96c1eu64, 0xb02bc1a4392f5158u64, 0x4ac43a792c325894u64)),
        PrimKey::U32WrappingShl => pin_row(b"u32.wrapping_shl", kname2(b"UInt32", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x8d6e87dd3e0eff65u64, 0x5f874642e96a925bu64, 0x81d6ffe5b07ea52bu64, 0x95fa4fc3d9268f12u64)),
        PrimKey::U32WrappingShr => pin_row(b"u32.wrapping_shr", kname2(b"UInt32", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x571eabca89f5368fu64, 0x0ceaba738ece6470u64, 0xc3817b8590d31a50u64, 0x157a97f3c18c20c8u64)),
        PrimKey::U32WrappingNeg => pin_row(b"u32.wrapping_neg", kname2(b"UInt32", b"complement"), PrimSafety::WrappingOrTrunc, d256(0x0f8e9da3177ee136u64, 0x89f68276f1e4dc58u64, 0x1163a34ea2fb1f21u64, 0x80dac123eeafa486u64)),
        PrimKey::U64WrappingAdd => pin_row(b"u64.wrapping_add", kname2(b"UInt64", b"add"), PrimSafety::WrappingOrTrunc, d256(0x1d0fb22ec8b53474u64, 0x05f804dd8e4ae05au64, 0x1cc5ef8c6a0388beu64, 0x842fff6a5abf8656u64)),
        PrimKey::U64WrappingSub => pin_row(b"u64.wrapping_sub", kname2(b"UInt64", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x2bdd22609ce00851u64, 0x7d1c76251ea2196fu64, 0xf7a9f4f5ad124effu64, 0xddb75470bfc61a17u64)),
        PrimKey::U64WrappingMul => pin_row(b"u64.wrapping_mul", kname2(b"UInt64", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x9d3b8c7ed32b2badu64, 0x39d9284e9fd06aceu64, 0x77a959df9e75a113u64, 0x204b473e540b6cb1u64)),
        PrimKey::U64WrappingDiv => pin_row(b"u64.wrapping_div", kname2(b"UInt64", b"div"), PrimSafety::WrappingOrTrunc, d256(0x065e19c146c2e7ccu64, 0xc157706ca9745fa6u64, 0xb22edb51fd15e398u64, 0xfd6e6d9082855be4u64)),
        PrimKey::U64WrappingRem => pin_row(b"u64.wrapping_rem", kname2(b"UInt64", b"mod"), PrimSafety::WrappingOrTrunc, d256(0xb900cf4ac48c619fu64, 0xfda1cc335901bdb3u64, 0x05db780be21ed1edu64, 0xcd3f7370dea7e7b3u64)),
        PrimKey::U64WrappingShl => pin_row(b"u64.wrapping_shl", kname2(b"UInt64", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x61f8056a79460f0fu64, 0xa051ec467e377ceau64, 0xa4a0ac95e2e493d4u64, 0x9e1c0c968a49482fu64)),
        PrimKey::U64WrappingShr => pin_row(b"u64.wrapping_shr", kname2(b"UInt64", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x003f52939e57cbe2u64, 0x0ff7244b59350618u64, 0x9099266dad77d675u64, 0x8c97e365bca3acd6u64)),
        PrimKey::U64WrappingNeg => pin_row(b"u64.wrapping_neg", kname2(b"UInt64", b"complement"), PrimSafety::WrappingOrTrunc, d256(0xb81625fda49e6e03u64, 0x568e215796039fdeu64, 0x65f3d30fd1873ed2u64, 0x1db2b4010665794fu64)),
        PrimKey::UsizeWrappingAdd => pin_row(b"usize.wrapping_add", kname2(b"USize", b"add"), PrimSafety::WrappingOrTrunc, d256(0x627e29fa0fc1a7cfu64, 0xc335d8ee9fdef7c6u64, 0x8627d46b8f397fecu64, 0x5006fb1c9bf7c0feu64)),
        PrimKey::UsizeWrappingSub => pin_row(b"usize.wrapping_sub", kname2(b"USize", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x8f2a9a5e9779d13cu64, 0x7584844c1299942au64, 0x725196f90d0e85f3u64, 0x104f94fbb641d67cu64)),
        PrimKey::UsizeWrappingMul => pin_row(b"usize.wrapping_mul", kname2(b"USize", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x92493d68031da474u64, 0x9f2c964c92f50c44u64, 0x93e457018cc9cd2eu64, 0xdb42edfd7864813bu64)),
        PrimKey::UsizeWrappingDiv => pin_row(b"usize.wrapping_div", kname2(b"USize", b"div"), PrimSafety::WrappingOrTrunc, d256(0x8c566a74b26113ddu64, 0x6658b7e1dc951977u64, 0xf3f24364ddd65cf4u64, 0xbe02058011c905a9u64)),
        PrimKey::UsizeWrappingRem => pin_row(b"usize.wrapping_rem", kname2(b"USize", b"mod"), PrimSafety::WrappingOrTrunc, d256(0x606810def27a45a4u64, 0x54377f329f6f278bu64, 0x64b6b23078dc70aeu64, 0x40e2d10610f4cfb8u64)),
        PrimKey::UsizeWrappingShl => pin_row(b"usize.wrapping_shl", kname2(b"USize", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x6984c6c3a1259422u64, 0x8e8b40d5def0da76u64, 0x5ecfbd255a2b4e5fu64, 0xf560116e8895a68au64)),
        PrimKey::UsizeWrappingShr => pin_row(b"usize.wrapping_shr", kname2(b"USize", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0xfff0f95e1af65e39u64, 0x3a18d9780b8fea78u64, 0x20c026c4c800baa2u64, 0x8f41875d82e63fb4u64)),
        PrimKey::UsizeWrappingNeg => pin_row(b"usize.wrapping_neg", kname2(b"USize", b"complement"), PrimSafety::WrappingOrTrunc, d256(0x34fb8d4440838a7du64, 0xb31bd3a0f23637edu64, 0x3082885d6a44c0c1u64, 0x9cf96f6ab88f26e3u64)),
        PrimKey::I8WrappingAdd => pin_row(b"i8.wrapping_add", kname2(b"Int8", b"add"), PrimSafety::WrappingOrTrunc, d256(0xd07c67f0b91b22c6u64, 0xb08952d159285efeu64, 0x9176cd5a35c07e68u64, 0x37cb3f9e31b47a3bu64)),
        PrimKey::I8WrappingSub => pin_row(b"i8.wrapping_sub", kname2(b"Int8", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x224920a40efd4810u64, 0x4a3ee394efefc97cu64, 0x79c5f7fe513c257cu64, 0x25d9716769135746u64)),
        PrimKey::I8WrappingMul => pin_row(b"i8.wrapping_mul", kname2(b"Int8", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x363af29f3ee8bb53u64, 0x093f15abaf2b740au64, 0x5c474ffed7c4c94fu64, 0xb7284ed080857a42u64)),
        PrimKey::I8WrappingDiv => pin_row(b"i8.wrapping_div", kname2(b"Int8", b"div"), PrimSafety::WrappingOrTrunc, d256(0xe46b8b5760932648u64, 0x5817781c6d57d29au64, 0xd98a93949334d6bbu64, 0x3af5737e826d0c3eu64)),
        PrimKey::I8WrappingRem => pin_row(b"i8.wrapping_rem", kname2(b"Int8", b"mod"), PrimSafety::WrappingOrTrunc, d256(0x82ed2d06ac891ad6u64, 0x0aa4b9f27d827fc3u64, 0xb22dba7adc30f0c7u64, 0x2685f7ced2cad5d8u64)),
        PrimKey::I8WrappingShl => pin_row(b"i8.wrapping_shl", kname2(b"Int8", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x34ce7323e6c2d809u64, 0xb9bccf658503dc93u64, 0x963a701809474491u64, 0x1665b1435cbbfe9bu64)),
        PrimKey::I8WrappingShr => pin_row(b"i8.wrapping_shr", kname2(b"Int8", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x004a647fe0ded02bu64, 0x30a4b6e5130013d0u64, 0xe8be59bb084ee3d5u64, 0x70ce4c1227b23c7bu64)),
        PrimKey::I8WrappingNeg => pin_row(b"i8.wrapping_neg", kname2(b"Int8", b"neg"), PrimSafety::WrappingOrTrunc, d256(0xa0960443619d213au64, 0x02783e9fb8f73a53u64, 0x98e3082d57dec823u64, 0x813a4c9f9d23a811u64)),
        PrimKey::I16WrappingAdd => pin_row(b"i16.wrapping_add", kname2(b"Int16", b"add"), PrimSafety::WrappingOrTrunc, d256(0xf2f08cd37159f952u64, 0x6c65c831525570a7u64, 0x0d5eeb01130bf34fu64, 0xdad6219142fefcdcu64)),
        PrimKey::I16WrappingSub => pin_row(b"i16.wrapping_sub", kname2(b"Int16", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x418c3ff9d988b666u64, 0x0882c94317d4d87eu64, 0x2200974e83a07015u64, 0x13dc33e1688aab30u64)),
        PrimKey::I16WrappingMul => pin_row(b"i16.wrapping_mul", kname2(b"Int16", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x1303a792ce883076u64, 0x2eb87599ab14cb95u64, 0x1a94e41995c6ef47u64, 0x140a854640c6504eu64)),
        PrimKey::I16WrappingDiv => pin_row(b"i16.wrapping_div", kname2(b"Int16", b"div"), PrimSafety::WrappingOrTrunc, d256(0x09ed0edaeb8db270u64, 0x10172e79565aa5c7u64, 0x5ddc8fec6853cc6cu64, 0xe64eca42d9d3986au64)),
        PrimKey::I16WrappingRem => pin_row(b"i16.wrapping_rem", kname2(b"Int16", b"mod"), PrimSafety::WrappingOrTrunc, d256(0xaa10760b823fbde7u64, 0x25924d23ee3b4efau64, 0x3bcb0f63d439d52du64, 0xc632364b0c21022bu64)),
        PrimKey::I16WrappingShl => pin_row(b"i16.wrapping_shl", kname2(b"Int16", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x0e6a633de1da717bu64, 0x5583fa4d9911be11u64, 0x00dfbf0c6b38a58du64, 0x3e955953dddfd64eu64)),
        PrimKey::I16WrappingShr => pin_row(b"i16.wrapping_shr", kname2(b"Int16", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x4fea840af6e7eb73u64, 0x276a824103e257a3u64, 0x3b06d046f6aa64d2u64, 0xaa21bda5f9108b54u64)),
        PrimKey::I16WrappingNeg => pin_row(b"i16.wrapping_neg", kname2(b"Int16", b"neg"), PrimSafety::WrappingOrTrunc, d256(0x0b8ffb6351ebbbb8u64, 0x90307ef7a958f3dfu64, 0xd1ddf7a7936e7e5eu64, 0x01cff40cba5f6d55u64)),
        PrimKey::I32WrappingAdd => pin_row(b"i32.wrapping_add", kname2(b"Int32", b"add"), PrimSafety::WrappingOrTrunc, d256(0x44fe8fe1b96df84du64, 0xd523140a1b02884bu64, 0x5e71e5f3c4ff91b1u64, 0x8e8c4e0b991eb58au64)),
        PrimKey::I32WrappingSub => pin_row(b"i32.wrapping_sub", kname2(b"Int32", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x8fc68fe65f0ebe7du64, 0x6f68ff1a119ded26u64, 0x2b27e70b575fa041u64, 0xc2d69a283e8169c8u64)),
        PrimKey::I32WrappingMul => pin_row(b"i32.wrapping_mul", kname2(b"Int32", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x2f6b2f799d7c1957u64, 0xb6366921bf4370aeu64, 0xfc1e1066f3246fb4u64, 0x74f0dfbd7c17ac15u64)),
        PrimKey::I32WrappingDiv => pin_row(b"i32.wrapping_div", kname2(b"Int32", b"div"), PrimSafety::WrappingOrTrunc, d256(0x9f9c6b8317dab68bu64, 0xe18a226f6c82e170u64, 0xda00afa7cd3d1136u64, 0x86df7e1155b67d6fu64)),
        PrimKey::I32WrappingRem => pin_row(b"i32.wrapping_rem", kname2(b"Int32", b"mod"), PrimSafety::WrappingOrTrunc, d256(0x31671f5aa4a7d46fu64, 0xa356cb971e8255e8u64, 0x439a84c130079397u64, 0x033bfb7d3a548b5cu64)),
        PrimKey::I32WrappingShl => pin_row(b"i32.wrapping_shl", kname2(b"Int32", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0xe9c993c9b2136915u64, 0xca698d469a18c20cu64, 0x7aa6c7081444ed00u64, 0x7d774c86c24b510bu64)),
        PrimKey::I32WrappingShr => pin_row(b"i32.wrapping_shr", kname2(b"Int32", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x5359780cc765b935u64, 0x29a3a29b9304432au64, 0xab8bfa41b4bedf15u64, 0x43c5d5496a395a5cu64)),
        PrimKey::I32WrappingNeg => pin_row(b"i32.wrapping_neg", kname2(b"Int32", b"neg"), PrimSafety::WrappingOrTrunc, d256(0xeb1debc3c2ef39efu64, 0x3627aa9dcadd8ed3u64, 0xd205ce656008cfaau64, 0xd7e4fb8c65773da8u64)),
        PrimKey::I64WrappingAdd => pin_row(b"i64.wrapping_add", kname2(b"Int64", b"add"), PrimSafety::WrappingOrTrunc, d256(0x6aa2460c37382413u64, 0xf8154fe7805be7f8u64, 0xa5f9802632cfce80u64, 0x3c40ec09abb5a4d3u64)),
        PrimKey::I64WrappingSub => pin_row(b"i64.wrapping_sub", kname2(b"Int64", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x18e9d7402c999265u64, 0x289a9a53a5502afeu64, 0x1fee5dd377f7053fu64, 0xbb5c95e557211463u64)),
        PrimKey::I64WrappingMul => pin_row(b"i64.wrapping_mul", kname2(b"Int64", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x9d0ee87166bd7379u64, 0x8a4002f71dc1412eu64, 0x0e7fe621961e737cu64, 0x793ee754965eeff9u64)),
        PrimKey::I64WrappingDiv => pin_row(b"i64.wrapping_div", kname2(b"Int64", b"div"), PrimSafety::WrappingOrTrunc, d256(0x82ad6b01d3e608d3u64, 0x66b2039a7f45627bu64, 0xf9796d9a155caf1du64, 0xb5be23b46469b953u64)),
        PrimKey::I64WrappingRem => pin_row(b"i64.wrapping_rem", kname2(b"Int64", b"mod"), PrimSafety::WrappingOrTrunc, d256(0x40350bc1e9c7f70au64, 0xa31f8536d6af7577u64, 0xbec1b09c9fc5b6f9u64, 0x1db1bb7dae1436e6u64)),
        PrimKey::I64WrappingShl => pin_row(b"i64.wrapping_shl", kname2(b"Int64", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x09ea64d7e57ab76bu64, 0x45b85927b819d3d0u64, 0x3aa98b8db99885b2u64, 0x09263d434d183d6du64)),
        PrimKey::I64WrappingShr => pin_row(b"i64.wrapping_shr", kname2(b"Int64", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0xabb74fe125643e32u64, 0x8d14736cb59652f2u64, 0x195d130e075dc87eu64, 0x779dd2dbde2aa9a5u64)),
        PrimKey::I64WrappingNeg => pin_row(b"i64.wrapping_neg", kname2(b"Int64", b"neg"), PrimSafety::WrappingOrTrunc, d256(0x9ba689948fe5e113u64, 0x52330df063ab7db3u64, 0x4d498631955e9a70u64, 0x79720ebcd95a5629u64)),
        PrimKey::IsizeWrappingAdd => pin_row(b"isize.wrapping_add", kname2(b"ISize", b"add"), PrimSafety::WrappingOrTrunc, d256(0x04d326f69b417681u64, 0xaf0868e046e4cf49u64, 0x67c97fc05db72556u64, 0x24c8cde9c4c78026u64)),
        PrimKey::IsizeWrappingSub => pin_row(b"isize.wrapping_sub", kname2(b"ISize", b"sub"), PrimSafety::WrappingOrTrunc, d256(0x60b2cc3ac4735bb3u64, 0xc2d5e7d16e95c4e2u64, 0xa689c945e080fcb8u64, 0xfea8035976cc085au64)),
        PrimKey::IsizeWrappingMul => pin_row(b"isize.wrapping_mul", kname2(b"ISize", b"mul"), PrimSafety::WrappingOrTrunc, d256(0x3121102a43d76bf7u64, 0xdaa06ebe029b7a22u64, 0x34dea6a6014865bau64, 0x4945aecccbe17032u64)),
        PrimKey::IsizeWrappingDiv => pin_row(b"isize.wrapping_div", kname2(b"ISize", b"div"), PrimSafety::WrappingOrTrunc, d256(0x00c5da264d964d33u64, 0xfcef80c2a074da5cu64, 0x92ca3a380497076fu64, 0x788c0df69fde375au64)),
        PrimKey::IsizeWrappingRem => pin_row(b"isize.wrapping_rem", kname2(b"ISize", b"mod"), PrimSafety::WrappingOrTrunc, d256(0x424d98f7b6c564a1u64, 0x673106c2390d663cu64, 0x5f8adee333f79d1cu64, 0xcba4fffd826f0394u64)),
        PrimKey::IsizeWrappingShl => pin_row(b"isize.wrapping_shl", kname2(b"ISize", b"shiftLeft"), PrimSafety::WrappingOrTrunc, d256(0x64bf36156545111cu64, 0x6c3731b466621e46u64, 0x39f8a140a3647d7fu64, 0xe88c48ea5b713709u64)),
        PrimKey::IsizeWrappingShr => pin_row(b"isize.wrapping_shr", kname2(b"ISize", b"shiftRight"), PrimSafety::WrappingOrTrunc, d256(0x4249d50583fe7d02u64, 0x84c5d43663b654b5u64, 0x47219a9b73147b31u64, 0x542e476342ba388fu64)),
        PrimKey::IsizeWrappingNeg => pin_row(b"isize.wrapping_neg", kname2(b"ISize", b"neg"), PrimSafety::WrappingOrTrunc, d256(0xa1c6a4c7bf9ad766u64, 0x217a8618607467b1u64, 0x019adedfa04f3d07u64, 0xb7c80076f88e7ce7u64)),
        PrimKey::U8BitAnd => pin_row(b"u8.bitand", kname2(b"UInt8", b"land"), PrimSafety::Total, d256(0x082c28f30877bbe0u64, 0xd44ff428c98e0118u64, 0x7230697d5c72ee6au64, 0xea1607add2b4d48cu64)),
        PrimKey::U8BitOr => pin_row(b"u8.bitor", kname2(b"UInt8", b"lor"), PrimSafety::Total, d256(0x1780a30acdce25b1u64, 0x3a1ee38adfcb6b2du64, 0x93a7a127939c14bfu64, 0x090cbbaf4980d34du64)),
        PrimKey::U8BitXor => pin_row(b"u8.bitxor", kname2(b"UInt8", b"xor"), PrimSafety::Total, d256(0xfd46e443f6c383f3u64, 0x3250fce880519d26u64, 0x8c1fb41e0885959fu64, 0xcda420d65a0dbc08u64)),
        PrimKey::U8BitNot => pin_row(b"u8.bitnot", kname2(b"UInt8", b"complement"), PrimSafety::Total, d256(0x22f6687fae8b6a9eu64, 0xe0940cf3b42eab49u64, 0x054f1921d93145dau64, 0xbbaa557a12a53cdau64)),
        PrimKey::U16BitAnd => pin_row(b"u16.bitand", kname2(b"UInt16", b"land"), PrimSafety::Total, d256(0x7c05bf70b929a584u64, 0xef07df947f044f7cu64, 0x66c3838bcc91469fu64, 0x4d90747318b2070du64)),
        PrimKey::U16BitOr => pin_row(b"u16.bitor", kname2(b"UInt16", b"lor"), PrimSafety::Total, d256(0x5f18d1529c71f59fu64, 0x318dc13fd8726e8fu64, 0x54d264fe94df8ffeu64, 0xd1eee2887d1be8afu64)),
        PrimKey::U16BitXor => pin_row(b"u16.bitxor", kname2(b"UInt16", b"xor"), PrimSafety::Total, d256(0x1e4862b6d6a32a78u64, 0x0b10e90f9c2a274au64, 0x7075085bd846b494u64, 0xd1f53a6bee5785b2u64)),
        PrimKey::U16BitNot => pin_row(b"u16.bitnot", kname2(b"UInt16", b"complement"), PrimSafety::Total, d256(0x80fba7323a473474u64, 0xfe0fd97cfe64b932u64, 0x372c2e433ccf9eb5u64, 0x76d7e78b4331f195u64)),
        PrimKey::U32BitAnd => pin_row(b"u32.bitand", kname2(b"UInt32", b"land"), PrimSafety::Total, d256(0x24e90ff7d5b6761fu64, 0xd9e811a0fbe07deau64, 0x57fa398ba862ff86u64, 0x1c4b2d9a6a51aa31u64)),
        PrimKey::U32BitOr => pin_row(b"u32.bitor", kname2(b"UInt32", b"lor"), PrimSafety::Total, d256(0x8a8e49c968bd556au64, 0x3f9792577b3c7c7eu64, 0x7d6a58d4bc822c9eu64, 0x4ebe79458f6c556du64)),
        PrimKey::U32BitXor => pin_row(b"u32.bitxor", kname2(b"UInt32", b"xor"), PrimSafety::Total, d256(0x7f023fa588ac8f39u64, 0xc320e240c42e8d13u64, 0x882d6e0d5b4c4ff1u64, 0xc02ba3fc4db4d4b0u64)),
        PrimKey::U32BitNot => pin_row(b"u32.bitnot", kname2(b"UInt32", b"complement"), PrimSafety::Total, d256(0x0f8e9da3177ee136u64, 0x89f68276f1e4dc58u64, 0x1163a34ea2fb1f21u64, 0x80dac123eeafa486u64)),
        PrimKey::U64BitAnd => pin_row(b"u64.bitand", kname2(b"UInt64", b"land"), PrimSafety::Total, d256(0x59223cfa0ddc59b8u64, 0x4f9fc6063084730au64, 0xbc29311bf91cac44u64, 0x8371cb3e47bc06a5u64)),
        PrimKey::U64BitOr => pin_row(b"u64.bitor", kname2(b"UInt64", b"lor"), PrimSafety::Total, d256(0xeab9693d51eae11au64, 0x3c75f35037860043u64, 0x161125191f9f4d07u64, 0xf04772b0ea539ab8u64)),
        PrimKey::U64BitXor => pin_row(b"u64.bitxor", kname2(b"UInt64", b"xor"), PrimSafety::Total, d256(0x3283e54b4ed81e5fu64, 0x755e4e6cf4402918u64, 0xd640a1e91e1b027au64, 0x908516fe92b13fd9u64)),
        PrimKey::U64BitNot => pin_row(b"u64.bitnot", kname2(b"UInt64", b"complement"), PrimSafety::Total, d256(0xb81625fda49e6e03u64, 0x568e215796039fdeu64, 0x65f3d30fd1873ed2u64, 0x1db2b4010665794fu64)),
        PrimKey::UsizeBitAnd => pin_row(b"usize.bitand", kname2(b"USize", b"land"), PrimSafety::Total, d256(0x26ff14e6447d9389u64, 0xa27cc7051540fb2eu64, 0xc5aa92af15906070u64, 0xfe182b7e1124e806u64)),
        PrimKey::UsizeBitOr => pin_row(b"usize.bitor", kname2(b"USize", b"lor"), PrimSafety::Total, d256(0xbbe74a7c880a92f2u64, 0x1dfca4e0ba103fecu64, 0xa6941685bbd25d7au64, 0x95f3043f78833525u64)),
        PrimKey::UsizeBitXor => pin_row(b"usize.bitxor", kname2(b"USize", b"xor"), PrimSafety::Total, d256(0x569078693ae7e672u64, 0x45a342526a16fdf7u64, 0x1b4172cdb104f4deu64, 0xad69bc43dc87af75u64)),
        PrimKey::UsizeBitNot => pin_row(b"usize.bitnot", kname2(b"USize", b"complement"), PrimSafety::Total, d256(0x34fb8d4440838a7du64, 0xb31bd3a0f23637edu64, 0x3082885d6a44c0c1u64, 0x9cf96f6ab88f26e3u64)),
        PrimKey::I8BitAnd => pin_row(b"i8.bitand", kname2(b"Int8", b"land"), PrimSafety::Total, d256(0x90ec2f3d0008617du64, 0xa5337cf14cc73155u64, 0x57e936937ef3b986u64, 0xd4832020f49a8b46u64)),
        PrimKey::I8BitOr => pin_row(b"i8.bitor", kname2(b"Int8", b"lor"), PrimSafety::Total, d256(0x9fe4f801ab6e9c59u64, 0xa63d5f3f08b53739u64, 0x65dbe0f18c1c72afu64, 0xf73958e0ce8fa59fu64)),
        PrimKey::I8BitXor => pin_row(b"i8.bitxor", kname2(b"Int8", b"xor"), PrimSafety::Total, d256(0xb4bae624e5ee31cdu64, 0x37353211e2bf014cu64, 0x39fd5aa5c048193du64, 0x4eb297fde216f135u64)),
        PrimKey::I8BitNot => pin_row(b"i8.bitnot", kname2(b"Int8", b"complement"), PrimSafety::Total, d256(0x5196b8b3f5cb9352u64, 0x000a78e82fdab243u64, 0x6daf58bab072e00du64, 0x8e266865278d35bbu64)),
        PrimKey::I16BitAnd => pin_row(b"i16.bitand", kname2(b"Int16", b"land"), PrimSafety::Total, d256(0x7b232e6d65a625b6u64, 0xf99ac1e3fdca4cf6u64, 0xf028e2a7e5e8de47u64, 0xcdc54268c3f4348cu64)),
        PrimKey::I16BitOr => pin_row(b"i16.bitor", kname2(b"Int16", b"lor"), PrimSafety::Total, d256(0x33a7d562a91b9a51u64, 0xf1680a034407215eu64, 0xb982601d1b30e2fau64, 0xe3688aee7403c7deu64)),
        PrimKey::I16BitXor => pin_row(b"i16.bitxor", kname2(b"Int16", b"xor"), PrimSafety::Total, d256(0xe45592cbc5b20a9du64, 0xddfa181a5d880545u64, 0xf8dff2a795879df2u64, 0x30bd532a97543f0au64)),
        PrimKey::I16BitNot => pin_row(b"i16.bitnot", kname2(b"Int16", b"complement"), PrimSafety::Total, d256(0xc88a0fb91c332513u64, 0xa951cdc12d1f5069u64, 0x01c3ddcc74f7b38au64, 0x9ebb1e74c7c14e59u64)),
        PrimKey::I32BitAnd => pin_row(b"i32.bitand", kname2(b"Int32", b"land"), PrimSafety::Total, d256(0x98597a283874b25fu64, 0x1a75cde3d076a02au64, 0x18476bf8e5ea285fu64, 0xcbacab20a66a2483u64)),
        PrimKey::I32BitOr => pin_row(b"i32.bitor", kname2(b"Int32", b"lor"), PrimSafety::Total, d256(0x21a27d2a05a2eb41u64, 0xce9548a64ce4c32au64, 0x941eb043d958bfeau64, 0x6b730fc2f3975667u64)),
        PrimKey::I32BitXor => pin_row(b"i32.bitxor", kname2(b"Int32", b"xor"), PrimSafety::Total, d256(0x860f03cfff3ee1e4u64, 0x96b8420186b2c193u64, 0x06e925ad7c4cc17au64, 0x23f1c75e3d76c47fu64)),
        PrimKey::I32BitNot => pin_row(b"i32.bitnot", kname2(b"Int32", b"complement"), PrimSafety::Total, d256(0x5acf7b67e80a43fau64, 0xdf3c136d7a4c8d32u64, 0x79a4edeb01ccbf96u64, 0x8fb8f178d494b69eu64)),
        PrimKey::I64BitAnd => pin_row(b"i64.bitand", kname2(b"Int64", b"land"), PrimSafety::Total, d256(0x88e0a4cb07e23460u64, 0x4b9ae7df6234e6bbu64, 0x92aeeb58a3be6b60u64, 0x0b52f5750df304dbu64)),
        PrimKey::I64BitOr => pin_row(b"i64.bitor", kname2(b"Int64", b"lor"), PrimSafety::Total, d256(0x17356f41fcbee3f2u64, 0x311a0bf47cc77ca3u64, 0x4619cd993e06ef03u64, 0x68e88748095575c4u64)),
        PrimKey::I64BitXor => pin_row(b"i64.bitxor", kname2(b"Int64", b"xor"), PrimSafety::Total, d256(0x4e1c868c00543bc5u64, 0x7b02f50952b230c1u64, 0x2f506791bda22959u64, 0x577cb7184afc66f3u64)),
        PrimKey::I64BitNot => pin_row(b"i64.bitnot", kname2(b"Int64", b"complement"), PrimSafety::Total, d256(0xc2b0baf3397b0649u64, 0x828387decbd88e71u64, 0x1e7a0ad5194cec42u64, 0xa610ec2c20056056u64)),
        PrimKey::IsizeBitAnd => pin_row(b"isize.bitand", kname2(b"ISize", b"land"), PrimSafety::Total, d256(0x1ddeb8624a81647cu64, 0xbbfb8aa51590d221u64, 0xf1a65cc815232c30u64, 0xae80c7f86dbf50e0u64)),
        PrimKey::IsizeBitOr => pin_row(b"isize.bitor", kname2(b"ISize", b"lor"), PrimSafety::Total, d256(0xefb9ffff61d2b2dau64, 0x1598a80d25320de4u64, 0x1862347e02c4f508u64, 0x551f75a2b0fb5740u64)),
        PrimKey::IsizeBitXor => pin_row(b"isize.bitxor", kname2(b"ISize", b"xor"), PrimSafety::Total, d256(0xccd6a9aa38774a02u64, 0xac5ee6d3d4416d77u64, 0xad6334bf93ef4283u64, 0x77a117bc8a6db55bu64)),
        PrimKey::IsizeBitNot => pin_row(b"isize.bitnot", kname2(b"ISize", b"complement"), PrimSafety::Total, d256(0x0b8e664a69cc3778u64, 0xdde168b57ad311f0u64, 0xf16ba6fdc4442a7bu64, 0xd0ff803ed3ea3adfu64)),
        PrimKey::BoolNot => pin_row(b"bool.not", kname2(b"Bool", b"not"), PrimSafety::Total, d256(0xabe67449080f7c20u64, 0x3c112e40b4c6daaau64, 0xd46ba4703da42ab8u64, 0x935e78d37f063931u64)),
        PrimKey::BoolBitAnd => pin_row(b"bool.bitand", kname2(b"Bool", b"and"), PrimSafety::Total, d256(0xed1430bdcbc1c23bu64, 0x9e39dd0935f27145u64, 0xe9378accf82d5a7cu64, 0x5c6115b205c95ed5u64)),
        PrimKey::BoolBitOr => pin_row(b"bool.bitor", kname2(b"Bool", b"or"), PrimSafety::Total, d256(0xfaff54a0d22a92fbu64, 0x8b8578c442a85b8cu64, 0x3d41f94efcb89d8au64, 0x1a8efddcf27633fau64)),
        PrimKey::BoolBitXor => pin_row(b"bool.bitxor", kname2(b"Bool", b"xor"), PrimSafety::Total, d256(0x8af964fd31088d40u64, 0xf7ded9aac42c8d2eu64, 0xe1de9420f37ce3feu64, 0x01410f4f3d078321u64)),
        PrimKey::U8Eq => pin_row(b"u8.eq", kname2(b"UInt8", b"decEq"), PrimSafety::Total, d256(0xf59bd1b424cc5395u64, 0x93c48545a00c0b18u64, 0x19f12832ed41eaf6u64, 0xb88866938f98509bu64)),
        PrimKey::U8Ne => pin_row(b"u8.ne", kname2(b"UInt8", b"decEq"), PrimSafety::Total, d256(0xf59bd1b424cc5395u64, 0x93c48545a00c0b18u64, 0x19f12832ed41eaf6u64, 0xb88866938f98509bu64)),
        PrimKey::U8Lt => pin_row(b"u8.lt", kname2(b"UInt8", b"decLt"), PrimSafety::Total, d256(0xe1b4ea1c5719df22u64, 0xd60084c44dbca66bu64, 0x328f58d8e2b919bfu64, 0x0ac3104fee21c9e9u64)),
        PrimKey::U8Le => pin_row(b"u8.le", kname2(b"UInt8", b"decLe"), PrimSafety::Total, d256(0x87b9a840ae4e343au64, 0x23531212670fd5bau64, 0xe40f4efaba2cb51au64, 0x25edcf118cbafbbfu64)),
        PrimKey::U16Eq => pin_row(b"u16.eq", kname2(b"UInt16", b"decEq"), PrimSafety::Total, d256(0x08a9df040247a57bu64, 0xd0b8038134cc791bu64, 0x146219d90f060de5u64, 0xee1aebbbf5a6d99fu64)),
        PrimKey::U16Ne => pin_row(b"u16.ne", kname2(b"UInt16", b"decEq"), PrimSafety::Total, d256(0x08a9df040247a57bu64, 0xd0b8038134cc791bu64, 0x146219d90f060de5u64, 0xee1aebbbf5a6d99fu64)),
        PrimKey::U16Lt => pin_row(b"u16.lt", kname2(b"UInt16", b"decLt"), PrimSafety::Total, d256(0x6bddd0ccfade7814u64, 0xbbe6d0afda7a8e8cu64, 0xe733396fc7539a77u64, 0x622e66a67a60cfa1u64)),
        PrimKey::U16Le => pin_row(b"u16.le", kname2(b"UInt16", b"decLe"), PrimSafety::Total, d256(0xcee7460d59116341u64, 0x5ab4cb5295beaf73u64, 0xb237b8edf9be3dceu64, 0xe61f8053347f1340u64)),
        PrimKey::U32Eq => pin_row(b"u32.eq", kname2(b"UInt32", b"decEq"), PrimSafety::Total, d256(0xa5cc719739e7f33bu64, 0x097b5d4951cb17b0u64, 0xb2f61d898005a218u64, 0x39da198d98cc1f5bu64)),
        PrimKey::U32Ne => pin_row(b"u32.ne", kname2(b"UInt32", b"decEq"), PrimSafety::Total, d256(0xa5cc719739e7f33bu64, 0x097b5d4951cb17b0u64, 0xb2f61d898005a218u64, 0x39da198d98cc1f5bu64)),
        PrimKey::U32Lt => pin_row(b"u32.lt", kname2(b"UInt32", b"decLt"), PrimSafety::Total, d256(0x48a2c5df0dae0e62u64, 0x589f0531cbe31abdu64, 0x6e0a422e28d87f0fu64, 0xbbaedddbe01e8a8fu64)),
        PrimKey::U32Le => pin_row(b"u32.le", kname2(b"UInt32", b"decLe"), PrimSafety::Total, d256(0x77b4ff94350eaedcu64, 0x3b9f0bb9ad788ab3u64, 0x4ee3a6deeaeb3206u64, 0xe3890135ab23f81cu64)),
        PrimKey::U64Eq => pin_row(b"u64.eq", kname2(b"UInt64", b"decEq"), PrimSafety::Total, d256(0x364c4ca88aca4182u64, 0x3e7f968f0864857fu64, 0x24cc6a4739268604u64, 0xdd91d3e33d21f6fbu64)),
        PrimKey::U64Ne => pin_row(b"u64.ne", kname2(b"UInt64", b"decEq"), PrimSafety::Total, d256(0x364c4ca88aca4182u64, 0x3e7f968f0864857fu64, 0x24cc6a4739268604u64, 0xdd91d3e33d21f6fbu64)),
        PrimKey::U64Lt => pin_row(b"u64.lt", kname2(b"UInt64", b"decLt"), PrimSafety::Total, d256(0xfb71478cc4b412bdu64, 0x993b281677f2b166u64, 0xe9298a46ec5c2090u64, 0x45e55db110b8d824u64)),
        PrimKey::U64Le => pin_row(b"u64.le", kname2(b"UInt64", b"decLe"), PrimSafety::Total, d256(0xc2d0cc3907db1fbbu64, 0xd1008fbe2dd33f2bu64, 0xe6b1dc78b1800bf7u64, 0xbacecd5d9c2cc169u64)),
        PrimKey::UsizeEq => pin_row(b"usize.eq", kname2(b"USize", b"decEq"), PrimSafety::Total, d256(0x1ae53436b630b10eu64, 0x07e295c51dbf853bu64, 0xe79a574152642844u64, 0x296ebb6c05958316u64)),
        PrimKey::UsizeNe => pin_row(b"usize.ne", kname2(b"USize", b"decEq"), PrimSafety::Total, d256(0x1ae53436b630b10eu64, 0x07e295c51dbf853bu64, 0xe79a574152642844u64, 0x296ebb6c05958316u64)),
        PrimKey::UsizeLt => pin_row(b"usize.lt", kname2(b"USize", b"decLt"), PrimSafety::Total, d256(0xb0ff909ec0976025u64, 0x2ff5edcfb489f163u64, 0x9a8492886c90598au64, 0x38ee48888fde2b3bu64)),
        PrimKey::UsizeLe => pin_row(b"usize.le", kname2(b"USize", b"decLe"), PrimSafety::Total, d256(0xc852b3548f479299u64, 0xad735dd1199905e9u64, 0x5e30b9b185212431u64, 0x7923b635b31c1815u64)),
        PrimKey::I8Eq => pin_row(b"i8.eq", kname2(b"Int8", b"decEq"), PrimSafety::Total, d256(0x9c17f995df7bbc81u64, 0x695362b7252276a2u64, 0xbe3b9d13351f2935u64, 0xd45ebe0741514e1bu64)),
        PrimKey::I8Ne => pin_row(b"i8.ne", kname2(b"Int8", b"decEq"), PrimSafety::Total, d256(0x9c17f995df7bbc81u64, 0x695362b7252276a2u64, 0xbe3b9d13351f2935u64, 0xd45ebe0741514e1bu64)),
        PrimKey::I8Lt => pin_row(b"i8.lt", kname2(b"Int8", b"decLt"), PrimSafety::Total, d256(0x644d70274f94a1d7u64, 0x7794e6eafb9275edu64, 0x97b72c083bc95f4eu64, 0x052b6e996aeb0e0cu64)),
        PrimKey::I8Le => pin_row(b"i8.le", kname2(b"Int8", b"decLe"), PrimSafety::Total, d256(0x913f521c391fe181u64, 0xd0298b0d9ab303deu64, 0xd184521a737dc97au64, 0x9859dd659d7d2b06u64)),
        PrimKey::I16Eq => pin_row(b"i16.eq", kname2(b"Int16", b"decEq"), PrimSafety::Total, d256(0x7bf6712ba0ef1293u64, 0x15331681076ec42cu64, 0x9b68b5990d7f76d5u64, 0xae3a75fe6ddefa43u64)),
        PrimKey::I16Ne => pin_row(b"i16.ne", kname2(b"Int16", b"decEq"), PrimSafety::Total, d256(0x7bf6712ba0ef1293u64, 0x15331681076ec42cu64, 0x9b68b5990d7f76d5u64, 0xae3a75fe6ddefa43u64)),
        PrimKey::I16Lt => pin_row(b"i16.lt", kname2(b"Int16", b"decLt"), PrimSafety::Total, d256(0x7150bb0d79a727f9u64, 0xaf51e373074d50a0u64, 0x9c3a762a6e8de655u64, 0xb5bce665816454b8u64)),
        PrimKey::I16Le => pin_row(b"i16.le", kname2(b"Int16", b"decLe"), PrimSafety::Total, d256(0xf1d848c19112c52cu64, 0xefa358b5bd6024dau64, 0xd0a9b30a91b2ff77u64, 0x655bb50e6379f8c5u64)),
        PrimKey::I32Eq => pin_row(b"i32.eq", kname2(b"Int32", b"decEq"), PrimSafety::Total, d256(0xfcd9d08a827ef288u64, 0x635e098d5f1b7239u64, 0x0cb959aba18c8f20u64, 0x1a603e96e7f7835cu64)),
        PrimKey::I32Ne => pin_row(b"i32.ne", kname2(b"Int32", b"decEq"), PrimSafety::Total, d256(0xfcd9d08a827ef288u64, 0x635e098d5f1b7239u64, 0x0cb959aba18c8f20u64, 0x1a603e96e7f7835cu64)),
        PrimKey::I32Lt => pin_row(b"i32.lt", kname2(b"Int32", b"decLt"), PrimSafety::Total, d256(0x9d716f1a0d44cf35u64, 0xf1939c5d17f7bc2eu64, 0x8bb1155b592c06c3u64, 0x95c8e2c2576c78eau64)),
        PrimKey::I32Le => pin_row(b"i32.le", kname2(b"Int32", b"decLe"), PrimSafety::Total, d256(0xa4fbeedc5dd580ccu64, 0x9ff721c3b8efbf8bu64, 0x11601feee95e9e0au64, 0x8c5f831f2fa64d9eu64)),
        PrimKey::I64Eq => pin_row(b"i64.eq", kname2(b"Int64", b"decEq"), PrimSafety::Total, d256(0xc00f4d560ccbfa3du64, 0x4d570b7bd2b57bf9u64, 0x7ccd19ec5549b85du64, 0x76c627a0f867d5b3u64)),
        PrimKey::I64Ne => pin_row(b"i64.ne", kname2(b"Int64", b"decEq"), PrimSafety::Total, d256(0xc00f4d560ccbfa3du64, 0x4d570b7bd2b57bf9u64, 0x7ccd19ec5549b85du64, 0x76c627a0f867d5b3u64)),
        PrimKey::I64Lt => pin_row(b"i64.lt", kname2(b"Int64", b"decLt"), PrimSafety::Total, d256(0x23e5269d3931aae5u64, 0xd1ff76077d6b35f9u64, 0x20adfc4b93844d1cu64, 0x3b919384bc5f5facu64)),
        PrimKey::I64Le => pin_row(b"i64.le", kname2(b"Int64", b"decLe"), PrimSafety::Total, d256(0x4047c87ae9935c81u64, 0xa715a123e704ea34u64, 0x1b61ac0e18b6a978u64, 0xd9ad86cbfe0617c8u64)),
        PrimKey::IsizeEq => pin_row(b"isize.eq", kname2(b"ISize", b"decEq"), PrimSafety::Total, d256(0xa8772b5e6b64b919u64, 0x84607dc9dd20c393u64, 0xc4f2113d05d7b4d0u64, 0x1945522cd0cacee2u64)),
        PrimKey::IsizeNe => pin_row(b"isize.ne", kname2(b"ISize", b"decEq"), PrimSafety::Total, d256(0xa8772b5e6b64b919u64, 0x84607dc9dd20c393u64, 0xc4f2113d05d7b4d0u64, 0x1945522cd0cacee2u64)),
        PrimKey::IsizeLt => pin_row(b"isize.lt", kname2(b"ISize", b"decLt"), PrimSafety::Total, d256(0xe7c604655d08810cu64, 0x84a73102bc38d011u64, 0xa6c9f1884fa521ffu64, 0x6a87805be3b17177u64)),
        PrimKey::IsizeLe => pin_row(b"isize.le", kname2(b"ISize", b"decLe"), PrimSafety::Total, d256(0x4b8420d43ce52afbu64, 0x6c3bd102a07762aau64, 0xa0c229799bd12125u64, 0x39f14d1427f0cf13u64)),
        PrimKey::BoolEq => pin_row(b"bool.eq", kname2(b"Bool", b"beq"), PrimSafety::Total, d256(0xf5291507bd6fbaf0u64, 0xf1ab3ebbc5a30d16u64, 0x3233554f37d1cc55u64, 0x26dd257f79ce69c0u64)),
        PrimKey::BoolNe => pin_row(b"bool.ne", kname2(b"Bool", b"beq"), PrimSafety::Total, d256(0xf5291507bd6fbaf0u64, 0xf1ab3ebbc5a30d16u64, 0x3233554f37d1cc55u64, 0x26dd257f79ce69c0u64)),
        PrimKey::BoolLt => pin_row(b"bool.lt", kname2(b"Bool", b"instDecidableLt"), PrimSafety::Total, d256(0x2832c5cd75d0c393u64, 0x671d02de0523c7e1u64, 0x5fffb23c467c9428u64, 0xf49e07bde5274ce2u64)),
        PrimKey::BoolLe => pin_row(b"bool.le", kname2(b"Bool", b"instDecidableLe"), PrimSafety::Total, d256(0x9e4d72f804a752b0u64, 0x7bec8323f82cb04fu64, 0x666a0b73637daa9bu64, 0x5c48ea4ecce0aeafu64)),
        PrimKey::CharEq => pin_row(b"char.eq", kname1(b"instDecidableEqChar"), PrimSafety::Total, d256(0x6f2bb3d58e583404u64, 0xff49a099e886a711u64, 0xf9dee8bfbaae6094u64, 0x1627b58e17cccd16u64)),
        PrimKey::CharNe => pin_row(b"char.ne", kname1(b"instDecidableEqChar"), PrimSafety::Total, d256(0x6f2bb3d58e583404u64, 0xff49a099e886a711u64, 0xf9dee8bfbaae6094u64, 0x1627b58e17cccd16u64)),
        PrimKey::CharLt => pin_row(b"char.lt", kname2(b"Char", b"lt"), PrimSafety::Total, d256(0x13240091e7cfb056u64, 0x7b79797332250ad4u64, 0x81f85767234edfa9u64, 0x848c27a6b7f26047u64)),
        PrimKey::CharLe => pin_row(b"char.le", kname2(b"Char", b"le"), PrimSafety::Total, d256(0xe38e545b0e86843fu64, 0xd985685a02b6d922u64, 0x27ce24f4e29664a6u64, 0x916d0bacb31999e5u64)),
        PrimKey::U8Widen => pin_row(b"u8.widen", kname2(b"UInt8", b"ofNat"), PrimSafety::Total, d256(0x14584d2bad09a017u64, 0xda792f3a1448bff7u64, 0xdea77983661116bcu64, 0xb17991724061307bu64)),
        PrimKey::U16Widen => pin_row(b"u16.widen", kname2(b"UInt16", b"ofNat"), PrimSafety::Total, d256(0x3a4d4adaa649a334u64, 0x6f0fc5247c4aa3a4u64, 0xefe55c22dda63633u64, 0xb39614456f24ff8au64)),
        PrimKey::U32Widen => pin_row(b"u32.widen", kname2(b"UInt32", b"ofNat"), PrimSafety::Total, d256(0x0299027578f84822u64, 0x8bbd2e05eef1ded9u64, 0x449dc6416828dd09u64, 0xb701d5814070ecb4u64)),
        PrimKey::U64Widen => pin_row(b"u64.widen", kname2(b"UInt64", b"ofNat"), PrimSafety::Total, d256(0x8f28b1a4cb7644b9u64, 0x3eb4a70542cd9d2bu64, 0xdac2ec96986010a1u64, 0x72e6a9f4335b6f21u64)),
        PrimKey::UsizeWiden => pin_row(b"usize.widen", kname2(b"USize", b"ofNat"), PrimSafety::Total, d256(0x046a69f998b1b550u64, 0x2591d82c0e65021au64, 0xb1cdefb511578c97u64, 0xc53865503058b474u64)),
        PrimKey::I8Widen => pin_row(b"i8.widen", kname2(b"Int8", b"ofInt"), PrimSafety::Total, d256(0x778ccfcbfd397e66u64, 0x13e53549fb32ce28u64, 0x79d317b08c64efb7u64, 0xe0d5f9c551f58e24u64)),
        PrimKey::I16Widen => pin_row(b"i16.widen", kname2(b"Int16", b"ofInt"), PrimSafety::Total, d256(0x5a99c4d646d92229u64, 0x557ca1d3cc5153d3u64, 0x40b8e22dbb8cceceu64, 0x5802b86c44e8041cu64)),
        PrimKey::I32Widen => pin_row(b"i32.widen", kname2(b"Int32", b"ofInt"), PrimSafety::Total, d256(0xb9c985c4d8c40652u64, 0xe0d7b4e8b43ac492u64, 0x09b5bf6b2dc31adeu64, 0xd625fe1a0fb0fd05u64)),
        PrimKey::I64Widen => pin_row(b"i64.widen", kname2(b"Int64", b"ofInt"), PrimSafety::Total, d256(0xd512121c68d8255bu64, 0xd0290d098297e417u64, 0x11c9fcd9a3d99f59u64, 0xdabda383ca54cbe5u64)),
        PrimKey::IsizeWiden => pin_row(b"isize.widen", kname2(b"ISize", b"ofInt"), PrimSafety::Total, d256(0xaeca90f3474d2e5bu64, 0x76cfc10757496a9fu64, 0xa7a0130ec581c403u64, 0xe6845c5acd10d52fu64)),
        PrimKey::CharWiden => pin_row(b"char.widen", kname2(b"Char", b"ofNat"), PrimSafety::Total, d256(0x7e103a81540b1c5eu64, 0xc77b00120aa9b47eu64, 0x1a0410ca7331464du64, 0x45c1d14f6226298au64)),
        PrimKey::U8Narrow => pin_row(b"u8.narrow", kname2(b"UInt8", b"ofNat"), PrimSafety::Checked, d256(0x14584d2bad09a017u64, 0xda792f3a1448bff7u64, 0xdea77983661116bcu64, 0xb17991724061307bu64)),
        PrimKey::U16Narrow => pin_row(b"u16.narrow", kname2(b"UInt16", b"ofNat"), PrimSafety::Checked, d256(0x3a4d4adaa649a334u64, 0x6f0fc5247c4aa3a4u64, 0xefe55c22dda63633u64, 0xb39614456f24ff8au64)),
        PrimKey::U32Narrow => pin_row(b"u32.narrow", kname2(b"UInt32", b"ofNat"), PrimSafety::Checked, d256(0x0299027578f84822u64, 0x8bbd2e05eef1ded9u64, 0x449dc6416828dd09u64, 0xb701d5814070ecb4u64)),
        PrimKey::U64Narrow => pin_row(b"u64.narrow", kname2(b"UInt64", b"ofNat"), PrimSafety::Checked, d256(0x8f28b1a4cb7644b9u64, 0x3eb4a70542cd9d2bu64, 0xdac2ec96986010a1u64, 0x72e6a9f4335b6f21u64)),
        PrimKey::UsizeNarrow => pin_row(b"usize.narrow", kname2(b"USize", b"ofNat"), PrimSafety::Checked, d256(0x046a69f998b1b550u64, 0x2591d82c0e65021au64, 0xb1cdefb511578c97u64, 0xc53865503058b474u64)),
        PrimKey::I8Narrow => pin_row(b"i8.narrow", kname2(b"Int8", b"ofInt"), PrimSafety::Checked, d256(0x778ccfcbfd397e66u64, 0x13e53549fb32ce28u64, 0x79d317b08c64efb7u64, 0xe0d5f9c551f58e24u64)),
        PrimKey::I16Narrow => pin_row(b"i16.narrow", kname2(b"Int16", b"ofInt"), PrimSafety::Checked, d256(0x5a99c4d646d92229u64, 0x557ca1d3cc5153d3u64, 0x40b8e22dbb8cceceu64, 0x5802b86c44e8041cu64)),
        PrimKey::I32Narrow => pin_row(b"i32.narrow", kname2(b"Int32", b"ofInt"), PrimSafety::Checked, d256(0xb9c985c4d8c40652u64, 0xe0d7b4e8b43ac492u64, 0x09b5bf6b2dc31adeu64, 0xd625fe1a0fb0fd05u64)),
        PrimKey::I64Narrow => pin_row(b"i64.narrow", kname2(b"Int64", b"ofInt"), PrimSafety::Checked, d256(0xd512121c68d8255bu64, 0xd0290d098297e417u64, 0x11c9fcd9a3d99f59u64, 0xdabda383ca54cbe5u64)),
        PrimKey::IsizeNarrow => pin_row(b"isize.narrow", kname2(b"ISize", b"ofInt"), PrimSafety::Checked, d256(0xaeca90f3474d2e5bu64, 0x76cfc10757496a9fu64, 0xa7a0130ec581c403u64, 0xe6845c5acd10d52fu64)),
        PrimKey::CharNarrow => pin_row(b"char.narrow", kname2(b"Char", b"ofNat"), PrimSafety::Checked, d256(0x7e103a81540b1c5eu64, 0xc77b00120aa9b47eu64, 0x1a0410ca7331464du64, 0x45c1d14f6226298au64)),
        PrimKey::U8Truncate => pin_row(b"u8.truncate", kname2(b"UInt8", b"ofNatTruncate"), PrimSafety::WrappingOrTrunc, d256(0xb6885fcdd51f7e25u64, 0xc2e528666ff0811au64, 0x0e1a40773f23f803u64, 0x51ac5bc32608f504u64)),
        PrimKey::U16Truncate => pin_row(b"u16.truncate", kname2(b"UInt16", b"ofNatTruncate"), PrimSafety::WrappingOrTrunc, d256(0x31a8978f3881bff5u64, 0x997befa7b7420974u64, 0xcb971c1b66a9e207u64, 0xb078c5dc5cd06dc3u64)),
        PrimKey::U32Truncate => pin_row(b"u32.truncate", kname2(b"UInt32", b"ofNatTruncate"), PrimSafety::WrappingOrTrunc, d256(0xe0db260a0f62e22du64, 0xe18e9362294d0ce5u64, 0xd5fe4c704761e758u64, 0xe39c58b14672c44fu64)),
        PrimKey::U64Truncate => pin_row(b"u64.truncate", kname2(b"UInt64", b"ofNatTruncate"), PrimSafety::WrappingOrTrunc, d256(0xc154f099781aa44eu64, 0x85f983425af6d17eu64, 0x609b7952bc3089e8u64, 0x032aab8c05e86375u64)),
        PrimKey::UsizeTruncate => pin_row(b"usize.truncate", kname2(b"USize", b"ofNatTruncate"), PrimSafety::WrappingOrTrunc, d256(0xacaea0f27d185ca5u64, 0xf9b8e39323fb455au64, 0x9f550ed58bcb833cu64, 0xbc37c574e57ce691u64)),
        PrimKey::I8Truncate => pin_row(b"i8.truncate", kname2(b"Int8", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0x9f8e32be7d84ddfdu64, 0x50ebb41172b44153u64, 0x9c82af292fbd395du64, 0x5f830461bf8bafceu64)),
        PrimKey::I16Truncate => pin_row(b"i16.truncate", kname2(b"Int16", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xc920c194987cdf6bu64, 0xc466220ea217c393u64, 0xa628b8afd25db711u64, 0x167c04eaf812c8c0u64)),
        PrimKey::I32Truncate => pin_row(b"i32.truncate", kname2(b"Int32", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0x55bf0faab2508bf7u64, 0x3577199e692ab61eu64, 0x73bde6b5a770fbcbu64, 0xdcac66aa2135d2e1u64)),
        PrimKey::I64Truncate => pin_row(b"i64.truncate", kname2(b"Int64", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xb32b7425cde2318au64, 0xc76ef1b937f4a170u64, 0x902e7540cc0288c2u64, 0x7f1c8793cbedaeacu64)),
        PrimKey::IsizeTruncate => pin_row(b"isize.truncate", kname2(b"ISize", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xfa27b7355a250291u64, 0x6b3fc3fc8c02776au64, 0x70ba52bd887b799bu64, 0x2b3829ad60b03c07u64)),
        PrimKey::U8CastSigned => pin_row(b"u8.cast_signed", kname2(b"Int8", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0x9f8e32be7d84ddfdu64, 0x50ebb41172b44153u64, 0x9c82af292fbd395du64, 0x5f830461bf8bafceu64)),
        PrimKey::U16CastSigned => pin_row(b"u16.cast_signed", kname2(b"Int16", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xc920c194987cdf6bu64, 0xc466220ea217c393u64, 0xa628b8afd25db711u64, 0x167c04eaf812c8c0u64)),
        PrimKey::U32CastSigned => pin_row(b"u32.cast_signed", kname2(b"Int32", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0x55bf0faab2508bf7u64, 0x3577199e692ab61eu64, 0x73bde6b5a770fbcbu64, 0xdcac66aa2135d2e1u64)),
        PrimKey::U64CastSigned => pin_row(b"u64.cast_signed", kname2(b"Int64", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xb32b7425cde2318au64, 0xc76ef1b937f4a170u64, 0x902e7540cc0288c2u64, 0x7f1c8793cbedaeacu64)),
        PrimKey::UsizeCastSigned => pin_row(b"usize.cast_signed", kname2(b"ISize", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xfa27b7355a250291u64, 0x6b3fc3fc8c02776au64, 0x70ba52bd887b799bu64, 0x2b3829ad60b03c07u64)),
        PrimKey::I8CastUnsigned => pin_row(b"i8.cast_unsigned", kname2(b"UInt8", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xa46e6364f8ad1fb3u64, 0x2539f7752e949c57u64, 0x42ea7fbb97068899u64, 0xb502db9bf5050f46u64)),
        PrimKey::I16CastUnsigned => pin_row(b"i16.cast_unsigned", kname2(b"UInt16", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xa15628dd005a9853u64, 0xd5a93f5b7b46fe35u64, 0x814b18aec34ed861u64, 0x9bdcbf1fc1cb0038u64)),
        PrimKey::I32CastUnsigned => pin_row(b"i32.cast_unsigned", kname2(b"UInt32", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xf8c06a6ef991c546u64, 0x461b73c9e93104f7u64, 0xb0eece92786b6092u64, 0xa8601cb89418e566u64)),
        PrimKey::I64CastUnsigned => pin_row(b"i64.cast_unsigned", kname2(b"UInt64", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0xbad89a7ea9dacfd4u64, 0x87fd66bc1ebf7b0bu64, 0xae39fa29af9a13ffu64, 0xa6c4cb2eaf5abea6u64)),
        PrimKey::IsizeCastUnsigned => pin_row(b"isize.cast_unsigned", kname2(b"USize", b"ofBitVec"), PrimSafety::WrappingOrTrunc, d256(0x9ea7179b3efd5028u64, 0x42c17ce6770a3e92u64, 0xa33e8e0d1bcaab5du64, 0x1d8d5246a2dd011fu64)),
        PrimKey::SliceLen => pin_row(b"slice.len", kname2(b"List", b"length"), PrimSafety::Total, d256(0xb8338f29f0965f94u64, 0xaa7defce91878973u64, 0x8625b9d021b07002u64, 0xcc29d9e7cf341647u64)),
        PrimKey::SliceIndexChk => pin_row(b"slice.index_chk", kname2(b"List", b"get"), PrimSafety::Checked, d256(0x51a23529bd8ea095u64, 0x2fa2da5ee25da4c1u64, 0xf89621a54b99e6fcu64, 0x65f879509cfbdaf6u64)),
        PrimKey::SliceUpdateChk => pin_row(b"slice.update_chk", kname2(b"List", b"set"), PrimSafety::Checked, d256(0xc0eb818defcc4553u64, 0x07a64cef56276ad2u64, 0x53b65d0fe14b8886u64, 0x58e3ed825e1f1b6eu64)),
        PrimKey::SliceSubSliceChk => pin_row(b"slice.sub_slice_chk", kname2(b"List", b"extract"), PrimSafety::Checked, d256(0xf16c7419cc95e0c0u64, 0xbc02afa49c3b4c5eu64, 0x20ee4796189a16dbu64, 0x85aa32506e332e5eu64)),
        PrimKey::SliceGetUnchecked => pin_row(b"slice.get_unchecked", kname2(b"List", b"getD"), PrimSafety::UncheckedIndex, d256(0x2e35c486eeffa737u64, 0x2a2b3ae5f36de6b1u64, 0xdab23e6f5d3626c8u64, 0xa136524560075225u64)),
        PrimKey::SliceUpdateUnchecked => pin_row(b"slice.update_unchecked", kname2(b"List", b"set"), PrimSafety::UncheckedIndex, d256(0xc0eb818defcc4553u64, 0x07a64cef56276ad2u64, 0x53b65d0fe14b8886u64, 0x58e3ed825e1f1b6eu64)),
        PrimKey::SliceSubSliceUnchecked => pin_row(b"slice.sub_slice_unchecked", kname2(b"List", b"extract"), PrimSafety::UncheckedIndex, d256(0xf16c7419cc95e0c0u64, 0xbc02afa49c3b4c5eu64, 0x20ee4796189a16dbu64, 0x85aa32506e332e5eu64)),
        PrimKey::StrLen => pin_row(b"str.len", kname2(b"String", b"utf8ByteSize"), PrimSafety::Total, d256(0xa08b44237ab7d7bcu64, 0x99d58a3fcb0f646bu64, 0x06632e70cea13286u64, 0x4135f1e4400698ecu64)),
        PrimKey::StrAsBytes => pin_row(b"str.as_bytes", kname2(b"String", b"toUTF8"), PrimSafety::Total, d256(0xdcf40d854e2a1d4au64, 0x8d72c6576ad29cadu64, 0x9e2548f09da39fc6u64, 0x21b6a48c69780575u64)),
        PrimKey::StrSubSliceChk => pin_row(b"str.sub_slice_chk", kname2(b"String", b"extract"), PrimSafety::Checked, d256(0x09115e89da1c6c1au64, 0xaa014475285600b7u64, 0xb806da0867d5aff5u64, 0xb1fed6a8f354bbacu64)),
        PrimKey::ArrayLen => pin_row(b"array.len", kname2(b"List", b"length"), PrimSafety::Total, d256(0xb8338f29f0965f94u64, 0xaa7defce91878973u64, 0x8625b9d021b07002u64, 0xcc29d9e7cf341647u64)),
        PrimKey::ArrayIndexChk => pin_row(b"array.index_chk", kname2(b"List", b"get"), PrimSafety::Checked, d256(0x51a23529bd8ea095u64, 0x2fa2da5ee25da4c1u64, 0xf89621a54b99e6fcu64, 0x65f879509cfbdaf6u64)),
        PrimKey::ArrayUpdateChk => pin_row(b"array.update_chk", kname2(b"List", b"set"), PrimSafety::Checked, d256(0xc0eb818defcc4553u64, 0x07a64cef56276ad2u64, 0x53b65d0fe14b8886u64, 0x58e3ed825e1f1b6eu64)),
        PrimKey::ArraySplat => pin_row(b"array.splat", kname3(b"Pcb", b"CoreOp", b"ArrSplat"), PrimSafety::Total, d256(0x661a8516c980ff77u64, 0xf99f9c2d878f3b61u64, 0x53e165291cc5ec25u64, 0x78c73e14aabad8d5u64)),
        PrimKey::PtrLoad => pin_row(b"ptr.load", kname3(b"Pcb", b"CoreOp", b"Load"), PrimSafety::TokenMem, d256(0xa83e67d873eb2dabu64, 0x5f6b9942d8c67561u64, 0x6ae01a9e0ae8acf1u64, 0xd45a9240a9515cf9u64)),
        PrimKey::PtrStore => pin_row(b"ptr.store", kname3(b"Pcb", b"CoreOp", b"Store"), PrimSafety::TokenMem, d256(0xb0293ad2964a5368u64, 0x5f1d2db05474297bu64, 0x3f8c0f299212da29u64, 0x8a5b622930e3c788u64)),
        PrimKey::PtrAdd => pin_row(b"ptr.add", kname3(b"Pcb", b"CoreOp", b"PtrAdd"), PrimSafety::TokenMem, d256(0x9ab6428731a5702cu64, 0x0876d0a426e986f8u64, 0xaf5abcd5d23fef32u64, 0x99f78138345e1046u64)),
        PrimKey::PtrAddr => pin_row(b"ptr.addr", kname2(b"USize", b"ofNat"), PrimSafety::TokenMem, d256(0x046a69f998b1b550u64, 0x2591d82c0e65021au64, 0xb1cdefb511578c97u64, 0xc53865503058b474u64)),
        PrimKey::TokCellsSplit => pin_row(b"tok.cells_split", kname3(b"Pcb", b"TokPrim", b"Split"), PrimSafety::TokenMem, d256(0xa0b3e6ce309caaddu64, 0x3f244534ec0453e8u64, 0xbca39e276bdb3f21u64, 0xcd2579f912850637u64)),
        PrimKey::TokCellsJoin => pin_row(b"tok.cells_join", kname3(b"Pcb", b"TokPrim", b"Join"), PrimSafety::TokenMem, d256(0x5445fdcee174d1f3u64, 0xa65a6607c954fdacu64, 0x8ad4e41d839e772au64, 0xc214ea7ed78b4ab5u64)),
        PrimKey::TokBytesSplit => pin_row(b"tok.bytes_split", kname3(b"Pcb", b"TokPrim", b"Split"), PrimSafety::TokenMem, d256(0xa0b3e6ce309caaddu64, 0x3f244534ec0453e8u64, 0xbca39e276bdb3f21u64, 0xcd2579f912850637u64)),
        PrimKey::TokBytesJoin => pin_row(b"tok.bytes_join", kname3(b"Pcb", b"TokPrim", b"Join"), PrimSafety::TokenMem, d256(0x5445fdcee174d1f3u64, 0xa65a6607c954fdacu64, 0x8ad4e41d839e772au64, 0xc214ea7ed78b4ab5u64)),
        PrimKey::TokTake => pin_row(b"tok.take", kname3(b"Pcb", b"TokPrim", b"Take"), PrimSafety::TokenMem, d256(0x4cc231aace59abebu64, 0xdecbffd5c1ebf228u64, 0x24677c0912f50e17u64, 0x96e11d1be8cbab87u64)),
        PrimKey::TokPut => pin_row(b"tok.put", kname3(b"Pcb", b"TokPrim", b"PutElem"), PrimSafety::TokenMem, d256(0xc58aaf97e55e66f9u64, 0x84b93ceb5d12cff7u64, 0x95d304c2e9cc8978u64, 0xf076c4dcc3e68149u64)),
        PrimKey::TokFreeze => pin_row(b"tok.freeze", kname3(b"Pcb", b"TokPrim", b"Freeze"), PrimSafety::TokenMem, d256(0x7f61c80c4c1b4f75u64, 0x5e2740f8acc1cb82u64, 0x971c72070eb2b07cu64, 0xe29d34554d8e145cu64)),
        PrimKey::TokThaw => pin_row(b"tok.thaw", kname3(b"Pcb", b"TokPrim", b"Thaw"), PrimSafety::TokenMem, d256(0xf41c18c2999dbf88u64, 0x6bd76c1e1a0df716u64, 0x59938bade1a92745u64, 0xccce8d7ea35e7d86u64)),
        PrimKey::TokSliceOf => pin_row(b"tok.slice_of", kname3(b"Pcb", b"CoreOp", b"SliceOf"), PrimSafety::TokenMem, d256(0x4248eca4078382c6u64, 0x8229269dcd183c7au64, 0x84f18cc933ca43c9u64, 0xaf209d4868270b17u64)),
        PrimKey::Select => pin_row(b"select", kname3(b"Pcb", b"CoreOp", b"Select"), PrimSafety::Total, d256(0x9fda27c6d53a995bu64, 0x6f7acb8dcd2a643cu64, 0xcfb8a2fed2494291u64, 0x300d337962ff165cu64)),
        PrimKey::Trap => pin_row(b"trap", kname3(b"Pcb", b"Term", b"Trap"), PrimSafety::ControlTrap, d256(0xacb5f674b2641b81u64, 0x1626b9133dd33dd0u64, 0xe17a4bca41e5921eu64, 0xd7d928f25af08723u64)),
        PrimKey::Unreachable => pin_row(b"unreachable", kname3(b"Pcb", b"TrapKind", b"Unreachable"), PrimSafety::ControlTrap, d256(0x544311f52e03b651u64, 0xe4edb07251919642u64, 0x75bf3c948b960f48u64, 0x128ac87fc41fb8c6u64)),
    }
}

/// Operational safety classification of `k` in O(1).
pub open(pub) fn prim_safety(k: &PrimKey) -> (s: PrimSafety)
    ensures s == prim_entry(k).safety
{
    prim_entry(k).safety
}

/// Canonical `#[prim("..")]` byte spelling of `k`.
pub open(pub) fn prim_key_bytes(k: &PrimKey) -> (b: &'static [u8])
    ensures b == prim_entry(k).key
{
    prim_entry(k).key
}

/// Unified key summing `PrimKey` (`340` primitives) and `WellKnown` (`53` kernel constants).
pub enum PinKey {
    Prim(PrimKey),
    WellKnown(WellKnown),
}

/// Unified lookup across all `393` closed entries (`PrimKey` + `WellKnown`).
pub open(pub) fn pin_entry(k: &PinKey) -> (e: PinEntry)
    ensures 1u8 <= e.kernel_name.len && e.kernel_name.len <= 3u8
    ensures digest256_is_nonzero(&e.def_hash)
{
    match k {
        PinKey::Prim(pk) => prim_entry(pk),
        PinKey::WellKnown(wk) => well_known_entry(wk),
    }
}

/// 1-component `«Quot.sound»` (`["Quot.sound"]`) is rejected by structured-name axiom comparison.
pub law single_component_escaped_quotsound_rejected()
    ensures !is_allowed_axiom_name(&kname1(b"Quot.sound"))
    by crush([is_allowed_axiom_name, kernel_name_eq, kname1, kname2]);

/// 2-component `Quot.sound` (`["Quot", "sound"]`) and 1-component `propext` are accepted.
pub law strict_two_axioms_accepted()
    ensures is_allowed_axiom_name(&kname1(b"propext"))
    ensures is_allowed_axiom_name(&kname2(b"Quot", b"sound"))
{
    by crush([is_allowed_axiom_name, kernel_name_eq, name_seg_eq, bytes_eq, kname1, kname2])
}

/// Every pinned well-known kernel constant carries a non-zero 256-bit definition hash.
pub law well_known_hashes_are_nonzero(w: WellKnown)
    ensures digest256_is_nonzero(&well_known_entry(&w).def_hash)
    by crush([well_known_entry, digest256_is_nonzero, pin_row, d256]);
