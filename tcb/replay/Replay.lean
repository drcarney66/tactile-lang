import Lean
set_option autoImplicit false
namespace Tcb.Replay
open Lean

/-! # Section 1: Pure-Lean FIPS 180-4 SHA-256 & Injective Constant Definition Hashing -/
namespace Sha256
private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

def hash (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let rem := (msg.size + 9) % 64
  let padZero := if rem == 0 then 0 else 64 - rem
  let mut padded := (ByteArray.emptyWithCapacity (msg.size + 9 + padZero) ++ msg).push 0x80
  for _ in [:padZero] do padded := padded.push 0
  for i in [:8] do padded := padded.push ((bitLen >>> ((7 - i) * 8).toUInt64) &&& (0xff : UInt64)).toUInt8
  let mut h0 : UInt32 := 0x6a09e667; let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372; let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f; let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab; let mut h7 : UInt32 := 0x5be0cd19
  for b in [:padded.size / 64] do
    let base := b * 64
    let mut w := Array.replicate 64 (0 : UInt32)
    for i in [:16] do
      let o := base + i * 4
      let v := (padded.get! o).toUInt32 <<< 24 ||| (padded.get! (o + 1)).toUInt32 <<< 16 |||
               (padded.get! (o + 2)).toUInt32 <<< 8 ||| (padded.get! (o + 3)).toUInt32
      w := w.set! i v
    for i in [16:64] do
      let (w15, w2) := (w[i - 15]!, w[i - 2]!)
      let s0 := rotr w15 7 ^^^ rotr w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr w2 17 ^^^ rotr w2 19 ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0; let mut b1 := h1; let mut c := h2; let mut d := h3
    let mut e := h4; let mut f := h5; let mut g := h6; let mut h := h7
    for i in [:64] do
      let s1 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let t1 := h + s1 + ch + kTable[i]! + w[i]!
      let s0 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
      let maj := (a &&& b1) ^^^ (a &&& c) ^^^ (b1 &&& c)
      h := g; g := f; f := e; e := d + t1; d := c; c := b1; b1 := a; a := t1 + s0 + maj
    h0 := h0 + a; h1 := h1 + b1; h2 := h2 + c; h3 := h3 + d
    h4 := h4 + e; h5 := h5 + f; h6 := h6 + g; h7 := h7 + h
  let mut out := ByteArray.emptyWithCapacity 32
  for word in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    out := ((out.push ((word >>> 24) &&& 0xff).toUInt8).push ((word >>> 16) &&& 0xff).toUInt8).push
             ((word >>> 8) &&& 0xff).toUInt8 |>.push (word &&& 0xff).toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (97 + (n.toNat - 10))
def hex (ba : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.emptyWithCapacity (ba.size * 2)
  for i in [:ba.size] do
    let b := ba.get! i
    chars := (chars.push (hexDigit (b >>> 4))).push (hexDigit (b &&& (0x0f : UInt8)))
  return String.ofList chars.toList
def hashHex (msg : ByteArray) : String := hex (hash msg)
end Sha256

def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | .app f a => .app (stripMData f) (stripMData a)
  | .lam n d b bi => .lam n (stripMData d) (stripMData b) bi
  | .forallE n d b bi => .forallE n (stripMData d) (stripMData b) bi
  | .letE n t v b nd => .letE n (stripMData t) (stripMData v) (stripMData b) nd
  | .proj t i s => .proj t i (stripMData s)
  | e => e

private def pushU32LE (b : ByteArray) (n : Nat) : ByteArray :=
  let u := n.toUInt32
  (((b.push (u &&& 0xff).toUInt8).push ((u >>> 8) &&& 0xff).toUInt8).push
    ((u >>> 16) &&& 0xff).toUInt8).push ((u >>> 24) &&& 0xff).toUInt8

private def pushU64LE (b : ByteArray) (n : Nat) : ByteArray := Id.run do
  let u := n.toUInt64
  let mut out := b
  for i in [:8] do out := out.push ((u >>> (i * 8).toUInt64) &&& (0xff : UInt64)).toUInt8
  return out

private def pushBytes (b bs : ByteArray) : ByteArray := pushU32LE b bs.size ++ bs
private def pushStr (b : ByteArray) (s : String) : ByteArray := pushBytes b s.toUTF8
private def encodeBool (b : ByteArray) (v : Bool) : ByteArray := b.push (if v then 1 else 0)

/-- Injective encoding of structured `Lean.Name` components (never flattened strings). -/
def encodeName (b : ByteArray) : Name → ByteArray
  | .anonymous => b.push 0x00 | .str pre s => pushStr (encodeName (b.push 0x01) pre) s
  | .num pre i => pushU64LE (encodeName (b.push 0x02) pre) i
private def encodeNames (b : ByteArray) (ns : List Name) : ByteArray := ns.foldl encodeName (pushU32LE b ns.length)
private def findLvlIdx : List Name → Name → Nat → Option Nat
  | [], _, _ => none | p :: rest, n, i => if p == n then some i else findLvlIdx rest n (i + 1)
private def encodeLevel (ps : List Name) (b : ByteArray) : Level → ByteArray
  | .zero => b.push 0x00 | .succ l => encodeLevel ps (b.push 0x01) l
  | .max l1 l2 => encodeLevel ps (encodeLevel ps (b.push 0x02) l1) l2
  | .imax l1 l2 => encodeLevel ps (encodeLevel ps (b.push 0x03) l1) l2
  | .param n => match findLvlIdx ps n 0 with | some idx => pushU32LE (b.push 0x04) idx | none => encodeName (b.push 0x05) n
  | .mvar id => encodeName (b.push 0x06) id.name
private def encodeLevels (ps : List Name) (b : ByteArray) (ls : List Level) : ByteArray :=
  ls.foldl (encodeLevel ps) (pushU32LE b ls.length)

private def encodeExpr (ps : List Name) (b : ByteArray) : Expr → ByteArray
  | .mdata _ e => encodeExpr ps b e
  | .bvar idx => pushU64LE (b.push 0x01) idx
  | .fvar id => encodeName (b.push 0x02) id.name
  | .mvar id => encodeName (b.push 0x03) id.name
  | .sort u => encodeLevel ps (b.push 0x04) u
  | .const c us => encodeLevels ps (encodeName (b.push 0x05) c) us
  | .app f a => encodeExpr ps (encodeExpr ps (b.push 0x06) f) a
  | .lam _ ty body _ => encodeExpr ps (encodeExpr ps (b.push 0x07) ty) body
  | .forallE _ ty body _ => encodeExpr ps (encodeExpr ps (b.push 0x08) ty) body
  | .letE _ ty val body _ => encodeExpr ps (encodeExpr ps (encodeExpr ps (b.push 0x09) ty) val) body
  | .lit (.natVal n) => pushStr (b.push 0x0a) (toString n)
  | .lit (.strVal s) => pushStr (b.push 0x0b) s
  | .proj tyName idx s => encodeExpr ps (pushU64LE (encodeName (b.push 0x0c) tyName) idx) s

private def encodeHints (b : ByteArray) : ReducibilityHints → ByteArray
  | .opaque => b.push 0x00 | .abbrev => b.push 0x01 | .regular h => pushU32LE (b.push 0x02) h.toNat
private def encodeSafety (b : ByteArray) : DefinitionSafety → ByteArray
  | .unsafe => b.push 0x00 | .safe => b.push 0x01 | .partial => b.push 0x02
private def encodeQuotKind (b : ByteArray) : QuotKind → ByteArray
  | .type => b.push 0x00 | .ctor => b.push 0x01 | .lift => b.push 0x02 | .ind => b.push 0x03

/-- Canonical injective encoding of a kernel `ConstantInfo`. -/
def encodeConstantInfo (ci : ConstantInfo) : ByteArray :=
  let ps := ci.levelParams
  let b := encodeExpr ps (pushU32LE (encodeName (ByteArray.emptyWithCapacity 256) ci.name) ps.length) ci.type
  match ci with
  | .axiomInfo v => encodeBool (b.push 0x10) v.isUnsafe
  | .defnInfo v => encodeSafety (encodeHints (encodeExpr ps (b.push 0x11) v.value) v.hints) v.safety
  | .thmInfo v => encodeExpr ps (b.push 0x12) v.value
  | .opaqueInfo v => encodeBool (encodeExpr ps (b.push 0x13) v.value) v.isUnsafe
  | .quotInfo v => encodeQuotKind (b.push 0x14) v.kind
  | .inductInfo v =>
    let b := encodeNames (encodeNames (pushU32LE (pushU32LE (b.push 0x15) v.numParams) v.numIndices) v.all) v.ctors
    encodeBool (encodeBool (encodeBool (pushU32LE b v.numNested) v.isRec) v.isUnsafe) v.isReflexive
  | .ctorInfo v =>
    encodeBool (pushU32LE (pushU32LE (pushU32LE (encodeName (b.push 0x16) v.induct) v.cidx) v.numParams) v.numFields) v.isUnsafe
  | .recInfo v =>
    let b := pushU32LE (pushU32LE (pushU32LE (pushU32LE (encodeNames (b.push 0x17) v.all) v.numParams)
               v.numIndices) v.numMotives) v.numMinors
    let b := v.rules.foldl (fun acc r =>
      encodeExpr ps (pushU32LE (encodeName acc r.ctor) r.nfields) r.rhs) (pushU32LE b v.rules.length)
    encodeBool (encodeBool b v.k) v.isUnsafe

def constDefHash (ci : ConstantInfo) : String := Sha256.hashHex (encodeConstantInfo ci)

/-! # Section 2: Structured Axiom Policy, Pinned Hashes, Field Comparators & Theorems -/

def propextName : Name := .str .anonymous "propext"
def quotSoundName : Name := .str (.str .anonymous "Quot") "sound"

/-- Strict two-axiom allowlist over structured `Lean.Name` components (never flattened strings). -/
def isAllowedAxiom (n : Name) : Bool := n == propextName || n == quotSoundName

def bvarMaxExclusive : Nat := 4294967295
def validBVarIdx (idx : Nat) : Bool := decide (idx < bvarMaxExclusive)

/-- Exact field-by-field comparison of kernel-derived vs exported `InductiveVal`. -/
def indValMatches (derived exported : InductiveVal) : Bool :=
  derived.name == exported.name && derived.levelParams == exported.levelParams &&
  derived.type == exported.type && derived.numParams == exported.numParams &&
  derived.numIndices == exported.numIndices && derived.all == exported.all &&
  derived.ctors == exported.ctors && derived.numNested == exported.numNested &&
  derived.isRec == exported.isRec && derived.isReflexive == exported.isReflexive &&
  derived.isUnsafe == exported.isUnsafe

/-- Exact field-by-field comparison of kernel-derived vs exported `ConstructorVal`. -/
def ctorValMatches (derived exported : ConstructorVal) : Bool :=
  derived.name == exported.name && derived.levelParams == exported.levelParams &&
  derived.type == exported.type && derived.induct == exported.induct &&
  derived.cidx == exported.cidx && derived.numParams == exported.numParams &&
  derived.numFields == exported.numFields && derived.isUnsafe == exported.isUnsafe

/-- Metadata field-by-field comparison of kernel-derived vs exported `RecursorVal`. -/
def recValMetaMatches (derived exported : RecursorVal) : Bool :=
  derived.name == exported.name && derived.all == exported.all &&
  derived.numParams == exported.numParams && derived.numIndices == exported.numIndices &&
  derived.numMotives == exported.numMotives && derived.numMinors == exported.numMinors &&
  derived.k == exported.k && derived.isUnsafe == exported.isUnsafe &&
  derived.levelParams.length == exported.levelParams.length &&
  derived.rules.length == exported.rules.length

private def rulesMatch (dLvls : List Name) (substLvls : List Level) :
    List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | dr :: drs, er :: ers =>
    dr.ctor == er.ctor && dr.nfields == er.nfields &&
    (dr.rhs.instantiateLevelParams dLvls substLvls).eqv er.rhs &&
    rulesMatch dLvls substLvls drs ers
  | _, _ => false

/-- Complete `RecursorVal` comparison (metadata + universe suffix + type + every rule). -/
def recValMatches (indLvls : List Name) (derived exported : RecursorVal) : Bool :=
  recValMetaMatches derived exported &&
  decide exported.levelParams.Nodup && indLvls.isSuffixOf exported.levelParams &&
  let substLvls := exported.levelParams.map mkLevelParam
  (derived.type.instantiateLevelParams derived.levelParams substLvls).eqv exported.type &&
  rulesMatch derived.levelParams substLvls derived.rules exported.rules

/-- Metadata field-by-field comparison of kernel-derived vs exported `QuotVal`. -/
def quotValMetaMatches (derived exported : QuotVal) : Bool :=
  derived.name == exported.name && derived.kind == exported.kind &&
  derived.levelParams.length == exported.levelParams.length

/-- Complete `QuotVal` comparison (name, kind, universe parameters, and type). -/
def quotValMatches (derived exported : QuotVal) : Bool :=
  quotValMetaMatches derived exported && decide exported.levelParams.Nodup &&
  let substLvls := exported.levelParams.map mkLevelParam
  (derived.type.instantiateLevelParams derived.levelParams substLvls).eqv exported.type

theorem spoof_quot_sound_rejected :
    isAllowedAxiom (.str .anonymous "Quot.sound") = false := rfl

theorem evil_ax_no_collision :
    Name.str .anonymous "evil.ax" ≠ Name.str (Name.str .anonymous "evil") "ax" ∧
    isAllowedAxiom (.str .anonymous "evil.ax") = false := by decide

theorem allowed_axioms_exact (n : Name) :
    isAllowedAxiom n = true ↔ (n = propextName ∨ n = quotSoundName) := by
  unfold isAllowedAxiom; simp [Bool.or_eq_true, beq_iff_eq]

theorem validBVar_iff_lt_u32_max (idx : Nat) :
    validBVarIdx idx = true ↔ idx < 4294967295 := by
  unfold validBVarIdx bvarMaxExclusive; exact decide_eq_true_iff

theorem validBVar_rejects_u32_max : validBVarIdx 4294967295 = false := rfl

theorem indValMatches_sound (a b : InductiveVal) (h : indValMatches a b = true) :
    a.isRec = b.isRec ∧ a.isReflexive = b.isReflexive ∧ a.numNested = b.numNested ∧
    a.numParams = b.numParams ∧ a.numIndices = b.numIndices ∧ a.isUnsafe = b.isUnsafe := by
  unfold indValMatches at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hnp⟩, hni⟩, _⟩, _⟩, hnn⟩, hrec⟩, hrefl⟩, huns⟩
  exact ⟨hrec, hrefl, hnn, hnp, hni, huns⟩

theorem recValMetaMatches_sound (a b : RecursorVal) (h : recValMetaMatches a b = true) :
    a.k = b.k ∧ a.numParams = b.numParams ∧ a.numIndices = b.numIndices ∧
    a.numMotives = b.numMotives ∧ a.numMinors = b.numMinors ∧
    a.isUnsafe = b.isUnsafe ∧ a.rules.length = b.rules.length := by
  unfold recValMetaMatches at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hnp⟩, hni⟩, hnmot⟩, hnmin⟩, hk⟩, huns⟩, _⟩, hrules⟩
  exact ⟨hk, hnp, hni, hnmot, hnmin, huns, hrules⟩

private theorem quotKind_eq_of_beq {x y : QuotKind} (h : (x == y) = true) : x = y := by
  cases x <;> cases y <;> cases h <;> rfl

theorem quotValMetaMatches_sound (a b : QuotVal) (h : quotValMetaMatches a b = true) :
    a.name = b.name ∧ a.kind = b.kind ∧ a.levelParams.length = b.levelParams.length := by
  unfold quotValMetaMatches at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hname, hkind⟩, hlen⟩
  exact ⟨eq_of_beq hname, quotKind_eq_of_beq hkind, eq_of_beq hlen⟩

/-- Pinned SHA-256 of the clean 0-unsafe Lean 4.35.0 `Init` base closure. -/
def pinnedInitClosureSha256 : String :=
  "d3a0ac9f36beb2c3f31354e79e8544a10301641d35e54eaf12ed41c232836c0b"

/-- Pinned Lean 4.35.0 well-known constant definition hashes (SHA-256 of `encodeConstantInfo`). -/
def t9PinnedHashes : Array (Name × String) := #[
  (`Eq, "344714dfc20df378c31d3369b7b1ef7c2e75bd0d5ce74bf2fc3faa30b7d11bdb"), (`Eq.refl, "aa708fcc0fe3b4692a90486d92d9a4dca56578e0c92a0be18a37cfa6635b8b83"),
  (`Eq.rec, "3ccdb0328d79f45c74f43b9394d1452672b322ff7c1d28de6ced8fb6371f5e64"), (`Quot, "b28c50d793f9203b1e8489ca1838a9af4827f79be00df3ad42fc0dc524755b50"),
  (`Quot.mk, "2494c6130b726629cfb79cffe8bc9759daac395fa328a543f6a7f98b759e1677"), (`Quot.lift, "37cadb39b2270e9ca74849406c3ee29fba107fa326d4c905f1412617fe99d97c"),
  (`Quot.ind, "e23437a77c564f3d13cc1f947dc911126bfc6c876eca4f5bf947a731e74c142b"), (`Quot.sound, "1a901dedb621084031efe786ef1831cd36bc1cd904b2a7dfd87a397bc24b5289"),
  (`propext, "5401bd4be1630041c549663e86e28a389b462a7bfb77694fdb1a59842e69f155"), (`True, "8a0847ba6c17291469ee9372bb10192aac87f77c17ba48476a6d431833c69c6a"),
  (`True.intro, "15d3be13b0e4b2d78e79558ca26efa11fb792dfc47c629d4d33ed512b4c7ec4b"), (`False, "486c1f08f558e2b95eb2de8d2be0a65153ec3dbd1397fc95c336eeec87150703"),
  (`Bool, "9be318e412b1b215aa0a025e8a137eeb3c0079c4b639ef9936c77fdea1d96c34"), (`Bool.false, "75618ffcf486bb8c457152e476d95c271bc588210c97e18d07dbc73fd0e7b47d"),
  (`Bool.true, "88b53fa2fc7207505d1c8ce44aa6b8003e40ae4b3c470f5057ef12460a384410"), (`Nat, "820f1ab295bdc1519d9ff6814ad27eee555140a325d15a2c596372f59420dd0f"),
  (`Nat.zero, "d0c172c02f9a6286eb6819a3db2dacdc9fa418f33cc7833ce498994382e13737"), (`Nat.succ, "711972993d023a4f873845f0160077141f5e9c6d235127056b0fb9f542f75990"),
  (`Nat.rec, "7626531779144f69e7212812814eebbb69ec397c53302641ebc194fce8181fe6"), (`Nat.add, "6aa80c960c7f459c0148440ef500145ebd8eb842c8fcfb8d5b5fd3fc2bd93a53"),
  (`Nat.sub, "32f342cc659f92c06d8e8762ef37090d0af780c929cdfcd0d2837e564d39a41f"), (`Nat.mul, "00031aeeba478610901811894cd722904121b1f6a1b1049f5aefa7c796ef2f0c"),
  (`Nat.div, "b65cf8c599b83e691a6267ff055a0080f561c3e7ea1cf6c4a1391a90c1586edc"), (`Nat.mod, "b657c57513202ed9a1b281faf42fd59416cbac91fd6b7755c3dfd6d304c9b9e7"),
  (`Nat.pow, "1bf963eb51bcbd98e55250faa045aa142c7bd0c8ad9c852ef7ace52b3e86765f"), (`Nat.gcd, "91cb6f25e69e0f86321a7ace69e642ec4db63cee37ed5c2ed8673d58514ab13f"),
  (`Nat.beq, "284ef77664ab4e7d4a35cc0245f55581f121f81685cbad747ea4bc5332ff48b2"), (`Nat.ble, "d8fec8e0d1943da0fbef84a3e306a3a2a1e536bd8212f1e15a563f0207362b24"),
  (`Nat.land, "cba465a6f68d7a138f85655a00b3fcf9ce4068bceb347ce03798a8a4f5dbdf18"), (`Nat.lor, "aebb0e5320618e66915bd99119f306f9be14bec3aadcc0861f7534e7f25bf38e"),
  (`Nat.xor, "d75eddf70fd294e7340b448575a36d55f6c8e98fe7756ad0d6f364f81eebbb5d"), (`Nat.shiftLeft, "c8576accea6bea1c554db9036e1d6ebcdb6dc01c03a0806bb9b3ce2a21e6bce9"),
  (`Nat.shiftRight, "7d3718351b63b7e8ab3d7e6b74589ba4abcb2bc222d728fa39e9ffb7b2cdfa96"), (`List, "f0d4cd968eff23148dc7d8e77f6a20673fb7e9b5300c44b11babdebd99a0c172"),
  (`List.nil, "d9fa992570770f37fbd9f6bb4e0f4aaec8407c4a8b788213764e5b9c5bce7e64"), (`List.cons, "352963cc2e79c50a272de8d685f36d789b5402a94b3c2050799ad56c4debceec"),
  (`Char, "d7ec125c6a2126057b93d75a00ac15966faa95f8ed70ead9ab132592d5249be9"), (`Char.ofNat, "7e103a81540b1c5ec77b00120aa9b47e1a0410ca7331464d45c1d14f6226298a"),
  (`String, "3e3797b3d52b91aa08819b7834216d0686b2c70b3593bcdda17de854c7e05c37"), (`String.ofList, "bbd8b4f3231e2292330472533975baa894b2146c1de6edea8c7a9fca3b81fc9d"),
  (`UInt8, "a19e68fcac786c2f56f957bba7a2f4528d14e24bc9bf12e423ac94c8621a26a2"), (`UInt16, "4d9fe08b9ec011b0e1a9113287d36441241cbf6ebb06516a0f6fe20750343740"),
  (`UInt32, "d03b663b7774981bc1d24e867545d120369a44b0ddaea75f8538b656e01977c6"), (`UInt64, "04cefa4c251ca324fa0f90fb4d1b910666d27e42941c1aa435ed84e6e1863027"),
  (`BitVec, "0575f053841aad5010c0c3791ba30725674c914537634752f6c84955cff75499"), (`String.mk, "80125d2dbf28956f3d237a6a03031110b60c5d023b62b3ea2bf92d261de47669"),
  (`Int, "63edcfd06a8943a9e9e6c771b1d0d3ea67e7fb6239402306705f61a1b9a8ff54"), (`Int.ofNat, "6f313dc26f0ff07f09000411e11e306f4cd2d76aa6961b59c1731c344c93d0f3"),
  (`Int.negSucc, "3fd84079de468af3362e7c10a8fbe7ce2688db506b0894e147ee92d037ff50fa"), (`Int.tdiv, "7b15d99ec4c087b5178e43fbc25415d29acb59724c72bed779678545e10a0d2b"),
  (`Int.tmod, "9f62d4134d81c76a8220a770d2acffc0f992454a00745953d63f7fcd198e8aff"), (`Int.ediv, "1f6f24fff060a302cc65c52b4c19306b5934cca3994d3e4db5fb60aee295616e"),
  (`Int.emod, "6fc244cf225e2b19d024a8d840df2654e9d5c9a2f1edfb23c638fcbacef0c145")
]

def t9Map : Std.HashMap Name String := t9PinnedHashes.foldl (fun m (n, h) => m.insert n h) {}
def t9NatLitRequired : Array Name := #[`Nat, `Nat.zero, `Nat.succ, `Nat.rec]
def t9StrLitRequired : Array Name := #[`String, `String.ofList, `Char, `Char.ofNat, `List, `List.nil, `List.cons]
def t9CoreRequired : Array Name := t9PinnedHashes.map (·.1)

/-! # Section 3: Strict RFC 8259 / `lean4export 3.1.0` NDJSON Parser (Total, Zero `partial`) -/

inductive JVal where
  | null | bool (v : Bool) | num (v : Nat) | str (v : String)
  | arr (items : Array JVal) | obj (fields : Array (String × JVal))
  deriving Inhabited

@[inline] private def isJsonBlank (b : UInt8) : Bool := b == 0x20 || b == 0x09 || b == 0x0d

private def skipBlanks (bs : ByteArray) (hi : Nat) : Nat → Nat → Nat
  | 0, pos => pos
  | fuel + 1, pos => if pos < hi && isJsonBlank (bs.get! pos) then skipBlanks bs hi fuel (pos + 1) else pos

private def matchBytes (bs : ByteArray) (hi pos : Nat) : List UInt8 → Option Nat
  | [] => some pos
  | c :: cs => if pos < hi && bs.get! pos == c then matchBytes bs hi (pos + 1) cs else none

private def hexVal? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10) else none

private def readHex4 (bs : ByteArray) (hi pos : Nat) : Option (Nat × Nat) := do
  if pos + 4 > hi then none
  let a ← hexVal? (bs.get! pos); let b ← hexVal? (bs.get! (pos + 1))
  let c ← hexVal? (bs.get! (pos + 2)); let d ← hexVal? (bs.get! (pos + 3))
  some (((a * 16 + b) * 16 + c) * 16 + d, pos + 4)

private def decodeUtf8Char (bs : ByteArray) (hi pos : Nat) : Except String (Char × Nat) := do
  let b0 := bs.get! pos
  if b0 < 0x80 then return (Char.ofNat b0.toNat, pos + 1)
  else if b0 < 0xe0 then
    if pos + 2 > hi then throw "truncated UTF-8"
    let cp := ((b0.toNat &&& 0x1f) <<< 6) ||| ((bs.get! (pos + 1)).toNat &&& 0x3f)
    if !cp.isValidChar then throw "invalid UTF-8 scalar" else return (Char.ofNat cp, pos + 2)
  else if b0 < 0xf0 then
    if pos + 3 > hi then throw "truncated UTF-8"
    let cp := ((b0.toNat &&& 0x0f) <<< 12) ||| (((bs.get! (pos + 1)).toNat &&& 0x3f) <<< 6) |||
              ((bs.get! (pos + 2)).toNat &&& 0x3f)
    if !cp.isValidChar then throw "invalid UTF-8 scalar" else return (Char.ofNat cp, pos + 3)
  else
    if pos + 4 > hi then throw "truncated UTF-8"
    let cp := ((b0.toNat &&& 0x07) <<< 18) ||| (((bs.get! (pos + 1)).toNat &&& 0x3f) <<< 12) |||
              (((bs.get! (pos + 2)).toNat &&& 0x3f) <<< 6) ||| ((bs.get! (pos + 3)).toNat &&& 0x3f)
    if !cp.isValidChar then throw "invalid UTF-8 scalar" else return (Char.ofNat cp, pos + 4)

private def parseJStringBody (bs : ByteArray) (hi : Nat) :
    Nat → Nat → Array Char → Except String (String × Nat)
  | 0, _, _ => throw "JSON string exceeded fuel"
  | fuel + 1, pos, acc => do
    if pos ≥ hi then throw "unterminated JSON string"
    let b := bs.get! pos
    if b == 0x22 then return (String.ofList acc.toList, pos + 1)
    else if b == 0x5c then
      if pos + 1 ≥ hi then throw "unterminated JSON escape"
      let (esc, p2) := (bs.get! (pos + 1), pos + 2)
      if esc == 0x22 then parseJStringBody bs hi fuel p2 (acc.push '"')
      else if esc == 0x5c then parseJStringBody bs hi fuel p2 (acc.push '\\')
      else if esc == 0x2f then parseJStringBody bs hi fuel p2 (acc.push '/')
      else if esc == 0x62 then parseJStringBody bs hi fuel p2 (acc.push (Char.ofNat 8))
      else if esc == 0x66 then parseJStringBody bs hi fuel p2 (acc.push (Char.ofNat 12))
      else if esc == 0x6e then parseJStringBody bs hi fuel p2 (acc.push '\n')
      else if esc == 0x72 then parseJStringBody bs hi fuel p2 (acc.push '\r')
      else if esc == 0x74 then parseJStringBody bs hi fuel p2 (acc.push '\t')
      else if esc == 0x75 then
        let some (u1, p3) := readHex4 bs hi p2 | throw "invalid \\uXXXX escape"
        if u1 < 0xd800 || 0xe000 ≤ u1 then
          if !u1.isValidChar then throw "invalid Unicode scalar"
          parseJStringBody bs hi fuel p3 (acc.push (Char.ofNat u1))
        else if u1 < 0xdc00 then
          if p3 + 2 > hi || bs.get! p3 != 0x5c || bs.get! (p3 + 1) != 0x75 then throw "lone UTF-16 high surrogate"
          let some (u2, p4) := readHex4 bs hi (p3 + 2) | throw "invalid low surrogate \\uXXXX"
          if u2 < 0xdc00 || 0xe000 ≤ u2 then throw "invalid UTF-16 low surrogate"
          let cp := 0x10000 + (u1 - 0xd800) * 0x400 + (u2 - 0xdc00)
          if !cp.isValidChar then throw "invalid surrogate pair"
          parseJStringBody bs hi fuel p4 (acc.push (Char.ofNat cp))
        else throw "lone UTF-16 low surrogate"
      else throw "invalid JSON escape"
    else if b < 0x20 then throw "unescaped control character in JSON string"
    else
      let (ch, nextPos) ← decodeUtf8Char bs hi pos
      parseJStringBody bs hi fuel nextPos (acc.push ch)

private def parseJString (bs : ByteArray) (hi pos : Nat) : Except String (String × Nat) := do
  if pos ≥ hi || bs.get! pos != 0x22 then throw "expected JSON string"
  parseJStringBody bs hi (hi - pos) (pos + 1) #[]

private def parseDigitsLoop (bs : ByteArray) (hi : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, pos, acc => (acc, pos)
  | fuel + 1, pos, acc =>
    if pos < hi && 0x30 ≤ bs.get! pos && bs.get! pos ≤ 0x39 then
      parseDigitsLoop bs hi fuel (pos + 1) (acc * 10 + ((bs.get! pos).toNat - 0x30))
    else (acc, pos)

private def parseJNat (bs : ByteArray) (hi pos : Nat) : Except String (Nat × Nat) := do
  if pos ≥ hi then throw "expected JSON integer"
  let b := bs.get! pos
  if b == 0x30 then
    if pos + 1 < hi && 0x30 ≤ bs.get! (pos + 1) && bs.get! (pos + 1) ≤ 0x39 then throw "leading zero in JSON integer"
    return (0, pos + 1)
  else if 0x31 ≤ b && b ≤ 0x39 then return parseDigitsLoop bs hi (hi - pos) (pos + 1) (b.toNat - 0x30)
  else throw "invalid JSON non-negative integer"

mutual
private def parseJVal (bs : ByteArray) (hi : Nat) : Nat → Nat → Except String (JVal × Nat)
  | 0, _ => throw "JSON fuel exhausted"
  | fuel + 1, pos0 => do
    let pos := skipBlanks bs hi (hi - pos0) pos0
    if pos ≥ hi then throw "unexpected end of JSON line"
    let b := bs.get! pos
    if b == 0x22 then let (s, p') ← parseJString bs hi pos; return (.str s, p')
    else if b == 0x7b then
      let p1 := skipBlanks bs hi (hi - (pos + 1)) (pos + 1)
      if p1 < hi && bs.get! p1 == 0x7d then return (.obj #[], p1 + 1) else parseJObj bs hi fuel p1 #[]
    else if b == 0x5b then
      let p1 := skipBlanks bs hi (hi - (pos + 1)) (pos + 1)
      if p1 < hi && bs.get! p1 == 0x5d then return (.arr #[], p1 + 1) else parseJArr bs hi fuel p1 #[]
    else if b == 0x74 then
      let some p' := matchBytes bs hi pos [0x74, 0x72, 0x75, 0x65] | throw "expected true"
      return (.bool true, p')
    else if b == 0x66 then
      let some p' := matchBytes bs hi pos [0x66, 0x61, 0x6c, 0x73, 0x65] | throw "expected false"
      return (.bool false, p')
    else if b == 0x6e then
      let some p' := matchBytes bs hi pos [0x6e, 0x75, 0x6c, 0x6c] | throw "expected null"
      return (.null, p')
    else if 0x30 ≤ b && b ≤ 0x39 then let (n, p') ← parseJNat bs hi pos; return (.num n, p')
    else throw "unexpected token in JSON line"

private def parseJArr (bs : ByteArray) (hi : Nat) : Nat → Nat → Array JVal → Except String (JVal × Nat)
  | 0, _, _ => throw "JSON array fuel exhausted"
  | fuel + 1, pos, acc => do
    let (v, p1) ← parseJVal bs hi fuel pos
    let p2 := skipBlanks bs hi (hi - p1) p1
    if p2 ≥ hi then throw "unterminated JSON array"
    if bs.get! p2 == 0x5d then return (.arr (acc.push v), p2 + 1)
    else if bs.get! p2 == 0x2c then parseJArr bs hi fuel (p2 + 1) (acc.push v)
    else throw "expected ',' or ']' in JSON array"

private def parseJObj (bs : ByteArray) (hi : Nat) :
    Nat → Nat → Array (String × JVal) → Except String (JVal × Nat)
  | 0, _, _ => throw "JSON object fuel exhausted"
  | fuel + 1, pos0, acc => do
    let pos := skipBlanks bs hi (hi - pos0) pos0
    let (key, p1) ← parseJString bs hi pos
    if acc.any (·.1 == key) then throw s!"duplicate JSON object key `{key}`"
    let p2 := skipBlanks bs hi (hi - p1) p1
    if p2 ≥ hi || bs.get! p2 != 0x3a then throw s!"expected ':' after key `{key}`"
    let (val, p3) ← parseJVal bs hi fuel (p2 + 1)
    let p4 := skipBlanks bs hi (hi - p3) p3
    if p4 ≥ hi then throw "unterminated JSON object"
    if bs.get! p4 == 0x7d then return (.obj (acc.push (key, val)), p4 + 1)
    else if bs.get! p4 == 0x2c then parseJObj bs hi fuel (p4 + 1) (acc.push (key, val))
    else throw "expected ',' or '}' in JSON object"
end

private def parseJsonLine (bs : ByteArray) (lo hi : Nat) : Except String (Array (String × JVal)) := do
  let (v, pEnd) ← parseJVal bs hi (hi - lo + 2) lo
  if skipBlanks bs hi (hi - pEnd) pEnd != hi then throw "trailing characters after JSON object on line"
  match v with | .obj fields => return fields | _ => throw "NDJSON line must be a JSON object"

private def getField (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String JVal :=
  match fs.find? (·.1 == k) with | some (_, v) => return v | none => throw s!"{ctx}: missing required field `{k}`"

private def expectExactKeys (ctx : String) (fs : Array (String × JVal)) (exp : Array String) : Except String Unit := do
  if fs.size != exp.size then throw s!"{ctx}: wrong field count (got {fs.size}, expected {exp.size})"
  for k in exp do unless fs.any (·.1 == k) do throw s!"{ctx}: missing required field `{k}`"

private def asObj (ctx : String) : JVal → Except String (Array (String × JVal))
  | .obj fs => return fs | _ => throw s!"{ctx}: expected object"
private def asArr (ctx : String) : JVal → Except String (Array JVal)
  | .arr xs => return xs | _ => throw s!"{ctx}: expected array"
private def asStr (ctx : String) : JVal → Except String String
  | .str s => return s | _ => throw s!"{ctx}: expected string"
private def asBool (ctx : String) : JVal → Except String Bool
  | .bool b => return b | _ => throw s!"{ctx}: expected boolean"
private def asNatLt (ctx : String) (bound : Nat) : JVal → Except String Nat
  | .num n => if n < bound then return n else throw s!"{ctx}: integer {n} out of range (< {bound})"
  | _ => throw s!"{ctx}: expected non-negative integer"
private def asU32 (ctx : String) (v : JVal) : Except String Nat := asNatLt ctx 4294967296 v
private def asU64 (ctx : String) (v : JVal) : Except String Nat := asNatLt ctx 18446744073709551616 v

private def parseDecimalNat (ctx s : String) : Except String Nat := do
  let bs := s.toUTF8
  if bs.isEmpty || bs.size > 25000 || (bs.size > 1 && bs.get! 0 == 0x30) then
    throw s!"{ctx}: invalid decimal natVal"
  let mut acc : Nat := 0; let mut chunk : Nat := 0; let mut chunkPow : Nat := 1
  for i in [:bs.size] do
    let b := bs.get! i
    if b < 0x30 || 0x39 < b then throw s!"{ctx}: non-digit in decimal natVal"
    chunk := chunk * 10 + (b.toNat - 0x30); chunkPow := chunkPow * 10
    if chunkPow == 1000000000 then acc := acc * 1000000000 + chunk; chunk := 0; chunkPow := 1
  return if chunkPow > 1 then acc * chunkPow + chunk else acc

inductive ParsedDecl where
  | axiomD (v : AxiomVal) | defn (v : DefinitionVal) | thm (v : TheoremVal)
  | opaqueD (v : OpaqueVal) | quot (v : QuotVal)
  | induct (types : List InductiveVal) (ctors : List ConstructorVal) (recs : List RecursorVal)

structure ParsedStream where
  decls : Array ParsedDecl
  sawNatLit : Bool
  sawStrLit : Bool

private def lookupName (names : Array Name) (ctx : String) (id : Nat) : Except String Name :=
  if h : id < names.size then return names[id] else throw s!"{ctx}: forward or dangling NameId {id} (table size {names.size})"
private def lookupLevel (levels : Array Level) (ctx : String) (id : Nat) : Except String Level :=
  if h : id < levels.size then return levels[id] else throw s!"{ctx}: forward or dangling LevelId {id} (table size {levels.size})"
private def lookupExpr (exprs : Array Expr) (ctx : String) (id : Nat) : Except String Expr :=
  if h : id < exprs.size then return exprs[id] else throw s!"{ctx}: forward or dangling ExprId {id} (table size {exprs.size})"
private def fU32 (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String Nat := do asU32 ctx (← getField ctx fs k)
private def fU64 (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String Nat := do asU64 ctx (← getField ctx fs k)
private def fBool (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String Bool := do asBool ctx (← getField ctx fs k)
private def fStr (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String String := do asStr ctx (← getField ctx fs k)
private def fName (ns : Array Name) (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String Name := do lookupName ns ctx (← fU32 ctx fs k)
private def fExpr (es : Array Expr) (ctx : String) (fs : Array (String × JVal)) (k : String) : Except String Expr := do lookupExpr es ctx (← fU32 ctx fs k)

private def fNames (ns : Array Name) (ctx : String) (fs : Array (String × JVal)) (k : String) :
    Except String (List Name) := do
  (← asArr ctx (← getField ctx fs k)).toList.mapM fun x => do lookupName ns ctx (← asU32 ctx x)

private def fLvls (ns : Array Name) (ctx : String) (fs : Array (String × JVal)) (k : String) :
    Except String (List Name) := do
  let ps ← fNames ns ctx fs k
  if !ps.Nodup || ps.any (· == .anonymous) then throw s!"{ctx}: invalid universe levelParams"
  return ps

private def fHdr (ns : Array Name) (es : Array Expr) (ctx : String) (fs : Array (String × JVal)) :
    Except String (Name × List Name × Expr) := do
  return (← fName ns ctx fs "name", ← fLvls ns ctx fs "levelParams", ← fExpr es ctx fs "type")

private def parseTableId (ctx key : String) (fs : Array (String × JVal)) (expected : Nat) :
    Except String (String × JVal) := do
  if fs.size != 2 then throw s!"{ctx}: malformed `{key}` entry"
  let id ← asNatLt ctx bvarMaxExclusive (← getField ctx fs key)
  if id != expected then throw s!"{ctx}: non-dense or duplicate `{key}` id {id} (expected {expected})"
  let some pair := fs.find? (·.1 != key) | throw s!"{ctx}: missing `{key}` variant"
  return pair

private def parseBinder (ns : Array Name) (es : Array Expr) (ctx : String) (v : JVal) :
    Except String (Name × Expr × Expr × BinderInfo) := do
  let fs ← asObj ctx v; expectExactKeys ctx fs #["binderInfo", "body", "name", "type"]
  let bi ← match ← fStr ctx fs "binderInfo" with
    | "default" => pure .default | "implicit" => pure .implicit
    | "strictImplicit" => pure .strictImplicit | "instImplicit" => pure .instImplicit
    | s => throw s!"{ctx}: invalid binderInfo `{s}`"
  return (← fName ns ctx fs "name", ← fExpr es ctx fs "type", ← fExpr es ctx fs "body", bi)

private def parseHints (ctx : String) : JVal → Except String ReducibilityHints
  | .str "abbrev" => return .abbrev | .str "opaque" => return .opaque
  | .obj fs => do expectExactKeys ctx fs #["regular"]; return .regular (← fU32 ctx fs "regular").toUInt32
  | _ => throw s!"{ctx}: invalid hints"

private def parseSafety (ctx : String) (v : JVal) : Except String DefinitionSafety := do
  match ← asStr ctx v with
  | "safe" => return .safe | "unsafe" => return .unsafe | "partial" => return .partial
  | s => throw s!"{ctx}: invalid safety `{s}`"

private def parseQuotKind (ctx : String) (v : JVal) : Except String QuotKind := do
  match ← asStr ctx v with
  | "type" => return .type | "ctor" => return .ctor | "lift" => return .lift | "ind" => return .ind
  | s => throw s!"{ctx}: invalid quot kind `{s}`"

private def parseMetaLine (fs : Array (String × JVal)) : Except String Unit := do
  expectExactKeys "meta line" fs #["meta"]
  let mfs ← asObj "meta" (← getField "meta line" fs "meta")
  expectExactKeys "meta" mfs #["exporter", "format", "lean"]
  let efs ← asObj "meta.exporter" (← getField "meta" mfs "exporter")
  expectExactKeys "meta.exporter" efs #["name", "version"]
  let _ ← fStr "meta.exporter" efs "name"; let _ ← fStr "meta.exporter" efs "version"
  let ffs ← asObj "meta.format" (← getField "meta" mfs "format")
  expectExactKeys "meta.format" ffs #["version"]
  let ver ← fStr "meta.format" ffs "version"
  unless ver == "3.1.0" do throw s!"unsupported format version `{ver}`"
  let lfs ← asObj "meta.lean" (← getField "meta" mfs "lean")
  expectExactKeys "meta.lean" lfs #["githash", "version"]
  let _ ← fStr "meta.lean" lfs "githash"; let _ ← fStr "meta.lean" lfs "version"

/-- Strict `lean4export 3.1.0` NDJSON stream parser. -/
def parseNdjsonStream (label : String) (bytes : ByteArray) : Except String ParsedStream := do
  if (String.fromUTF8? bytes).isNone then throw s!"{label}: invalid UTF-8 in NDJSON stream"
  if bytes.isEmpty then throw s!"{label}: empty NDJSON stream (missing meta header)"
  if bytes.get! (bytes.size - 1) != 0x0a then throw s!"{label}: truncated NDJSON stream (missing trailing newline)"
  let mut lineRanges : Array (Nat × Nat) := #[]
  let mut start : Nat := 0
  for i in [:bytes.size] do
    if bytes.get! i == 0x0a then
      if i == start then throw s!"{label}:{lineRanges.size + 1}: empty line in NDJSON stream"
      lineRanges := lineRanges.push (start, i); start := i + 1
  if lineRanges.isEmpty then throw s!"{label}: empty NDJSON stream"
  let (lo0, hi0) := lineRanges[0]!
  let metaFs ← (parseJsonLine bytes lo0 hi0).mapError (s!"{label}:1: {·}")
  (parseMetaLine metaFs).mapError (s!"{label}:1: missing or invalid meta header: {·}")
  let mut names : Array Name := #[.anonymous]; let mut levels : Array Level := #[.zero]
  let mut exprs : Array Expr := #[]; let mut decls : Array ParsedDecl := #[]
  let mut sawNatLit := false; let mut sawStrLit := false; let mut lastWasDecl := false
  for lineIdx in [1:lineRanges.size] do
    let ctx := s!"{label}:{lineIdx + 1}"
    let (lo, hi) := lineRanges[lineIdx]!
    let fs ← (parseJsonLine bytes lo hi).mapError (s!"{ctx}: {·}")
    if fs.any (·.1 == "meta") then throw s!"{ctx}: unexpected duplicate meta header after line 1"
    else if fs.any (·.1 == "in") then
      let (tag, payload) ← parseTableId ctx "in" fs names.size
      let pfs ← asObj ctx payload
      let nm ← match tag with
        | "str" => expectExactKeys ctx pfs #["pre", "str"]; pure (.str (← fName names ctx pfs "pre") (← fStr ctx pfs "str"))
        | "num" => expectExactKeys ctx pfs #["i", "pre"]; pure (.num (← fName names ctx pfs "pre") (← fU64 ctx pfs "i"))
        | _ => throw s!"{ctx}: unknown name variant `{tag}`"
      names := names.push nm; lastWasDecl := false
    else if fs.any (·.1 == "il") then
      let (tag, payload) ← parseTableId ctx "il" fs levels.size
      let lvl ← match tag with
        | "succ" => pure (.succ (← lookupLevel levels ctx (← asU32 ctx payload)))
        | "max" | "imax" =>
          let pair ← asArr ctx payload; if pair.size != 2 then throw s!"{ctx}: {tag} expects 2 levels"
          let (l1, l2) := (← lookupLevel levels ctx (← asU32 ctx pair[0]!), ← lookupLevel levels ctx (← asU32 ctx pair[1]!))
          pure (if tag == "max" then .max l1 l2 else .imax l1 l2)
        | "param" => pure (.param (← lookupName names ctx (← asU32 ctx payload)))
        | _ => throw s!"{ctx}: unknown level variant `{tag}`"
      levels := levels.push lvl; lastWasDecl := false
    else if fs.any (·.1 == "ie") then
      let (tag, payload) ← parseTableId ctx "ie" fs exprs.size
      let e ← match tag with
        | "app" =>
          let pfs ← asObj ctx payload; expectExactKeys ctx pfs #["arg", "fn"]
          pure (.app (← fExpr exprs ctx pfs "fn") (← fExpr exprs ctx pfs "arg"))
        | "const" =>
          let pfs ← asObj ctx payload; expectExactKeys ctx pfs #["name", "us"]
          let us ← (← asArr ctx (← getField ctx pfs "us")).toList.mapM fun u => do lookupLevel levels ctx (← asU32 ctx u)
          pure (.const (← fName names ctx pfs "name") us)
        | "forallE" => let (nm, ty, body, bi) ← parseBinder names exprs ctx payload; pure (.forallE nm ty body bi)
        | "lam" => let (nm, ty, body, bi) ← parseBinder names exprs ctx payload; pure (.lam nm ty body bi)
        | "bvar" =>
          let idx ← asU64 ctx payload
          if !validBVarIdx idx then throw s!"{ctx}: bvar index {idx} >= 2^32 - 1"
          pure (.bvar idx)
        | "sort" => pure (.sort (← lookupLevel levels ctx (← asU32 ctx payload)))
        | "letE" =>
          let pfs ← asObj ctx payload; expectExactKeys ctx pfs #["body", "name", "nondep", "type", "value"]
          pure (.letE (← fName names ctx pfs "name") (← fExpr exprs ctx pfs "type")
                      (← fExpr exprs ctx pfs "value") (← fExpr exprs ctx pfs "body") (← fBool ctx pfs "nondep"))
        | "proj" =>
          let pfs ← asObj ctx payload; expectExactKeys ctx pfs #["idx", "struct", "typeName"]
          let idx ← fU64 ctx pfs "idx"
          if !validBVarIdx idx then throw s!"{ctx}: proj index {idx} >= 2^32 - 1"
          pure (.proj (← fName names ctx pfs "typeName") idx (← fExpr exprs ctx pfs "struct"))
        | "natVal" => sawNatLit := true; pure (.lit (.natVal (← parseDecimalNat ctx (← asStr ctx payload))))
        | "strVal" => sawStrLit := true; pure (.lit (.strVal (← asStr ctx payload)))
        | "mdata" => throw s!"{ctx}: mdata records are refused in kernel export"
        | _ => throw s!"{ctx}: unknown expr variant `{tag}`"
      exprs := exprs.push e; lastWasDecl := false
    else
      if fs.size != 1 then throw s!"{ctx}: declaration line must have exactly one top-level key"
      let (tag, payload) := fs[0]!
      let pfs ← asObj ctx payload
      let d ← match tag with
        | "axiom" =>
          expectExactKeys ctx pfs #["isUnsafe", "levelParams", "name", "type"]
          let (name, levelParams, type) ← fHdr names exprs ctx pfs
          pure (.axiomD { name, levelParams, type, isUnsafe := ← fBool ctx pfs "isUnsafe" })
        | "def" =>
          expectExactKeys ctx pfs #["all", "hints", "levelParams", "name", "safety", "type", "value"]
          let (name, levelParams, type) ← fHdr names exprs ctx pfs
          pure (.defn { name, levelParams, type, value := ← fExpr exprs ctx pfs "value",
                        hints := ← parseHints ctx (← getField ctx pfs "hints"),
                        safety := ← parseSafety ctx (← getField ctx pfs "safety"), all := ← fNames names ctx pfs "all" })
        | "thm" =>
          expectExactKeys ctx pfs #["all", "levelParams", "name", "type", "value"]
          let (name, levelParams, type) ← fHdr names exprs ctx pfs
          pure (.thm { name, levelParams, type, value := ← fExpr exprs ctx pfs "value", all := ← fNames names ctx pfs "all" })
        | "opaque" =>
          expectExactKeys ctx pfs #["all", "isUnsafe", "levelParams", "name", "type", "value"]
          let (name, levelParams, type) ← fHdr names exprs ctx pfs
          pure (.opaqueD { name, levelParams, type, value := ← fExpr exprs ctx pfs "value",
                           isUnsafe := ← fBool ctx pfs "isUnsafe", all := ← fNames names ctx pfs "all" })
        | "quot" =>
          expectExactKeys ctx pfs #["kind", "levelParams", "name", "type"]
          let (name, levelParams, type) ← fHdr names exprs ctx pfs
          pure (.quot { name, levelParams, type, kind := ← parseQuotKind ctx (← getField ctx pfs "kind") })
        | "inductive" =>
          expectExactKeys ctx pfs #["ctors", "recs", "types"]
          let tys ← (← asArr ctx (← getField ctx pfs "types")).toList.mapM fun tv => do
            let tfs ← asObj ctx tv
            expectExactKeys ctx tfs #["all", "ctors", "isRec", "isReflexive", "isUnsafe",
              "levelParams", "name", "numIndices", "numNested", "numParams", "type"]
            let (name, levelParams, type) ← fHdr names exprs ctx tfs
            pure { name, levelParams, type, numParams := ← fU32 ctx tfs "numParams",
                   numIndices := ← fU32 ctx tfs "numIndices", all := ← fNames names ctx tfs "all",
                   ctors := ← fNames names ctx tfs "ctors", numNested := ← fU32 ctx tfs "numNested",
                   isRec := ← fBool ctx tfs "isRec", isUnsafe := ← fBool ctx tfs "isUnsafe",
                   isReflexive := ← fBool ctx tfs "isReflexive" : InductiveVal }
          let cts ← (← asArr ctx (← getField ctx pfs "ctors")).toList.mapM fun cv => do
            let cfs ← asObj ctx cv
            expectExactKeys ctx cfs #["cidx", "induct", "isUnsafe", "levelParams", "name", "numFields", "numParams", "type"]
            let (name, levelParams, type) ← fHdr names exprs ctx cfs
            pure { name, levelParams, type, induct := ← fName names ctx cfs "induct",
                   cidx := ← fU32 ctx cfs "cidx", numParams := ← fU32 ctx cfs "numParams",
                   numFields := ← fU32 ctx cfs "numFields", isUnsafe := ← fBool ctx cfs "isUnsafe" : ConstructorVal }
          let rcs ← (← asArr ctx (← getField ctx pfs "recs")).toList.mapM fun rv => do
            let rfs ← asObj ctx rv
            expectExactKeys ctx rfs #["all", "isUnsafe", "k", "levelParams", "name",
              "numIndices", "numMinors", "numMotives", "numParams", "rules", "type"]
            let (name, levelParams, type) ← fHdr names exprs ctx rfs
            let rules ← (← asArr ctx (← getField ctx rfs "rules")).toList.mapM fun rlv => do
              let rlfs ← asObj ctx rlv; expectExactKeys ctx rlfs #["ctor", "nfields", "rhs"]
              pure { ctor := ← fName names ctx rlfs "ctor", nfields := ← fU32 ctx rlfs "nfields",
                     rhs := ← fExpr exprs ctx rlfs "rhs" : RecursorRule }
            pure { name, levelParams, type, all := ← fNames names ctx rfs "all",
                   numParams := ← fU32 ctx rfs "numParams", numIndices := ← fU32 ctx rfs "numIndices",
                   numMotives := ← fU32 ctx rfs "numMotives", numMinors := ← fU32 ctx rfs "numMinors",
                   rules, k := ← fBool ctx rfs "k", isUnsafe := ← fBool ctx rfs "isUnsafe" : RecursorVal }
          pure (.induct tys cts rcs)
        | _ => throw s!"{ctx}: unknown declaration tag `{tag}`"
      decls := decls.push d; lastWasDecl := true
  if decls.isEmpty then throw s!"{label}: truncated or empty NDJSON stream (0 declarations)"
  if !lastWasDecl then throw s!"{label}: truncated NDJSON stream (trailing table records after last declaration)"
  return { decls, sawNatLit, sawStrLit }

/-! # Section 4: Sequential Kernel Replay, Derive-and-Compare & Verification -/

private def formatKernelException : Kernel.Exception → String
  | .unknownConstant _ c => s!"unknownConstant `{c}`"
  | .alreadyDeclared _ c => s!"alreadyDeclared `{c}`"
  | .declTypeMismatch _ _ givenT => s!"declTypeMismatch (given: {givenT.dbgToString})"
  | .declHasMVars .. => "declHasMVars" | .declHasFVars .. => "declHasFVars"
  | .funExpected _ _ t => s!"funExpected ({t.dbgToString})"
  | .typeExpected _ _ t => s!"typeExpected ({t.dbgToString})"
  | .letTypeMismatch .. => "letTypeMismatch"
  | .exprTypeMismatch _ _ hasT expT => s!"exprTypeMismatch ({hasT.dbgToString} vs {expT.dbgToString})"
  | .appTypeMismatch .. => "appTypeMismatch" | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp .. => "thmTypeIsNotProp" | .other msg => s!"other ({msg})"
  | _ => "kernelException"

private def verifyT9ConstantIfKnown (label : String) (kenv : Kernel.Environment) (n : Name) : Except String Unit := do
  if let some expectedHash := t9Map[n]? then
    let some ci := kenv.find? n | throw s!"{label}: missing constant `{n}`"
    let actualHash := constDefHash ci
    if actualHash != expectedHash then
      throw s!"{label}: well-known definition-hash mismatch for `{n}` (got {actualHash}, expected {expectedHash})"

/-! ## Pinned dependency closures

The kernel computes the accelerated `Nat` operations on literals and trusts `propext` by name. A
definition hash covers a constant's own type and value and only names the rest, so for these
everything they depend on is pinned too: a changed helper would make unfolding disagree with the
literal arithmetic, and a weaker `Iff` would let `propext` prove `False`. The digests are those of
the pinned base. -/

def t9ClosurePins : Array (Name × String) := #[
  (`Nat.add, "ab70984069610cbf5cda6003aa3bccc2537aecdd5adbebd0f2f2b927725f13e8"), (`Nat.sub, "9771e6759e2e88f22ea9867913b6fc4a1a6ba32292c4e4a8a2495da24f7b6ba9"),
  (`Nat.mul, "a0de81ae063b69648401301968851d8b6a07fd99e28532fd720af96746efd985"), (`Nat.div, "dc53ae2503eedf909fcfee52355b81a1643dc166f81db0659d491dcd17f63236"),
  (`Nat.mod, "995f527ec6fe61b139f8762512004a5f39edda54a77f500b00cbcc670e1f4a99"), (`Nat.pow, "41829d887bfebe489ed24e4e7370f7482a6712f7c38ef0b730e19090f0dbaaf0"),
  (`Nat.gcd, "b6077bd4231307b58562fb51e6cd9f9d0b7325ce6b7f56fd6095774af350f1f0"), (`Nat.beq, "58c8440a16effa341330a1bda41a5902f3088c16db1ef1f3ddca162b161feb31"),
  (`Nat.ble, "813dbfdf246cc9607d8594509f3bb5cf7f4a95dc1f2e3ecb27f6a84bbdfc2c29"), (`Nat.land, "b2b61a5596c1b83ef15bff2571d644e2fef7d26da5ecca95c4b07446fa6501c5"),
  (`Nat.lor, "c81ca4b49ef2a09bc5fc8c0dd903cab5ea85d0712115f744b392896ba0f1592e"), (`Nat.xor, "ac46f9766d44613e7e5263b302e22733ffe2396d1d23acbbf459cbbe72ccb498"),
  (`Nat.shiftLeft, "40b060aa683398af6db37b44d3a4cce5ab68e4e1c35d32872b5074462b76bebc"), (`Nat.shiftRight, "2c11ce24f377912212fe9aebbcf355bd4eec17e400122a985cf8fb0c8070ea25"),
  (`propext, "595f6d6d880146a3d698aa291f2c5872dde7e172dbf504017f7a29660f46e848")
]

/-- The constants `root` names, a literal standing for the constants it expands to. -/
private def namedConstants (root : Expr) : Array Name := Id.run do
  let mut out : Array Name := #[]; let mut seen : Std.HashSet Expr := {}; let mut stack : Array Expr := #[root]
  while !stack.isEmpty do
    let e := stack.back!; stack := stack.pop
    unless seen.contains e do
      seen := seen.insert e
      match e with
      | .const n _ => out := out.push n
      | .app f a => stack := (stack.push a).push f
      | .lam _ t b _ | .forallE _ t b _ => stack := (stack.push b).push t
      | .letE _ t v b _ => stack := ((stack.push b).push v).push t
      | .mdata _ x => stack := stack.push x
      | .proj t _ x => out := out.push t; stack := stack.push x
      | .lit (.natVal _) => out := out.push `Nat
      | .lit (.strVal _) => out := (out.push `String.ofList).push `Char.ofNat
      | _ => pure ()
  return out

/-- A theorem's proof is left out: any proof of the same statement computes the same. -/
private def closureHash (ci : ConstantInfo) : String :=
  match ci with
  | .thmInfo v => constDefHash (.thmInfo { v with value := .bvar 0 })
  | _ => constDefHash ci

/-- SHA-256 over the hashes of `root` and of everything it depends on, in the order a depth-first
walk of their types and definitions meets them. `memo` keeps the hashes between roots. -/
private def dependencyClosureDigest (label : String) (kenv : Kernel.Environment) (root : Name)
    (memo : Std.HashMap Name String) : Except String (String × Std.HashMap Name String) := do
  let mut memo := memo; let mut done : NameSet := {}; let mut todo : Array Name := #[root]; let mut buf : String := ""
  while !todo.isEmpty do
    let n := todo.back!; todo := todo.pop
    unless done.contains n do
      done := done.insert n
      let some ci := kenv.find? n | throw s!"{label}: missing constant `{n}` in a pinned closure"
      let h := match memo[n]? with | some h => h | none => closureHash ci
      memo := memo.insert n h
      buf := buf ++ h
      todo := todo ++ namedConstants ci.type
      match ci with
      | .defnInfo v | .opaqueInfo v => todo := todo ++ namedConstants v.value
      | .inductInfo v => todo := todo ++ v.all.toArray ++ v.ctors.toArray
      | .ctorInfo v => todo := todo.push v.induct
      | .recInfo v => todo := todo ++ v.all.toArray
      | _ => pure ()
  return (Sha256.hashHex buf.toUTF8, memo)

/-- Checks the closure of every pinned name `kenv` declares and `before` does not. -/
private def verifyClosurePins (label : String) (before kenv : Kernel.Environment) : Except String Unit := do
  let mut memo : Std.HashMap Name String := {}
  let mut bad : Array String := #[]
  for (n, want) in t9ClosurePins do
    if (kenv.find? n).isSome && (before.find? n).isNone then
      let (got, memo') ← dependencyClosureDigest label kenv n memo
      memo := memo'
      if got != want then bad := bad.push s!"`{n}` (got {got}, expected {want})"
  unless bad.isEmpty do throw s!"{label}: pinned dependency closure mismatch for {", ".intercalate bad.toList}"

private def verifyPinSetPresent (label : String) (kenv : Kernel.Environment) (req : Array Name) : Except String Unit := do
  for n in req do
    let some expectedHash := t9Map[n]? | throw s!"{label}: internal missing pin for `{n}`"
    let some ci := kenv.find? n | throw s!"{label}: missing required base constant `{n}`"
    let actualHash := constDefHash ci
    if actualHash != expectedHash then
      throw s!"{label}: well-known definition-hash mismatch for `{n}` (got {actualHash}, expected {expectedHash})"

private def quotCanonNames : List Name :=
  [.str .anonymous "Quot", .str (.str .anonymous "Quot") "mk",
   .str (.str .anonymous "Quot") "lift", .str (.str .anonymous "Quot") "ind"]

structure ReplayEnvState where
  env : Environment
  baseNames : NameSet
  baseOrder : Array Name
  unitNames : NameSet
  unitOrder : Array Name
  declRecords : Nat

private def checkFreshName (label : String) (isBase : Bool) (st : ReplayEnvState) (n : Name) : Except String Unit := do
  if n == .anonymous then throw s!"{label}: anonymous declaration name refused"
  if !isBase && st.baseNames.contains n then throw s!"{label}: unit redeclares pinned base constant `{n}`"
  if st.baseNames.contains n || st.unitNames.contains n then throw s!"{label}: duplicate declaration `{n}`"

private def recordName (isBase : Bool) (st : ReplayEnvState) (n : Name) : ReplayEnvState :=
  if isBase then { st with baseNames := st.baseNames.insert n, baseOrder := st.baseOrder.push n }
  else { st with unitNames := st.unitNames.insert n, unitOrder := st.unitOrder.push n }

def replayParsedStream (label : String) (isBase requireFullT9 : Bool)
    (recDepth : USize) (ps : ParsedStream) (st0 : ReplayEnvState) : Except String ReplayEnvState := do
  let mut st := st0; let mut quotTriggeredHere := false; let mut quotSeenHere : NameSet := {}
  let scopeStr := if isBase then "base" else "unit"
  let addSimpleDecl (st : ReplayEnvState) (nm : Name) (decl : Declaration) : Except String ReplayEnvState := do
    checkFreshName label isBase st nm
    match st.env.addDeclCore 0 recDepth decl none with
    | .ok env' =>
      let st' := recordName isBase { st with env := env', declRecords := st.declRecords + 1 } nm
      verifyT9ConstantIfKnown label st'.env.toKernelEnv nm; return st'
    | .error e => throw s!"{label}: kernel rejected `{nm}`: {formatKernelException e}"
  for d in ps.decls do
    match d with
    | .axiomD v =>
      if v.isUnsafe then throw s!"{label}: unsafe axiom `{v.name}` refused"
      if !isBase then throw s!"{label}: declared axiom `{v.name}` refused in unit (0 axioms allowed in units)"
      if !isAllowedAxiom v.name then
        throw s!"{label}: disallowed axiom `{v.name}` in base (only structured propext and Quot.sound allowed)"
      st ← addSimpleDecl st v.name (.axiomDecl v)
    | .defn v =>
      if v.safety != .safe then
        let kindStr := if v.safety == .unsafe then "unsafe" else "partial"
        throw s!"{label}: {kindStr} definition `{v.name}` refused in {scopeStr}"
      if !v.all.contains v.name || !v.all.Nodup then throw s!"{label}: safe definition `{v.name}` has invalid mutual `all` list"
      st ← addSimpleDecl st v.name (.defnDecl v)
    | .thm v =>
      if v.all != [v.name] then throw s!"{label}: theorem `{v.name}` has invalid `all` list"
      st ← addSimpleDecl st v.name (.thmDecl v)
    | .opaqueD v =>
      if v.isUnsafe then throw s!"{label}: unsafe opaque `{v.name}` refused in {scopeStr}"
      if v.all != [v.name] then throw s!"{label}: opaque `{v.name}` has invalid `all` list"
      st ← addSimpleDecl st v.name (.opaqueDecl v)
    | .quot v =>
      if !quotCanonNames.contains v.name then
        throw s!"{label}: forged quotient constant `{v.name}` (not a kernel quotient)"
      if !isBase && st.baseNames.contains v.name then
        throw s!"{label}: unit redeclares pinned base quotient `{v.name}`"
      if quotSeenHere.contains v.name || (!quotTriggeredHere && (st.env.toKernelEnv.find? v.name).isSome) then
        throw s!"{label}: duplicate quotient declaration `{v.name}`"
      if !quotTriggeredHere then
        match st.env.addDeclCore 0 recDepth .quotDecl none with
        | .ok env' => st := { st with env := env' }; quotTriggeredHere := true
        | .error e => throw s!"{label}: kernel rejected quotient derivation: {formatKernelException e}"
      let kenv := st.env.toKernelEnv
      let some (.quotInfo derived) := kenv.find? v.name | throw s!"{label}: missing derived quotient `{v.name}`"
      if !quotValMatches derived v then
        throw s!"{label}: forged quotient `{v.name}` disagrees with kernel-derived QuotVal"
      quotSeenHere := quotSeenHere.insert v.name
      st := recordName isBase { st with declRecords := st.declRecords + 1 } v.name
      verifyT9ConstantIfKnown label kenv v.name
    | .induct types ctors recs =>
      let first :: _ := types | throw s!"{label}: inductive block with empty `types`"
      if types.any (·.isUnsafe) || ctors.any (·.isUnsafe) || recs.any (·.isUnsafe) then
        throw s!"{label}: unsafe inductive block `{first.name}` refused in {scopeStr}"
      let allTypeNames := types.map (·.name)
      let allBlockNames := allTypeNames ++ ctors.map (·.name) ++ recs.map (·.name)
      if !allBlockNames.Nodup then throw s!"{label}: duplicate constant name inside inductive block `{first.name}`"
      for bn in allBlockNames do checkFreshName label isBase st bn
      let mut ctorCursor := ctors
      let mut indTypes : Array InductiveType := Array.emptyWithCapacity types.length
      for t in types do
        if t.all != allTypeNames || t.levelParams != first.levelParams || t.numParams != first.numParams then
          throw s!"{label}: inconsistent mutual inductive header on `{t.name}`"
        let mut tCtors : Array Constructor := Array.emptyWithCapacity t.ctors.length
        for idx in [:t.ctors.length] do
          let k :: rest := ctorCursor | throw s!"{label}: constructor count mismatch in `{t.name}`"
          ctorCursor := rest
          if k.name != t.ctors[idx]! || k.induct != t.name || k.cidx != idx ||
             k.levelParams != first.levelParams || k.numParams != first.numParams then
            throw s!"{label}: constructor `{k.name}` header mismatch in `{t.name}`"
          tCtors := tCtors.push { name := k.name, type := k.type }
        indTypes := indTypes.push { name := t.name, type := t.type, ctors := tCtors.toList }
      if !ctorCursor.isEmpty then throw s!"{label}: extra unlisted constructors in `{first.name}`"
      let decl := Declaration.inductDecl first.levelParams first.numParams indTypes.toList false
      let env' ← (st.env.addDeclCore 0 recDepth decl none).mapError
        (fun err => s!"{label}: kernel rejected inductive `{first.name}`: {formatKernelException err}")
      let kenv := env'.toKernelEnv
      for t in types do
        let some (.inductInfo dt) := kenv.find? t.name | throw s!"{label}: missing derived inductive `{t.name}`"
        if !indValMatches dt t then throw s!"{label}: inductive `{t.name}` disagrees with kernel-derived InductiveVal"
      for k in ctors do
        let some (.ctorInfo dk) := kenv.find? k.name | throw s!"{label}: missing derived constructor `{k.name}`"
        if !ctorValMatches dk k then throw s!"{label}: constructor `{k.name}` disagrees with kernel-derived ConstructorVal"
      let some (.inductInfo dFirst) := kenv.find? first.name | throw s!"{label}: missing derived `{first.name}`"
      let expectedRecNames := types.map (Name.str ·.name "rec") ++
        (List.range dFirst.numNested).map (fun i => Name.str first.name s!"rec_{i + 1}")
      if recs.length != expectedRecNames.length then
        throw s!"{label}: inductive `{first.name}` recursor count mismatch (got {recs.length}, derived {expectedRecNames.length})"
      for en in expectedRecNames do
        unless (recs.map (·.name)).contains en do
          throw s!"{label}: inductive `{first.name}` missing kernel-derived recursor `{en}`"
      for r in recs do
        let some (.recInfo dr) := kenv.find? r.name | throw s!"{label}: recursor `{r.name}` not in kernel env"
        if !recValMatches first.levelParams dr r then
          throw s!"{label}: recursor `{r.name}` disagrees with kernel-derived RecursorVal"
      st := { st with env := env', declRecords := st.declRecords + 1 }
      for bn in allBlockNames do st := recordName isBase st bn; verifyT9ConstantIfKnown label kenv bn
  if quotTriggeredHere then
    for qn in quotCanonNames do
      unless quotSeenHere.contains qn do throw s!"{label}: incomplete quotient group (missing `{qn}`)"
  let kenvFinal := st.env.toKernelEnv
  if ps.sawNatLit then verifyPinSetPresent label kenvFinal t9NatLitRequired
  if ps.sawStrLit then verifyPinSetPresent label kenvFinal t9StrLitRequired
  if requireFullT9 then verifyPinSetPresent label kenvFinal t9CoreRequired
  verifyClosurePins label st0.env.toKernelEnv kenvFinal
  return st

/-! # Section 5: Tarjan SCC Transitive Declared-or-Used Axiom Closure over Structured `Lean.Name`s -/

private def directRefsOf (kenv : Kernel.Environment) (ci : ConstantInfo) : Array Name := Id.run do
  let mut refs : Array Name := ci.type.getUsedConstants
  match ci with
  | .defnInfo v | .thmInfo v | .opaqueInfo v => refs := refs ++ v.value.getUsedConstants
  | .axiomInfo _ => pure ()
  | .quotInfo _ => for qd in (`Eq :: quotCanonNames) do if (kenv.find? qd).isSome then refs := refs.push qd
  | .inductInfo v => refs := refs ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => refs := refs.push v.induct
  | .recInfo v =>
    refs := refs ++ v.all.toArray
    for r in v.rules do refs := (refs.push r.ctor) ++ r.rhs.getUsedConstants
  return refs

private def mergeAxiomLists (a b : Array Name) : Array Name :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

/-- Exact SCC-closed transitive axiom closure over structured `Lean.Name`s. -/
def computeAxiomClosure (kenv : Kernel.Environment) (allNames : Array Name) :
    Except String (Std.HashMap Name (Array Name)) := do
  let mut nodes : Array Name := #[]; let mut idxOf : Std.HashMap Name Nat := {}; let mut discQueue := allNames
  while !discQueue.isEmpty do
    let n := discQueue.back!; discQueue := discQueue.pop
    unless idxOf.contains n do
      let some ci := kenv.find? n | throw s!"axiom closure encountered unknown constant `{n}`"
      idxOf := idxOf.insert n nodes.size; nodes := nodes.push n
      for dep in directRefsOf kenv ci do
        unless idxOf.contains dep do discQueue := discQueue.push dep
  let numNodes := nodes.size
  let mut edges : Array (Array Nat) := Array.replicate numNodes #[]
  let mut isAxNode : Array Bool := Array.replicate numNodes false
  for i in [:numNodes] do
    let some ci := kenv.find? nodes[i]! | throw s!"missing constant `{nodes[i]!}`"
    if ci matches .axiomInfo _ then isAxNode := isAxNode.set! i true
    let mut adj : Array Nat := #[]
    for dep in directRefsOf kenv ci do
      if let some j := idxOf[dep]? then unless adj.contains j do adj := adj.push j
    edges := edges.set! i adj
  let unvisited := numNodes + 1
  let mut dfn := Array.replicate numNodes unvisited; let mut low := Array.replicate numNodes unvisited
  let mut onStack := Array.replicate numNodes false; let mut tarjanStack : Array Nat := #[]; let mut timer := 0
  let mut sccIdOf := Array.replicate numNodes 0; let mut sccs : Array (Array Nat) := #[]; let mut callStack : Array (Nat × Nat) := #[]
  for root in [:numNodes] do
    if dfn[root]! == unvisited then
      dfn := dfn.set! root timer; low := low.set! root timer; timer := timer + 1
      onStack := onStack.set! root true; tarjanStack := tarjanStack.push root
      callStack := callStack.push (root, 0)
      while !callStack.isEmpty do
        let (v, ei) := callStack.back!
        let vEdges := edges[v]!
        if ei < vEdges.size then
          callStack := callStack.pop.push (v, ei + 1)
          let w := vEdges[ei]!
          if dfn[w]! == unvisited then
            dfn := dfn.set! w timer; low := low.set! w timer; timer := timer + 1
            onStack := onStack.set! w true; tarjanStack := tarjanStack.push w
            callStack := callStack.push (w, 0)
          else if onStack[w]! && dfn[w]! < low[v]! then low := low.set! v dfn[w]!
        else
          callStack := callStack.pop
          if let some (parent, _) := callStack.back? then
            if low[v]! < low[parent]! then low := low.set! parent low[v]!
          if low[v]! == dfn[v]! then
            let cid := sccs.size
            let mut comp : Array Nat := #[]
            let mut popping : Bool := true
            while popping && !tarjanStack.isEmpty do
              let top := tarjanStack.back!; tarjanStack := tarjanStack.pop
              onStack := onStack.set! top false; sccIdOf := sccIdOf.set! top cid
              comp := comp.push top
              if top == v then popping := false
            sccs := sccs.push comp
  let mut sccAxioms : Array (Array Name) := Array.replicate sccs.size #[]
  for cid in [:sccs.size] do
    let mut axs : Array Name := #[]
    for v in sccs[cid]! do
      if isAxNode[v]! then axs := mergeAxiomLists axs #[nodes[v]!]
      for w in edges[v]! do
        let wCid := sccIdOf[w]!
        if wCid != cid then axs := mergeAxiomLists axs sccAxioms[wCid]!
    sccAxioms := sccAxioms.set! cid axs
  let mut result : Std.HashMap Name (Array Name) := {}
  for i in [:numNodes] do result := result.insert nodes[i]! sccAxioms[sccIdOf[i]!]!
  return result

def enforceAxiomPolicy (label : String) (closure : Std.HashMap Name (Array Name)) (names : Array Name) :
    Except String Unit := do
  for n in names do
    let some axs := closure[n]? | throw s!"{label}: missing axiom footprint for `{n}`"
    for ax in axs do
      if !isAllowedAxiom ax then throw s!"{label}: axiom policy violation on `{n}`: reaches disallowed axiom `{ax}`"

/-! # Section 6: ELF64 & Mach-O 64-bit Binary Image Extractor & `--check-exe` Kernel Check -/

inductive ExeFormat where | elf64 | macho64 deriving DecidableEq

structure ExeSegment where
  vaddr : UInt64
  memsz : UInt64
  flags : UInt32
  bytes : ByteArray
structure ExeImage where
  format : ExeFormat
  arch : UInt32
  entry : UInt64
  stackSize : UInt64
  segments : Array ExeSegment
  fixups : ByteArray
  externSyms : Array String

private def rdU16LE (bs : ByteArray) (o : Nat) : Option UInt16 :=
  if o + 2 ≤ bs.size then some ((bs.get! o).toUInt16 ||| ((bs.get! (o + 1)).toUInt16 <<< 8)) else none
private def rdU32LE (bs : ByteArray) (o : Nat) : Option UInt32 :=
  if o + 4 ≤ bs.size then
    some ((bs.get! o).toUInt32 ||| ((bs.get! (o + 1)).toUInt32 <<< 8) |||
          ((bs.get! (o + 2)).toUInt32 <<< 16) ||| ((bs.get! (o + 3)).toUInt32 <<< 24))
  else none
private def rdU64LE (bs : ByteArray) (o : Nat) : Option UInt64 :=
  if o + 8 ≤ bs.size then
    some (((rdU32LE bs o).getD 0).toUInt64 ||| (((rdU32LE bs (o + 4)).getD 0).toUInt64 <<< 32))
  else none

private def rdCStr (bs : ByteArray) (lo hi : Nat) : String := Id.run do
  let lim := Nat.min hi bs.size
  let mut p := lo
  while p < lim && bs.get! p != 0 do p := p + 1
  return String.fromUTF8? (bs.extract lo p) |>.getD ""

private def parseElf64Image (bs : ByteArray) : Except String ExeImage := do
  if bs.size < 64 then throw "ELF64: truncated header"
  if bs.get! 4 != 2 || bs.get! 5 != 1 then throw "ELF64: expected 64-bit little-endian ELF"
  let eType := (rdU16LE bs 16).getD 0
  if eType != 2 then throw s!"ELF64: non-static executable refused (e_type={eType}, expected ET_EXEC=2)"
  let (eMachine, eEntry) := ((rdU16LE bs 18).getD 0, (rdU64LE bs 24).getD 0)
  let (ePhoff, eShoff) := (((rdU64LE bs 32).getD 0).toNat, ((rdU64LE bs 40).getD 0).toNat)
  let (ePhent, ePhnum) := (((rdU16LE bs 54).getD 0).toNat, ((rdU16LE bs 56).getD 0).toNat)
  let (eShent, eShnum, eShstr) :=
    (((rdU16LE bs 58).getD 0).toNat, ((rdU16LE bs 60).getD 0).toNat, ((rdU16LE bs 62).getD 0).toNat)
  if (ePhnum > 0 && ePhent < 56) || ePhoff + ePhnum * ePhent > bs.size then throw "ELF64: invalid program header table"
  let mut segs : Array ExeSegment := #[]; let mut stackSize : UInt64 := 8388608
  for i in [:ePhnum] do
    let po := ePhoff + i * ePhent
    let (pType, pFlags) := ((rdU32LE bs po).getD 0, (rdU32LE bs (po + 4)).getD 0)
    let (pOff, pVaddr) := ((rdU64LE bs (po + 8)).getD 0, (rdU64LE bs (po + 16)).getD 0)
    let (pFilesz, pMemsz) := ((rdU64LE bs (po + 32)).getD 0, (rdU64LE bs (po + 40)).getD 0)
    if pType == 3 then throw "ELF64: PT_INTERP refused (loader-directed executable)"
    if pType == 2 then throw "ELF64: PT_DYNAMIC / DT_NEEDED refused"
    if pType == 0x6474e551 then
      if (pFlags &&& 1) != 0 then throw "ELF64: executable PT_GNU_STACK refused"
      if pMemsz > 0 then stackSize := pMemsz
    if pType == 1 then
      if (pFlags &&& 4) == 0 || ((pFlags &&& 2) != 0 && (pFlags &&& 1) != 0) then
        throw s!"ELF64: PT_LOAD segment violates W^X or is unreadable (flags={pFlags})"
      if pOff.toNat + pFilesz.toNat > bs.size || pFilesz > pMemsz then throw "ELF64: PT_LOAD segment out of bounds"
      segs := segs.push { vaddr := pVaddr, memsz := pMemsz, flags := pFlags,
                          bytes := bs.extract pOff.toNat (pOff.toNat + pFilesz.toNat) }
  if segs.isEmpty then throw "ELF64: no PT_LOAD segments"
  let mut externSyms : Array String := #[]
  if eShnum > 0 then
    if eShent < 64 || eShoff + eShnum * eShent > bs.size then throw "ELF64: section headers out of bounds"
    let (shStrOff, shStrSz) :=
      if eShstr < eShnum then
        let so := eShoff + eShstr * eShent
        (((rdU64LE bs (so + 24)).getD 0).toNat, ((rdU64LE bs (so + 32)).getD 0).toNat)
      else (0, 0)
    for i in [:eShnum] do
      let so := eShoff + i * eShent
      let (shNameOff, shType) := (((rdU32LE bs so).getD 0).toNat, (rdU32LE bs (so + 4)).getD 0)
      let (shOff, shSize) := (((rdU64LE bs (so + 24)).getD 0).toNat, ((rdU64LE bs (so + 32)).getD 0).toNat)
      let (shLink, shEnt) := (((rdU32LE bs (so + 40)).getD 0).toNat, ((rdU64LE bs (so + 56)).getD 0).toNat)
      let secName := if shStrSz > 0 && shStrOff + shNameOff < bs.size then rdCStr bs (shStrOff + shNameOff) (shStrOff + shStrSz) else ""
      if (shType == 14 || shType == 15 || shType == 16 || secName == ".init_array" || secName == ".preinit_array" || secName == ".fini_array") && shSize > 0 then
        throw s!"ELF64: non-empty initializer section `{secName}` refused"
      if (shType == 4 || shType == 9 || shType == 19) && shSize > 0 then
        throw "ELF64: non-empty relocation section refused in static ET_EXEC"
      if shType == 2 && shEnt ≥ 24 && shOff + shSize ≤ bs.size && shLink < eShnum then
        let strSo := eShoff + shLink * eShent
        let (strOff, strSz) := (((rdU64LE bs (strSo + 24)).getD 0).toNat, ((rdU64LE bs (strSo + 32)).getD 0).toNat)
        for si in [1 : shSize / shEnt] do
          let symO := shOff + si * shEnt
          let (stName, stShndx) := (((rdU32LE bs symO).getD 0).toNat, (rdU16LE bs (symO + 6)).getD 0)
          if stShndx == 0 && stName > 0 && strOff + stName < bs.size then
            let sName := rdCStr bs (strOff + stName) (strOff + strSz)
            if !sName.isEmpty && !externSyms.contains sName then externSyms := externSyms.push sName
  return { format := .elf64, arch := eMachine.toUInt32, entry := eEntry,
           stackSize, segments := segs, fixups := ByteArray.empty, externSyms }

private def parseMachO64Image (bs : ByteArray) : Except String ExeImage := do
  if bs.size < 32 then throw "Mach-O: truncated header"
  let (cpuType, fileType) := ((rdU32LE bs 4).getD 0, (rdU32LE bs 12).getD 0)
  if fileType != 2 then throw s!"Mach-O: expected MH_EXECUTE (2), got {fileType}"
  let (ncmds, sizeofcmds) := (((rdU32LE bs 16).getD 0).toNat, ((rdU32LE bs 20).getD 0).toNat)
  if 32 + sizeofcmds > bs.size then throw "Mach-O: load commands out of bounds"
  let mut segs : Array ExeSegment := #[]; let mut entry? : Option UInt64 := none; let mut stackSize : UInt64 := 0
  let mut fixups := ByteArray.empty; let mut externSyms : Array String := #[]; let mut cmdOff : Nat := 32
  for _ in [:ncmds] do
    if cmdOff + 8 > 32 + sizeofcmds then throw "Mach-O: truncated load command"
    let (cmd, cmdSize) := ((rdU32LE bs cmdOff).getD 0, ((rdU32LE bs (cmdOff + 4)).getD 0).toNat)
    if cmdSize < 8 || cmdOff + cmdSize > 32 + sizeofcmds then throw "Mach-O: invalid load command size"
    if cmd == 0x19 then
      if cmdSize < 72 then throw "Mach-O: truncated LC_SEGMENT_64"
      let segName := rdCStr bs (cmdOff + 8) (cmdOff + 24)
      let (vmaddr, vmsize) := ((rdU64LE bs (cmdOff + 24)).getD 0, (rdU64LE bs (cmdOff + 32)).getD 0)
      let (fileoff, filesize) := ((rdU64LE bs (cmdOff + 40)).getD 0, (rdU64LE bs (cmdOff + 48)).getD 0)
      let (initprot, nsects) := ((rdU32LE bs (cmdOff + 60)).getD 0, ((rdU32LE bs (cmdOff + 64)).getD 0).toNat)
      if 72 + nsects * 80 > cmdSize then throw "Mach-O: sections overflow LC_SEGMENT_64"
      for si in [:nsects] do
        let secO := cmdOff + 72 + si * 80
        let secName := rdCStr bs secO (secO + 16)
        let secSize := (rdU64LE bs (secO + 40)).getD 0
        let secType := ((rdU32LE bs (secO + 64)).getD 0) &&& (0xff : UInt32)
        if (secType == 0x09 || secType == 0x16 || secName == "__mod_init_func" || secName == "__init_offsets") && secSize > 0 then
          throw s!"Mach-O: initializer section `{secName}` refused"
      if segName == "__PAGEZERO" && initprot != 0 then throw "Mach-O: __PAGEZERO must have prot=0"
      if segName != "__PAGEZERO" && segName != "__LINKEDIT" && vmsize > 0 then
        if (initprot &&& 1) == 0 || ((initprot &&& 2) != 0 && (initprot &&& 4) != 0) then
          throw s!"Mach-O: segment `{segName}` violates W^X or is unreadable (initprot={initprot})"
        if fileoff.toNat + filesize.toNat > bs.size || filesize > vmsize then
          throw s!"Mach-O: segment `{segName}` out of bounds"
        segs := segs.push { vaddr := vmaddr, memsz := vmsize, flags := initprot,
                            bytes := bs.extract fileoff.toNat (fileoff.toNat + filesize.toNat) }
    else if cmd == 0x1a || cmd == 0x11 then throw "Mach-O: LC_ROUTINES initializer refused"
    else if cmd == 0x05 then throw "Mach-O: legacy LC_UNIXTHREAD entry refused"
    else if cmd == 0x22 || cmd == 0x80000022 then throw "Mach-O: legacy LC_DYLD_INFO(_ONLY) refused"
    else if cmd == 0x0c || cmd == 0x80000018 || cmd == 0x8000001f || cmd == 0x20 || cmd == 0x80000020 || cmd == 0x80000023 then
      if cmdSize < 24 then throw "Mach-O: truncated LC_LOAD_DYLIB"
      let nameOff := ((rdU32LE bs (cmdOff + 8)).getD 0).toNat
      if nameOff ≥ cmdSize then throw "Mach-O: invalid dylib name offset"
      let dylib := rdCStr bs (cmdOff + nameOff) (cmdOff + cmdSize)
      if dylib != "/usr/lib/libSystem.B.dylib" then throw s!"Mach-O: non-libSystem dylib `{dylib}` refused"
    else if cmd == 0x80000028 then
      if cmdSize < 24 then throw "Mach-O: truncated LC_MAIN"
      entry? := some ((rdU64LE bs (cmdOff + 8)).getD 0); stackSize := (rdU64LE bs (cmdOff + 16)).getD 0
    else if cmd == 0x80000034 then
      if cmdSize < 16 then throw "Mach-O: truncated LC_DYLD_CHAINED_FIXUPS"
      let (doff, dsz) := (((rdU32LE bs (cmdOff + 8)).getD 0).toNat, ((rdU32LE bs (cmdOff + 12)).getD 0).toNat)
      if doff + dsz > bs.size then throw "Mach-O: chained fixups out of bounds"
      fixups := bs.extract doff (doff + dsz)
    else if cmd == 0x02 then
      if cmdSize < 24 then throw "Mach-O: truncated LC_SYMTAB"
      let (symoff, nsyms) := (((rdU32LE bs (cmdOff + 8)).getD 0).toNat, ((rdU32LE bs (cmdOff + 12)).getD 0).toNat)
      let (stroff, strsize) := (((rdU32LE bs (cmdOff + 16)).getD 0).toNat, ((rdU32LE bs (cmdOff + 20)).getD 0).toNat)
      if symoff + nsyms * 16 > bs.size || stroff + strsize > bs.size then throw "Mach-O: symtab out of bounds"
      for si in [:nsyms] do
        let so := symoff + si * 16
        let (strx, nType) := (((rdU32LE bs so).getD 0).toNat, bs.get! (so + 4))
        if (nType &&& 0x0e) == 0x00 && (nType &&& 0x01) == 0x01 && strx < strsize then
          let sName := rdCStr bs (stroff + strx) (stroff + strsize)
          if !sName.isEmpty && !externSyms.contains sName then externSyms := externSyms.push sName
    else if !(cmd == 0x0b || cmd == 0x0e || cmd == 0x1b || cmd == 0x1d || cmd == 0x26 ||
              cmd == 0x29 || cmd == 0x2a || cmd == 0x32 || cmd == 0x80000033) then
      throw s!"Mach-O: unsupported load command 0x{String.ofList (Nat.toDigits 16 cmd.toNat)} refused"
    cmdOff := cmdOff + cmdSize
  let some entry := entry? | throw "Mach-O: missing LC_MAIN entry point"
  if segs.isEmpty then throw "Mach-O: no loadable segments"
  return { format := .macho64, arch := cpuType, entry, stackSize, segments := segs, fixups, externSyms }

/-- `image(file)` extractor for ELF64 and 64-bit Mach-O executables. -/
def parseExeImage (bs : ByteArray) : Except String ExeImage := do
  if bs.size < 4 then throw "image: file smaller than 4 bytes"
  if bs.get! 0 == 0x7f && bs.get! 1 == 0x45 && bs.get! 2 == 0x4c && bs.get! 3 == 0x46 then parseElf64Image bs
  else if (rdU32LE bs 0) == some 0xfeedfacf then parseMachO64Image bs
  else throw "image: unrecognized executable magic (expected ELF64 or Mach-O 64)"

def encodeExeImage (img : ExeImage) : ByteArray := Id.run do
  let mut b := (ByteArray.emptyWithCapacity 256).push (match img.format with | .elf64 => 1 | .macho64 => 2)
  b := pushU32LE (pushU64LE (pushU64LE (pushU32LE b img.arch.toNat) img.entry.toNat) img.stackSize.toNat) img.segments.size
  for seg in img.segments do
    b := pushBytes (pushU32LE (pushU64LE (pushU64LE b seg.vaddr.toNat) seg.memsz.toNat) seg.flags.toNat) seg.bytes
  b := pushU32LE (pushBytes b img.fixups) img.externSyms.size
  for sym in img.externSyms do b := pushStr b sym
  return b

def exeImageDigestHex (img : ExeImage) : String := Sha256.hashHex (encodeExeImage img)

private def extractStmtImageExpr (ty : Expr) : Option Expr :=
  match ty.getAppFn, ty.getAppArgs with
  | .const nm _, args =>
    if (nm == `Tcb.exe_satisfies || nm == `Tcb.fn_certified) && args.size == 4 then
      args[0]?.filter (!·.hasLooseBVars)
    else none
  | _, _ => none

private def mkByteListExpr (bs : ByteArray) : Expr := Id.run do
  let u8Ty := mkConst `UInt8 []
  let (nilE, consFn) := (mkApp (mkConst `List.nil [.zero]) u8Ty, mkApp (mkConst `List.cons [.zero]) u8Ty)
  let mut acc := nilE
  for i in [:bs.size] do
    let b := bs.get! (bs.size - 1 - i)
    acc := mkApp2 consFn (mkApp (mkConst `UInt8.ofNat []) (mkRawNatLit b.toNat)) acc
  return acc

/-- Verifies `--check-exe FILE` by parsing `exeBytes` and checking equality in Lean's kernel via `addDeclCore`. -/
def verifyExeImageInKernel (env : Environment) (recDepth : USize) (unitOrder : Array Name)
    (exeThmName? : Option Name) (exeBytes : ByteArray) : Except String String := do
  let img ← parseExeImage exeBytes
  let digest := exeImageDigestHex img
  let kenv := env.toKernelEnv
  let targetThm ← match exeThmName? with
    | some nm => pure nm
    | none =>
      let thms := unitOrder.filter fun n => (kenv.find? n) matches some (.thmInfo _)
      let some last := thms.back? | throw "--check-exe: no theorem found in replayed unit"
      pure last
  let some (.thmInfo tv) := kenv.find? targetThm | throw s!"--check-exe: `{targetThm}` is not a verified theorem"
  let some stmtImg := extractStmtImageExpr tv.type | throw s!"--check-exe: `{targetThm}` carries no image argument"
  let mut candidates : Array (Expr × Expr) := #[
    (mkConst `String [], mkStrLit digest),
    (mkApp (mkConst `List [.zero]) (mkConst `UInt8 []), mkByteListExpr (encodeExeImage img))
  ]
  if let some ci := kenv.find? `Tcb.image then
    let retTy := match ci.type with | .forallE _ _ body _ => body | t => t
    candidates := candidates.push (retTy, mkApp (mkConst `Tcb.image []) (mkByteListExpr exeBytes))
  let checkName := Name.str targetThm "_tcb_check_exe_eq"
  let mut matched := false
  for (imgTy, diskExpr) in candidates do
    if !matched then
      let eqTy := mkApp3 (mkConst `Eq [.succ .zero]) imgTy stmtImg diskExpr
      let eqPrf := mkApp2 (mkConst `Eq.refl [.succ .zero]) imgTy diskExpr
      let chkDecl := Declaration.thmDecl { name := checkName, levelParams := [], type := eqTy, value := eqPrf }
      if (env.addDeclCore 0 recDepth chkDecl none).isOk then matched := true
  if !matched then throw s!"--check-exe: kernel Eq.refl rejected image(FILE) ({digest}) against `{targetThm}`"
  return digest

/-! # Section 7: Pinned Clean `Init` Base Builder, Receipts, `--print`, Manifest Suite & CLI -/

private def jsonEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if c.toNat < 0x20 then
      let hexC (d : Nat) := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (97 + d - 10)
      out := out ++ "\\u00" ++ String.ofList [hexC (c.toNat / 16), hexC (c.toNat % 16)]
    else out := out.push c
  return out.push '"'

private def nameComponentsJson (n : Name) : String :=
  let rec collect : Name → List String
    | .anonymous => []
    | .str pre s => collect pre ++ [s!"[\"str\",{jsonEscape s}]"]
    | .num pre i => collect pre ++ [s!"[\"num\",{i}]"]
  "[" ++ ",".intercalate (collect n) ++ "]"

private def constKindStr : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def renderReceiptJsonl (baseSha : String) (unitShas : Array String) (unitDeclRecords : Nat)
    (st : ReplayEnvState) (closure : Std.HashMap Name (Array Name)) : String := Id.run do
  let kenv := st.env.toKernelEnv
  let unitsJson := "[" ++ ",".intercalate (unitShas.toList.map jsonEscape) ++ "]"
  let hdr :=
    "{\"header\":{\"checker\":\"lean-4.35.0-tcb-replay\",\"mode\":\"cold-sequential\"," ++
    "\"policy\":\"strict:{propext,Quot.sound};unit_axioms:0;unsafe:refuse\"," ++
    s!"\"base_sha256\":{jsonEscape baseSha},\"unit_sha256s\":{unitsJson}," ++
    s!"\"unit_constants\":{st.unitOrder.size},\"decl_records\":{unitDeclRecords},\"total_decl_records\":{st.declRecords},\"verdict\":\"accepted\"}}"
  let mut lines : Array String := #[hdr]
  for n in st.unitOrder do
    if let some ci := kenv.find? n then
      let axsJson := "[" ++ ",".intercalate ((closure.getD n #[]).toList.map nameComponentsJson) ++ "]"
      lines := lines.push (
        s!"\{\"decl\":\{\"name\":{nameComponentsJson n},\"display\":{jsonEscape n.toString}," ++
        s!"\"kind\":{jsonEscape (constKindStr ci)},\"decl_key\":{jsonEscape (constDefHash ci)},\"axioms\":{axsJson}}}")
  return "\n".intercalate lines.toList ++ "\n"

/-- Statement & transitive unit ghost-definition closure printer via Lean's `PrettyPrinter`. -/
def printTrustStatements (st : ReplayEnvState) (closure : Std.HashMap Name (Array Name))
    (roots : Array Name) (baseSha : String) : IO Unit := do
  let kenv := st.env.toKernelEnv
  let targetRoots := if roots.isEmpty then st.unitOrder else roots
  for r in targetRoots do
    if (kenv.find? r).isNone then throw <| IO.userError s!"--print: unknown constant `{r}`"
  let mut vis : NameSet := {}; let mut topo : Array Name := #[]; let mut stack := targetRoots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!; stack := stack.pop
    if done then
      if !topo.contains n then topo := topo.push n
    else if !vis.contains n && st.unitNames.contains n then
      if let some ci := kenv.find? n then
        vis := vis.insert n; stack := stack.push (n, true)
        for dep in directRefsOf kenv ci do
          if st.unitNames.contains dep && !vis.contains dep then stack := stack.push (dep, false)
  IO.println s!"-- tcb/replay statement & ghost closure (Lean {Lean.versionString}, base={baseSha})"
  let ppInEnv (e : Expr) : IO Format := do
    let (fmt, _) ← Meta.MetaM.toIO (PrettyPrinter.ppExpr e)
      { fileName := "<tcb-replay-print>", fileMap := default } { env := st.env } {} {}
    return fmt
  for n in topo do
    if let some ci := kenv.find? n then
      let lvls := if ci.levelParams.isEmpty then "" else ".{" ++ ", ".intercalate (ci.levelParams.map Name.toString) ++ "}"
      let axs := (closure.getD n #[]).toList.map Name.toString
      let axTag := if axs.isEmpty then "[]" else "[" ++ ", ".intercalate axs ++ "]"
      match ci with
      | .thmInfo v => IO.println s!"-- axioms: {axTag}\ntheorem {n}{lvls} : {← ppInEnv v.type}"
      | .defnInfo v => IO.println s!"def {n}{lvls} : {← ppInEnv v.type} :=\n  {← ppInEnv v.value}"
      | .opaqueInfo v => IO.println s!"opaque {n}{lvls} : {← ppInEnv v.type}"
      | .axiomInfo v => IO.println s!"axiom {n}{lvls} : {← ppInEnv v.type}"
      | .quotInfo v => IO.println s!"quot {n}{lvls} : {← ppInEnv v.type}"
      | .inductInfo v =>
        if v.all.head? == some v.name then
          for tn in v.all do
            if let some (.inductInfo tv) := kenv.find? tn then
              IO.println s!"inductive {tn}{lvls} : {← ppInEnv tv.type}"
              for cn in tv.ctors do
                if let some (.ctorInfo cv) := kenv.find? cn then IO.println s!"  | {cn} : {← ppInEnv cv.type}"
      | .ctorInfo _ | .recInfo _ => pure ()

private def initBaseRoots : Array Name := #[
  `Eq, `Eq.refl, `Eq.rec, `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound, `propext,
  `True, `True.intro, `False, `Not, `And, `Or, `Iff, `Exists, `Decidable, `ite, `dite, `cond, `decide,
  `Unit, `PUnit, `Prod, `PProd, `Sum, `PSigma, `Sigma, `Subtype, `Option, `Bool, `Bool.false, `Bool.true,
  `Nat, `Nat.zero, `Nat.succ, `Nat.rec, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.pow, `Nat.gcd,
  `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight,
  `Fin, `BitVec, `UInt8, `UInt16, `UInt32, `UInt64, `USize,
  `Int, `Int.ofNat, `Int.negSucc, `Int.tdiv, `Int.tmod, `Int.ediv, `Int.emod,
  `List, `List.nil, `List.cons, `Array, `ByteArray, `Char, `Char.ofNat, `String, `String.ofList, `String.mk
]

/-- Builds and self-verifies the clean 0-unsafe `{propext, Quot.sound}` Lean 4.35 `Init` base. -/
def buildPinnedInitBase (recDepth : USize) : IO (Except String (ReplayEnvState × String)) := do
  initSearchPath (← findSysroot)
  let sysEnv ← importModules #[{ module := `Init }] {} (loadExts := false)
  let kenv := sysEnv.toKernelEnv
  let mut vis : NameSet := {}; let mut order : Array Name := #[]; let mut stack := initBaseRoots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!; stack := stack.pop
    if done then order := order.push n
    else if !vis.contains n then
      if let some ci := kenv.find? n then
        vis := vis.insert n; stack := stack.push (n, true)
        let mut deps : Array Name := (stripMData ci.type).getUsedConstants
        match ci with
        | .defnInfo v | .thmInfo v | .opaqueInfo v => deps := deps ++ (stripMData v.value).getUsedConstants
        | .axiomInfo _ => pure ()
        | .quotInfo _ => deps := deps.push `Eq
        | .inductInfo v =>
          for t in v.all do
            if let some (.inductInfo ti) := kenv.find? t then
              deps := deps ++ (stripMData ti.type).getUsedConstants
              for k in ti.ctors do
                if let some (.ctorInfo ki) := kenv.find? k then
                  deps := deps ++ ((stripMData ki.type).getUsedConstants.filter (!v.all.contains ·))
        | .ctorInfo v => deps := deps.push v.induct
        | .recInfo v => for t in v.all do deps := deps.push t
        for d in deps do if !vis.contains d then stack := stack.push (d, false)
  let mut env ← mkEmptyEnvironment 0; let mut baseNames : NameSet := {}
  let mut baseOrder : Array Name := #[]; let mut declRecords := 0; let mut addedQuot := false
  let recBase (ns : NameSet) (ord : Array Name) (nm : Name) : NameSet × Array Name :=
    if ns.contains nm then (ns, ord) else (ns.insert nm, ord.push nm)
  for n in order do
    if (env.toKernelEnv.find? n).isSome then continue
    let some ci := kenv.find? n | continue
    if ci.isUnsafe || (ci matches .defnInfo { safety := .partial, .. }) then
      return .error s!"pinned Init base reached unsafe/partial constant `{n}`"
    let singleDecl? : Option (Name × Declaration) ← match ci with
      | .defnInfo v => pure (some (v.name, .defnDecl { v with type := stripMData v.type, value := stripMData v.value }))
      | .thmInfo v => pure (some (v.name, .thmDecl { v with type := stripMData v.type, value := stripMData v.value }))
      | .opaqueInfo v => pure (some (v.name, .opaqueDecl { v with type := stripMData v.type, value := stripMData v.value }))
      | .axiomInfo v =>
        if !isAllowedAxiom v.name then return .error s!"pinned Init base reached disallowed axiom `{v.name}`"
        pure (some (v.name, .axiomDecl { v with type := stripMData v.type }))
      | _ => pure none
    if let some (nm, decl) := singleDecl? then
      match env.addDeclCore 0 recDepth decl none with
      | .ok e =>
        env := e; declRecords := declRecords + 1
        let (ns, ord) := recBase baseNames baseOrder nm; baseNames := ns; baseOrder := ord
      | .error err => return .error s!"Init base `{nm}` failed: {formatKernelException err}"
    else match ci with
      | .quotInfo _ =>
        if !addedQuot then
          match env.addDeclCore 0 recDepth .quotDecl none with
          | .ok e =>
            env := e; addedQuot := true; declRecords := declRecords + 4
            for qn in quotCanonNames do
              let (ns, ord) := recBase baseNames baseOrder qn; baseNames := ns; baseOrder := ord
          | .error err => return .error s!"Init base quot failed: {formatKernelException err}"
      | .inductInfo v =>
        let headName := v.all.headD v.name
        if let some (.inductInfo hv) := kenv.find? headName then
          let mut indTypes : Array InductiveType := #[]
          let mut allCtors : Array Name := #[]
          for t in hv.all do
            let some (.inductInfo ti) := kenv.find? t | return .error s!"Init base missing `{t}`"
            let mut ctors : Array Constructor := #[]
            for k in ti.ctors do
              let some (.ctorInfo ki) := kenv.find? k | return .error s!"Init base missing ctor `{k}`"
              ctors := ctors.push { name := ki.name, type := stripMData ki.type }; allCtors := allCtors.push ki.name
            indTypes := indTypes.push { name := ti.name, type := stripMData ti.type, ctors := ctors.toList }
          match env.addDeclCore 0 recDepth (.inductDecl hv.levelParams hv.numParams indTypes.toList hv.isUnsafe) none with
          | .ok e =>
            env := e; declRecords := declRecords + 1
            let numNested := match env.toKernelEnv.find? headName with
              | some (.inductInfo dHead) => dHead.numNested | _ => 0
            let recNames := hv.all.map (Name.str · "rec") ++
              (List.range numNested).map (fun i => Name.str headName s!"rec_{i + 1}")
            for bn in hv.all ++ allCtors.toList ++ recNames do
              let (ns, ord) := recBase baseNames baseOrder bn; baseNames := ns; baseOrder := ord
          | .error err => return .error s!"Init base induct `{headName}` failed: {formatKernelException err}"
      | _ => pure ()
  let finalKenv := env.toKernelEnv
  if let .error e := verifyPinSetPresent "Init-base" finalKenv (t9PinnedHashes.map (·.1)) then return .error e
  let mut hashBuf := ByteArray.emptyWithCapacity (baseOrder.size * 40)
  for bn in baseOrder do
    if let some bci := finalKenv.find? bn then hashBuf := hashBuf ++ encodeConstantInfo bci
  let baseSha := Sha256.hashHex hashBuf
  if baseSha != pinnedInitClosureSha256 then
    return .error s!"pinned Init closure hash drift (got {baseSha}, pinned {pinnedInitClosureSha256})"
  return .ok ({ env, baseNames, baseOrder, unitNames := {}, unitOrder := #[], declRecords }, baseSha)

inductive BaseConfig where
  | pinnedInit (expectedSha? : Option String) | baseFile (path : String) (expectedSha? : Option String) | closedStream

structure ReplayOptions where
  baseCfg : BaseConfig := .pinnedInit none
  unitFiles : Array String := #[]
  recDepth : USize := 4096
  expectDecls? : Option Nat := none
  receiptPath? : Option String := none
  doPrint : Bool := false
  printRoots : Array Name := #[]
  checkExePath? : Option String := none
  exeThmName? : Option Name := none

def executeReplay (opts : ReplayOptions) : IO (Except String String) := do
  let emptyState : IO ReplayEnvState := do
    return { env := ← mkEmptyEnvironment 0, baseNames := {}, baseOrder := #[], unitNames := {}, unitOrder := #[], declRecords := 0 }
  let (stBase, baseSha) ← match opts.baseCfg with
    | .pinnedInit expSha? =>
      match ← buildPinnedInitBase opts.recDepth with
      | .error e => return .error e
      | .ok (st, sha) =>
        if let some exp := expSha? then
          if sha != exp.toLower then return .error s!"pinned Init base hash mismatch (got {sha}, expected {exp.toLower})"
        pure (st, sha)
    | .baseFile bPath expSha? =>
      let bBytes ← IO.FS.readBinFile bPath
      let bSha := Sha256.hashHex bBytes
      if let some exp := expSha? then
        if bSha != exp.toLower then return .error s!"base hash mismatch on `{bPath}` (got {bSha}, expected {exp.toLower})"
      let es ← emptyState
      match parseNdjsonStream bPath bBytes >>= fun p => replayParsedStream bPath true true opts.recDepth p es with
      | .ok s => pure (s, bSha) | .error e => return .error e
    | .closedStream => pure (← emptyState, "closed-stream")
  let baseDeclRecords := stBase.declRecords
  let mut st := stBase; let mut unitShas : Array String := #[]
  let isClosed := opts.baseCfg matches .closedStream
  if opts.unitFiles.isEmpty && !(opts.baseCfg matches .baseFile _ _) then return .error "no NDJSON unit files supplied"
  for uPath in opts.unitFiles do
    let uBytes ← IO.FS.readBinFile uPath
    unitShas := unitShas.push (Sha256.hashHex uBytes)
    match parseNdjsonStream uPath uBytes >>= fun p => replayParsedStream uPath isClosed false opts.recDepth p st with
    | .ok s => st := if isClosed then { s with unitNames := s.baseNames, unitOrder := s.baseOrder } else s
    | .error e => return .error e
  let unitDeclRecords := if isClosed || opts.unitFiles.isEmpty then st.declRecords else st.declRecords - baseDeclRecords
  if let some expCount := opts.expectDecls? then
    if unitDeclRecords != expCount then
      return .error s!"verified declaration count mismatch (got {unitDeclRecords}, expected {expCount})"
  let allCheckedNames := if isClosed then st.baseOrder else st.baseOrder ++ st.unitOrder
  let closure ← match computeAxiomClosure st.env.toKernelEnv allCheckedNames with
    | .ok c => pure c | .error e => return .error e
  if let .error e := enforceAxiomPolicy "axiom-guard" closure allCheckedNames then return .error e
  if let some exePath := opts.checkExePath? then
    let exeBytes ← IO.FS.readBinFile exePath
    if let .error e := verifyExeImageInKernel st.env opts.recDepth st.unitOrder opts.exeThmName? exeBytes then
      return .error e
  if opts.doPrint then printTrustStatements st closure opts.printRoots baseSha
  if let some rPath := opts.receiptPath? then
    let jsonl := renderReceiptJsonl baseSha unitShas unitDeclRecords st closure
    if rPath == "-" then IO.print jsonl else IO.FS.writeFile rPath jsonl
  return .ok s!"tcb-replay: accepted {unitDeclRecords} declaration records ({st.unitOrder.size} unit constants, base={baseSha})"

structure FixtureSpec where
  name : String := ""
  file : String := ""
  sha256 : String := ""
  mode : String := "unit"
  expect : String := "refuse"
  errorContains : String := ""

private def isWsChar (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'
private def trimAscii (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWsChar).reverse.dropWhile isWsChar).reverse)
private def stripTomlString (v : String) : Option String :=
  match (trimAscii v).toList with
  | '"' :: rest => match rest.reverse with | '"' :: bodyRev => some (String.ofList bodyRev.reverse) | _ => none
  | _ => none

private def parseManifestToml (content : String) : Except String (Array FixtureSpec) := do
  let mut specs : Array FixtureSpec := #[]; let mut cur? : Option FixtureSpec := none
  for rawLine in content.splitOn "\n" do
    let line := match rawLine.splitOn "#" with | h :: _ => trimAscii h | [] => ""
    if line.isEmpty then continue
    if line == "[[fixture]]" then
      if let some prev := cur? then specs := specs.push prev
      cur? := some {}
    else if !line.startsWith "[" then
      if let [kRaw, vRaw] := line.splitOn "=" then
        let k := trimAscii kRaw
        let some v := stripTomlString vRaw | throw s!"manifest.toml: expected string for `{k}`"
        if let some cur := cur? then
          cur? := some (← match k with
            | "name" => pure { cur with name := v } | "file" => pure { cur with file := v }
            | "sha256" => pure { cur with sha256 := v } | "mode" => pure { cur with mode := v }
            | "expect" => pure { cur with expect := v } | "error_contains" => pure { cur with errorContains := v }
            | "category" | "description" => pure cur
            | _ => throw s!"manifest.toml: unknown key `{k}`")
  if let some last := cur? then specs := specs.push last
  if specs.isEmpty then throw "manifest.toml: 0 [[fixture]] entries found"
  return specs

def runManifestSuite (manifestPath : String) : IO UInt32 := do
  let specs ← match parseManifestToml (← IO.FS.readFile manifestPath) with
    | .ok s => pure s | .error e => IO.eprintln s!"tcb-replay: {e}"; return 1
  let parts := manifestPath.splitOn "/"
  let baseDir := if parts.length ≤ 1 then "." else "/".intercalate parts.dropLast
  let (initSt, initSha) ← match ← buildPinnedInitBase 4096 with
    | .ok r => pure r | .error e => IO.eprintln s!"tcb-replay: {e}"; return 1
  let initCl ← match computeAxiomClosure initSt.env.toKernelEnv initSt.baseOrder with
    | .ok c => pure c | .error e => IO.eprintln s!"tcb-replay: {e}"; return 1
  if let .error e := enforceAxiomPolicy "Init-base" initCl initSt.baseOrder then
    IO.eprintln s!"tcb-replay: {e}"; return 1
  let mut passed := 0; let mut failed := 0
  for sp in specs do
    let fPath := baseDir ++ "/" ++ sp.file
    let fBytes ← IO.FS.readBinFile fPath
    let actualSha := Sha256.hashHex fBytes
    if !sp.sha256.isEmpty && actualSha != sp.sha256.toLower then
      IO.eprintln s!"FAIL [{sp.name}]: sha256 mismatch (got {actualSha}, expected {sp.sha256})"
      failed := failed + 1; continue
    let res : Except String String ← match sp.mode with
      | "unit" =>
        pure (do
          let parsed ← parseNdjsonStream fPath fBytes
          let st' ← replayParsedStream fPath false false 4096 parsed initSt
          let cl ← computeAxiomClosure st'.env.toKernelEnv (st'.baseOrder ++ st'.unitOrder)
          enforceAxiomPolicy fPath cl st'.unitOrder
          return "accepted")
      | "base" => executeReplay { baseCfg := .baseFile fPath none, unitFiles := #[] }
      | "closed-stream" => executeReplay { baseCfg := .closedStream, unitFiles := #[fPath] }
      | m => pure (.error s!"unknown mode `{m}`")
    match sp.expect, res with
    | "accept", .ok _ => passed := passed + 1
    | "accept", .error e => IO.eprintln s!"FAIL [{sp.name}]: expected accept, got: {e}"; failed := failed + 1
    | "refuse", .ok msg => IO.eprintln s!"FAIL [{sp.name}]: expected refuse, ACCEPTED ({msg})!"; failed := failed + 1
    | "refuse", .error e =>
      if !sp.errorContains.isEmpty && (e.splitOn sp.errorContains).length < 2 then
        IO.eprintln s!"FAIL [{sp.name}]: unexpected error:\n  got: {e}\n  expected: {sp.errorContains}"
        failed := failed + 1
      else passed := passed + 1
    | exp, _ => IO.eprintln s!"FAIL [{sp.name}]: invalid expect `{exp}`"; failed := failed + 1
  IO.println s!"tcb-replay manifest: {passed}/{specs.size} fixtures verified (Init base sha256={initSha})"
  return if failed == 0 then 0 else 1

private def parseCliName (s : String) : Name := (s.splitOn ".").foldl Name.str .anonymous

private def parseCli (args : List String) : Except String ReplayOptions :=
  let args := match args with | "replay" :: rest => rest | other => other
  let rec loop : List String → ReplayOptions → Except String ReplayOptions
    | [], opts => return opts
    | a :: rest, opts =>
      if a.startsWith "--" then
        match a, rest with
        | "--init-base", r => loop r { opts with baseCfg := .pinnedInit none }
        | "--closed-stream", r => loop r { opts with baseCfg := .closedStream }
        | "--print", r => loop r { opts with doPrint := true }
        | "--init-base-sha256", sha :: r => loop r { opts with baseCfg := .pinnedInit (some sha) }
        | "--base", path :: r =>
          let prev := match opts.baseCfg with | .baseFile _ sh => sh | _ => none
          loop r { opts with baseCfg := .baseFile path prev }
        | "--base-sha256", sha :: r =>
          let cfg := match opts.baseCfg with
            | .baseFile p _ => .baseFile p (some sha) | .pinnedInit _ => .pinnedInit (some sha)
            | .closedStream => .closedStream
          loop r { opts with baseCfg := cfg }
        | "--rec-depth", d :: r =>
          match d.toNat? with | some n => loop r { opts with recDepth := n.toUSize } | none => throw s!"invalid --rec-depth `{d}`"
        | "--expect-decls", c :: r =>
          match c.toNat? with | some n => loop r { opts with expectDecls? := some n } | none => throw s!"invalid --expect-decls `{c}`"
        | "--receipt", p :: r => loop r { opts with receiptPath? := some p }
        | "--print-root", nm :: r => loop r { opts with doPrint := true, printRoots := opts.printRoots.push (parseCliName nm) }
        | "--check-exe", p :: r => loop r { opts with checkExePath? := some p }
        | "--exe-thm", nm :: r => loop r { opts with exeThmName? := some (parseCliName nm) }
        | flag, _ => throw s!"unknown or incomplete option `{flag}`"
      else loop rest { opts with unitFiles := opts.unitFiles.push a }
  loop args {}

def usageText : String :=
  "usage:\n" ++
  "  Replay [replay] [--init-base | --base BASE.ndjson [--base-sha256 HEX] | --closed-stream]\n" ++
  "         [--expect-decls N] [--rec-depth N] [--receipt OUT.jsonl]\n" ++
  "         [--print [--print-root NAME]] [--check-exe FILE [--exe-thm NAME]] UNIT.ndjson...\n" ++
  "  Replay --check-manifest MANIFEST.toml"

def runCli (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] | [] => IO.eprintln usageText; return 2
  | ["--check-manifest", mPath] | ["replay", "--check-manifest", mPath] => runManifestSuite mPath
  | _ =>
    match parseCli args with
    | .error e => IO.eprintln s!"tcb-replay: {e}\n{usageText}"; return 2
    | .ok opts =>
      match ← executeReplay opts with
      | .ok msg => IO.println msg; return 0
      | .error e => IO.eprintln s!"tcb-replay: REFUSED: {e}"; return 1

end Tcb.Replay

def main (args : List String) : IO UInt32 := Tcb.Replay.runCli args
