"""Random program generator, by level. Each level adds constructs to the one below:

  1  integer arithmetic at every width and signedness, comparisons, casts, let, if
  2  mutable locals, assignment, loops (while with invariants, for, loop/break/continue), return
  3  functions: calls, many parameters, `&mut` and `&` parameters, recursion, shadowing
  4  structs, tuples, enums and match
  5  arrays and slices

`avoid` names constructs with a known, recorded defect (see FINDINGS.md), so that a campaign can
look for new failures.
"""
from __future__ import annotations

import math
import random

from . import lang as L
from .interp import Diverge, Interp, Trap

SMALL = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 31, 32, 33, 63, 64, 65, 100, 127, 128,
         129, 200, 254, 255, 256, 257, 1000, 4095, 32767, 32768, 32769, 65535, 65536, 65537,
         2147483647, 2147483648, 4294967295, 4294967296, 9223372036854775807]

# `cast_signed` / `cast_unsigned` join a type to its own other signedness only.
SIGN_PAIRS = {(L.U8, L.I8), (L.U16, L.I16), (L.U32, L.I32), (L.U64, L.I64), (L.USIZE, L.ISIZE)}

SHAPES = {  # relative weights of expression shapes for an integer type
    "safe_arith": 3.0, "raw_arith": 0.35, "wrapping": 3.0, "safe_div": 1.0, "raw_div": 0.15,
    "bits": 2.0, "safe_shift": 1.2, "raw_shift": 0.15, "not": 0.6, "neg": 0.5, "conv": 2.2,
    "ifexpr": 1.0, "call": 2.5, "field": 2.0, "index": 2.0, "match": 1.2, "len": 0.5,
}


class Var:
    __slots__ = ("name", "ty", "mutable", "mode", "role")

    def __init__(self, name, ty, mutable=False, mode="val", role="var"):
        self.name = name
        self.ty = ty
        self.mutable = mutable
        self.mode = mode  # "val" | "ref" | "mut": a reference parameter
        self.role = role  # "var" | "counter"


class Gen:
    def __init__(self, seed: int, level: int, avoid=frozenset()):
        self.rng = random.Random(seed)
        self.seed = seed
        self.level = level
        self.avoid = set(avoid)
        self.uid = 0
        self.structs: list = []
        self.enums: list = []
        self.fns: list = []  # helpers that may be called
        self.effects_div: set = set()

    # ---- basics ------------------------------------------------------------------------------

    def fresh(self, prefix: str) -> str:
        self.uid += 1
        return f"{prefix}{self.uid}"

    def p(self, x: float) -> bool:
        return self.rng.random() < x

    def pick(self, xs):
        return self.rng.choice(xs)

    def weighted(self, table: dict) -> str:
        keys = list(table)
        return self.rng.choices(keys, weights=[table[k] for k in keys])[0]

    def int_ty(self) -> L.IntTy:
        return self.rng.choices(L.INTS, weights=[3, 2, 3, 3, 1.5, 3, 2, 3, 3, 0.5])[0]

    def scalar_ty(self):
        return L.BOOL if self.p(0.1) else self.int_ty()

    # ---- literals ----------------------------------------------------------------------------

    def value(self, ty: L.IntTy) -> int:
        r = self.rng.random()
        if r < 0.5:
            v = self.pick(SMALL)
            if ty.signed and self.p(0.4):
                v = -v
            if ty.fits(v):
                return v
            return ty.wrap(v)
        if r < 0.72:
            return self.pick([ty.hi, ty.hi - 1, ty.lo, ty.lo + 1, ty.hi // 2, ty.hi // 2 + 1, 0, 1,
                              -1 if ty.signed else ty.hi - 2])
        if r < 0.85:
            k = self.rng.randrange(ty.bits)
            return ty.wrap((1 << k) - self.pick([0, 1, -1]))
        return self.rng.randint(ty.lo, ty.hi)

    def lit(self, ty: L.IntTy, v: int | None = None) -> L.Lit:
        if v is None:
            v = self.value(ty)
        style = "dec"
        if v == ty.lo and ty.signed:
            styles = ["minexpr"]
            if "assoc_const" not in self.avoid:
                styles.append("min")
            if "min_literal" not in self.avoid:
                styles.append("dec")
            style = self.pick(styles)
        elif v == ty.hi and "assoc_const" not in self.avoid and self.p(0.3):
            style = "max"
        elif v >= 0 and self.p(0.12):
            style = "hex"
        return L.Lit(ty, v, style)

    def u32(self, v: int) -> L.Lit:
        return L.Lit(L.U32, v)

    def blit(self) -> L.Lit:
        return L.Lit(L.BOOL, self.p(0.5))

    # ---- scope -------------------------------------------------------------------------------

    def vars_of(self, sc: list, ty, include_counter=True) -> list:
        return [v for v in sc if v.ty == ty and (include_counter or v.role != "counter")]

    def ref(self, v: Var) -> L.Expr:
        if v.mode != "val" and isinstance(v.ty, (L.IntTy, L.BoolTy)):
            return L.Deref(v.ty, v.name)
        return L.Var(v.ty, v.name)

    # ---- expressions -------------------------------------------------------------------------

    def leaf(self, ty, sc: list) -> L.Expr:
        cands = self.vars_of(sc, ty)
        if cands and self.p(0.75):
            return self.ref(self.pick(cands))
        if isinstance(ty, L.BoolTy):
            ints = [v for v in sc if isinstance(v.ty, L.IntTy)]
            if ints and self.p(0.7):
                v = self.pick(ints)
                return L.Binop(L.BOOL, self.pick(["<", "<=", ">", ">=", "==", "!="]), self.ref(v),
                               self.lit(v.ty))
            return self.blit()
        if isinstance(ty, L.IntTy):
            agg = self.aggregate_leaves(ty, sc)
            if agg and self.p(0.5):
                return self.pick(agg)
            ints = [v for v in sc if isinstance(v.ty, L.IntTy) and v.ty != ty]
            if ints and self.p(0.35):
                return self.convert_to(ty, self.ref(self.pick(ints)))
            return self.lit(ty)
        return self.make_value(ty, sc, 0)

    def aggregate_leaves(self, ty, sc: list) -> list:
        """Field, tuple and index reads of type `ty` from the variables in scope."""
        out = []
        for v in sc:
            base = L.Var(v.ty, v.name)
            if isinstance(v.ty, L.StructTy):
                for n, t in v.ty.fields:
                    if t == ty:
                        out.append(L.Field(t, base, n))
                    elif isinstance(t, L.StructTy):
                        for n2, t2 in t.fields:
                            if t2 == ty:
                                out.append(L.Field(t2, L.Field(t, base, n), n2))
                    elif isinstance(t, L.ArrayTy) and t.elem == ty:
                        out.append(L.Index(ty, L.Field(t, base, n), L.Lit(L.USIZE, self.rng.randrange(t.n))))
            elif isinstance(v.ty, L.TupleTy):
                for i, t in enumerate(v.ty.elems):
                    if t == ty:
                        out.append(L.TupleIdx(t, base, i))
            elif isinstance(v.ty, L.ArrayTy):
                if v.ty.elem == ty:
                    out.append(L.Index(ty, base, self.index_expr(v.ty.n, sc)))
                elif isinstance(v.ty.elem, L.StructTy):
                    for n, t in v.ty.elem.fields:
                        if t == ty:
                            elem = L.Index(v.ty.elem, base, self.index_expr(v.ty.n, sc))
                            out.append(L.Field(t, elem, n))
                elif isinstance(v.ty.elem, L.ArrayTy) and v.ty.elem.elem == ty:
                    row = L.Index(v.ty.elem, base, self.index_expr(v.ty.n, sc))
                    out.append(L.Index(ty, row, self.index_expr(v.ty.elem.n, sc)))
            elif isinstance(v.ty, L.SliceTy) and v.ty.elem == ty:
                # A read behind a length test: the slice's length is the caller's choice.
                i = self.lit(L.USIZE, self.rng.randrange(4))
                out.append(L.IfExpr(ty, L.Binop(L.BOOL, "<", i, L.Len(L.USIZE, base)),
                                    L.Block([], L.Index(ty, base, i)), L.Block([], self.lit(ty))))
        if ty == L.USIZE:
            for v in sc:
                if isinstance(v.ty, L.SliceTy):
                    out.append(L.Len(L.USIZE, L.Var(v.ty, v.name)))
        return out

    def index_expr(self, n: int, sc: list, depth: int = 1) -> L.Expr:
        """A usize index below `n`."""
        idx = [v for v in sc if v.ty == L.USIZE and v.role == "counter"]
        r = self.rng.random()
        if r < 0.45 or (not idx and r < 0.7):
            return L.Lit(L.USIZE, self.rng.randrange(n))
        if idx and r < 0.7:
            e = self.ref(self.pick(idx))
        else:
            e = self.gen(L.USIZE, depth, sc)
        return L.Binop(L.USIZE, "%", e, L.Lit(L.USIZE, n))

    def convert_to(self, ty: L.IntTy, e: L.Expr) -> L.Expr:
        """`e` (an int or bool) converted to `ty` by some conversion the language offers."""
        src = e.ty
        if isinstance(src, L.BoolTy):
            return L.Conv(ty, "as", e)
        options = []
        lossless = (not src.signed and not ty.signed and src.bits <= ty.bits) or \
                   (not src.signed and ty.signed and src.bits < ty.bits) or \
                   (src.signed and ty.signed and src.bits <= ty.bits)
        if lossless:
            options += ["as"] * 4
        if (src, ty) in SIGN_PAIRS or (ty, src) in SIGN_PAIRS:
            options += ["cast_signed" if ty.signed else "cast_unsigned"] * 3
        options += ["truncate", "narrow"]
        kind = self.pick(options)
        if kind == "truncate" and src.signed and src.bits < ty.bits and "signed_truncate_widen" in self.avoid:
            kind = "as" if lossless else "narrow"
        if kind == "narrow":
            # Keep the value in range most of the time.
            if not lossless and self.p(0.85):
                m = ty.hi if ty.signed else ty.hi
                mask = min(m, src.hi)
                if src.signed and ty.signed and ty.bits < src.bits and self.p(0.5):
                    e = L.Binop(src, "%", e, L.Lit(src, ty.hi))
                else:
                    bit = (1 << mask.bit_length()) - 1
                    bit = bit if bit <= mask else bit >> 1
                    e = L.Binop(src, "&", e, L.Lit(src, max(bit, 1)))
        return L.Conv(ty, kind, e)

    def gen(self, ty, depth: int, sc: list) -> L.Expr:
        if isinstance(ty, L.BoolTy):
            return self.gen_bool(depth, sc)
        if isinstance(ty, L.IntTy):
            return self.gen_int(ty, depth, sc)
        return self.make_value(ty, sc, depth)

    def gen_bool(self, depth: int, sc: list) -> L.Expr:
        if depth <= 0 or self.p(0.15):
            return self.leaf(L.BOOL, sc)
        k = self.weighted({"cmp": 6, "and": 0.8, "or": 0.8, "not": 0.4, "ifexpr": 0.3,
                           "call": 0.5 if self.level >= 3 else 0})
        if k == "cmp":
            ints = [v.ty for v in sc if isinstance(v.ty, L.IntTy)]
            ity = self.pick(ints) if ints and self.p(0.8) else self.int_ty()
            op = self.pick(["<", "<=", ">", ">=", "==", "!="])
            return L.Binop(L.BOOL, op, self.gen_int(ity, depth - 1, sc), self.gen_int(ity, depth - 1, sc))
        if k in ("and", "or"):
            op = "&&" if k == "and" else "||"
            return L.Binop(L.BOOL, op, self.gen_bool(depth - 1, sc), self.gen_bool(depth - 1, sc))
        if k == "not":
            return L.Unop(L.BOOL, "!", self.gen_bool(depth - 1, sc))
        if k == "call":
            c = self.gen_call(L.BOOL, depth, sc)
            if c is not None:
                return c
        return L.IfExpr(L.BOOL, self.gen_bool(depth - 1, sc), L.Block([], self.gen_bool(depth - 1, sc)),
                        L.Block([], self.gen_bool(depth - 1, sc)))

    def mask(self, ty: L.IntTy, e: L.Expr, bound: int) -> L.Expr:
        """An expression with |value| <= bound, derived from `e`."""
        bound = max(bound, 1)
        if ty.signed:
            return L.Binop(ty, "%", e, self.lit(ty, min(bound, ty.hi)))
        bit = (1 << bound.bit_length()) - 1
        if bit > bound:
            bit >>= 1
        return L.Binop(ty, "&", e, self.lit(ty, max(bit, 1)))

    def gen_int(self, ty: L.IntTy, depth: int, sc: list) -> L.Expr:
        if depth <= 0 or self.p(0.18):
            return self.leaf(ty, sc)
        table = dict(SHAPES)
        if not ty.signed:
            table["neg"] = 0
        if self.level < 3:
            table["call"] = 0
        if self.level < 4:
            table["field"] = table["match"] = 0
        if self.level < 5:
            table["index"] = table["len"] = 0
        k = self.weighted(table)
        a = lambda t=ty: self.gen_int(t, depth - 1, sc)
        if k == "safe_arith":
            op = self.pick(["+", "-", "*"])
            x, y = a(), a()
            if op == "*":
                b = math.isqrt(ty.hi)
                return L.Binop(ty, op, self.mask(ty, x, b), self.mask(ty, y, b))
            if op == "+":
                return L.Binop(ty, op, self.mask(ty, x, ty.hi // 2), self.mask(ty, y, ty.hi // 2))
            if ty.signed:
                return L.Binop(ty, op, self.mask(ty, x, ty.hi // 2), self.mask(ty, y, ty.hi // 2))
            top = 1 << (ty.bits - 1)
            return L.Binop(ty, op, L.Binop(ty, "|", x, self.lit(ty, top)),
                           L.Binop(ty, "&", y, self.lit(ty, top - 1)))
        if k == "raw_arith":
            return L.Binop(ty, self.pick(["+", "-", "*"]), a(), a())
        if k == "wrapping":
            methods = ["wrapping_add", "wrapping_sub", "wrapping_mul", "wrapping_add"]
            if "x86_wrapping_methods" not in self.avoid:
                methods += ["wrapping_neg", "wrapping_div", "wrapping_rem"]
            m = self.pick(methods)
            x = a()
            if m == "wrapping_neg":
                return L.Method(ty, m, x, [])
            y = self.leaf(ty, sc) if "x86_method_arg" in self.avoid else a()
            if m in ("wrapping_div", "wrapping_rem"):
                y = L.Binop(ty, "|", y, self.lit(ty, 1))
            return L.Method(ty, m, x, [y])
        if k == "safe_div":
            op = self.pick(["/", "%"])
            x, y = a(), a()
            if ty.signed:
                half = ty.hi // 2
                d = L.Binop(ty, "+" if self.p(0.7) else "-", L.Binop(ty, "%", y, self.lit(ty, half)),
                            self.lit(ty, half))
                return L.Binop(ty, op, x, d)
            return L.Binop(ty, op, x, L.Binop(ty, "|", y, self.lit(ty, 1)))
        if k == "raw_div":
            return L.Binop(ty, self.pick(["/", "%"]), a(), a())
        if k == "bits":
            return L.Binop(ty, self.pick(["&", "|", "^"]), a(), a())
        if k in ("safe_shift", "raw_shift"):
            s = self.gen_int(L.U32, depth - 1, sc)
            if k == "safe_shift":
                if self.p(0.5):
                    s = self.u32(self.rng.randrange(ty.bits))
                else:
                    s = L.Binop(L.U32, "&", s, self.u32(ty.bits - 1))
            return L.Binop(ty, self.pick(["<<", ">>"]), a(), s)
        if k == "not":
            return L.Unop(ty, "!", a())
        if k == "neg":
            x = a()
            if self.p(0.8):
                x = self.mask(ty, x, ty.hi)
            return L.Unop(ty, "-", x)
        if k == "conv":
            if self.p(0.08):
                return self.convert_to(ty, self.gen_bool(depth - 1, sc))
            src = self.int_ty()
            ints = [v.ty for v in sc if isinstance(v.ty, L.IntTy)]
            if ints and self.p(0.5):
                src = self.pick(ints)
            if src == ty:
                return self.leaf(ty, sc)
            return self.convert_to(ty, self.gen_int(src, depth - 1, sc))
        if k == "ifexpr":
            return L.IfExpr(ty, self.gen_bool(depth - 1, sc), L.Block([], a()), L.Block([], a()))
        if k == "call":
            c = self.gen_call(ty, depth, sc)
            return c if c is not None else self.leaf(ty, sc)
        if k in ("field", "index", "len"):
            agg = self.aggregate_leaves(ty, sc)
            return self.pick(agg) if agg else self.leaf(ty, sc)
        if k == "match":
            m = self.gen_match(ty, depth, sc)
            return m if m is not None else self.leaf(ty, sc)
        raise ValueError(k)

    # ---- aggregates --------------------------------------------------------------------------

    def make_value(self, ty, sc: list, depth: int) -> L.Expr:
        """A value of an aggregate (or scalar) type."""
        cands = self.vars_of(sc, ty)
        if cands and self.p(0.35 if depth > 0 else 0.6):
            return L.Var(ty, self.pick(cands).name)
        if isinstance(ty, L.StructTy):
            names = list(ty.fields)
            if self.p(0.3):
                self.rng.shuffle(names)
            if "field_order" in self.avoid:
                names = list(ty.fields)
            base = None
            if cands and self.p(0.2) and "struct_update" not in self.avoid:
                base = L.Var(ty, self.pick(cands).name)
                names = names[: max(1, len(names) // 2)]
            return L.StructLit(ty, [(n, self.gen(t, depth - 1, sc)) for n, t in names], base)
        if isinstance(ty, L.EnumTy):
            v = self.pick(ty.variants)
            if v.kind == "unit":
                return L.EnumLit(ty, v.name, [])
            if v.kind == "tuple":
                return L.EnumLit(ty, v.name, [self.gen(t, depth - 1, sc) for _, t in v.fields])
            names = list(v.fields)
            if self.p(0.4) and "record_variant_order" not in self.avoid:
                self.rng.shuffle(names)
            return L.EnumLit(ty, v.name, [(n, self.gen(t, depth - 1, sc)) for n, t in names])
        if isinstance(ty, L.TupleTy):
            return L.TupleLit(ty, [self.gen(t, depth - 1, sc) for t in ty.elems])
        if isinstance(ty, L.ArrayTy):
            if self.p(0.35):
                return L.ArrayRep(ty, self.gen(ty.elem, depth - 1, sc), ty.n)
            return L.ArrayLit(ty, [self.gen(ty.elem, depth - 1, sc) for _ in range(ty.n)])
        if isinstance(ty, (L.IntTy, L.BoolTy)):
            return self.gen(ty, depth, sc)
        raise ValueError(f"cannot make {ty}")

    def declare_types(self):
        if self.level >= 4:
            for i in range(self.rng.randint(1, 2)):
                fields = []
                for j in range(self.rng.randint(1, 4)):
                    t = self.scalar_ty()
                    if i > 0 and self.p(0.2):
                        t = self.structs[0]
                    elif self.level >= 5 and self.p(0.15):
                        t = L.ArrayTy(self.int_ty(), self.rng.randint(1, 3))
                    fields.append((f"a{j}", t))
                self.structs.append(L.StructTy(f"S{i}", tuple(fields)))
            for i in range(self.rng.randint(1, 2)):
                variants = []
                for j in range(self.rng.randint(1, 4)):
                    kind = self.pick(["unit", "tuple", "record"])
                    if kind == "unit":
                        fs = ()
                    else:
                        fs = []
                        for k in range(self.rng.randint(1, 3)):
                            t = self.scalar_ty()
                            if self.p(0.1):
                                t = self.pick(self.structs)
                            fs.append((None if kind == "tuple" else f"m{k}", t))
                        fs = tuple(fs)
                    variants.append(L.Variant(f"V{j}", kind, fs))
                self.enums.append(L.EnumTy(f"E{i}", tuple(variants)))

    def agg_ty(self):
        """A struct, enum, tuple or array type, by level."""
        opts = []
        if self.level >= 4:
            opts += [self.pick(self.structs), self.pick(self.structs), self.pick(self.enums), self.pick(self.enums),
                     L.TupleTy(tuple(self.scalar_ty() for _ in range(self.rng.randint(2, 3))))]
        if self.level >= 5:
            elem = self.int_ty()
            if self.structs and self.p(0.2):
                elem = self.pick(self.structs)
            arr = L.ArrayTy(elem, self.rng.randint(1, 6))
            opts += [arr, arr, arr, arr]
            if self.p(0.3) and isinstance(elem, L.IntTy):
                opts += [L.ArrayTy(L.ArrayTy(elem, self.rng.randint(1, 3)), self.rng.randint(1, 3))] * 2
        return self.pick(opts) if opts else self.int_ty()

    # ---- patterns and match ------------------------------------------------------------------

    def scalar_pattern(self, ty, sc_binds: list, literal_ok: bool):
        r = self.rng.random()
        if literal_ok and "literal_pattern" not in self.avoid and r < 0.3 and isinstance(ty, L.IntTy):
            if r < 0.08:
                lo = self.value(ty)
                hi = self.value(ty)
                return L.PRange(min(lo, hi), max(lo, hi), ty)
            return L.PLit(self.value(ty), ty)
        if r < 0.8:
            name = self.fresh("b")
            sc_binds.append(Var(name, ty))
            return L.PBind(name, ty)
        return L.PWild()

    def pattern_for(self, ty, sc_binds: list, literal_ok: bool = True):
        if isinstance(ty, (L.IntTy, L.BoolTy)):
            return self.scalar_pattern(ty, sc_binds, literal_ok)
        if isinstance(ty, L.StructTy) and self.p(0.5) and "nested_pattern" not in self.avoid:
            fields = [(n, self.pattern_for(t, sc_binds, literal_ok)) for n, t in ty.fields]
            return L.PStruct(ty, fields)
        name = self.fresh("b")
        sc_binds.append(Var(name, ty))
        return L.PBind(name, ty)

    def match_arms(self, ety: L.EnumTy, body, sc: list, wild_ok=True) -> list:
        """Exhaustive arms over an enum; `body(sc)` builds each arm's block."""
        arms = []
        variants = list(ety.variants)
        self.rng.shuffle(variants)
        keep = len(variants)
        if wild_ok and len(variants) > 1 and self.p(0.25):
            keep = self.rng.randint(1, len(variants) - 1)
        for v in variants[:keep]:
            binds: list = []
            args = []
            if v.kind == "tuple":
                args = [self.pattern_for(t, binds, "literal_pattern" not in self.avoid) for _, t in v.fields]
            elif v.kind == "record":
                names = list(v.fields)
                if self.p(0.4) and "record_pattern_order" not in self.avoid:
                    self.rng.shuffle(names)
                args = [(n, self.pattern_for(t, binds, "literal_pattern" not in self.avoid)) for n, t in names]
            refutable = self.refutable(args, v.kind)
            guard = None
            if "match_guard" not in self.avoid and binds and self.p(0.12):
                guard = self.gen_bool(1, sc + binds)
            pat = L.PCtor(ety, v.name, args)
            arms.append((pat, guard, body(sc + binds)))
            if refutable or guard is not None:
                binds2: list = []
                args2 = []
                if v.kind == "tuple":
                    args2 = [self.irrefutable(t, binds2) for _, t in v.fields]
                elif v.kind == "record":
                    args2 = [(n, self.irrefutable(t, binds2)) for n, t in v.fields]
                arms.append((L.PCtor(ety, v.name, args2), None, body(sc + binds2)))
        if keep < len(variants):
            arms.append((L.PWild(), None, body(sc)))
        return arms

    def irrefutable(self, ty, binds: list):
        if self.p(0.7):
            name = self.fresh("b")
            binds.append(Var(name, ty))
            return L.PBind(name, ty)
        return L.PWild()

    def refutable(self, args, kind) -> bool:
        pats = args if kind == "tuple" else [p for _, p in args]

        def ref(p):
            if isinstance(p, (L.PLit, L.PRange, L.POr)):
                return True
            if isinstance(p, L.PStruct):
                return any(ref(q) for _, q in p.fields)
            return False

        return any(ref(p) for p in pats)

    def int_match_arms(self, ity: L.IntTy, body, sc: list) -> list:
        arms = []
        used = set()
        for _ in range(self.rng.randint(1, 3)):
            r = self.rng.random()
            if r < 0.6:
                v = self.value(ity)
                pat = L.PLit(v, ity)
            elif r < 0.8:
                lo, hi = sorted((self.value(ity), self.value(ity)))
                pat = L.PRange(lo, hi, ity)
            else:
                vs = [self.value(ity) for _ in range(2)]
                if "or_pattern" in self.avoid:
                    pat = L.PLit(vs[0], ity)
                else:
                    pat = L.POr([L.PLit(v, ity) for v in vs])
            if repr(pat) in used:
                continue
            used.add(repr(pat))
            arms.append((pat, None, body(sc)))
        binds = []
        if self.p(0.4):
            name = self.fresh("b")
            binds = [Var(name, ity)]
            arms.append((L.PBind(name, ity), None, body(sc + binds)))
        else:
            arms.append((L.PWild(), None, body(sc)))
        return arms

    def gen_match(self, ty, depth: int, sc: list):
        enum_vars = [v for v in sc if isinstance(v.ty, L.EnumTy)]
        body = lambda s: L.Block([], self.gen(ty, depth - 1, s))
        r = self.rng.random()
        if (enum_vars or r < 0.4) and self.enums:
            if enum_vars and self.p(0.7):
                v = self.pick(enum_vars)
                scrut = L.Var(v.ty, v.name)
                ety = v.ty
            else:
                ety = self.pick(self.enums)
                scrut = self.make_value(ety, sc, 1)
            return L.Match(ty, scrut, self.match_arms(ety, body, sc))
        if "literal_pattern" in self.avoid:
            return None
        ity = self.int_ty()
        return L.Match(ty, self.gen_int(ity, depth - 1, sc), self.int_match_arms(ity, body, sc))

    # ---- calls -------------------------------------------------------------------------------

    def gen_call(self, ty, depth: int, sc: list):
        cands = [f for f in self.fns if f.ret == ty and all(p.mode == "val" for p in f.params)]
        if not cands:
            return None
        f = self.pick(cands)
        return L.Call(ty, f.name, [self.gen(p.ty, depth - 2, sc) for p in f.params])

    # ---- statements --------------------------------------------------------------------------

    def stmts(self, n: int, sc: list, depth: int, loop: bool, ret, in_loop_budget: int) -> list:
        """`n` statements; new variables are appended to `sc`."""
        out = []
        for _ in range(n):
            out += self.stmt(sc, depth, loop, ret, in_loop_budget)
        return out

    def let(self, sc: list, depth: int, ty=None) -> L.Let:
        if ty is None:
            if self.level >= 4 and self.p(0.3):
                ty = self.agg_ty()
            else:
                ty = self.scalar_ty()
        mutable = self.level >= 2 and self.p(0.5)
        value = self.gen(ty, depth, sc)
        # Shadowing: sometimes reuse the name of a visible variable.
        name = None
        if self.level >= 3 and "shadowing" not in self.avoid and self.p(0.06):
            olds = [v for v in sc if v.role != "counter" and v.mode == "val"]
            if olds:
                name = self.pick(olds).name
        if name is None:
            name = self.fresh("x")
        sc[:] = [v for v in sc if v.name != name] + [Var(name, ty, mutable)]
        return L.Let(name, ty, value, mutable)

    def places(self, sc: list) -> list:
        """Assignable scalar or aggregate places."""
        out = []
        for v in sc:
            if v.role == "counter":
                continue
            if v.mode == "mut":
                if isinstance(v.ty, (L.IntTy, L.BoolTy)):
                    out.append(L.Deref(v.ty, v.name))
                    continue
                base = L.Var(v.ty, v.name)
            elif v.mutable:
                base = L.Var(v.ty, v.name)
                out.append(base)
            else:
                continue
            out += self.subplaces(base, v.ty, sc, 2)
        return out

    def subplaces(self, base, ty, sc, depth) -> list:
        if depth == 0:
            return []
        out = []
        if isinstance(ty, L.StructTy):
            for n, t in ty.fields:
                p = L.Field(t, base, n)
                out.append(p)
                out += self.subplaces(p, t, sc, depth - 1)
        elif isinstance(ty, L.TupleTy):
            for i, t in enumerate(ty.elems):
                out.append(L.TupleIdx(t, base, i))
        elif isinstance(ty, L.ArrayTy):
            p = L.Index(ty.elem, base, self.index_expr(ty.n, sc))
            out.append(p)
            out += self.subplaces(p, ty.elem, sc, depth - 1)
        elif isinstance(ty, L.SliceTy):
            pass
        return out

    def stmt(self, sc: list, depth: int, loop: bool, ret, budget: int) -> list:
        table = {"let": 4}
        if self.level >= 2:
            table.update({"assign": 3, "compound": 1.0, "if": 1.5, "while": 0.8, "for": 0.6, "loop": 0.3,
                          "return": 0.3 if ret is not None else 0, "break": 0.3 if loop else 0,
                          "continue": 0.25 if loop else 0, "assert": 0.2, "defer": 0.0})
        if self.level >= 3:
            table.update({"mutcall": 1.0, "tupledef": 0.0})
        if self.level >= 4:
            table.update({"match": 0.8, "iflet": 0.5, "lettuple": 0.6})
        if self.level >= 5:
            table.update({"copy_mutate": 0.6, "slicecall": 0.6})
        if budget <= 0:
            for k in ("if", "while", "for", "loop", "match", "iflet"):
                table[k] = 0
        k = self.weighted(table)
        inner = lambda s, n=None, lp=loop: L.Block(
            self.stmts(n if n is not None else self.rng.randint(1, 3), s, depth, lp, ret, budget - 1))
        if k == "let":
            return [self.let(sc, depth)]
        if k in ("assign", "compound"):
            places = self.places(sc)
            if not places:
                return [self.let(sc, depth)]
            pl = self.pick(places)
            if k == "compound" and isinstance(pl.ty, L.IntTy):
                op = self.pick(["+", "-", "*", "&", "|", "^"])
                plain = op in "+-*" and "x86_method_arg" in self.avoid
                rhs = self.leaf(pl.ty, sc) if plain else self.gen(pl.ty, depth - 1, sc)
                if op in "+-*" and self.p(0.8):
                    if pl.ty.signed or op == "-":
                        return [L.Assign(pl, L.Method(pl.ty, {"+": "wrapping_add", "-": "wrapping_sub",
                                                              "*": "wrapping_mul"}[op], pl, [rhs]))]
                    rhs = self.mask(pl.ty, rhs, 3)
                return [L.Assign(pl, rhs, op)]
            return [L.Assign(pl, self.gen(pl.ty, depth, sc))]
        if k == "if":
            c = self.gen_bool(depth - 1, sc)
            then = inner(list(sc))
            els = inner(list(sc)) if self.p(0.6) else None
            return [L.If(c, then, els)]
        if k == "while":
            return self.while_loop(sc, depth, ret, budget)
        if k == "for":
            return self.for_loop(sc, depth, ret, budget)
        if k == "loop":
            return self.bare_loop(sc, depth, ret, budget)
        if k == "return":
            c = self.gen_bool(depth - 1, sc)
            return [L.If(c, L.Block([L.Return(self.gen(ret, depth - 1, sc))]))]
        if k == "break":
            return [L.If(self.gen_bool(depth - 1, sc), L.Block([L.Break()]))]
        if k == "continue":
            return [L.If(self.gen_bool(depth - 1, sc), L.Block([L.Continue()]))]
        if k == "assert":
            c = self.pick([L.Lit(L.BOOL, True), self.self_eq(sc, depth)])
            return [L.Assert(c)]
        if k == "mutcall":
            return self.mut_call(sc, depth) or [self.let(sc, depth)]
        if k == "match":
            if self.p(0.5) and self.enums:
                evs = [v for v in sc if isinstance(v.ty, L.EnumTy)]
                if evs:
                    v = self.pick(evs)
                    scrut, ety = L.Var(v.ty, v.name), v.ty
                else:
                    ety = self.pick(self.enums)
                    scrut = self.make_value(ety, sc, 1)
                arms = self.match_arms(ety, lambda s: inner(list(s), self.rng.randint(0, 2)), sc)
                return [L.ExprStmt(L.Match(L.UNIT, scrut, arms))]
            if "literal_pattern" in self.avoid:
                return [self.let(sc, depth)]
            ity = self.int_ty()
            scrut = self.gen_int(ity, depth - 1, sc)
            arms = self.int_match_arms(ity, lambda s: inner(list(s), self.rng.randint(0, 2)), sc)
            return [L.ExprStmt(L.Match(L.UNIT, scrut, arms))]
        if k == "iflet":
            if not self.enums:
                return [self.let(sc, depth)]
            ety = self.pick(self.enums)
            v = self.pick(ety.variants)
            binds: list = []
            args = []
            if v.kind == "tuple":
                args = [self.irrefutable(t, binds) for _, t in v.fields]
            elif v.kind == "record":
                args = [(n, self.irrefutable(t, binds)) for n, t in v.fields]
            then = inner(list(sc) + binds)
            els = inner(list(sc)) if self.p(0.5) else None
            return [L.IfLet(L.PCtor(ety, v.name, args), self.make_value(ety, sc, 1), then, els)]
        if k == "lettuple":
            if self.structs and self.p(0.5):
                sty = self.pick(self.structs)
                binds = []
                fields = [(n, self.irrefutable(t, binds)) for n, t in sty.fields]
                value = self.make_value(sty, sc, depth)
                sc += binds
                if "struct_let_pattern" in self.avoid:
                    return [self.let(sc, depth)]
                return [L.LetPat(L.PStruct(sty, fields), value)]
            tys = tuple(self.scalar_ty() for _ in range(self.rng.randint(2, 3)))
            binds = []
            pats = [self.irrefutable(t, binds) for t in tys]
            value = self.make_value(L.TupleTy(tys), sc, depth)
            sc += binds
            return [L.LetPat(L.PTuple(pats), value)]
        if k == "copy_mutate":
            # Copy an aggregate, change the copy, and observe both: values do not alias.
            arrs = [v for v in sc if isinstance(v.ty, (L.ArrayTy, L.StructTy))]
            if not arrs:
                return [self.let(sc, depth, self.agg_ty())]
            v = self.pick(arrs)
            name = self.fresh("x")
            sc.append(Var(name, v.ty, True))
            out = [L.Let(name, v.ty, L.Var(v.ty, v.name), True)]
            subs = self.subplaces(L.Var(v.ty, name), v.ty, sc, 2)
            if subs:
                pl = self.pick(subs)
                out.append(L.Assign(pl, self.gen(pl.ty, depth - 1, sc)))
            return out
        if k == "slicecall":
            return self.mut_call(sc, depth, slices=True) or [self.let(sc, depth)]
        return [self.let(sc, depth)]

    def self_eq(self, sc: list, depth: int) -> L.Expr:
        ints = [v for v in sc if isinstance(v.ty, L.IntTy)]
        if not ints:
            return L.Lit(L.BOOL, True)
        v = self.pick(ints)
        return L.Binop(L.BOOL, "==", self.ref(v), self.ref(v))

    def mut_call(self, sc: list, depth: int, slices=False) -> list | None:
        """Call a helper with `&mut` or slice parameters, passing places of this function."""
        cands = []
        for f in self.fns:
            modes = [p.mode for p in f.params]
            if "mut" not in modes and not any(isinstance(p.ty, L.SliceTy) for p in f.params):
                continue
            cands.append(f)
        if not cands:
            return None
        f = self.pick(cands)
        used: set = set()
        args = []
        lets = []
        # The lets below reach the caller's scope only if the call is made.
        outer, sc = sc, list(sc)
        for p in f.params:
            if isinstance(p.ty, L.SliceTy):
                arrs = [v for v in sc if isinstance(v.ty, L.ArrayTy) and v.ty.elem == p.ty.elem
                        and (p.mode != "mut" or v.mutable) and v.name not in used and v.mode == "val"]
                if not arrs:
                    name = self.fresh("x")
                    aty = L.ArrayTy(p.ty.elem, self.rng.randint(1, 4))
                    lets.append(L.Let(name, aty, self.make_value(aty, sc, 1), True))
                    sc.append(Var(name, aty, True))
                    v = sc[-1]
                else:
                    v = self.pick(arrs)
                used.add(v.name)
                args.append(L.AsSlice(p.ty, L.Var(v.ty, v.name), p.mode == "mut"))
                continue
            if p.mode == "val":
                args.append(self.gen(p.ty, depth - 1, sc))
                continue
            places = [pl for pl in self.places(sc) if pl.ty == p.ty and root_name(pl) not in used
                      and not isinstance(pl, L.Deref)]
            if "mut_arg_index" in self.avoid:
                places = [pl for pl in places if not isinstance(pl, L.Index)]
            if not places:
                name = self.fresh("x")
                lets.append(L.Let(name, p.ty, self.gen(p.ty, depth - 1, sc), True))
                sc.append(Var(name, p.ty, True))
                places = [L.Var(p.ty, name)]
            pl = self.pick(places)
            used.add(root_name(pl))
            args.append(L.Borrow(p.ty, p.mode == "mut", pl))
        # An argument must not read a place another argument borrows mutably.
        borrowed = {root_name(a.place) for a in args if isinstance(a, L.Borrow)} | \
                   {root_name(a.base) for a in args if isinstance(a, L.AsSlice) and a.mut}
        for a, p in zip(args, f.params):
            if p.mode == "val" and reads_of(a) & borrowed:
                return None
        call = L.Call(f.ret, f.name, args)
        outer[:] = sc
        if f.ret is L.UNIT:
            return lets + [L.ExprStmt(call)]
        name = self.fresh("x")
        outer.append(Var(name, f.ret, False))
        return lets + [L.Let(name, f.ret, call)]

    def while_loop(self, sc: list, depth: int, ret, budget: int) -> list:
        ity = L.USIZE if self.level >= 5 and self.p(0.5) else self.int_ty()
        i = self.fresh("i")
        down = self.p(0.25)
        if self.p(0.6):
            bound = self.lit(ity, self.rng.randint(0, 5))
        else:
            bound = L.Binop(ity, "&", self.gen_int(ity, 1, sc), self.lit(ity, 7))
            if ity.signed:
                bound = L.Binop(ity, "%", self.gen_int(ity, 1, sc), self.lit(ity, 7))
        n = self.fresh("n")
        out = [L.Let(n, ity, bound)]
        sc.append(Var(n, ity, False, role="counter"))
        N = L.Var(ity, n)
        I = L.Var(ity, i)
        zero = L.Lit(ity, 0)
        one = L.Lit(ity, 1)
        start = N if down else zero
        out.append(L.Let(i, ity, start, True))
        sc.append(Var(i, ity, True, role="counter"))
        step = L.Assign(I, L.Binop(ity, "-" if down else "+", I, one))
        body_sc = list(sc)
        body = self.stmts(self.rng.randint(1, 3), body_sc, depth - 1, True, ret, budget - 1)
        if down:
            cond = L.Binop(L.BOOL, ">", I, zero)
            invs = [L.Binop(L.BOOL, "<=", I, I)]
            dec = I
            body = [step] + body
        else:
            cond = L.Binop(L.BOOL, "<", I, N)
            invs = [L.Binop(L.BOOL, "<=", I, I)]
            dec = L.Binop(ity, "-", N, I)
            # The step comes first so that `continue` still makes progress.
            body = [step] + body
        out.append(L.While(cond, invs, dec, L.Block(body)))
        return out

    def for_loop(self, sc: list, depth: int, ret, budget: int) -> list:
        ity = L.USIZE if self.level >= 5 and self.p(0.6) else self.int_ty()
        k = self.fresh("k")
        lo = self.rng.randint(0, 2)
        hi = self.rng.randint(0, 5)
        lo_e = self.lit(ity, lo)
        hi_e = self.lit(ity, hi)
        if self.p(0.25):
            hi_e = L.Binop(ity, "%", self.gen_int(ity, 1, sc), self.lit(ity, 6))
        if self.p(0.1):
            lo_e = self.lit(ity, ity.hi - 2)
            hi_e = self.lit(ity, ity.hi)
        body_sc = list(sc) + [Var(k, ity, False, role="counter")]
        body = self.stmts(self.rng.randint(1, 3), body_sc, depth - 1, True, ret, budget - 1)
        return [L.For(k, ity, lo_e, hi_e, [], L.Block(body))]

    def bare_loop(self, sc: list, depth: int, ret, budget: int) -> list:
        ity = self.int_ty()
        i = self.fresh("i")
        I = L.Var(ity, i)
        out = [L.Let(i, ity, L.Lit(ity, 0), True)]
        sc.append(Var(i, ity, True, role="counter"))
        limit = L.Lit(ity, self.rng.randint(0, 5))
        guard = L.If(L.Binop(L.BOOL, ">=", I, limit), L.Block([L.Break()]))
        step = L.Assign(I, L.Binop(ity, "+", I, L.Lit(ity, 1)))
        body_sc = list(sc)
        body = self.stmts(self.rng.randint(1, 3), body_sc, depth - 1, True, ret, budget - 1)
        out.append(L.Loop(L.Block([guard, step] + body)))
        return out

    # ---- functions ---------------------------------------------------------------------------

    def params(self, n: int, mutable_ok: bool) -> list:
        out = []
        for i in range(n):
            if self.level >= 4 and self.p(0.2):
                ty = self.agg_ty()
            else:
                ty = self.scalar_ty()
            mutable = mutable_ok and self.level >= 2 and self.p(0.1)
            out.append(L.Param(f"p{i}", ty, "val", mutable))
        return out

    def helper(self) -> L.Fn:
        """A function other functions call."""
        name = self.fresh("h")
        kind = self.weighted({"plain": 5, "mut": 2 if self.level >= 3 else 0, "rec": 0.6 if self.level >= 3 else 0,
                              "slice": 2 if self.level >= 5 else 0, "many": 0.8 if self.level >= 3 else 0})
        if kind == "rec":
            return self.recursive_helper(name)
        if kind == "slice":
            return self.slice_helper(name)
        if kind == "many":
            params = self.params(self.rng.randint(7, 12), False)
        else:
            params = self.params(self.rng.randint(0 if kind == "plain" else 1, 3), True)
        if kind == "mut":
            for i, p in enumerate(params):
                if i == 0 or self.p(0.4):
                    p.mode = "mut" if self.p(0.85) else "ref"
                    p.mutable = False
        ret = self.scalar_ty() if self.level < 4 or self.p(0.6) else self.agg_ty()
        if kind == "mut" and self.p(0.3):
            ret = L.UNIT
        sc = [Var(p.name, p.ty, p.mutable, p.mode) for p in params]
        stmts = self.stmts(self.rng.randint(0, 3), sc, 2, False, None if ret is L.UNIT else ret,
                           1 if self.level >= 2 else 0)
        if kind == "mut":
            places = [pl for pl in self.places([v for v in sc if v.mode == "mut"])]
            for _ in range(self.rng.randint(1, 2)):
                if places:
                    pl = self.pick(places)
                    stmts.append(L.Assign(pl, self.gen(pl.ty, 2, sc)))
        tail = None if ret is L.UNIT else self.gen(ret, 2, sc)
        eff = ["div"] if has_loop(stmts) else []
        return L.Fn(name, params, ret, L.Block(stmts, tail), effects=eff)

    def recursive_helper(self, name: str) -> L.Fn:
        ity = self.int_ty()
        aty = self.scalar_ty()
        params = [L.Param("n", ity), L.Param("acc", aty)]
        sc = [Var("n", ity), Var("acc", aty)]
        n = L.Var(ity, "n")
        smaller = L.Binop(ity, "-", L.Binop(ity, "%", n, L.Lit(ity, 6)), L.Lit(ity, 1))
        step = self.gen(aty, 2, sc)
        rec = L.Call(aty, name, [smaller, step])
        cond = L.Binop(L.BOOL, "<=", L.Binop(ity, "%", n, L.Lit(ity, 6)), L.Lit(ity, 0))
        tail = L.IfExpr(aty, cond, L.Block([], self.gen(aty, 1, sc)), L.Block([], rec))
        return L.Fn(name, params, aty, L.Block([], tail), effects=["div"])

    def slice_helper(self, name: str) -> L.Fn:
        elem = self.int_ty()
        sty = L.SliceTy(elem)
        mode = "mut" if self.p(0.4) else "ref"
        params = [L.Param("s", sty, mode)]
        extra = self.rng.randint(0, 2)
        for i in range(extra):
            params.append(L.Param(f"p{i}", self.scalar_ty()))
        sc = [Var("s", sty, False, mode)] + [Var(p.name, p.ty) for p in params[1:]]
        acc = self.fresh("x")
        i = self.fresh("i")
        A = L.Var(elem, acc)
        I = L.Var(L.USIZE, i)
        S = L.Var(sty, "s")
        stmts = [L.Let(acc, elem, self.gen(elem, 1, sc), True), L.Let(i, L.USIZE, L.Lit(L.USIZE, 0), True)]
        body = [L.Assign(A, L.Method(elem, self.pick(["wrapping_add", "wrapping_mul", "wrapping_sub"]), A,
                                     [L.Index(elem, S, I)]))]
        if mode == "mut":
            body.append(L.Assign(L.Index(elem, S, I), self.gen(elem, 1, sc + [Var(acc, elem)])))
        body.append(L.Assign(I, L.Binop(L.USIZE, "+", I, L.Lit(L.USIZE, 1))))
        cond = L.Binop(L.BOOL, "<", I, L.Len(L.USIZE, S))
        dec = L.Binop(L.USIZE, "-", L.Len(L.USIZE, S), I)
        stmts.append(L.While(cond, [L.Binop(L.BOOL, "<=", I, I)], dec, L.Block(body)))
        return L.Fn(name, params, elem, L.Block(stmts, A), effects=["div"])

    def test_fn(self, k: int) -> L.Fn:
        """A function `main` calls with constants; it returns a scalar."""
        name = f"t{k}"
        params = []
        for i in range(self.rng.randint(1, 4)):
            params.append(L.Param(f"p{i}", self.scalar_ty()))
        ret = self.scalar_ty()
        sc = [Var(p.name, p.ty) for p in params]
        depth = 3 if self.level == 1 else 2
        stmts = []
        if self.level == 1:
            stmts = self.stmts(self.rng.randint(0, 3), sc, depth, False, None, 0)
        else:
            stmts = self.stmts(self.rng.randint(2, 6), sc, depth, False, ret, 2)
        tail = self.digest(ret, sc) if self.level >= 2 else self.gen(ret, depth, sc)
        eff = ["div"] if has_loop(stmts) or self.calls_div(stmts, tail) else []
        return L.Fn(name, params, ret, L.Block(stmts, tail), effects=eff)

    def digest(self, ret, sc: list) -> L.Expr:
        """A result that depends on many of the variables, so that a wrong value shows."""
        if isinstance(ret, L.BoolTy):
            e = self.gen_bool(2, sc)
            for v in self.rng.sample(sc, min(len(sc), 2)):
                if isinstance(v.ty, L.IntTy):
                    e = L.Binop(L.BOOL, "^", e, L.Binop(L.BOOL, "<", self.ref(v), self.lit(v.ty)))
            return e
        terms = []
        scalars = [v for v in sc if isinstance(v.ty, (L.IntTy, L.BoolTy))]
        for v in self.rng.sample(scalars, min(len(scalars), 4)):
            x = self.ref(v)
            if v.ty != ret:
                x = self.safe_to(ret, x)
            terms.append(x)
        aggs = [v for v in sc if not isinstance(v.ty, (L.IntTy, L.BoolTy, L.SliceTy, L.EnumTy))]
        for v in self.rng.sample(aggs, min(len(aggs), 3)):
            reads = self.all_reads(L.Var(v.ty, v.name), v.ty)
            for x in self.rng.sample(reads, min(len(reads), 4)):
                if x.ty != ret:
                    x = self.safe_to(ret, x)
                terms.append(x)
        enums = [v for v in sc if isinstance(v.ty, L.EnumTy)]
        for v in enums[: 0 if "x86_method_arg" in self.avoid else 2]:
            arms = self.match_arms(v.ty, lambda s: L.Block([], self.gen_int(ret, 1, s)), sc, wild_ok=False)
            terms.append(L.Match(ret, L.Var(v.ty, v.name), arms))
        if not terms:
            return self.gen(ret, 2, sc)
        acc = self.gen(ret, 1, sc)
        for t in terms:
            acc = L.Method(ret, "wrapping_add", L.Method(ret, "wrapping_mul", acc, [self.lit(ret, 31 if ret.hi >= 31 else 7)]), [t])
        return acc

    def all_reads(self, base, ty, depth=3) -> list:
        if isinstance(ty, (L.IntTy, L.BoolTy)):
            return [base]
        if depth == 0:
            return []
        out = []
        if isinstance(ty, L.StructTy):
            for n, t in ty.fields:
                out += self.all_reads(L.Field(t, base, n), t, depth - 1)
        elif isinstance(ty, L.TupleTy):
            for i, t in enumerate(ty.elems):
                out += self.all_reads(L.TupleIdx(t, base, i), t, depth - 1)
        elif isinstance(ty, L.ArrayTy):
            for i in range(ty.n):
                out += self.all_reads(L.Index(ty.elem, base, L.Lit(L.USIZE, i)), ty.elem, depth - 1)
        return out

    def safe_to(self, ty: L.IntTy, x: L.Expr) -> L.Expr:
        src = x.ty
        if isinstance(src, L.BoolTy):
            return L.Conv(ty, "as", x)
        lossless = (not src.signed and not ty.signed and src.bits <= ty.bits) or \
                   (not src.signed and ty.signed and src.bits < ty.bits) or \
                   (src.signed and ty.signed and src.bits <= ty.bits)
        if lossless:
            return L.Conv(ty, "as", x)
        if src.signed and "signed_truncate_widen" in self.avoid and src.bits < ty.bits:
            return L.Conv(ty, "truncate", L.Conv(L.I64, "as", x))
        return L.Conv(ty, "truncate", x)

    def calls_div(self, stmts, tail) -> bool:
        names = {f.name for f in self.fns if "div" in f.effects}
        if not names:
            return False
        return bool(called(stmts, tail) & names)

    # ---- programs ----------------------------------------------------------------------------

    def program(self, n_tests: int = 6, n_inputs: int = 4, trap_fraction: float = 0.12) -> L.Program:
        self.declare_types()
        if self.level >= 3:
            for _ in range(self.rng.randint(1, 4)):
                h = self.helper()
                if "div" not in h.effects and self.calls_div(h.body.stmts, h.body.tail):
                    h.effects = ["div"]
                self.fns.append(h)
        tests = [self.test_fn(k) for k in range(n_tests if self.level == 1 else max(2, n_tests // 2))]
        fns = self.fns + tests
        prog = L.Program(self.structs, self.enums, fns, [])
        good, traps = [], []
        for f in tests:
            found = 0
            for _ in range(n_inputs * 4):
                if found >= n_inputs:
                    break
                call = L.Call(f.ret, f.name, [self.input_lit(p.ty) for p in f.params])
                try:
                    Interp(prog, fuel=4000).ev(call, {})
                except Trap:
                    if len(traps) < 3:
                        traps.append(L.Check(call))
                    continue
                except Diverge:
                    continue
                found += 1
                good.append(L.Check(call, negate=self.p(0.3)))
        self.rng.shuffle(good)
        prog.checks = good
        if traps and self.rng.random() < trap_fraction:
            prog.checks = good[: self.rng.randint(0, min(3, len(good)))] + [traps[0]]
        return prog

    def input_lit(self, ty) -> L.Expr:
        if isinstance(ty, L.BoolTy):
            return self.blit()
        return self.lit(ty)


def root_name(e: L.Expr) -> str:
    while not isinstance(e, (L.Var, L.Deref)):
        e = e.base
    return e.name


def reads_of(e) -> set:
    out: set = set()
    walk(e, lambda n: out.add(n.name) if isinstance(n, (L.Var, L.Deref)) else None)
    return out


def walk(node, f):
    """Calls `f` on every syntax node below `node`, lists and tuples included."""
    if isinstance(node, (list, tuple)):
        for x in node:
            walk(x, f)
        return
    if not hasattr(node, "__dataclass_fields__"):
        return
    f(node)
    for name in node.__dataclass_fields__:
        if name in ("ty", "enum"):
            continue
        walk(getattr(node, name), f)


def has_loop(stmts) -> bool:
    found = []
    walk(stmts, lambda n: found.append(1) if isinstance(n, (L.While, L.For, L.Loop)) else None)
    return bool(found)


def called(stmts, tail) -> set:
    out: set = set()
    walk([stmts, tail], lambda n: out.add(n.fn) if isinstance(n, L.Call) else None)
    return out
