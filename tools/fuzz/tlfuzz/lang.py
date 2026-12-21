"""The fragment of Tactile the fuzzer generates: types and syntax trees.

The reference interpreter (interp.py) and the printer (emit.py) work on these trees. Nothing here
is derived from the compiler's code: the meaning of each node is what the machine does, written
independently in interp.py.
"""
from __future__ import annotations

from dataclasses import dataclass, field


# ---- Types ---------------------------------------------------------------------------------------

class Ty:
    """Types are immutable, so copies of a tree share them."""

    def __deepcopy__(self, memo):
        return self


@dataclass(frozen=True)
class IntTy(Ty):
    name: str
    bits: int
    signed: bool

    @property
    def lo(self) -> int:
        return -(1 << (self.bits - 1)) if self.signed else 0

    @property
    def hi(self) -> int:
        return (1 << (self.bits - 1)) - 1 if self.signed else (1 << self.bits) - 1

    def wrap(self, v: int) -> int:
        v &= (1 << self.bits) - 1
        if self.signed and v >> (self.bits - 1):
            v -= 1 << self.bits
        return v

    def fits(self, v: int) -> bool:
        return self.lo <= v <= self.hi

    def __str__(self) -> str:
        return self.name


U8 = IntTy("u8", 8, False)
U16 = IntTy("u16", 16, False)
U32 = IntTy("u32", 32, False)
U64 = IntTy("u64", 64, False)
USIZE = IntTy("usize", 64, False)
I8 = IntTy("i8", 8, True)
I16 = IntTy("i16", 16, True)
I32 = IntTy("i32", 32, True)
I64 = IntTy("i64", 64, True)
ISIZE = IntTy("isize", 64, True)
INTS = [U8, U16, U32, U64, USIZE, I8, I16, I32, I64, ISIZE]


@dataclass(frozen=True)
class BoolTy(Ty):
    def __str__(self) -> str:
        return "bool"


BOOL = BoolTy()


@dataclass(frozen=True)
class UnitTy(Ty):
    def __str__(self) -> str:
        return "()"


UNIT = UnitTy()


@dataclass(frozen=True)
class TupleTy(Ty):
    elems: tuple

    def __str__(self) -> str:
        return "(" + ", ".join(str(e) for e in self.elems) + ")"


@dataclass(frozen=True)
class StructTy(Ty):
    name: str
    fields: tuple  # ((name, ty), ...)

    def __str__(self) -> str:
        return self.name

    def field_ty(self, name: str) -> Ty:
        return dict(self.fields)[name]


@dataclass(frozen=True)
class Variant:
    name: str
    kind: str  # "unit" | "tuple" | "record"
    fields: tuple  # ((name or None, ty), ...)


@dataclass(frozen=True)
class EnumTy(Ty):
    name: str
    variants: tuple

    def __str__(self) -> str:
        return self.name

    def variant(self, name: str) -> Variant:
        for v in self.variants:
            if v.name == name:
                return v
        raise KeyError(name)


@dataclass(frozen=True)
class ArrayTy(Ty):
    elem: Ty
    n: int

    def __str__(self) -> str:
        return f"[{self.elem}; {self.n}usize]"


@dataclass(frozen=True)
class SliceTy(Ty):
    elem: Ty

    def __str__(self) -> str:
        return f"[{self.elem}]"


@dataclass(frozen=True)
class SpecIntTy(Ty):
    """The mathematical integers of specifications (`Int`)."""

    def __str__(self) -> str:
        return "Int"


SPECINT = SpecIntTy()


# ---- Expressions ---------------------------------------------------------------------------------

@dataclass
class Expr:
    ty: Ty


@dataclass
class Lit(Expr):
    value: object
    style: str = "dec"  # "dec" | "hex" | "max" | "min" (the named constant) | "minexpr"


@dataclass
class Var(Expr):
    name: str


@dataclass
class Deref(Expr):
    """`*p` for a `&mut` or `&` scalar parameter."""
    name: str


@dataclass
class Unop(Expr):
    op: str  # "!" | "-"
    arg: Expr


@dataclass
class Binop(Expr):
    op: str  # + - * / % & | ^ << >> == != < <= > >= && || ==>
    lhs: Expr
    rhs: Expr


@dataclass
class Method(Expr):
    method: str  # wrapping_add wrapping_sub wrapping_mul wrapping_div wrapping_rem wrapping_neg
    recv: Expr
    args: list


@dataclass
class Conv(Expr):
    kind: str  # "as" | "truncate" | "narrow" | "cast_signed" | "cast_unsigned"
    arg: Expr


@dataclass
class Block:
    stmts: list
    tail: Expr | None = None


@dataclass
class IfExpr(Expr):
    cond: Expr
    then: Block
    els: Block


@dataclass
class Call(Expr):
    fn: str
    args: list


@dataclass
class Borrow(Expr):
    mut: bool
    place: Expr


@dataclass
class Field(Expr):
    base: Expr
    name: str


@dataclass
class TupleIdx(Expr):
    base: Expr
    idx: int


@dataclass
class TupleLit(Expr):
    elems: list


@dataclass
class StructLit(Expr):
    fields: list  # [(name, Expr)] in the order written
    base: Expr | None = None  # `..base`


@dataclass
class EnumLit(Expr):
    variant: str
    args: list  # tuple variant: [Expr]; record variant: [(name, Expr)] in the order written


@dataclass
class Match(Expr):
    scrut: Expr
    arms: list  # [(Pat, guard Expr or None, Block)]


@dataclass
class Index(Expr):
    base: Expr
    index: Expr


@dataclass
class ArrayLit(Expr):
    elems: list


@dataclass
class ArrayRep(Expr):
    elem: Expr
    n: int


@dataclass
class Len(Expr):
    base: Expr


@dataclass
class AsSlice(Expr):
    base: Expr
    mut: bool = False


@dataclass
class Old(Expr):
    """`old(x)` in an `ensures` clause."""
    arg: Expr


@dataclass
class ResultVar(Expr):
    """The result binder of an `ensures` clause."""
    name: str = "r"


# ---- Patterns ------------------------------------------------------------------------------------

@dataclass
class PWild:
    pass


@dataclass
class PBind:
    name: str
    ty: Ty


@dataclass
class PLit:
    value: object
    ty: Ty


@dataclass
class PRange:
    lo: int
    hi: int  # inclusive
    ty: Ty


@dataclass
class POr:
    alts: list


@dataclass
class PCtor:
    enum: EnumTy
    variant: str
    args: list  # tuple: [Pat]; record: [(name, Pat)]; unit: []


@dataclass
class PTuple:
    elems: list


@dataclass
class PStruct:
    ty: StructTy
    fields: list  # [(name, Pat)]
    rest: bool = False


# ---- Statements ----------------------------------------------------------------------------------

@dataclass
class Let:
    name: str
    ty: Ty
    value: Expr
    mutable: bool = False


@dataclass
class LetPat:
    pat: object
    value: Expr


@dataclass
class Assign:
    place: Expr  # Var, Deref, Field, Index, TupleIdx
    value: Expr
    op: str | None = None  # compound assignment


@dataclass
class If:
    cond: Expr
    then: Block
    els: Block | None = None


@dataclass
class IfLet:
    pat: object
    value: Expr
    then: Block
    els: Block | None = None


@dataclass
class While:
    cond: Expr
    invariants: list
    decreases: Expr | None
    body: Block


@dataclass
class For:
    var: str
    ty: IntTy
    lo: Expr
    hi: Expr
    invariants: list
    body: Block


@dataclass
class Loop:
    body: Block


@dataclass
class Break:
    pass


@dataclass
class Continue:
    pass


@dataclass
class Return:
    value: Expr | None


@dataclass
class Assert:
    cond: Expr


@dataclass
class ExprStmt:
    expr: Expr


@dataclass
class Defer:
    body: Block


# ---- Items ---------------------------------------------------------------------------------------

@dataclass
class Param:
    name: str
    ty: Ty
    mode: str = "val"  # "val" | "ref" | "mut" (a `&` or `&mut` parameter)
    mutable: bool = False  # `mut name: T`
    shown: str | None = None  # the type as written, when it is a type parameter


@dataclass
class Fn:
    name: str
    params: list
    ret: Ty
    body: Block
    requires: list = field(default_factory=list)
    ensures: list = field(default_factory=list)
    effects: list = field(default_factory=list)
    generics: list = field(default_factory=list)  # type parameter names (all `: Copy`)
    ghost: bool = False
    ret_shown: str | None = None
    named_ret: bool = False  # keep `-> (r: T)` when the last `ensures` is deleted


@dataclass
class Check:
    """One test in `main`: call a function and compare its result with the reference's."""
    call: Expr
    negate: bool = False  # also require that a wrong value compares unequal
    code: int | None = None  # the exit code when it fails; None: its position
    positive: bool = True  # compare with the expected value (False: only the `negate` test is left)


@dataclass
class Program:
    structs: list
    enums: list
    fns: list
    checks: list
    imports: list = field(default_factory=list)  # further `use` paths
    impls: list = field(default_factory=list)  # further item lines, printed after the types

    def fn(self, name: str) -> Fn:
        for f in self.fns:
            if f.name == name:
                return f
        raise KeyError(name)


def clone(x):
    """A copy of a tree in which no node is shared, so a change in place stays where it is made."""
    if isinstance(x, list):
        return [clone(y) for y in x]
    if isinstance(x, tuple):
        return tuple(clone(y) for y in x)
    if isinstance(x, Ty) or not hasattr(x, "__dataclass_fields__"):
        return x
    new = object.__new__(type(x))
    for f in x.__dataclass_fields__:
        setattr(new, f, clone(getattr(x, f)))
    return new
