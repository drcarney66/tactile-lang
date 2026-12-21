"""Prints a generated program as Tactile source. Every binary operation is parenthesized, so the
text means exactly what the tree says."""
from __future__ import annotations

from . import lang as L

IND = "    "


def ty_str(t: L.Ty) -> str:
    return str(t)


def lit_str(e: L.Lit) -> str:
    t = e.ty
    if isinstance(t, L.BoolTy):
        return "true" if e.value else "false"
    if t is L.SPECINT:
        return str(e.value) if e.value >= 0 else f"(-{-e.value})"
    v = e.value
    if e.style == "max" and v == t.hi:
        return f"{t}::MAX"
    if e.style == "min" and v == t.lo:
        return f"{t}::MIN"
    if e.style == "minexpr" and t.signed and v == t.lo:
        return f"((-{t.hi}{t}) - 1{t})"
    if e.style == "hex" and v >= 0:
        return f"0x{v:x}{t}"
    if v < 0:
        return f"(-{-v}{t})"
    return f"{v}{t}"


def block_inline(b: L.Block) -> str | None:
    if b.stmts or b.tail is None:
        return None
    s = expr(b.tail, 0)
    return None if "\n" in s else s


def expr(e: L.Expr, depth: int = 0) -> str:
    t = type(e)
    if t is L.Lit:
        return lit_str(e)
    if t is L.Var:
        return e.name
    if t is L.Deref:
        return f"(*{e.name})"
    if t is L.Binop:
        return f"({expr(e.lhs, depth)} {e.op} {expr(e.rhs, depth)})"
    if t is L.Unop:
        return f"({e.op}{expr(e.arg, depth)})"
    if t is L.Method:
        recv = expr(e.recv, depth)
        if not isinstance(e.recv, L.Var):
            recv = f"({recv})"
        return f"{recv}.{e.method}({', '.join(expr(a, depth) for a in e.args)})"
    if t is L.Conv:
        if e.kind == "as":
            return f"({expr(e.arg, depth)} as {'Int' if e.ty is L.SPECINT else ty_str(e.ty)})"
        if e.kind in ("truncate", "narrow"):
            return f"{ty_str(e.ty)}::{e.kind}({expr(e.arg, depth)})"
        arg = expr(e.arg, depth)
        if not isinstance(e.arg, L.Var):
            arg = f"({arg})"
        return f"{arg}.{e.kind}()"
    if t is L.IfExpr:
        a, b = block_inline(e.then), block_inline(e.els)
        c = expr(e.cond, depth)
        if a is not None and b is not None and "\n" not in c:
            return f"(if {c} {{ {a} }} else {{ {b} }})"
        pad = IND * depth
        lines = [f"(if {c} {{"] + block_lines(e.then, depth + 1) + [pad + "} else {"]
        lines += block_lines(e.els, depth + 1) + [pad + "})"]
        return "\n".join(lines)
    if t is L.Call:
        return f"{e.fn}({', '.join(expr(a, depth) for a in e.args)})"
    if t is L.Borrow:
        return f"&{'mut ' if e.mut else ''}{expr(e.place, depth)}"
    if t is L.Field:
        return f"{postfix_base(e.base, depth)}.{e.name}"
    if t is L.TupleIdx:
        return f"{postfix_base(e.base, depth)}.{e.idx}"
    if t is L.TupleLit:
        return "(" + ", ".join(expr(x, depth) for x in e.elems) + ")"
    if t is L.StructLit:
        parts = [f"{n}: {expr(x, depth)}" for n, x in e.fields]
        if e.base is not None:
            parts.append(".." + expr(e.base, depth))
        return f"{e.ty.name} {{ {', '.join(parts)} }}"
    if t is L.EnumLit:
        v = e.ty.variant(e.variant)
        head = f"{e.ty.name}::{e.variant}"
        if v.kind == "unit":
            return head
        if v.kind == "tuple":
            return f"{head}({', '.join(expr(x, depth) for x in e.args)})"
        return f"{head} {{ {', '.join(f'{n}: {expr(x, depth)}' for n, x in e.args)} }}"
    if t is L.Match:
        pad = IND * depth
        scrut = expr(e.scrut, depth)
        if isinstance(e.scrut, L.StructLit):
            scrut = f"({scrut})"
        lines = [f"(match {scrut} {{"]
        for pat, guard, body in e.arms:
            g = f" if {expr(guard, depth + 1)}" if guard is not None else ""
            inline = block_inline(body)
            head = f"{pad}{IND}{pat_str(pat)}{g} => "
            if inline is not None:
                lines.append(head + inline + ",")
            else:
                lines.append(head + "{")
                lines += block_lines(body, depth + 2)
                lines.append(f"{pad}{IND}}}")
        lines.append(pad + "})")
        return "\n".join(lines)
    if t is L.Index:
        return f"{postfix_base(e.base, depth)}[{expr(e.index, depth)}]"
    if t is L.ArrayLit:
        return "[" + ", ".join(expr(x, depth) for x in e.elems) + "]"
    if t is L.ArrayRep:
        return f"[{expr(e.elem, depth)}; {e.n}usize]"
    if t is L.Len:
        return f"{postfix_base(e.base, depth)}.len()"
    if t is L.AsSlice:
        return f"{postfix_base(e.base, depth)}.{'as_mut_slice' if e.mut else 'as_slice'}()"
    if t is L.Old:
        return f"old({expr(e.arg, depth)})"
    if t is L.ResultVar:
        return e.name
    raise ValueError(f"cannot print {e}")


def postfix_base(e: L.Expr, depth: int) -> str:
    s = expr(e, depth)
    if isinstance(e, (L.Var, L.Field, L.TupleIdx, L.Index, L.Call, L.Old)):
        return s
    return f"({s})"


def pat_str(p) -> str:
    t = type(p)
    if t is L.PWild:
        return "_"
    if t is L.PBind:
        return p.name
    if t is L.PLit:
        return lit_str(L.Lit(p.ty, p.value)).strip("()")
    if t is L.PRange:
        lo = lit_str(L.Lit(p.ty, p.lo)).strip("()")
        hi = lit_str(L.Lit(p.ty, p.hi)).strip("()")
        return f"{lo}..={hi}"
    if t is L.POr:
        return " | ".join(pat_str(a) for a in p.alts)
    if t is L.PTuple:
        return "(" + ", ".join(pat_str(a) for a in p.elems) + ")"
    if t is L.PStruct:
        parts = [f"{n}: {pat_str(q)}" for n, q in p.fields]
        if p.rest:
            parts.append("..")
        return f"{p.ty.name} {{ {', '.join(parts)} }}"
    if t is L.PCtor:
        v = p.enum.variant(p.variant)
        head = f"{p.enum.name}::{p.variant}"
        if v.kind == "unit":
            return head
        if v.kind == "tuple":
            return f"{head}({', '.join(pat_str(a) for a in p.args)})"
        return f"{head} {{ {', '.join(f'{n}: {pat_str(q)}' for n, q in p.args)} }}"
    raise ValueError(p)


def block_lines(b: L.Block, depth: int) -> list:
    out = []
    pad = IND * depth
    for s in b.stmts:
        out += stmt_lines(s, depth)
    if b.tail is not None:
        out.append(pad + expr(b.tail, depth))
    return out


def stmt_lines(s, depth: int) -> list:
    pad = IND * depth
    t = type(s)
    if t is L.Let:
        mut = "mut " if s.mutable else ""
        return [f"{pad}let {mut}{s.name}: {ty_str(s.ty)} = {expr(s.value, depth)};"]
    if t is L.LetPat:
        return [f"{pad}let {pat_str(s.pat)} = {expr(s.value, depth)};"]
    if t is L.Assign:
        op = s.op or ""
        place = expr(s.place, depth)
        if isinstance(s.place, L.Deref):
            place = f"*{s.place.name}"
        return [f"{pad}{place} {op}= {expr(s.value, depth)};"]
    if t is L.If:
        out = [f"{pad}if {expr(s.cond, depth)} {{"] + block_lines(s.then, depth + 1)
        if s.els is not None:
            out += [f"{pad}}} else {{"] + block_lines(s.els, depth + 1)
        out.append(pad + "}")
        return out
    if t is L.IfLet:
        out = [f"{pad}if let {pat_str(s.pat)} = {expr(s.value, depth)} {{"] + block_lines(s.then, depth + 1)
        if s.els is not None:
            out += [f"{pad}}} else {{"] + block_lines(s.els, depth + 1)
        out.append(pad + "}")
        return out
    if t is L.While:
        out = [f"{pad}while {expr(s.cond, depth)}"]
        for inv in s.invariants:
            out.append(f"{pad}{IND}invariant {expr(inv, depth)}")
        if s.decreases is not None:
            out.append(f"{pad}{IND}decreases {expr(s.decreases, depth)}")
        out.append(pad + "{")
        out += block_lines(s.body, depth + 1)
        out.append(pad + "}")
        return out
    if t is L.For:
        out = [f"{pad}for {s.var} in {expr(s.lo, depth)}..{expr(s.hi, depth)}"]
        for inv in s.invariants:
            out.append(f"{pad}{IND}invariant {expr(inv, depth)}")
        out.append(pad + "{")
        out += block_lines(s.body, depth + 1)
        out.append(pad + "}")
        return out
    if t is L.Loop:
        return [f"{pad}loop {{"] + block_lines(s.body, depth + 1) + [pad + "}"]
    if t is L.Break:
        return [pad + "break;"]
    if t is L.Continue:
        return [pad + "continue;"]
    if t is L.Return:
        return [pad + ("return;" if s.value is None else f"return {expr(s.value, depth)};")]
    if t is L.Assert:
        return [f"{pad}assert({expr(s.cond, depth)});"]
    if t is L.ExprStmt:
        return [f"{pad}{expr(s.expr, depth)};"]
    if t is L.Defer:
        return [f"{pad}defer {{"] + block_lines(s.body, depth + 1) + [pad + "}"]
    raise ValueError(s)


def fn_lines(f: L.Fn) -> list:
    gen = f"<{', '.join(g + ': Copy' for g in f.generics)}>" if f.generics else ""
    params = []
    for p in f.params:
        pre = "mut " if p.mutable else ""
        ref = "&mut " if p.mode == "mut" else "&" if p.mode == "ref" else ""
        params.append(f"{pre}{p.name}: {ref}{p.shown or ty_str(p.ty)}")
    ghost = "ghost " if f.ghost else ""
    head = f"{ghost}fn {f.name}{gen}({', '.join(params)})"
    if f.ret is not L.UNIT:
        ret = f.ret_shown or ty_str(f.ret)
        head += f" -> (r: {ret})" if f.ensures or f.named_ret else f" -> {ret}"
    if f.effects:
        head += " with " + " + ".join(f.effects)
    out = [head]
    for r in f.requires:
        out.append(f"{IND}requires {expr(r, 1)}")
    for q in f.ensures:
        out.append(f"{IND}ensures {expr(q, 1)}")
    out.append("{")
    out += block_lines(f.body, 1)
    out.append("}")
    return out


def used_types(prog: L.Program) -> list:
    return ["u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize"]


def decl_lines(prog: L.Program) -> list:
    out = []
    for s in prog.structs:
        fields = ", ".join(f"pub {n}: {ty_str(t)}" for n, t in s.fields)
        out.append(f"pub struct {s.name} {{ {fields} }}")
    for e in prog.enums:
        vs = []
        for v in e.variants:
            if v.kind == "unit":
                vs.append(v.name)
            elif v.kind == "tuple":
                vs.append(f"{v.name}({', '.join(ty_str(t) for _, t in v.fields)})")
            else:
                vs.append(f"{v.name} {{ {', '.join(f'{n}: {ty_str(t)}' for n, t in v.fields)} }}")
        out.append(f"pub enum {e.name} {{ {', '.join(vs)} }}")
    return out


def program(prog: L.Program, expected: list, header: str = "", imports: list | None = None) -> str:
    """The source of `prog`. `main` returns 0 if every check holds, else the 1-based number of the
    first failing check (modulo 250)."""
    out = []
    if header:
        out += ["// " + h for h in header.splitlines()]
    out.append(f"use lang::int::{{{', '.join(used_types(prog))}}};")
    for i in [*(imports or []), *prog.imports]:
        out.append(f"use {i};")
    out.append("")
    out += decl_lines(prog) + prog.impls
    for f in prog.fns:
        out += fn_lines(f)
        out.append("")
    div = any("div" in f.effects for f in prog.fns)
    out.append(f"pub fn main() -> u8{' with div' if div else ''} {{")
    def const(ty, v):
        # `-128i8` is its own known case (x86_64 lowers it as `0 - 128`): write MIN without it.
        return lit_str(L.Lit(ty, v, "minexpr" if ty.signed and v == ty.lo else "dec"))

    for k, (chk, want) in enumerate(zip(prog.checks, expected)):
        code = chk.code if chk.code is not None else (k % 250) + 1
        call = expr(chk.call, 1)
        ty = chk.call.ty
        val, wrong = want
        if isinstance(ty, L.BoolTy):
            if chk.positive:
                out.append(f"{IND}if {call} != {'true' if val else 'false'} {{ return {code}u8; }}")
        else:
            if chk.positive:
                out.append(f"{IND}if {call} != {const(ty, val)} {{ return {code}u8; }}")
            if chk.negate and val != wrong:
                out.append(f"{IND}if {call} == {const(ty, wrong)} {{ return 251u8; }}")
    out.append(f"{IND}0u8")
    out.append("}")
    return "\n".join(out) + "\n"
