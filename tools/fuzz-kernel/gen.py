"""Random Lean declarations for the kernel differential fuzzer.

Lean elaborates them and FuzzExport.lean writes each group as a unit stream, so every exported
declaration is one the Lean elaborator accepted. Groups that fail to elaborate are dropped.
"""

import random

HEADER = """import FuzzExport
set_option genInjectivity false
set_option genSizeOfSpec false
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 4000
universe u v w
"""

SORTS = ["Type", "Type u", "Prop", "Sort u", "Type (max u v)", "Sort (max (u+1) (v+1))", "Sort (max u v)",
         "Sort (imax u v)", "Type (u+1)", "Sort (max 1 u)"]


def inductive_group(r, k):
    name = f"T{k}"
    params = r.choice([[], [("α", "Type u")], [("α", "Sort v")], [("n", "Nat")], [("α", "Type u"), ("a", "α")],
                       [("P", "Prop")]])
    index = r.choice([None, None, "Nat", "Bool"])
    sort = r.choice(SORTS)
    pnames = " ".join(p for p, _ in params)
    pdecl = " ".join(f"({p} : {t})" for p, t in params)
    applied = f"{name} {pnames}".strip()

    def at(ix):
        return f"({applied} {ix})" if index else f"({applied})" if pnames else name

    def idx_value(vars_):
        if index == "Nat":
            return r.choice(["0", "1", "2"] + vars_ + [f"({v} + 1)" for v in vars_])
        return r.choice(["true", "false"])

    ctors = []
    for c in range(r.choice([0, 1, 2, 2, 3])):
        fields, nat_vars = [], []
        for j in range(r.choice([0, 1, 1, 2, 3])):
            x = f"x{j}"
            kinds = ["nat", "bool", "rec", "rec", "fun", "prop", "sort"]
            if any(p == "α" for p, _ in params):
                kinds += ["alpha", "alpha", "afun"]
            if not index:
                kinds += ["list", "prod"]
            kind = r.choice(kinds)
            if kind == "nat":
                fields.append(f"({x} : Nat)")
                nat_vars.append(x)
            elif kind == "bool":
                fields.append(f"({x} : Bool)")
            elif kind == "alpha":
                fields.append(f"({x} : α)")
            elif kind == "rec":
                fields.append(f"({x} : {at(idx_value(nat_vars)) if index else at(None)})")
            elif kind == "fun":
                fields.append(f"({x} : Nat → {at(idx_value(nat_vars)) if index else at(None)})")
            elif kind == "afun":
                fields.append(f"({x} : α → {at(idx_value(nat_vars)) if index else at(None)})")
            elif kind == "list":
                fields.append(f"({x} : List {at(None)})")
            elif kind == "prod":
                fields.append(f"({x} : PProd Nat {at(None)})")
            elif kind == "prop":
                v = r.choice(nat_vars) if nat_vars else "0"
                fields.append(f"({x} : {v} = {v})")
            else:
                fields.append(f"({x} : Sort w)")
        result = at(idx_value(nat_vars)) if index else (at(None) if pnames else name)
        ctors.append(f"  | c{c} {' '.join(fields)} : {result}")
    head = f"inductive {name} {pdecl}" + (f" : {index} → {sort}" if index else f" : {sort}")
    src = head + (" where\n" + "\n".join(ctors) if ctors else "")
    return src, [f"{name}.rec"] + ([f"{name}.casesOn"] if r.random() < 0.3 else [])


def mutual_group(r, k):
    a, b = f"Ev{k}", f"Od{k}"
    sort = r.choice(["Type", "Prop", "Type u", "Sort (max u 1)"])
    idx = r.choice([True, False])
    if idx:
        src = (f"mutual\ninductive {a} : Nat → {sort} where\n  | zero : {a} 0\n"
               f"  | succ (n : Nat) (h : {b} n) : {a} (n+1)\n"
               f"inductive {b} : Nat → {sort} where\n  | succ (n : Nat) (h : {a} n) : {b} (n+1)\nend")
    else:
        src = (f"mutual\ninductive {a} : {sort} where\n  | nil : {a}\n  | cons (x : Nat) (t : {b}) : {a}\n"
               f"inductive {b} : {sort} where\n  | mk (f : Nat → {a}) : {b}\nend")
    return src, [f"{a}.rec", f"{b}.rec"]


def structure_group(r, k):
    s = f"S{k}"
    fields = r.choice([
        [("a", "Nat"), ("b", "Bool")],
        [("a", "Nat"), ("h", "a = a")],
        [("A", "Type"), ("x", "A")],
        [("a", "Nat"), ("f", "Nat → Nat")],
        [("p", "Prop"), ("q", "p → p")],
        [("a", "α"), ("n", "Nat")],
    ])
    params = "(α : Type u) " if fields[0][1] == "α" else ""
    body = "\n".join(f"  {n} : {t}" for n, t in fields)
    app = f"{s} α" if params else s
    first = fields[0][0]
    second = fields[1][0]
    src = (f"structure {s} {params}where\n{body}\n"
           f"theorem {s}_eta {params}(s : {app}) : {s}.mk s.{first} s.{second} = s := rfl\n"
           f"def {s}_get {params}(s : {app}) := s.{second}\n"
           f"theorem {s}_beta {params}({first} : {fields[0][1]}) ({second} : {fields[1][1]}) : "
           f"({s}.mk {first} {second}).{first} = {first} := rfl")
    return src, [f"{s}_eta", f"{s}_get", f"{s}_beta"]


def nat_expr(r, depth):
    """A random closed Nat expression and its value."""
    if depth <= 0 or r.random() < 0.25:
        v = r.choice([0, 1, 2, 3, 7, 10, 255, 256, 2**31, 2**32 - 1, 2**32, 2**32 + 1, 2**63, 2**64 - 1,
                      2**64, 2**64 + 1, 2**128 - 1, r.getrandbits(r.choice([8, 40, 96, 200]))])
        return str(v), v
    op = r.choice(["add", "sub", "mul", "div", "mod", "gcd", "land", "lor", "xor", "shiftLeft", "shiftRight",
                   "pow", "succ", "pred"])
    a, x = nat_expr(r, depth - 1)
    if op == "succ":
        return f"(Nat.succ {a})", x + 1
    if op == "pred":
        return f"(Nat.pred {a})", max(0, x - 1)
    if op in ("shiftLeft", "shiftRight"):
        s = r.choice([0, 1, 31, 32, 33, 64, 100])
        return f"(Nat.{op} {a} {s})", (x << s) if op == "shiftLeft" else (x >> s)
    if op == "pow":
        e = r.choice([0, 1, 2, 3, 5, 16])
        if x.bit_length() * e > 4000:
            e = 1
        return f"(Nat.pow {a} {e})", x ** e
    b, y = nat_expr(r, depth - 1)
    if x.bit_length() + y.bit_length() > 4000 and op == "mul":
        op = "add"
    val = {"add": lambda: x + y, "sub": lambda: max(0, x - y), "mul": lambda: x * y,
           "div": lambda: x // y if y else 0, "mod": lambda: x % y if y else x,
           "gcd": lambda: __import__("math").gcd(x, y), "land": lambda: x & y, "lor": lambda: x | y,
           "xor": lambda: x ^ y}[op]()
    return f"(Nat.{op} {a} {b})", val


def nat_group(r, k):
    src, roots = [], []
    for j in range(r.choice([1, 2, 3])):
        e, v = nat_expr(r, r.choice([1, 2, 3, 4]))
        n = f"n{k}_{j}"
        style = r.randrange(4)
        if style == 0:
            src.append(f"theorem {n} : Nat.beq {e} {v} = true := rfl")
        elif style == 1:
            src.append(f"theorem {n} : Nat.ble {e} {v} = true := rfl")
        else:
            src.append(f"theorem {n} : {e} = {v} := rfl")
        roots.append(n)
    return "\n".join(src), roots


def level_expr(r, depth):
    if depth <= 0 or r.random() < 0.3:
        return r.choice(["u", "v", "w", "0", "1", "u+1", "v+1"])
    op = r.choice(["max", "imax", "imax", "succ"])
    if op == "succ":
        return f"({level_expr(r, depth - 1)})+1"
    return f"{op} ({level_expr(r, depth - 1)}) ({level_expr(r, depth - 1)})"


def level_group(r, k):
    a = level_expr(r, r.choice([1, 2, 3]))
    b = level_expr(r, r.choice([1, 2]))
    variant = r.choice([
        (f"max ({a}) ({b})", f"max ({b}) ({a})"),
        (f"imax ({a}) (({b})+1)", f"max ({a}) (({b})+1)"),
        (f"imax ({a}) 0", "0"),
        (f"imax 0 ({a})", a),
        (f"imax ({a}) ({a})", a),
        (f"max ({a}) (imax ({b}) ({a}))", f"max ({a}) (imax ({b}) ({a}))"),
        (f"imax ({a}) (imax ({b}) w)", f"max (imax ({a}) w) (imax ({b}) w)"),
        (f"imax ({a}) (max ({b}) w)", f"max (imax ({a}) ({b})) (imax ({a}) w)"),
    ])
    lhs, rhs = variant
    src = (f"def L{k}.{{u_1, v_1}} : Sort (({lhs.replace('u', 'u_1').replace('v', 'v_1')})+1) := "
           f"Sort ({rhs.replace('u', 'u_1').replace('v', 'v_1')})")
    if "w" in src:
        src = src.replace("{u_1, v_1}", "{u_1, v_1, w}")
    src2 = (f"def M{k}.{{u}} : Sort (u+2) := Sort (u+1)\n"
            f"def N{k}.{{v}} : Sort (v+3) := M{k}.{{max v (v+1)}}")
    if r.random() < 0.3:
        return src2, [f"N{k}"]
    pi = (f"def P{k}.{{u, v, w}} (x : Sort ({a})) (y : Sort ({b})) : Sort (imax ({a}) ({b})) := "
          f"∀ _ : Sort 0, y")
    if r.random() < 0.3:
        return pi.replace("∀ _ : Sort 0, y", "x → y"), [f"P{k}"]
    return src, [f"L{k}"]


def quot_group(r, k):
    m = r.choice([1, 2, 3, 10, 2**32])
    a = r.choice([0, 1, 7, 10, 2**32 + 5])
    rel = f"(fun x y : Nat => x % {m} = y % {m})"
    src = (f"def qf{k} (q : Quot {rel}) : Nat := Quot.lift (fun x => x % {m}) (fun _ _ h => h) q\n"
           f"theorem qt{k} : qf{k} (Quot.mk _ {a}) = {a % m} := rfl\n"
           f"theorem qi{k} (q : Quot {rel}) : qf{k} q = qf{k} q := Quot.ind (β := fun q => qf{k} q = qf{k} q) "
           f"(fun _ => rfl) q\n"
           f"theorem qs{k} : Quot.mk {rel} {a} = Quot.mk {rel} {a % m} := Quot.sound "
           f"(by show {a} % {m} = ({a % m}) % {m}; exact rfl)")
    return src, [f"qt{k}", f"qi{k}", f"qs{k}"]


def recursion_group(r, k):
    t = f"Tr{k}"
    shape = r.randrange(3)
    if shape == 0:
        src = (f"inductive {t} : Type where\n  | leaf : {t}\n  | node (l r : {t}) : {t}\n"
               f"def sz{k} : {t} → Nat\n  | .leaf => 1\n  | .node l r => sz{k} l + sz{k} r\n"
               f"theorem sz{k}_t : sz{k} (.node (.node .leaf .leaf) .leaf) = 3 := rfl")
        return src, [f"sz{k}_t"]
    if shape == 1:
        src = (f"inductive {t} : Type where\n  | mk (kids : List {t}) : {t}\n"
               f"def sz{k} : {t} → Nat\n  | .mk kids => 1 + kids.length\n"
               f"theorem sz{k}_t : sz{k} (.mk [.mk [], .mk []]) = 3 := rfl")
        return src, [f"sz{k}_t", f"{t}.rec"]
    n = r.choice([0, 1, 5, 12])
    src = (f"def fib{k} : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n+2 => fib{k} n + fib{k} (n+1)\n"
           f"theorem fib{k}_t : fib{k} {n} = {_fib(n)} := rfl")
    return src, [f"fib{k}_t"]


def _fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def defeq_group(r, k):
    rule = r.choice([
        f"theorem d{k} (p : Prop) (h1 h2 : p) : h1 = h2 := rfl",
        f"theorem d{k} (f : Nat → Nat) : (fun x => f x) = f := rfl",
        f"theorem d{k} (a : Nat) (h : a = a) : Eq.rec (motive := fun _ _ => Nat) a h = a := rfl",
        f"theorem d{k} (x y : Unit) : x = y := rfl",
        f"theorem d{k} (x y : PUnit.{{u+1}}) : x = y := rfl",
        f"theorem d{k} : (3 : Nat) = Nat.succ (Nat.succ (Nat.succ Nat.zero)) := rfl",
        f"theorem d{k} (n : Nat) : n + 2 = Nat.succ (Nat.succ n) := rfl",
        f"theorem d{k} (p q : Nat × Nat) (h : p.1 = q.1) (i : p.2 = q.2) : (p.1, p.2) = p := rfl",
        f"theorem d{k} : \"ab\" = String.ofList ['a', 'b'] := rfl",
        f"theorem d{k} (α : Sort u) (a : α) : id a = a := rfl",
        f"theorem d{k} : (let x := 5; x * x) = 25 := rfl",
        f"theorem d{k} : decide (123456789012345 % 7 = {123456789012345 % 7}) = true := rfl",
    ])
    return rule, [f"d{k}"]


GROUPS = [(inductive_group, 30), (mutual_group, 6), (structure_group, 8), (nat_group, 14), (level_group, 18),
          (quot_group, 5), (recursion_group, 7), (defeq_group, 12)]


def negative_group(r, k):
    """A non-positive (or too-large) inductive, exported as safe: every kernel must refuse it."""
    name = f"Bad{k}"
    shape = r.randrange(5)
    sort = r.choice(["Type", "Type u", "Sort (u+1)"])
    body = [
        f"  | mk : ({name} → Nat) → {name}",
        f"  | mk : (({name} → Nat) → Nat) → {name}",
        f"  | leaf : {name}\n  | mk : (List {name} → Bool) → {name}",
        f"  | mk : (Nat → {name} → Nat) → {name}",
        f"  | mk : PProd Nat ({name} → {name}) → {name}",
    ][shape]
    return f"unsafe inductive {name} : {sort} where\n{body}", [f"{name}.rec"]


def program(r, count, negatives):
    """Returns (lean_source, groups) with groups as (forceSafe, roots, expect_accept)."""
    src, groups = [HEADER], []
    funcs, weights = zip(*GROUPS)
    for k in range(count):
        f = r.choices(funcs, weights)[0]
        text, roots = f(r, k)
        src.append(text)
        groups.append((False, roots, True))
    for k in range(negatives):
        text, roots = negative_group(r, k)
        src.append(text)
        groups.append((True, roots, False))
    return "\n".join(src) + "\n", groups


def seeded(seed, count=40, negatives=4):
    return program(random.Random(f"lean/{seed}"), count, negatives)
