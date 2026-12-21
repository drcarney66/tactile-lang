"""Mutations of accepted unit streams.

Every mutation is small: one subterm, level, flag, count or list. Most mutants should be refused;
some stay valid (renamed binders, definitionally equal subterms). Either way the kernels must
agree.
"""

import copy

import ndjson

SWAPS = {
    ("Nat", "add"): ("Nat", "sub"), ("Nat", "sub"): ("Nat", "add"), ("Nat", "mul"): ("Nat", "pow"),
    ("Nat", "div"): ("Nat", "mod"), ("Nat", "mod"): ("Nat", "div"), ("Nat", "beq"): ("Nat", "ble"),
    ("Nat", "ble"): ("Nat", "beq"), ("Nat", "gcd"): ("Nat", "land"), ("Nat", "land"): ("Nat", "lor"),
    ("Nat", "lor"): ("Nat", "xor"), ("Nat", "xor"): ("Nat", "lor"), ("Nat", "shiftLeft"): ("Nat", "shiftRight"),
    ("Nat", "shiftRight"): ("Nat", "shiftLeft"), ("Bool", "true"): ("Bool", "false"),
    ("Bool", "false"): ("Bool", "true"), ("Nat", "succ"): ("Nat", "pred"), ("Eq",): ("HEq",),
    ("Eq", "refl"): ("HEq", "refl"), ("True",): ("False",), ("Nat",): ("Bool",), ("Bool",): ("Nat",),
    ("Quot", "mk"): ("Quot",), ("Quot", "sound"): ("propext",), ("And",): ("Or",), ("PProd",): ("Prod",),
}


def children(e):
    k = e[0]
    if k == 'app':
        return (1, 2)
    if k in ('lam', 'pi'):
        return (2, 3)
    if k == 'let':
        return (2, 3, 4)
    if k == 'proj':
        return (3,)
    return ()


def random_path(r, e, stop=0.2):
    path = []
    while children(e) and r.random() >= stop:
        i = r.choice(children(e))
        path.append(i)
        e = e[i]
    return path, e


def replace_at(e, path, new):
    if not path:
        return new
    i = path[0]
    return e[:i] + (replace_at(e[i], path[1:], new),) + e[i + 1:]


def mutate_level(r, lv, params):
    some = ('param', r.choice(params)) if params and r.random() < 0.8 else ndjson.ZERO
    k = r.randrange(8)
    if k == 0:
        return ('succ', lv)
    if k == 1 and lv[0] == 'succ':
        return lv[1]
    if k == 2:
        return ('max', lv, some)
    if k == 3:
        return ('imax', lv, some)
    if k == 4 and lv[0] in ('max', 'imax'):
        return (lv[0], lv[2], lv[1])
    if k == 5 and lv[0] in ('max', 'imax'):
        return ('imax' if lv[0] == 'max' else 'max', lv[1], lv[2])
    if k == 6:
        return some
    if lv[0] == 'succ':
        return ('succ', mutate_level(r, lv[1], params))
    if lv[0] in ('max', 'imax'):
        i = r.choice((1, 2))
        return lv[:i] + (mutate_level(r, lv[i], params),) + lv[i + 1:]
    return ('succ', lv)


def all_terms(decls):
    for d in decls:
        if d["tag"] == "inductive":
            for x in d["types"] + d["ctors"] + d["recs"]:
                yield x["type"]
            for x in d["recs"]:
                for rule in x["rules"]:
                    yield rule["rhs"]
        else:
            yield d["type"]
            if "value" in d:
                yield d["value"]


def donor(r, pool_terms):
    t = r.choice(pool_terms)
    return random_path(r, t, 0.25)[1]


def mutate_expr(r, e, params, pool_terms):
    """Returns (new_expr, description) for one change somewhere inside e."""
    path, t = random_path(r, e, r.choice([0.08, 0.2, 0.4]))
    k = t[0]
    choices = ["donor", "wrap"]
    if k == 'app':
        choices += ["swap_app", "drop_arg", "dup_arg", "drop_fn"]
    if k in ('lam', 'pi'):
        choices += ["lam_pi", "binder_type", "binder_info"]
    if k == 'bvar':
        choices += ["bvar"] * 4
    if k == 'sort':
        choices += ["level"] * 4
    if k == 'const':
        choices += ["levels", "levels", "swap_name", "swap_name"] if t[2] else ["swap_name"] * 2 + ["add_level"]
    if k == 'nat':
        choices += ["nat"] * 4
    if k == 'str':
        choices += ["str"] * 3
    if k == 'proj':
        choices += ["proj_idx", "proj_idx", "proj_type"]
    if k == 'let':
        choices += ["nondep", "swap_let"]
    what = r.choice(choices)
    if what == "donor":
        new = donor(r, pool_terms)
    elif what == "wrap":
        ty = donor(r, pool_terms)
        new = ('app', ('lam', ("x",), ty, ('bvar', 0), "default"), t)
    elif what == "swap_app":
        new = ('app', t[2], t[1])
    elif what == "drop_arg":
        new = t[1]
    elif what == "drop_fn":
        new = t[2]
    elif what == "dup_arg":
        new = ('app', t, t[2])
    elif what == "lam_pi":
        new = ('pi' if k == 'lam' else 'lam',) + t[1:]
    elif what == "binder_type":
        new = t[:2] + (donor(r, pool_terms),) + t[3:]
    elif what == "binder_info":
        new = t[:4] + (r.choice(["default", "implicit", "strictImplicit", "instImplicit"]),)
    elif what == "bvar":
        new = ('bvar', r.choice([t[1] + 1, max(0, t[1] - 1), 0, t[1] + 2]))
    elif what == "level":
        new = ('sort', mutate_level(r, t[1], params))
    elif what == "levels":
        us = list(t[2])
        i = r.randrange(len(us))
        m = r.randrange(5)
        if m == 0:
            del us[i]
        elif m == 1:
            us.append(us[i])
        elif m == 2 and len(us) > 1:
            us.reverse()
        else:
            us[i] = mutate_level(r, us[i], params)
        new = ('const', t[1], tuple(us))
    elif what == "add_level":
        new = ('const', t[1], (mutate_level(r, ndjson.ZERO, params),))
    elif what == "swap_name":
        other = SWAPS.get(t[1])
        if other is None:
            consts = [x for x in pool_terms if x[0] == 'const'] or [t]
            found = consts[r.randrange(len(consts))]
            other = found[1]
        new = ('const', other, t[2])
    elif what == "nat":
        v = int(t[1])
        new = ('nat', str(r.choice([v + 1, max(0, v - 1), v * 2, v + 2**32, v + 2**64, 0, v ^ 1])))
    elif what == "str":
        new = ('str', t[1] + r.choice(["a", "é", "\U0001F600", ""]) if r.random() < 0.7 else t[1][:-1])
    elif what == "proj_idx":
        new = ('proj', t[1], r.choice([t[2] + 1, max(0, t[2] - 1), 0, 7]), t[3])
    elif what == "proj_type":
        new = ('proj', r.choice([("Prod",), ("PProd",), ("Nat",), ("And",)]), t[2], t[3])
    elif what == "nondep":
        new = t[:5] + (not t[5],)
    else:  # swap_let
        new = ('let', t[1], t[3], t[2], t[4], t[5])
    if new == t:
        new = ('app', t, t)
        what = "self_app"
    return replace_at(e, path, new), what


def mutate_list(r, xs, fresh):
    xs = list(xs)
    m = r.randrange(4)
    if m == 0 and xs:
        del xs[r.randrange(len(xs))]
    elif m == 1 and xs:
        xs.append(r.choice(xs))
    elif m == 2 and len(xs) > 1:
        i = r.randrange(len(xs) - 1)
        xs[i], xs[i + 1] = xs[i + 1], xs[i]
    else:
        xs.append(fresh)
    return xs


def bump(r, n):
    return r.choice([n + 1, n - 1 if n > 0 else n + 2, 0 if n else 1])


def header_sort(r, t, params):
    """Changes the result sort of an inductive type former (drives the elimination level)."""
    if t[0] == 'pi':
        return t[:3] + (header_sort(r, t[3], params),) + t[4:]
    if t[0] == 'sort':
        return ('sort', r.choice([ndjson.ZERO, ('succ', ndjson.ZERO), mutate_level(r, t[1], params)]))
    return t


def mutate_meta(r, d, params):
    """Returns a description after mutating one non-term field of d in place."""
    if d["tag"] == "inductive":
        section = r.choice(["types", "ctors", "ctors", "recs", "recs", "recs", "block"])
        if section != "block" and d[section]:
            x = r.choice(d[section])
            keys = [k for k in x if k not in ("type", "rules", "name")]
            if section == "recs" and x["rules"] and r.random() < 0.4:
                rules = x["rules"]
                m = r.randrange(5)
                i = r.randrange(len(rules))
                if m == 0:
                    del rules[i]
                elif m == 1:
                    rules.append(rules[i])
                elif m == 2 and len(rules) > 1:
                    j = (i + 1) % len(rules)
                    rules[i]["rhs"], rules[j]["rhs"] = rules[j]["rhs"], rules[i]["rhs"]
                elif m == 3:
                    rules[i]["nfields"] = bump(r, rules[i]["nfields"])
                else:
                    rules[i]["ctor"] = r.choice(d["ctors"])["name"] if d["ctors"] else ("x",)
                return f"rec.rules.{m}"
            if section == "types" and r.random() < 0.4:
                x["type"] = header_sort(r, x["type"], x["levelParams"])
                return "types.header_sort"
            k = r.choice(keys)
            v = x[k]
            if isinstance(v, bool):
                x[k] = not v
            elif isinstance(v, int):
                x[k] = bump(r, v)
            elif k == "induct":
                x[k] = ("Nat",)
            else:
                x[k] = mutate_list(r, v, ("extra",))
            return f"{section}.{k}"
        m = r.randrange(4)
        if m == 0 and len(d["ctors"]) > 1:
            d["ctors"].reverse()
            return "block.ctor_order"
        if m == 1 and d["recs"]:
            del d["recs"][r.randrange(len(d["recs"]))]
            return "block.drop_rec"
        if m == 2 and d["ctors"]:
            del d["ctors"][r.randrange(len(d["ctors"]))]
            return "block.drop_ctor"
        t = d["types"][0]
        t["type"] = header_sort(r, t["type"], t["levelParams"])
        return "types.header_sort"
    k = r.choice(["levelParams", "levelParams", "all", "hints", "safety", "name", "kind_change", "isUnsafe"])
    if k == "levelParams":
        d[k] = mutate_list(r, d[k], ("extra",))
    elif k == "all" and "all" in d:
        d[k] = mutate_list(r, d[k], ("extra",))
    elif k == "hints" and "hints" in d:
        d[k] = r.choice(["abbrev", "opaque", {"regular": 0}, {"regular": 100}])
    elif k == "safety" and "safety" in d:
        d[k] = r.choice(["unsafe", "partial"])
    elif k == "isUnsafe" and "isUnsafe" in d:
        d[k] = True
    elif k == "name":
        d["name"] = r.choice([("Nat", "add"), ("renamed",), ("Eq",), d["name"] + ("x",)])
        if "all" in d:
            d["all"] = [d["name"]]
    elif d["tag"] == "def":
        d["tag"] = "thm"
        del d["hints"], d["safety"]
        k = "def_to_thm"
    elif d["tag"] == "thm":
        d["tag"] = "def"
        d["hints"], d["safety"] = "abbrev", "safe"
        k = "thm_to_def"
    else:
        d["levelParams"] = mutate_list(r, d["levelParams"], ("extra",))
        k = "levelParams"
    return f"{d['tag']}.{k}"


def term_slots(decls):
    slots = []
    for i, d in enumerate(decls):
        if d["tag"] == "inductive":
            for sec in ("types", "ctors", "recs"):
                for j, x in enumerate(d[sec]):
                    slots.append((i, sec, j, None, x["levelParams"]))
            for j, x in enumerate(d["recs"]):
                for k in range(len(x["rules"])):
                    slots.append((i, "rules", j, k, x["levelParams"]))
        else:
            slots.append((i, "type", None, None, d["levelParams"]))
            if "value" in d:
                slots.append((i, "value", None, None, d["levelParams"]))
                slots.append((i, "value", None, None, d["levelParams"]))
    return slots


def clone(decls):
    """Copies the declaration dicts and lists; terms are immutable and shared."""
    return [{k: (copy.copy(v) if not isinstance(v, list) else
                 [dict(x, rules=[dict(y) for y in x["rules"]]) if isinstance(x, dict) and "rules" in x
                  else dict(x) if isinstance(x, dict) else x for x in v])
             if not isinstance(v, tuple) else v for k, v in d.items()} for d in decls]


def mutate(r, decls, pool, base):
    """One mutant of decls. pool supplies donor declarations."""
    out = clone(decls)
    pool_terms = list(all_terms(decls)) * 3 + list(all_terms(pool[r.randrange(len(pool)):][:3]))
    kind = r.random()
    # the last declaration is the root: mutate it, or one of the inductives, more often
    weights = [3 if i == len(out) - 1 else 2 if d["tag"] == "inductive" else 1 for i, d in enumerate(out)]
    idx = r.choices(range(len(out)), weights)[0]
    d = out[idx]
    if kind < 0.62:
        slots = [s for s in term_slots(out) if s[0] == idx] or term_slots(out)
        i, where, j, k, params = r.choice(slots)
        d = out[i]
        if where == "rules":
            old = d["recs"][j]["rules"][k]["rhs"]
        elif where in ("types", "ctors", "recs"):
            old = d[where][j]["type"]
        else:
            old = d[where]
        new, what = mutate_expr(r, old, params, pool_terms)
        if where == "rules":
            d["recs"][j]["rules"][k]["rhs"] = new
        elif where in ("types", "ctors", "recs"):
            d[where][j]["type"] = new
        else:
            d[where] = new
        return out, f"term.{where}.{what}"
    if kind < 0.96:
        return out, "meta." + mutate_meta(r, d, d.get("levelParams", []))
    m = r.randrange(3)
    if m == 0 and len(out) > 1:
        del out[r.randrange(len(out) - 1)]
        return out, "block.drop_decl"
    if m == 1 and len(out) > 1:
        i = r.randrange(len(out) - 1)
        out[i], out[i + 1] = out[i + 1], out[i]
        return out, "block.swap_decls"
    out.append(out[idx])
    return out, "block.dup_decl"
