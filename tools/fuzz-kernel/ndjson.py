"""lean4export 3.1.0 NDJSON streams as Python values, for generating and mutating them.

Names are tuples of components ((), ('Nat', 'add'), ...). Levels and expressions are tuples whose
children are tuples, so a mutation is a rebuild along one path:
  level: ('zero',) ('succ', l) ('max', a, b) ('imax', a, b) ('param', name)
  expr:  ('bvar', i) ('sort', l) ('const', name, levels) ('app', f, a)
         ('lam'|'pi', name, type, body, binderInfo) ('let', name, type, value, body, nondep)
         ('proj', typename, idx, struct) ('nat', decimal) ('str', s)
Declarations are dicts with the JSON keys and these values in place of table indices.
"""

import json

META = ('{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},'
        '"format":{"version":"3.1.0"},"lean":{"githash":"","version":"4.35.0"}}}')
ZERO = ('zero',)


def parse(text):
    """Returns (decls, tables); tables is (names, levels, exprs) as lists indexed by id."""
    names, levels, exprs, decls = [()], [ZERO], [], []
    for line in text.splitlines():
        o = json.loads(line)
        if "meta" in o:
            continue
        if "in" in o:
            if "str" in o:
                v = o["str"]
                names.append(names[v["pre"]] + (v["str"],))
            else:
                v = o["num"]
                names.append(names[v["pre"]] + (v["i"],))
        elif "il" in o:
            if "succ" in o:
                levels.append(('succ', levels[o["succ"]]))
            elif "param" in o:
                levels.append(('param', names[o["param"]]))
            else:
                k = "max" if "max" in o else "imax"
                levels.append((k, levels[o[k][0]], levels[o[k][1]]))
        elif "ie" in o:
            if "bvar" in o:
                e = ('bvar', o["bvar"])
            elif "sort" in o:
                e = ('sort', levels[o["sort"]])
            elif "const" in o:
                v = o["const"]
                e = ('const', names[v["name"]], tuple(levels[u] for u in v["us"]))
            elif "app" in o:
                v = o["app"]
                e = ('app', exprs[v["fn"]], exprs[v["arg"]])
            elif "lam" in o or "forallE" in o:
                tag = "lam" if "lam" in o else "forallE"
                v = o[tag]
                e = ('lam' if tag == "lam" else 'pi', names[v["name"]], exprs[v["type"]], exprs[v["body"]],
                     v["binderInfo"])
            elif "letE" in o:
                v = o["letE"]
                e = ('let', names[v["name"]], exprs[v["type"]], exprs[v["value"]], exprs[v["body"]], v["nondep"])
            elif "proj" in o:
                v = o["proj"]
                e = ('proj', names[v["typeName"]], v["idx"], exprs[v["struct"]])
            elif "natVal" in o:
                e = ('nat', o["natVal"])
            elif "strVal" in o:
                e = ('str', o["strVal"])
            else:
                raise ValueError("unknown expr " + line)
            exprs.append(e)
        else:
            (tag, v), = o.items()
            decls.append(_decl(tag, v, names, exprs))
    return decls, (names, levels, exprs)


def _decl(tag, v, names, exprs):
    def nm(i):
        return names[i]

    def nms(xs):
        return [names[i] for i in xs]

    def header(d):
        out = dict(d)
        out["name"] = nm(d["name"])
        out["levelParams"] = nms(d["levelParams"])
        out["type"] = exprs[d["type"]]
        if "all" in d:
            out["all"] = nms(d["all"])
        return out

    if tag == "inductive":
        types, ctors, recs = [], [], []
        for t in v["types"]:
            t = header(t)
            t["ctors"] = nms(t["ctors"])
            types.append(t)
        for c in v["ctors"]:
            c = header(c)
            c["induct"] = nm(c["induct"])
            ctors.append(c)
        for r in v["recs"]:
            r = header(r)
            r["rules"] = [{"ctor": nm(x["ctor"]), "nfields": x["nfields"], "rhs": exprs[x["rhs"]]} for x in r["rules"]]
            recs.append(r)
        return {"tag": tag, "types": types, "ctors": ctors, "recs": recs}
    d = header(v)
    d["tag"] = tag
    if "value" in v:
        d["value"] = exprs[v["value"]]
    return d


class Writer:
    """Interning serializer. A Writer can be forked from another (the base) to share its tables."""

    def __init__(self, parent=None):
        self.parent = parent
        if parent is None:
            self.names, self.levels, self.exprs = {(): 0}, {("zero",): 0}, {}
            self.nnames, self.nlevels, self.nexprs = 1, 1, 0
        else:
            self.names, self.levels, self.exprs = {}, {}, {}
            self.nnames, self.nlevels, self.nexprs = parent.nnames, parent.nlevels, parent.nexprs
        self.lines = []
        self._memo = {}

    def _find(self, table, key):
        w = self
        while w is not None:
            v = getattr(w, table).get(key)
            if v is not None:
                return v
            w = w.parent
        return None

    def name(self, n):
        i = self._find("names", n)
        if i is None:
            pre = self.name(n[:-1])
            i = self.nnames
            self.nnames += 1
            self.names[n] = i
            last = n[-1]
            if isinstance(last, int):
                self.lines.append(f'{{"in":{i},"num":{{"i":{last},"pre":{pre}}}}}')
            else:
                self.lines.append(f'{{"in":{i},"str":{{"pre":{pre},"str":{json.dumps(last, ensure_ascii=False)}}}}}')
        return i

    def level(self, lv):
        kind = lv[0]
        if kind == 'zero':
            return 0
        if kind == 'param':
            body = ("param", self.name(lv[1]))
        else:
            body = (kind,) + tuple(self.level(x) for x in lv[1:])
        i = self._find("levels", body)
        if i is None:
            i = self.nlevels
            self.nlevels += 1
            self.levels[body] = i
            if kind in ('max', 'imax'):
                self.lines.append(f'{{"il":{i},"{kind}":[{body[1]},{body[2]}]}}')
            else:
                self.lines.append(f'{{"il":{i},"{kind}":{body[1]}}}')
        return i

    def expr(self, e):
        got = self._memo.get(id(e))
        if got is not None and got[0] is e:
            return got[1]
        kind = e[0]
        if kind == 'bvar':
            body = f'"bvar":{e[1]}'
        elif kind == 'sort':
            body = f'"sort":{self.level(e[1])}'
        elif kind == 'const':
            n = self.name(e[1])
            us = ",".join(str(self.level(u)) for u in e[2])
            body = f'"const":{{"name":{n},"us":[{us}]}}'
        elif kind == 'app':
            f, a = self.expr(e[1]), self.expr(e[2])
            body = f'"app":{{"arg":{a},"fn":{f}}}'
        elif kind in ('lam', 'pi'):
            n, t, b = self.name(e[1]), self.expr(e[2]), self.expr(e[3])
            tag = "lam" if kind == 'lam' else "forallE"
            body = f'"{tag}":{{"binderInfo":"{e[4]}","body":{b},"name":{n},"type":{t}}}'
        elif kind == 'let':
            n, t, v, b = self.name(e[1]), self.expr(e[2]), self.expr(e[3]), self.expr(e[4])
            body = f'"letE":{{"body":{b},"name":{n},"nondep":{json.dumps(e[5])},"type":{t},"value":{v}}}'
        elif kind == 'proj':
            n, s = self.name(e[1]), self.expr(e[3])
            body = f'"proj":{{"idx":{e[2]},"struct":{s},"typeName":{n}}}'
        elif kind == 'nat':
            body = f'"natVal":"{e[1]}"'
        elif kind == 'str':
            body = f'"strVal":{json.dumps(e[1], ensure_ascii=False)}'
        else:
            raise ValueError(f"unknown expr {kind}")
        i = self._find("exprs", body)
        if i is None:
            i = self.nexprs
            self.nexprs += 1
            self.exprs[body] = i
            self.lines.append(f'{{"ie":{i},{body}}}')
        self._memo[id(e)] = (e, i)
        return i

    def decl(self, d):
        tag = d["tag"]

        def hdr(x):
            out = {k: v for k, v in x.items() if k != "tag"}
            out["name"] = self.name(x["name"])
            out["levelParams"] = [self.name(p) for p in x["levelParams"]]
            for p in x["levelParams"]:
                self.level(("param", p))  # nanoda wants each parameter level declared
            out["type"] = self.expr(x["type"])
            if "all" in x:
                out["all"] = [self.name(p) for p in x["all"]]
            return out

        if tag == "inductive":
            types, ctors, recs = [], [], []
            for t in d["types"]:
                t2 = hdr(t)
                t2["ctors"] = [self.name(c) for c in t["ctors"]]
                types.append(t2)
            for c in d["ctors"]:
                c2 = hdr(c)
                c2["induct"] = self.name(c["induct"])
                ctors.append(c2)
            for r in d["recs"]:
                r2 = hdr(r)
                r2["rules"] = [{"ctor": self.name(x["ctor"]), "nfields": x["nfields"], "rhs": self.expr(x["rhs"])}
                               for x in r["rules"]]
                recs.append(r2)
            payload = {"ctors": ctors, "recs": recs, "types": types}
        else:
            payload = hdr(d)
            if "value" in d:
                payload["value"] = self.expr(d["value"])
        self.lines.append(json.dumps({tag: payload}, separators=(",", ":"), ensure_ascii=False))


def unit_text(decls):
    w = Writer()
    for d in decls:
        w.decl(d)
    return META + "\n" + "\n".join(w.lines) + "\n"


class Base:
    """The pinned base: its text, and a Writer holding its tables for building merged streams."""

    def __init__(self, path):
        with open(path, encoding="utf-8") as f:
            self.text = f.read()
        self.decls, (names, levels, exprs) = parse(self.text)
        w = Writer()
        for i, n in enumerate(names):
            w.names[n] = i
        w.nnames = len(names)
        for i, lv in enumerate(levels[1:], 1):
            if lv[0] == 'param':
                key = ("param", w.names[lv[1]])
            else:
                key = (lv[0],) + tuple(w.level(x) for x in lv[1:])
            w.levels[key] = i
        w.nlevels = len(levels)
        # re-derive each base expression's intern key without emitting lines
        for i, e in enumerate(exprs):
            w.nexprs = i
            before = len(w.lines)
            got = w.expr(e)
            if got != i:  # a duplicate entry in the base keeps its first index
                w.nexprs = i + 1
                del w.lines[before:]
        w.nexprs = len(exprs)
        w.lines = []
        w._memo = {}
        self.writer = w
        self.constants = {}
        for d in self.decls:
            for x in (d["types"] + d["ctors"] + d["recs"]) if d["tag"] == "inductive" else [d]:
                self.constants[x["name"]] = x

    def merged(self, decls):
        w = Writer(self.writer)
        for d in decls:
            w.decl(d)
        return self.text + "\n".join(w.lines) + "\n"


def dotted(name):
    return ".".join(str(c) for c in name)


def name_of(s):
    return tuple(s.split("."))
