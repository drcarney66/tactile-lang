"""Mutation testing of the proven kernel code: the proof gate must fail on a wrong implementation.

  python3 tools/fuzz-kernel/mutants.py [--files kernel/level.tl,kernel/bignat.tl] [--jobs N]
                                       [--per-fn K] [--limit N] [--seed N] [--only SUBSTRING]
                                       [--work DIR]

Each mutant changes one token or statement of an executable function body (contracts, invariants,
assertions and proof blocks are never touched), and the proof gate is run on it: the kernel proof
bundle, and for bignat.tl also the standalone proof of that file (which checks its safety sites).
  killed    the gate fails: some obligation no longer proves
  invalid   the mutant does not type check; says nothing
  survived  the gate still says verdict=pass
A survivor is then run against the Lean reference (the bignat and level drivers): `wrong` means the
implementation now computes something else and every proof still holds, which is a hole in what the
theorems say; `unobserved` means no difference was found (possibly an equivalent mutant).
"""

import argparse
import json
import os
import random
import re
import shutil
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from queue import Queue

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import bignat  # noqa: E402
import common  # noqa: E402
import level  # noqa: E402

BUNDLE = ["spec/level.tl", "spec/expr.tl", "spec/env.tl", "spec/typing.tl", "bignat.tl",
          "proofs/bignat_sound.tl", "level.tl", "proofs/level_sound.tl", "expr.tl",
          "proofs/expr_sound.tl", "proofs/whnf_sound.tl"]
DRIVER_DEPS = ["door", "export", "kernel", "lang", "pcb", "std", "tactics_api", "tcb", "term"]

TOKEN = re.compile(r'''(?P<str>b?"(?:\\.|[^"\\])*")|(?P<chr>b?'(?:\\.|[^'\\])')|(?P<comment>//.*)
    |(?P<num>\d[\d_]*(?:u8|u16|u32|u64|usize|i8|i16|i32|i64|isize)?\b)|(?P<name>[A-Za-z_]\w*)
    |(?P<op><<=|>>=|=>|->|::|==|!=|<=|>=|&&|\|\||<<|>>|\+=|-=|\*=|/=|%=|&=|\|=|\^=|\.\.=|\.\.|[^\s\w])
    |(?P<ws>\s+)''', re.X)

FN = re.compile(r'^(\s*)(?:pub(?:\([a-z]+\))?\s+)?(?:const\s+)?fn\s+(\w+)')
SPACED = {"<": "<=", "<=": "<", ">": ">=", ">=": ">", "+": "-", "-": "+", "*": "+", "/": "*", "%": "/",
          "&": "|", "|": "&", "^": "|", "<<": ">>", ">>": "<<"}
ANY = {"==": "!=", "!=": "==", "&&": "||", "||": "&&", "+=": "-=", "-=": "+=", "|=": "&=", "&=": "|=",
       "<<=": ">>=", ">>=": "<<="}
WORDS = {"true": "false", "false": "true", "Less": "Greater", "Greater": "Less", "Equal": "Less",
         "break": "continue", "continue": "break"}


def bare(line):
    """The line without string, character and comment contents, for brace counting."""
    return "".join(" " if m.lastgroup in ("str", "chr", "comment") else m.group() for m in TOKEN.finditer(line))


def body_lines(lines, start, indent):
    """(first, last) line numbers of the body of the fn declared at lines[start], or None."""
    contract = False
    for i in range(start, len(lines)):
        code = bare(lines[i]).rstrip()
        if re.match(r'\s*(requires|ensures|decreases)\b', code):
            contract = True
        if code == indent + "{" or (not contract and code.endswith("{")):
            break
        if not contract and code.endswith("}") and "{" in code:
            return (i, i)
        if i > start and FN.match(lines[i]):
            return None
    else:
        return None
    depth = 0
    for j in range(i, len(lines)):
        code = bare(lines[j])
        if j == i:
            code = code[code.rstrip().rfind("{"):]
        depth += code.count("{") - code.count("}")
        if depth == 0:
            return (i, j)
    return None


def params_of(sig):
    """{name: type text} of a signature."""
    start = sig.find("(")
    depth, i = 0, start
    for i in range(start, len(sig)):
        depth += {"(": 1, ")": -1}.get(sig[i], 0)
        if depth == 0:
            break
    inner, out, depth, cur = sig[start + 1:i], {}, 0, ""
    for c in inner + ",":
        depth += {"(": 1, "[": 1, "<": 1, ")": -1, "]": -1, ">": -1}.get(c, 0)
        if c == "," and depth == 0:
            name, _, ty = cur.partition(":")
            if ty:
                out[name.strip().removeprefix("mut ").strip()] = ty.strip()
            cur = ""
        else:
            cur += c
    return out


def mutable_lines(lines, first, last):
    """Line numbers inside a body that are executable code."""
    skip_until = None  # brace depth below which a proof block ends
    in_invariant = False
    depth = 0
    for i in range(first, last + 1):
        code = bare(lines[i])
        s = code.strip()
        opened = code.count("{") - code.count("}")
        if skip_until is not None:
            depth += opened
            if depth <= skip_until:
                skip_until = None
            continue
        if re.match(r'(assert\b.*\bby\s*\{|proof\s*\{|by\s*\{|forall\b)', s) and opened > 0:
            skip_until = depth
            depth += opened
            continue
        depth += opened
        if in_invariant:
            if s.endswith("{"):
                in_invariant = False
            continue
        if re.match(r'(invariant|decreases)\b', s):
            in_invariant = not s.endswith("{")
            continue
        if not s or re.match(r'(requires|ensures|assert|ghost|let\s+ghost|by|proof|exists)\b', s):
            continue
        if "crate::proofs" in code or re.search(r'\bby\s+(crush|simp)', code):
            continue
        yield i


def line_mutants(line, params):
    """(column, old, new, operator) rewrites of one line."""
    toks = [m for m in TOKEN.finditer(line)]
    for m in toks:
        kind, text, a, b = m.lastgroup, m.group(), m.start(), m.end()
        spaced = a > 0 and line[a - 1] == " " and (b == len(line) or line[b] == " ")
        if kind == "op":
            if text in SPACED and spaced:
                yield a, text, SPACED[text], "operator"
            elif text in ANY:
                yield a, text, ANY[text], "operator"
            elif text == "!" and b < len(line) and line[b] != "=":
                yield a, text, "", "negation"
        elif kind == "num":
            digits = re.match(r'[\d_]*', text).group()
            suffix, n = text[len(digits):], int(digits.replace("_", ""))
            yield a, text, f"{n + 1}{suffix}", "literal"
            if n > 0:
                yield a, text, f"{n - 1}{suffix}", "literal"
        elif kind == "name":
            if text in WORDS:
                yield a, text, WORDS[text], "word"
            elif text in params and not line[:a].rstrip().endswith(".") and not line[b:].lstrip().startswith(":"):
                for other, ty in params.items():
                    if other != text and ty == params[text] and other != "self":
                        yield a, text, other, "variable"
    m = re.match(r'^(\s*(?:\}\s*else\s+)?if\s+)(?!let\b)(.+?)(\s*\{.*)$', line)
    if m:
        yield len(m.group(1)), m.group(2), f"!({m.group(2)})", "condition"
    stmt = re.match(r'^\s*(?:[\w.\[\]]+\s*(?:[-+*/|&^]|<<|>>)?=(?!=)[^;]*|[\w.]+\.(?:push|insert|clear|reserve|truncate)\(.*\)|[\w.]+\([^;]*\));\s*$', line)
    if stmt and not line.lstrip().startswith(("let ", "assert")):
        yield len(line) - len(line.lstrip()), line.strip(), "", "delete"
    for m in re.finditer(r'return\b[^;{}]*;', line):
        yield m.start(), m.group(), "", "delete"


def mutants_of(rel):
    with open(os.path.join(common.REPO, rel), encoding="utf-8") as f:
        lines = f.read().split("\n")
    out = []
    for i, text in enumerate(lines):
        m = FN.match(text)
        if not m:
            continue
        span = body_lines(lines, i, m.group(1))
        if span is None:
            continue
        sig = " ".join(lines[i:span[0] + 1])
        params = params_of(sig)
        single = span[0] == span[1]
        for n in mutable_lines(lines, *span):
            line = lines[n]
            offset = line.find("{") + 1 if single else 0
            for col, old, new, op in line_mutants(line[offset:] if single else line, params):
                col += offset
                assert line[col:col + len(old)] == old, (rel, n, old)
                out.append({"file": rel, "fn": m.group(2), "line": n + 1, "col": col, "old": old, "new": new, "op": op})
    seen, uniq = set(), []
    for x in out:
        key = (x["file"], x["line"], x["col"], x["old"], x["new"])
        if key not in seen:
            seen.add(key)
            uniq.append(x)
    return uniq


def mutated_source(x):
    with open(os.path.join(common.REPO, x["file"]), encoding="utf-8") as f:
        lines = f.read().split("\n")
    n = x["line"] - 1
    line = lines[n]
    lines[n] = line[:x["col"]] + x["new"] + line[x["col"] + len(x["old"]):]
    return "\n".join(lines)


def show(x):
    return f"{x['file']}:{x['line']}:{x['col'] + 1} {x['fn']}: `{x['old']}` -> `{x['new']}`"


def make_tree(root):
    """A copy of the kernel crate next to links to every other top-level directory: the crates it
    depends on, and the files tlc reads relative to its working directory."""
    shutil.rmtree(root, ignore_errors=True)
    os.makedirs(root)
    for d in os.listdir(common.REPO):
        path = os.path.join(common.REPO, d)
        if d not in ("kernel", "build", "tmp") and not d.startswith(".") and os.path.isdir(path):
            os.symlink(path, os.path.join(root, d))
    shutil.copytree(os.path.join(common.REPO, "kernel"), os.path.join(root, "kernel"))


def prove(root, timeout, mutated=""):
    """Runs the proof gate on the tree at root; returns (outcome, detail)."""
    if mutated.endswith("bignat.tl"):
        outcome, detail = tlc_verdict([os.path.join(root, mutated)], timeout, root)
        if outcome != "survived":
            return outcome, f"standalone: {detail}"
    args = [os.path.join(root, "kernel", "tl.toml")]
    for f in BUNDLE:
        args += ["--file", f]
    return tlc_verdict(args + ["--base", common.BASE, "--allow-traps"], timeout, root)


def tlc_verdict(args, timeout, root):
    cmd = [common.tlc()] + args + ["--kernel", "internal", "--no-ndjson"]
    # From the tree's root: its `std` and `lang` are the ones tlc trusts.
    rc, out = common.run(common.unlimited(cmd), timeout=timeout, cwd=root)
    line = next((ln for ln in out.splitlines() if " verdict=" in ln), "")
    verdict = re.search(r' verdict=(\w+)', line)
    detail = line.split(" detail=", 1)[1] if " detail=" in line else ""
    detail = detail.split(" kernels=")[0][:200]
    if rc == 124:
        return "killed", "timeout"
    if rc == 0 and verdict and verdict.group(1) == "pass":
        return "survived", ""
    if not verdict:
        return "crash", f"rc={rc} {out[-200:]}"
    if re.match(r'(proof failed|unproved|refuted)|.*(obligation|overflow|ensures|requires|invariant|decreases)', detail) \
            or verdict.group(1) in ("unproved", "refuted"):
        return "killed", detail
    return "invalid", f"{verdict.group(1)} {detail}"


class Reference:
    """The Lean answers for one fixed set of cases per file, computed once."""

    def __init__(self, work, seed):
        r = random.Random(f"mutants/{seed}")
        self.dir = os.path.join(work, "reference")
        os.makedirs(self.dir, exist_ok=True)
        trees = level.trees_up_to(4)
        self.level_cases = [level.pair_case(a, b) for a in trees for b in trees]
        for _ in range(3000):
            nodes = level.gen_dag(r)
            self.level_cases.append((nodes, level.gen_queries(r, nodes)))
        self.bignat_cases = [bignat.gen_case(r) for _ in range(20000)]
        for name, src in (("level", "level"), ("bignat", "bignat")):
            oracle = common.lean_exe(f"{name}_oracle", os.path.join(common.HERE, f"{src}_oracle.lean"), self.dir)
            cases = self.level_cases if name == "level" else self.bignat_cases
            path = os.path.join(self.dir, f"{name}.cases")
            enc = level.encode if name == "level" else bignat.line
            with open(path, "w") as f:
                f.write("".join(enc(c) + "\n" for c in cases))
            rc, out = common.run(common.unlimited([oracle, path]), timeout=900)
            if rc != 0:
                sys.exit(f"mutants: the {name} oracle failed: {out[-500:]}")
            setattr(self, f"{name}_want", out.splitlines())

    def differs(self, x, root):
        """A case on which the mutated code answers differently from Lean, or None."""
        name = os.path.splitext(os.path.basename(x["file"]))[0]
        work = os.path.join(root, "driver")
        d = os.path.join(work, f"{name}_driver")
        os.makedirs(d, exist_ok=True)
        shutil.copyfile(os.path.join(common.HERE, f"{name}_driver.tl.in"), os.path.join(d, "main.tl"))
        with open(os.path.join(d, "tl.toml"), "w") as f:
            f.write(f'[package]\nname = "{name}_driver"\nversion = "0.1.0"\nkind = "bin"\nentry = "main.tl"\n\n[dependencies]\n')
            for c in DRIVER_DEPS:
                f.write(f'{c} = {{ path = "{os.path.join(root, c)}" }}\n')
        c_file, exe = os.path.join(d, "driver.c"), os.path.join(d, "driver")
        rc, out = common.run(common.unlimited([common.tlc(), "--no-verify", "--target", "c",
                                               os.path.join(d, "tl.toml"), "-o", c_file]), timeout=900)
        if "verdict=unverified" not in out:
            return f"driver did not build: {out[-200:]}"
        rc, out = common.run(["clang", "-std=c99", "-O1", "-w", common.RT_C, c_file, "-o", exe], timeout=900)
        if rc != 0:
            return f"driver did not compile: {out[-200:]}"
        rc, out = common.run(common.unlimited([exe, os.path.join(self.dir, f"{name}.cases")]), timeout=120)
        got = out.splitlines()
        if name == "bignat":
            for c, g, w in zip(self.bignat_cases, got + [""] * len(self.bignat_cases), self.bignat_want):
                if g != w:
                    return f"case `{bignat.line(c)[:200]}` gives `{g[:120]}`, Lean `{w[:120]}`"
        else:
            gi = wi = 0
            for c in self.level_cases:
                n, m = level.nlines(c), level.nlines(c, lean=True)
                if gi + n > len(got):
                    return f"rc={rc} at case `{level.encode(c)[:200]}`"
                try:
                    bad = level.judge(c, got[gi:gi + n], self.level_want[wi:wi + m])
                except Exception as exc:  # unreadable driver output is a different answer
                    bad = [("CRASH", None, repr(exc))]
                if bad:
                    cls, q, detail = bad[0]
                    return f"{cls}: {detail[:160]} on `{level.encode(c)[:160]}`"
                gi, wi = gi + n, wi + m
        return None if rc == 0 else f"rc={rc}"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--files", default="kernel/level.tl,kernel/bignat.tl")
    ap.add_argument("--jobs", type=int, default=common.DEFAULT_JOBS)
    ap.add_argument("--per-fn", type=int, default=0, help="at most this many mutants per function")
    ap.add_argument("--limit", type=int, default=0, help="a random sample of this many mutants")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--only", default="", help="mutants whose description contains this")
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--work", default=os.path.join(common.REPO, "build", "fuzz-mutants"))
    args = ap.parse_args()
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    todo = [x for f in args.files.split(",") for x in mutants_of(f) if args.only in show(x)]
    # In random order, so that a run cut short still samples every function.
    random.Random(f"sample/{args.seed}").shuffle(todo)
    if args.per_fn:
        taken = {}
        for x in todo:
            taken.setdefault((x["file"], x["fn"]), []).append(x)
        todo = [x for group in taken.values() for x in group[:args.per_fn]]
        random.Random(f"order/{args.seed}").shuffle(todo)
    if args.limit:
        todo = todo[:args.limit]
    print(f"mutants: {len(todo)}", flush=True)
    slots = Queue()
    for k in range(args.jobs):
        root = os.path.join(work, f"tree{k}")
        make_tree(root)
        slots.put(root)
    root = slots.get()
    outcome, detail = prove(root, args.timeout)
    slots.put(root)
    if outcome != "survived":
        sys.exit(f"mutants: the unmutated kernel does not prove: {outcome} {detail}")
    reference = Reference(work, args.seed)

    lock = threading.Lock()
    journal = open(os.path.join(work, "results.jsonl"), "w")

    def one(x):
        root = slots.get()
        path = os.path.join(root, x["file"])
        try:
            with open(path, encoding="utf-8") as f:
                original = f.read()
            with open(path, "w", encoding="utf-8") as f:
                f.write(mutated_source(x))
            x["outcome"], x["detail"] = prove(root, args.timeout, x["file"])
            if x["outcome"] == "survived":
                diff = reference.differs(x, root)
                x["outcome"], x["detail"] = ("wrong", diff) if diff else ("unobserved", "")
            with open(path, "w", encoding="utf-8") as f:
                f.write(original)
        finally:
            slots.put(root)
        with lock:
            journal.write(json.dumps(x) + "\n")
            journal.flush()
            print(f"{x['outcome']:10} {show(x)}  {x['detail'][:200]}", flush=True)
        return x

    with ThreadPoolExecutor(args.jobs) as pool:
        done = list(pool.map(one, todo))
    journal.close()
    table = {}
    for x in done:
        row = table.setdefault((x["file"], x["fn"]), {})
        row[x["outcome"]] = row.get(x["outcome"], 0) + 1
    for (file, fn), row in sorted(table.items()):
        print(f"{file} {fn}: " + " ".join(f"{k}={v}" for k, v in sorted(row.items())))
    total = {}
    for x in done:
        total[x["outcome"]] = total.get(x["outcome"], 0) + 1
    print(f"mutants: total {total}", flush=True)
    sys.exit(1 if total.get("wrong") or total.get("crash") else 0)


if __name__ == "__main__":
    main()
