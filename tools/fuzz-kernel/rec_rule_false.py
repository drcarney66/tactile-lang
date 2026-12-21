"""Regenerates the recursor-rule fixtures in tcb/replay/fixtures (see FINDINGS.md, K1).

  python3 tools/fuzz-kernel/rec_rule_false.py [--work DIR]

Each refused fixture is a closed stream (no base) in which the rule of `Pick.a` is replaced by
`Pick.b junk`, a proof that is ill typed (`junk : Acc R B.r` where `Acc R B.l` is expected) and,
`Pick` being a proposition, definitionally equal to the rule it replaces. A kernel that compares
exported rules with derived ones without type checking them reduces `q` to `junk` and accepts
`boom : False`. The accept fixture is both honest streams in one, without the replacement.
"""

import argparse
import hashlib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import common  # noqa: E402
import kernel  # noqa: E402
import ndjson  # noqa: E402

FIXTURES = os.path.join(common.REPO, "tcb", "replay", "fixtures")

HEADER = """import FuzzExport
set_option genInjectivity false
set_option genSizeOfSpec false
set_option autoImplicit false
set_option linter.all false

inductive B : Type where
  | l : B
  | r : B
def R : B → B → Prop := fun _ _ => False
def good : Acc R B.l := Acc.intro B.l (fun _ h => False.elim h)
def junk : Acc R B.r := Acc.intro B.r (fun _ h => False.elim h)
noncomputable def val (x : B) (p : Acc R x) : B := Acc.rec (motive := fun _ _ => B) (fun x _ _ => x) p
theorem val_eq (x : B) (p : Acc R x) : val x p = x :=
  Acc.rec (motive := fun x p => val x p = x) (fun _ _ _ => rfl) p
def D (b : B) : Prop := B.rec (motive := fun _ => Prop) True False b
"""

# Two constructors, so the recursor eliminates into Prop only and its rules are proofs.
DIRECT = """
inductive Pick : Prop where
  | a : Pick
  | b (q : Acc R B.l) : Pick
noncomputable def q : Acc R B.l := Pick.rec (motive := fun _ => Acc R B.l) good (fun q => q) Pick.a
theorem claim (h : val B.l q = B.r) : False := @Eq.ndrec B B.l D True.intro B.r ((val_eq B.l q).symm.trans h)
"""

# The nested occurrence gives the block a second recursor, `NPick.rec_1`.
NESTED = """
inductive NPick : Prop where
  | a : NPick
  | b (h : And NPick True) (q : Acc R B.l) : NPick
noncomputable def nq : Acc R B.l :=
  NPick.rec (motive_1 := fun _ => Acc R B.l) (motive_2 := fun _ => True) good (fun _ q _ => q)
    (fun _ _ _ => True.intro) NPick.a
theorem nclaim (h : val B.l nq = B.r) : False := @Eq.ndrec B B.l D True.intro B.r ((val_eq B.l nq).symm.trans h)
"""


def boom(claim):
    """`boom : False := claim (Eq.refl B.r)`, added without the elaborator's kernel check."""
    return f"""
open Lean Elab Term in
#eval show TermElabM Unit from do
  let rflr := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``B) (mkConst ``B.r)
  let decl := Declaration.thmDecl
    {{ name := `boom, levelParams := [], type := mkConst ``False, value := mkApp (mkConst ``{claim}) rflr }}
  withOptions (fun o => debug.skipKernelTC.set o true) <| addDecl decl
"""


def export(work, exporter, name, source, roots):
    out = os.path.join(work, name)
    os.makedirs(out, exist_ok=True)
    empty = os.path.join(work, "empty.txt")
    open(empty, "w").close()
    path = os.path.join(out, "Prog.lean")
    lit = "[(false, [{}])]".format(", ".join("`" + x for x in roots))
    with open(path, "w", encoding="utf-8") as f:
        f.write(source + f'\n#eval FuzzExport.exportUnits "{out}" "{empty}" {lit}\n')
    rc, log = common.run(["lean", "-j1", path], timeout=600, env=dict(os.environ, LEAN_PATH=exporter))
    got = os.path.join(out, "0.ndjson")
    if rc != 0 or not os.path.exists(got):
        sys.exit(f"rec_rule_false: {name} did not export (rc={rc}): {log[-3000:]}")
    with open(got, encoding="utf-8") as f:
        return ndjson.parse(f.read())[0]


def app(f, *args):
    for a in args:
        f = ('app', f, a)
    return f


def const(dotted):
    return ('const', ndjson.name_of(dotted), ())


def replace_body(e, new):
    """e with the body under its leading lambdas replaced."""
    if e[0] == 'lam':
        return e[:3] + (replace_body(e[3], new),) + e[4:]
    return new


def replace_rule(decls, inductive, rhs):
    hits = 0
    for d in decls:
        if d["tag"] == "inductive" and ndjson.dotted(d["types"][0]["name"]) == inductive:
            for rule in d["recs"][0]["rules"]:
                if ndjson.dotted(rule["ctor"]) == inductive + ".a":
                    rule["rhs"] = replace_body(rule["rhs"], rhs)
                    hits += 1
    assert hits == 1, (inductive, hits)
    return decls


# The rule binds motive, a, b; then `b` is #0.
DIRECT_RHS = app(('bvar', 0), const("junk"))
# The rule binds motive_1, motive_2, a, b, and_intro; then and_intro is #0, b is #1, a is #2.
NESTED_RHS = app(('bvar', 1), app(const("And.intro"), const("NPick"), const("True"), const("NPick.a"),
                                  const("True.intro")),
                 const("junk"), app(('bvar', 0), const("NPick.a"), const("True.intro"), ('bvar', 2)))


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--work", default=os.path.join(common.REPO, "build", "fuzz-kernel", "rec-rule"))
    args = ap.parse_args()
    work = os.path.abspath(args.work)
    os.makedirs(work, exist_ok=True)
    exporter, _ = kernel.build_exporter(work)
    streams = {
        "rec_rule_ill_typed_false": replace_rule(
            export(work, exporter, "direct", HEADER + DIRECT + boom("claim"), ["junk", "boom"]), "Pick", DIRECT_RHS),
        "rec_rule_ill_typed_false_nested": replace_rule(
            export(work, exporter, "nested", HEADER + NESTED + boom("nclaim"), ["junk", "boom"]), "NPick", NESTED_RHS),
        "accept_rec_rule_control": export(work, exporter, "control", HEADER + DIRECT + NESTED,
                                          ["junk", "claim", "nclaim"]),
    }
    for name, decls in streams.items():
        text = ndjson.unit_text(decls)
        with open(os.path.join(FIXTURES, name + ".ndjson"), "w", encoding="utf-8") as f:
            f.write(text)
        print(name, "lines", len(text.splitlines()), "sha256", hashlib.sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    main()
