#!/usr/bin/env python3
"""Compare the externally reported Comparator Live text with a local replay (stdlib only).

usage: python3 -I scripts/crosscheck_external.py EXTERNAL.md OUT_DIR

Compares what both sources show:
  * the (line, column, kind) of every warning/info message of Solution.lean and Challenge.lean;
  * the three info messages (#check, #print, #print axioms);
  * the declaration counts printed by lean4lean, con-ron and con-leche, and con-*'s hoisting note.
Agreement is evidence that both runs elaborated the same Solution.lean with the same
toolchain behaviour. It does not authenticate the external text.
"""
import pathlib, re, sys

ext = pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")
out = pathlib.Path(sys.argv[2])
build = (out / "logs/lake_build.log").read_text(encoding="utf-8")
fails = []

def chk(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond: fails.append(msg)

def positions(text, f):
    return sorted(set(re.findall(rf"(warning|info): {f}:(\d+):(\d+):", text)), key=lambda t: (int(t[1]), int(t[2]), t[0]))

for f in ["Solution.lean", "Challenge.lean"]:
    e, l = positions(ext, f), positions(build, f)
    chk(e == l, f"{f}: {len(e)} external vs {len(l)} local message positions identical")
    if e != l:
        print("    only external:", sorted(set(e) - set(l)))
        print("    only local:   ", sorted(set(l) - set(e)))

for msg in ["ReedR000.reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal",
            "'ReedR000.reedGirthFiveGoal' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "ReedResearch.NoFourCycle G → (∀ (v : V), ReedResearch.deg G v ≤ 6) → ReedResearch.ColorableOn G Finset.univ 5"]:
    chk(msg in ext and msg in build, f"both contain: {msg[:70]}")

def first(pattern, text):
    m = re.search(pattern, text); return m.group(1) if m else None

pairs = [("lean4lean", r"checked (\d+) declarations", "kernel_lean4lean.out"),
         ("con-ron", r"con-ron: accepted (\d+) declarations", "kernel_con-ron.out"),
         ("con-leche", r"con-leche: accepted (\d+) declarations", "kernel_con-leche.out")]
for name, pat, f in pairs:
    e, l = first(pat, ext), first(pat, (out / "logs" / f).read_text())
    chk(e is not None and e == l, f"{name}: external {e} vs local {l} declarations")
hoist = "2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul"
for k in ["con-ron", "con-leche"]:
    chk(hoist in ext and hoist in (out / "logs" / f"kernel_{k}.err").read_text(), f"{k}: same hoisting note")
for k in ["nanoda", "lean4lean", "con-ron", "con-leche", "Lean paranoid", "Lean default"]:
    chk(f"{k} returned 👍 success" in ext, f"external reports success for {k}")

sys.exit(1 if fails else 0)
