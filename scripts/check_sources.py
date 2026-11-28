#!/usr/bin/env python3
"""Static identities between the Lean sources of this repository (stdlib only).

usage: python3 -I scripts/check_sources.py [REPO_ROOT]

Checks
  1. Solution.lean is byte-identical to Playground/R000_Playground.lean.
  2. Ignoring comments and blank lines:
     - the Playground equals the five modules R000Basic..R000Final concatenated,
       without their `import` lines, followed by three `#check`/`#print` commands;
     - manuscript/supplementary/R142.lean equals the Playground without those commands.
  3. The frozen `ReedResearch` block (six definitions) is the same, ignoring comments and
     blank lines, in Challenge.lean, Solution.lean, R000Basic.lean and R142.lean. The five
     definitions other than the goal match the original target reference/LeanWebDownload.lean
     (`VertexCritical5` and the `set_option` dropped, as the challenge header states). The registry extract
     reference/registry-8.1-ReedGirthFiveGoal.md matches the `ReedGirthFiveGoal` definition.
  4. Challenge.lean has exactly one `sorry` outside comments, as the proof of the theorem.
  5. Outside comments, the solution and the modules contain no `sorry`, `admit`, `axiom`
     declaration, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.
This is a convenience check. The binding checks are Lake's compare_statements on the
exports and the kernels (scripts/replay.sh).
"""
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
MODULES = ["R000Basic", "R000Orbit", "R000Max", "R000Product", "R000Final"]
FAIL = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAIL.append(msg)


def strip_comments(src: str) -> str:
    """Remove Lean line comments and (nested) block comments, keeping string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2
            elif src.startswith("-/", i):
                depth -= 1; i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif src.startswith("/-", i):
            depth = 1; i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def code_lines(text: str):
    return [l.rstrip() for l in strip_comments(text).splitlines() if l.strip()]


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def block(lines, start="namespace ReedResearch", end="end ReedResearch"):
    i = lines.index(start)
    j = lines.index(end, i)
    return lines[i:j + 1]


def drop_def(lines, name):
    """Drop a top-level `def name` and its indented body."""
    out, skipping = [], False
    for l in lines:
        if re.match(rf"^(noncomputable )?def {re.escape(name)}\b", l):
            skipping = True; continue
        if skipping and (l.startswith(" ") or l.startswith("\t")):
            continue
        skipping = False
        out.append(l)
    return out


print("1. Solution.lean vs Playground/R000_Playground.lean")
a, b = (ROOT / "Solution.lean").read_bytes(), (ROOT / "Playground/R000_Playground.lean").read_bytes()
check(a == b, f"byte-identical (sha256 {hashlib.sha256(a).hexdigest()})")

print("2. Playground vs modules vs R142.lean (code only)")
pg = code_lines(read("Playground/R000_Playground.lean"))
mods = []
for m in MODULES:
    mods += [l for l in code_lines(read(f"Formalization/{m}.lean")) if not l.startswith("import R000")]
tail = ["#check ReedR000.reedGirthFiveGoal", "#print ReedResearch.ReedGirthFiveGoal",
        "#print axioms ReedR000.reedGirthFiveGoal"]
check(pg[-3:] == tail, "Playground ends with #check / #print / #print axioms")
check(pg[:-3] == mods, f"Playground code = concatenated modules ({len(mods)} code lines)")
r142 = code_lines(read("manuscript/supplementary/R142.lean"))
check(r142 == pg[:-3], "R142.lean code = Playground code without the three commands")

print("3. frozen ReedResearch block")
ref = block(code_lines(read("Challenge.lean")))
for rel in ["Solution.lean", "Formalization/R000Basic.lean", "manuscript/supplementary/R142.lean"]:
    check(block(code_lines(read(rel))) == ref, f"{rel} block = Challenge.lean block")
orig = code_lines(read("reference/LeanWebDownload.lean"))
orig_block = drop_def(block(orig), "VertexCritical5")
# The original file ends its block after VertexCritical5; the goal comes from registry §8.1.
reg = code_lines(read("reference/registry-8.1-ReedGirthFiveGoal.md"))
goal_def = reg[:reg.index("end ReedResearch")]
ch_wo_goal = drop_def(ref, "ReedGirthFiveGoal")
# The original namespace continues with helper theorems after its five definitions.
check(orig_block[:len(ch_wo_goal) - 1] == ch_wo_goal[:-1],
      "LeanWebDownload.lean: the five definitions (VertexCritical5 dropped) = Challenge's")
i = ref.index("def ReedGirthFiveGoal : Prop :=")
check(ref[i:i + len(goal_def)] == goal_def, "registry §8.1 ReedGirthFiveGoal = Challenge definition")

print("4. Challenge.lean has a single sorry")
ch_code = strip_comments(read("Challenge.lean"))
check(len(re.findall(r"\bsorry\b", ch_code)) == 1, "exactly one `sorry` outside comments")
check(re.search(r"theorem reedGirthFiveGoal : ReedResearch\.ReedGirthFiveGoal := by\s+sorry", ch_code)
      is not None, "the sorry is the proof of ReedR000.reedGirthFiveGoal")

print("5. forbidden tokens outside comments")
pat = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|opaque)\b|^\s*axiom\b", re.M)
for rel in ["Solution.lean", "manuscript/supplementary/R142.lean"] + [f"Formalization/{m}.lean" for m in MODULES]:
    hits = pat.findall(strip_comments(read(rel)))
    check(not hits, f"{rel}: none" if not hits else f"{rel}: {hits}")

if FAIL:
    print(f"\n{len(FAIL)} check(s) failed"); sys.exit(1)
print("\nall source checks passed")
