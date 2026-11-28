#!/usr/bin/env bash
# Full local replay of the R-000 certification.
#
#   scripts/replay.sh [OUT_DIR]        (default OUT_DIR: ./out)
#
# Prerequisites: elan, git, python3 (stdlib only), and a project whose Mathlib
# dependency has been fetched (`lake exe cache get`). Steps:
#   1. pin check      — toolchain, Lean githash, Mathlib + 8 transitive revisions
#   2. sources check  — scripts/check_sources.py (identities between the Lean files)
#   3. lake build     — R000 (5 modules), Challenge, Solution, R142; no `sorry` outside Challenge
#   4. axioms         — `#print axioms` for the three developments
#   5. export         — leanexport Challenge/Solution with comparator's export targets
#   6. compare        — Lake's own compareAt + checkAxioms (scripts/CompareLocal.lean)
#   7. kernels        — the six kernels of `lake comparator --paranoid`, same command lines
#   8. olean replay   — leanchecker over the compiled modules (extra, not part of comparator)
# Writes only to OUT_DIR and .lake. Exits nonzero on the first failure.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT="${1:-$ROOT/out}"
mkdir -p "$OUT/logs"
OUT="$(cd "$OUT" && pwd)"
cd "$ROOT"

sha() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }
say() { printf '\n== %s\n' "$*"; }
fail() { echo "FAIL: $*" >&2; exit 1; }

THEOREM="ReedR000.reedGirthFiveGoal"
# Export targets, in the order `Lake.CLI.Check.compareIt` builds them:
# builtinTargets ++ theorem_names ++ permitted_axioms ++ primitiveTargets.
TARGETS=(Quot Quot.mk Quot.lift Quot.ind "$THEOREM" propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)

# ---------------------------------------------------------------- 1. pins
say "1. pins"
EXPECTED_TOOLCHAIN="leanprover/lean4:v4.37.0-rc1"
EXPECTED_LEAN_GITHASH="0b77e12952ad39077d80d8bd6b66d601f225c321"
[ "$(cat lean-toolchain)" = "$EXPECTED_TOOLCHAIN" ] || fail "lean-toolchain is not $EXPECTED_TOOLCHAIN"
LEAN_GITHASH="$(lake env lean --githash)"
[ "$LEAN_GITHASH" = "$EXPECTED_LEAN_GITHASH" ] || fail "Lean githash $LEAN_GITHASH"
PREFIX="$(lake env lean --print-prefix)"
BIN="$PREFIX/bin"
python3 - "$ROOT" <<'PY'
import json, subprocess, sys, pathlib
root = pathlib.Path(sys.argv[1])
man = json.loads((root / "lake-manifest.json").read_text())
bad = []
for p in man["packages"]:
    d = root / man["packagesDir"] / p["name"]
    if not d.is_dir():
        bad.append(f"{p['name']}: not fetched ({d})"); continue
    rev = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    dirty = subprocess.run(["git", "-C", str(d), "status", "--porcelain", "--untracked-files=no"],
                           capture_output=True, text=True).stdout.strip()
    print(f"  {p['name']:18} {rev} {'DIRTY' if dirty else 'clean'}")
    if rev != p["rev"]: bad.append(f"{p['name']}: {rev} != {p['rev']}")
    if dirty: bad.append(f"{p['name']}: tracked files modified")
mt = (root / man["packagesDir"] / "mathlib" / "lean-toolchain").read_text().strip()
if mt != (root / "lean-toolchain").read_text().strip(): bad.append(f"mathlib toolchain {mt}")
if bad: print("\n".join(bad), file=sys.stderr); sys.exit(1)
PY
{
  echo "lean-toolchain: $(cat lean-toolchain)"
  echo "lean --version: $(lake env lean --version)"
  echo "lean githash:   $LEAN_GITHASH"
  echo "lake --version: $(lake --version)"
  echo "uname:          $(uname -srm)"
  echo
  echo "sha256 of the checker binaries ($BIN):"
  for b in lean lake leanexport leanchecker leanchecker-paranoid lean4lean nanoda_bin con-leche con-ron; do
    sha "$BIN/$b" | sed "s#$BIN/##"
  done
  echo
  echo "self-reported versions:"
  echo "  leanexport: $(env -i PATH="$BIN:/usr/bin:/bin" "$BIN/leanexport" --version 2>&1 | head -1 || true)"
  echo "  nanoda_bin: $("$BIN/nanoda_bin" --help 2>&1 | head -1 || true)"
} > "$OUT/versions.txt"
cat "$OUT/versions.txt"

# ---------------------------------------------------------------- 2. sources
say "2. source identities"
python3 -I scripts/check_sources.py "$ROOT" | tee "$OUT/logs/check_sources.log"

# ---------------------------------------------------------------- 3. build
say "3. lake build"
set +e
lake build R000 Challenge Solution R142 > "$OUT/logs/lake_build.log" 2>&1
rc=$?
set -e
tail -n 3 "$OUT/logs/lake_build.log"
[ $rc -eq 0 ] || { cat "$OUT/logs/lake_build.log"; fail "lake build exited $rc"; }
# `lake build` replays cached logs, so the messages of each module are also recorded below.
SORRY_LINES="$(grep -E "declaration uses .sorry." "$OUT/logs/lake_build.log" || true)"
echo "$SORRY_LINES" | grep -v -E "^(warning: )?Challenge.lean:57:8: |^$" && fail "sorry outside Challenge.lean" || true
grep -q "Challenge.lean:57:8: declaration uses .sorry." "$OUT/logs/lake_build.log" \
  || echo "note: Challenge sorry warning not replayed in this log (cached build)"

# ---------------------------------------------------------------- 4. axioms
say "4. axioms"
for f in AxiomsR000 AxiomsR142 AxiomsSolution; do
  lake env lean "scripts/axioms/$f.lean" > "$OUT/logs/axioms_$f.log" 2>&1 || { cat "$OUT/logs/axioms_$f.log"; fail "$f"; }
  echo "--- $f"; cat "$OUT/logs/axioms_$f.log"
  grep -q "'$THEOREM' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/logs/axioms_$f.log" \
    || fail "$f: unexpected axioms"
done

# ---------------------------------------------------------------- 5. export
say "5. export"
for m in Challenge Solution; do
  lake env env LEAN_ABORT_ON_PANIC=1 "$BIN/leanexport" "$m" -- "${TARGETS[@]}" \
    > "$OUT/$m.ndjson" 2> "$OUT/logs/export_$m.err" || { cat "$OUT/logs/export_$m.err"; fail "export $m"; }
  echo "  $m.ndjson: $(wc -c < "$OUT/$m.ndjson" | tr -d ' ') bytes, $(wc -l < "$OUT/$m.ndjson" | tr -d ' ') records"
done
printf '%s\n' "${TARGETS[@]}" > "$OUT/export_targets.txt"

# ---------------------------------------------------------------- 6. compare
say "6. compare_statements + check_axioms (Lake.Check.compareAt / checkAxioms)"
LEAN_PATH="$PREFIX/lib/lean" "$BIN/lean" --run scripts/CompareLocal.lean \
  "$OUT/Challenge.ndjson" "$OUT/Solution.ndjson" | tee "$OUT/logs/compare.log"
grep -q "^compare_statements: success" "$OUT/logs/compare.log" || fail compare
grep -q "^check_axioms: success" "$OUT/logs/compare.log" || fail axioms

# ---------------------------------------------------------------- 7. kernels
say "7. kernels (command lines of Lake.CLI.Check.bundledKernels / runBuiltinKernel)"
X="$OUT/Solution.ndjson"
python3 - "$X" "$OUT/nanoda.json" <<'PY'
import json, sys
# The configuration `runExternalKernel` writes for every kernel (nanoda reads it).
json.dump({"use_stdin": False, "export_file_path": sys.argv[1],
           "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "unpermitted_axiom_hard_error": False, "num_threads": 4,
           "nat_extension": True, "string_extension": True}, open(sys.argv[2], "w"))
PY
KT="$(mktemp -d)"
declare -a NAMES=("Lean paranoid" "lean4lean" "nanoda" "con-leche" "con-ron" "Lean default")
run_kernel() {
  local name="$1"; shift
  local slug; slug="$(echo "$name" | tr ' A-Z' '-a-z')"
  set +e
  ( cd "$KT" && env -i HOME="$HOME" PATH="$BIN:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1 "$@" \
      > "$OUT/logs/kernel_$slug.out" 2> "$OUT/logs/kernel_$slug.err" )
  local rc=$?
  set -e
  echo "$rc" > "$OUT/logs/kernel_$slug.exit"
  printf '  %-14s exit %s  %s\n' "$name" "$rc" \
    "$( (cat "$OUT/logs/kernel_$slug.out"; grep -v 'stats:' "$OUT/logs/kernel_$slug.err") | tr '\n' ' ' | cut -c1-110)"
  [ "$rc" -eq 0 ] || KFAIL=1
}
KFAIL=0
run_kernel "Lean paranoid" "$BIN/leanchecker-paranoid" --silent --from-export "$X"
run_kernel "lean4lean"     "$BIN/lean4lean" --import "$X"
run_kernel "nanoda"        "$BIN/nanoda_bin" "$OUT/nanoda.json"
run_kernel "con-leche"     "$BIN/con-leche" "$X"
run_kernel "con-ron"       "$BIN/con-ron" "$X"
run_kernel "Lean default"  "$BIN/leanchecker" --silent --from-export "$X"
# nanoda prints nothing in comparator's configuration; a second run prints its declaration count.
python3 - "$OUT/nanoda.json" "$OUT/nanoda-verbose.json" <<'PY'
import json, sys
c = json.load(open(sys.argv[1])); c["print_success_message"] = True; json.dump(c, open(sys.argv[2], "w"))
PY
( cd "$KT" && env -i PATH="$BIN:/usr/bin:/bin" "$BIN/nanoda_bin" "$OUT/nanoda-verbose.json" ) \
  > "$OUT/logs/kernel_nanoda-verbose.out" 2>&1 || KFAIL=1
echo "  nanoda (verbose): $(head -1 "$OUT/logs/kernel_nanoda-verbose.out")"
rm -rf "$KT"
[ "$KFAIL" -eq 0 ] || fail "a kernel rejected the solution"

# ---------------------------------------------------------------- 8. olean replay
say "8. leanchecker over compiled modules (extra)"
lake env "$BIN/leanchecker" R000Basic R000Orbit R000Max R000Product R000Final Solution R142 \
  > "$OUT/logs/leanchecker_modules.log" 2>&1 || { cat "$OUT/logs/leanchecker_modules.log"; fail leanchecker; }
echo "  leanchecker R000Basic R000Orbit R000Max R000Product R000Final Solution R142: exit 0"

# ---------------------------------------------------------------- summary
say "summary"
{
  echo "date_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "repository_commit: $(git -C "$ROOT" rev-parse HEAD 2>/dev/null || echo none)"
  echo "repository_dirty: $(git -C "$ROOT" status --porcelain 2>/dev/null | grep -v '^?? out/' | wc -l | tr -d ' ') files"
  echo
  echo "sha256 of inputs:"
  sha Challenge.lean Solution.lean Playground/R000_Playground.lean Formalization/R000*.lean \
      manuscript/supplementary/R142.lean comparator.json lakefile.toml lake-manifest.json lean-toolchain
  echo
  echo "sha256 of exports:"
  ( cd "$OUT" && sha Challenge.ndjson Solution.ndjson )
  echo
  for n in "${NAMES[@]}"; do
    s="$(echo "$n" | tr ' A-Z' '-a-z')"; echo "kernel $n: exit $(cat "$OUT/logs/kernel_$s.exit")"
  done
  echo "compare_statements: success"
  echo "check_axioms: success"
  echo "verdict: accepted (all comparator steps reproduced without the bwrap sandbox)"
} | tee "$OUT/summary.txt"
