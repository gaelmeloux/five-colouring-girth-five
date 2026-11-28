---
title: "Certification and reproducibility record for R-000"
subtitle: "Five-colouring graphs of girth at least five and maximum degree at most six. Repository five-colouring-girth-five, release candidate v1.0.0-rc1"
date: "28 November 2026"
---

# 1. Verdict

The Lean declaration `ReedR000.reedGirthFiveGoal` has type `ReedResearch.ReedGirthFiveGoal`.
Its statement is identical to that of the Comparator challenge `Challenge.lean`. It depends only
on `propext`, `Classical.choice` and `Quot.sound`, and six independent kernels accept it.

| | Evidence class | Where |
|---|---|---|
| Build, axioms, statement comparison, six kernels, negative controls | **Independently reproduced.** Run for this record from a fresh clone, on the machine described in §4 | §5, `evidence/local/` |
| `lake comparator --paranoid` with its sandbox, on Comparator Live | **Externally reported.** Text pasted by the user. Not authenticated, but its checkable parts were cross-checked | §6, `evidence/external/` |
| Earlier replays of the same proof (Nanoda, leanchecker, target tests) | **Historical.** Earlier runs, archived, not re-executed for this record | §7, `evidence/historical/` |
| `lake comparator --paranoid` sandboxed by bubblewrap on GitHub Actions | **Not run.** The workflow is stored inactive in `ci/github-actions-ci.yml` | §8 |

This record certifies a formal statement. It does not certify the manuscript's prose, any
claim of priority or novelty, or that the formal statement captures the informal theorem.
§2 and §9 discuss that last question.

# 2. The theorem

## 2.1 Formal statement

From `Challenge.lean` (identical in `Solution.lean`, `Formalization/R000Basic.lean` and
`manuscript/supplementary/R142.lean`, as `scripts/check_sources.py` checks):

```lean
namespace ReedResearch
variable {V : Type*} [Fintype V] [DecidableEq V]

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c : V,
    G.Adj a b → G.Adj b c → ¬ G.Adj a c

def NoFourCycle (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c →
    G.Adj c d → ¬ G.Adj d a

noncomputable def neighborsIn
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset V := by
  classical
  exact S.filter (fun w => G.Adj v w)

noncomputable def deg
    (G : SimpleGraph V) (v : V) : ℕ :=
  (neighborsIn G Finset.univ v).card

def ColorableOn
    (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) : Prop :=
  ∃ c : V → Fin k,
    ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y

def ReedGirthFiveGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    NoTriangle G → NoFourCycle G → (∀ v : V, deg G v ≤ 6) →
      ColorableOn G Finset.univ 5
end ReedResearch

theorem ReedR000.reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal
```

## 2.2 Reading

For every finite type `V` with decidable equality and every simple graph `G` on `V` that meets
three conditions, there is a map `c : V → Fin 5` with `c x ≠ c y` for every edge `xy`. The
conditions are: no triangle; no four-cycle `a b c d` with `a ≠ c` and `b ≠ d` (consecutive
vertices are distinct because `SimpleGraph` is loopless); and every vertex has at most six
neighbours. A simple graph has girth at least five exactly when it has no triangle and no
four-cycle. The statement therefore reads: *every finite simple graph of girth at least five
and maximum degree at most six is 5-colourable.* No connectedness, non-emptiness or minimum
degree is assumed. Graphs on `Type` (universe 0) are covered, which loses no generality for
finite graphs.

## 2.3 Provenance of the statement

The five definitions other than the goal are copied verbatim from the original frozen target
`reference/LeanWebDownload.lean`, which is `originaux/LeanWebDownload.lean` of the Reed research
repository, SHA-256 `2e14ad4bfcfc0b9d6c90511a68f943205a517244eace08dbb2a4ae864807ce69`. The goal `ReedGirthFiveGoal` is taken from registry §8.1
at research-repository commit `52b926ca24ffec9eb2cdbf0ac9c337755d5a3d0e`
(`reference/registry-8.1-ReedGirthFiveGoal.md`). The original target also defines
`VertexCritical5` and sets a linter option. The challenge omits both because the goal uses
neither. These definitions were fixed before the proof was written.

# 3. Certified artefacts

| File | Lines | SHA-256 |
|---|---:|---|
| `Challenge.lean` | 60 | `bb9e687c2da2cb2329f2b2422e44d404e8ca164b125f2c8734d4c48370e2e62a` |
| `Solution.lean` = `Playground/R000_Playground.lean` | 1915 | `62c44302e7a5272031ab579ea5799bc189e1d729391767981f454d310f0e00eb` |
| `Formalization/R000Basic.lean` | 891 | `1ab05be4d50ba4c1e0857dc053587dc7c96a203e1eb810cab9aa66b72400555e` |
| `Formalization/R000Orbit.lean` | 117 | `15af0131fc52f418b0665a34a9161bbcc14cd74de54db81cdaccd7c4b0f197b1` |
| `Formalization/R000Max.lean` | 317 | `175e7fd548501ae010e0f45f704b3268d5e79b7cfd02bcfadf74ff02cefca38f` |
| `Formalization/R000Product.lean` | 303 | `429e503eb134a937b2be7943b5ffd86c0ee8b9416916c0a99cc692ecbfbfb5e3` |
| `Formalization/R000Final.lean` | 280 | `1cf8280051b4c40c37f5c691ca9ed118442cfefd1c5e2219bb3dbeed7e1952bd` |
| `manuscript/supplementary/R142.lean` | 1919 | `2bedcade34dbc4c4107beb886e7405d571f0d2c5f2917dadd31d8f62000dc5ec` |
| `comparator.json` | | `33abe171956b240f0e439b0bc97c43172c568185943a000f168406e034411b38` |

The three developments are one proof. Ignoring comments and blank lines, the Playground equals
the five modules concatenated without their `import` lines, followed by `#check`, `#print` and
`#print axioms`. `R142.lean`, the file cited by the manuscript, equals the Playground without
those three commands. `Solution.lean` is byte-identical to the Playground. All three are built
and axiom-checked in §5.

The Comparator configuration names the theorem `ReedR000.reedGirthFiveGoal`, no definition
holes, and the permitted axioms `propext`, `Quot.sound` and `Classical.choice`.

# 4. Environment and pins

| Component | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The release contains Lake 5.0.0-src+0b77e12 and the bundled checkers |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (tag `v4.37.0-rc1`) |
| plausible | `0d8633efc105d6b15b59a8103614ae0291ee8827` |
| LeanSearchClient | `146200e1ecbf7397e361475b5c0905adc5fe0670` |
| importGraph | `cf947504529b8e2ee114e852133d13e4ac923e9b` |
| proofwidgets | `197b8bdfd8bbfea6dff6ac04170a710b231c3aaa` |
| aesop | `637fdbb8689a3387a82568b07355231f892144d7` |
| Qq | `ad0c9f87cfe7b41b93446472004724a1646a22f4` |
| batteries | `87486d547af639cb39c01f0d2f8025aa47d7dde1` |
| Cli | `c830de39b67d5d447d854a4e390fff9bb0a9c897` |
| Exporter | `leanexport` (lean4export 3.1.0, export format 3.1.0), bundled |
| Kernels | `leanchecker` and `leanchecker-paranoid` (Lean's C++ kernel), `lean4lean` (Lean 4 kernel written in Lean), `nanoda_bin` 0.4.31 (Rust), `con-leche` and `con-ron` (both offer a `--verified` mode, the mode their stated soundness theorem covers). All are bundled with the toolchain above |
| Machine for §5 | Apple M4, macOS 27.2.1, `Darwin 27.2.0 arm64` |

`scripts/replay.sh` checks every revision on each run, together with clean working trees and the Lean githash. SHA-256 of the
binaries used (platform-specific, from `evidence/local/run-2026-11-28-fresh-clone/versions.txt`):

```
c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de  lean
a623e36bff59ad0b3df78fbce7bb282176e91fd0d6df6de75b8dd4b83caf9d3c  lake
748692e11022c0d73fc0d206631b47520efae6de8cd883c4f4f3ce86b592cd17  leanexport
126e8d474af2ce45618018dbdac36cfe1bbd6cb40727a816c48650ad547ccd00  leanchecker
7e0f8d1ac8cf1f7afc4ba4aac995d3a4ee1dc4d3bc5652ee935c9f5d1672b53a  leanchecker-paranoid
5d9522abac7f701e7b5324c96b0be5b0091d5d557b558d2a023d950688eccdea  lean4lean
f3fcbe67999ab41acba0a24d8e979709d7fa8668bedaedcbc05d62a645915778  nanoda_bin
b45954719eb53f78de8d475f69fda7a26e1fd183e517190302c631f0ff7c91b2  con-leche
4208f2d49ee6dffabb2d4cc7fd90814ca14b7fda0a35e5c4710f717b511924fa  con-ron
```

# 5. Independently reproduced results

**Run A (archived evidence).** `git clone` of this repository at commit
`a2464eab07c9933ea13b9ad053db06778fa5aef1` into an empty directory (see §11 for how that
commit maps to the published history). Then `lake exe cache get` (Lake fetched all nine pinned packages, at their pinned revisions, from
GitHub; the Mathlib `.olean` archives came from the user-level Mathlib cache, see §9), then
`scripts/replay.sh` and `scripts/negative-controls.sh`. Completed 2026-11-28 16:05 UTC. The
replay took 5 min 32 s. The Lean sources and `scripts/replay.sh` at that commit are identical to
those of the release candidate. The negative-control script then had one fix (§5.4). The raw
logs are in `evidence/local/run-2026-11-28-fresh-clone/`.

**Run B (release-candidate check).** `git clone --branch v1.0.0-rc1` at commit
`455e28d70a5a4cb2ebe1c940c3b9b202b51de5c9`, with `MATHLIB_CACHE_DIR` set to an empty directory.
All 9,133 Mathlib cache files were downloaded (3 min 49 s). All 109 entries of `SHA256SUMS`
verified, and `replay.sh`, `negative-controls.sh` and `crosscheck_external.py` all succeeded
with the same results as run A. Completed 2026-11-28 16:21 UTC. Both exports were
byte-identical to those of run A. Its logs are in `evidence/local/run-2026-11-28-rc1-empty-cache/`.

## 5.1 Comparator's steps, reproduced

`lake comparator` judges a solution in five steps: build, export, `compare_statements`,
`check_axioms` and kernels. Each step was reproduced with the same inputs. The bubblewrap
sandbox was not used, because it needs Linux and the run was on macOS.

| Comparator step | How it was reproduced | Result | Evidence (`logs/`) |
|---|---|---|---|
| build challenge / solution | `lake build R000 Challenge Solution R142` (18,313 jobs) | success. The only `sorry` is at `Challenge.lean:57:8` | `lake_build.log` |
| export challenge / solution | the bundled `leanexport M -- <targets>`, with the targets `compareIt` passes: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, the theorem, the three axioms and the 26 kernel primitives (`export_targets.txt`) | Challenge: 1,948 constants, 6,160,157 bytes. Solution: 9,651 constants, 42,687,668 bytes | `export_*.err`, `../*.ndjson.xz` |
| `compare_statements` | `scripts/CompareLocal.lean` calls the toolchain's own `Lake.Check.compareAt`, with the theorem and the axioms as targets and the primitive list copied from `Lake/CLI/Check.lean` | success | `compare.log` |
| `check_axioms` | `Lake.Check.checkAxioms` with the permitted axioms | success. Axioms in the closure: `propext`, `Classical.choice`, `Quot.sound` | `compare.log` |
| kernel "Lean paranoid" | `leanchecker-paranoid --silent --from-export Solution.ndjson` | exit 0 | `kernel_lean-paranoid.*` |
| kernel "lean4lean" | `lean4lean --import Solution.ndjson` | exit 0, "checked 8856 declarations" | `kernel_lean4lean.*` |
| kernel "nanoda" | `nanoda_bin nanoda.json`, the configuration comparator writes | exit 0. A second run with `print_success_message` reports "Checked 9651 declarations with no typechecker errors". It also reports one pretty-printer error, "Unable to print axioms", which concerns printing only | `kernel_nanoda*.out` |
| kernel "con-leche" | `con-leche Solution.ndjson` | exit 0, "accepted 8859 declarations (--verified)" | `kernel_con-leche.*` |
| kernel "con-ron" | `con-ron Solution.ndjson` | exit 0, "accepted 8859 declarations (--verified)" | `kernel_con-ron.*` |
| kernel "Lean default" | `leanchecker --silent --from-export Solution.ndjson` | exit 0 | `kernel_lean-default.*` |

The kernels ran as comparator runs them: `env -i` with only `PATH`, `HOME` and
`LEAN_ABORT_ON_PANIC=1`, from an empty temporary working directory. The command lines are those
of `Lake.CLI.Check.bundledKernels` and `runBuiltinKernel` in the toolchain source. The
declaration counts differ between kernels because each counts differently (nanoda counts every
exported constant). SHA-256 of the uncompressed exports: Challenge `15b4ace3…fdb1920`, Solution
`7aefa132…1999bce` (`summary.txt`).

## 5.2 Axiom audit

| Development | `#print axioms ReedR000.reedGirthFiveGoal` |
|---|---|
| five modules (`import R000Final`) | `[propext, Classical.choice, Quot.sound]` |
| `R142.lean` | `[propext, Classical.choice, Quot.sound]` |
| `Solution.lean` | `[propext, Classical.choice, Quot.sound]` (also printed by the file itself at line 1915) |
| exported closure (`Lake.Check.usedAxioms`) | `propext`, `Classical.choice`, `Quot.sound` |

The static scan of `check_sources.py` finds none of `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `unsafe` or `opaque` outside comments in the solution, the five
modules or `R142.lean`. Since `native_decide` and `implemented_by` are absent, nothing in the
proof relies on compiled code or on `Lean.ofReduceBool`.

## 5.3 Additional checks

* `leanchecker R000Basic R000Orbit R000Max R000Product R000Final Solution R142` replayed the
  compiled modules in Lean's kernel: exit 0 (`leanchecker_modules.log`).
* `check_sources.py` (§3): all identities hold (`check_sources.log`).

## 5.4 Negative controls

Each control must be rejected. All were.

| Control | Expected | Observed |
|---|---|---|
| A. The challenge used as its own solution | `check_axioms` fails | `Illegal axiom detected: 'sorryAx'` |
| B. Challenge with the degree bound changed from 6 to 5 | `compare_statements` fails | `Const does not match between challenge and target 'ReedResearch.ReedGirthFiveGoal'` |
| C. In the solution export, the proof of `reedGirthFiveGoal` replaced by that of `reedGirthFiveGoal_of_mainClaim` | every kernel rejects | Lean paranoid exit 1; lean4lean exit 134 (panic, abort); nanoda exit 101 (`assertion failed: self.def_eq(u, v)`); con-leche exit 1 (`type mismatch`); con-ron exit 1 (`type mismatch`); Lean default exit 1 |

The first run of control B was *not* rejected. Its `LEAN_PATH` put the project's own
`Challenge.olean` ahead of the altered one, so the original challenge was exported again. That
was a bug in the control script, not in the checker. After the fix, the export is of the altered
module and the mismatch is reported (`logs/negative-controls.stdout.log`, `clone-state.txt`). An
earlier exploratory run, not archived, had also tested a tamper that leaves a universe parameter
undeclared. All six kernels rejected it.

# 6. Externally reported results: Comparator Live

`evidence/external/comparator-live-2026-11-28.md` holds the text of a Comparator Live run, as
pasted by the user on 28 November 2026. Comparator Live runs `lake comparator` in its sandbox.
The text reports for `Challenge.lean`: "Build completed successfully (18293 jobs)", with the single `sorry`
warning at 57:8. For `Solution.lean` it reports the same, with 46 deprecation and linter warnings, the three info messages
and `depends on axioms: [propext, Classical.choice, Quot.sound]`. It then reports "returned success",
with a thumbs-up symbol, for nanoda, lean4lean, con-ron, con-leche, Lean paranoid and Lean default.

This text is **not independently verified**. No machine-readable report, run identifier or URL
was captured, and the Comparator Live project, hence its Lean and Mathlib versions, is not
recorded in it. The text does not show the `compare_statements` and `check_axioms` steps
explicitly. A kernel run implies they passed, because comparator runs the kernels only after
both succeed.

**Cross-check** (`scripts/crosscheck_external.py`, output in `logs/crosscheck_external.log`):
these parts of the external text agree exactly with the local run in §5.

* All 48 distinct message positions in `Solution.lean` (line, column, kind) and the one in
  `Challenge.lean`.
* The texts of `#check`, `#print` and `#print axioms`.
* lean4lean's count (8,856), the con-ron and con-leche counts (8,859), and their note
  "2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul".

This agreement is consistent with the Live run having judged the same `Solution.lean` under a
Lean v4.37.0-rc1 toolchain with a Mathlib close to `31ce06e`. It does not prove it.

# 7. Historical results (not re-executed here)

`evidence/historical/` keeps earlier records of the same proof from the R141 manuscript package.
The package's own `SHA256SUMS` are in `R141-manuscript-package.SHA256SUMS`.

* `replay.json`: a replay of `R142.lean` on the same toolchain and Mathlib. leanchecker exit 0.
  Nanoda reported "Checked 9644 declarations with no errors" on a 42,661,685-byte export, with
  `unpermitted_axiom_hard_error: true`.
* `lean.json`, `controle.json`: earlier audits of the target and checker tests.
* `R141.md`, `historical-audit.md`: the R-141 argument and its blind audit (stress tests outside
  the proof's dependency chain).

# 8. Continuous integration

`ci/github-actions-ci.yml` defines four jobs on `ubuntu-24.04`:

1. `checksums`: runs `sha256sum -c SHA256SUMS` and `check_sources.py`.
2. `replay`: runs `lake exe cache get`, then `replay.sh` and `negative-controls.sh`.
3. `comparator`: installs bubblewrap, allows unprivileged user namespaces, then runs the real
   `lake comparator --paranoid --json` through `scripts/comparator.sh` on a clone where nothing
   has been built.
4. `manuscript`: builds the manuscript and this record with Tectonic 0.17.0.

**No CI result exists.** GitHub refuses a push that adds a file under `.github/workflows/`
unless the pushing token has the `workflow` scope. The repository was therefore published
with the workflow moved to `ci/github-actions-ci.yml`, where GitHub does not run it. To
enable it, copy it to `.github/workflows/ci.yml` and push with a token that has that scope
(`gh auth refresh -h github.com -s workflow`). Until then, the only sandboxed comparator
result is the external report of §6.

# 9. Scope and limitations

1. **Meaning of the statement.** Comparator and the kernels certify that the proof proves the
   statement as written. They cannot certify that the six definitions mean what §2.2 says. That
   reading has to be checked by a human against the 30 lines of §2.1. The manuscript
   reproduces them in its Appendix A.
2. **Trusted base.** Lean's kernel or, in paranoid mode, at least one of the six kernels. The
   Mathlib definitions the statement uses (`SimpleGraph`, `Finset`, `Fintype`, `Fin`, …): the
   comparison checks that challenge and solution use the same constants, not that Mathlib's
   definitions are right. `leanexport` and the export format. The toolchain binaries listed in
   §4, as distributed by the Lean release.
3. **No sandbox locally.** The local run in §5 executed Lake's comparison code and the kernels
   directly. The bubblewrap sandbox protects against a malicious solution build and does not
   change the verdict on these inputs. We read the solution source in full before running it,
   and it is the project's own proof. The only sandboxed run is the external one (§6). The
   CI job of §8 has not run.
4. **One machine, warm Mathlib cache.** §5 ran on one Apple-silicon Mac. `lake exe cache get`
   reused Mathlib archives already present in `~/.cache/mathlib`. Mathlib addresses those
   archives by hash, but they were not freshly downloaded. Linux has not been tested locally.
   Run B (§5) repeated the check with an empty Mathlib cache, downloading every archive.
5. **Independence of the kernels.** The six kernels share the exporter, its export and the
   toolchain that produced the `.olean` files. Leanchecker and leanchecker-paranoid are the same
   C++ kernel in two modes. lean4lean, nanoda, con-leche and con-ron are separate
   implementations.
6. **The manuscript is outside this record.** Its lemma-by-lemma correspondence with the
   formal proof (`manuscript/CORRESPONDENCE.md`) is informative only. Its novelty and
   authorship questions are discussed in `manuscript/LITERATURE.md`, not here.
7. **Warnings.** The build emits deprecation and linter warnings, unchanged in the frozen
   sources. They do not affect the kernel check.

# 10. Reproduction

```bash
git clone <repository> five-colouring-girth-five && cd five-colouring-girth-five
shasum -a 256 -c SHA256SUMS           # or sha256sum -c SHA256SUMS on Linux
lake exe cache get                    # Mathlib 31ce06e and its .olean cache
scripts/replay.sh out                 # §5.1–5.3; exits nonzero on any failure
scripts/negative-controls.sh out      # §5.4; each control must be rejected
python3 -I scripts/crosscheck_external.py \
  certification/evidence/external/comparator-live-2026-11-28.md out   # §6
scripts/comparator.sh out/comparator-report.json   # Linux + bubblewrap, clean build only
```

To reproduce without any local cache, set `MATHLIB_CACHE_DIR` to an empty directory before
`lake exe cache get`. The Playground file can also be pasted into Comparator Live, as
`Solution` against `Challenge.lean`.

# 11. Revisions and checksums

| Item | Revision |
|---|---|
| Reed research repository (frozen target, registry §8.1) | `52b926ca24ffec9eb2cdbf0ac9c337755d5a3d0e` |
| Lean | `0b77e12952ad39077d80d8bd6b66d601f225c321` (v4.37.0-rc1) |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| This repository, run A | `a2464eab07c9933ea13b9ad053db06778fa5aef1`, published as `608cb65` |
| This repository, run B | `455e28d70a5a4cb2ebe1c940c3b9b202b51de5c9`, published as `0a808f4` |
| This repository, release candidate | tag `v1.0.0-rc1` |

Runs A and B used local commits that contained `.github/workflows/ci.yml`. Before publication
the history was rewritten to move that one file to `ci/github-actions-ci.yml` (§8). Each
published commit has the same tree as its original except for that path:
`git diff a2464ea 608cb65` and `git diff 455e28d 0a808f4` show only that rename. The original
commits are kept in the local branch `backup/rc1-with-workflow` and in the git bundle of the
release files. The tag `v1.0.0-rc1` points to the commit that records this change. That commit
also updated this record, the README and `SHA256SUMS`, and added the logs of run B.

`SHA256SUMS` at the repository root lists every tracked file except itself.

# 12. Provenance of this record

Claude (Anthropic), working in a Claude Code session for Gaël Meloux, prepared this record. It
assembled the repository, wrote the replay, comparison and control scripts, and ran every check
in §5. The external report in §6 was supplied by Gaël Meloux. The records in §7 come from earlier
sessions. No certificate, log or result has been written by hand or edited, except the
explanatory header of the external report. Every log under `evidence/local/` is the raw output
of the command named in §5.
