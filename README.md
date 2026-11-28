# five-colouring-girth-five

Every finite simple graph with no triangle, no four-cycle and maximum degree at most six is
5-colourable. This repository contains the manuscript of that result, a complete Lean 4 /
Mathlib proof, a challenge for Lake's `comparator` (`lake comparator`) for its statement, and the evidence that the proof was checked.

> **Status: release candidate `v1.0.0-rc1`, private.** The manuscript is a draft circulated
> for expert assessment, not for citation. Its mathematics, its Lean formalization and its
> text were produced by AI systems (see the manuscript's statement on contributions and use of
> AI). The formal proof has been kernel-checked. The exposition has not been peer reviewed.

## The theorem

```lean
def ReedGirthFiveGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    NoTriangle G → NoFourCycle G → (∀ v : V, deg G v ≤ 6) →
      ColorableOn G Finset.univ 5

theorem ReedR000.reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal
```

`NoTriangle`, `NoFourCycle`, `neighborsIn`, `deg`, `ColorableOn` and `ReedGirthFiveGoal` are
the six frozen definitions in [`Challenge.lean`](Challenge.lean). The proof depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Verification summary

| Check | Where it ran | Result |
|---|---|---|
| `lake build` (Lean v4.37.0-rc1, Mathlib `31ce06e`) | local, fresh clone | success; `sorry` only in `Challenge.lean` |
| `#print axioms` (five modules, Solution, R142) | local | `[propext, Classical.choice, Quot.sound]` |
| Lake `compare_statements` / `check_axioms` on the exports | local, without sandbox | success |
| Lean default, Lean paranoid, lean4lean, nanoda, con-leche, con-ron | local, without sandbox | all six accept |
| Negative controls (altered statement, `sorry`, tampered proof term) | local | all rejected |
| `lake comparator --paranoid`, sandboxed | Comparator Live (external, reported) | all six kernels report success |
| `lake comparator --paranoid`, sandboxed with bubblewrap | GitHub Actions (`comparator` job) | not run: the workflow is stored inactive in `ci/` (see CERTIFICATION.md §8) |

[`certification/CERTIFICATION.md`](certification/CERTIFICATION.md) ([PDF](certification/CERTIFICATION.pdf))
states the exact scope and limitations. It separates the results reproduced here from those
reported externally.

## Layout

| Path | Content |
|---|---|
| `Challenge.lean` | Comparator challenge: the frozen definitions and the theorem with `sorry` |
| `Solution.lean` | Comparator solution, byte-identical to `Playground/R000_Playground.lean` |
| `Playground/R000_Playground.lean` | Standalone single file (`import Mathlib` only), for the Lean web editor or Comparator Live |
| `Formalization/` | The development as five modules: `R000Basic` → `R000Orbit` → `R000Max` → `R000Product` → `R000Final`, plus `BLUEPRINT.md` |
| `manuscript/` | `manuscript.tex`, `references.bib`, `manuscript.pdf`, `CORRESPONDENCE.md` (proof ↔ declarations), `LITERATURE.md` |
| `manuscript/supplementary/R142.lean` | The single-file development cited by the manuscript (SHA-256 `2bedcade…`). Same code as the Playground; only comments differ |
| `reference/` | The original frozen target (`LeanWebDownload.lean`) and the registry extract §8.1 |
| `certification/` | `CERTIFICATION.md/.tex/.pdf` and `evidence/` (`local/` reproduced here, `external/` reported, `historical/` earlier runs) |
| `scripts/` | `replay.sh`, `negative-controls.sh`, `comparator.sh`, `check_sources.py`, `crosscheck_external.py`, `CompareLocal.lean` |
| `ci/github-actions-ci.yml` | GitHub Actions workflow (checksums, replay, sandboxed `lake comparator --paranoid`, PDFs). Stored inactive; copy it to `.github/workflows/` to enable it |
| `comparator.json` | Comparator configuration (theorem `ReedR000.reedGirthFiveGoal`, the three standard axioms) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned dependencies: Lean v4.37.0-rc1, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its eight locked dependencies |
| `SHA256SUMS` | Checksums of every tracked file except itself |

## Reproduce

Requirements: [elan](https://github.com/leanprover/elan), git, Python ≥ 3.9 (standard library
only), about 8 GB of disk and network access for the first fetch.

```bash
git clone <this repository> five-colouring-girth-five && cd five-colouring-girth-five
sha256sum -c SHA256SUMS            # macOS: shasum -a 256 -c SHA256SUMS
lake exe cache get                 # fetches Mathlib 31ce06e and its prebuilt .olean cache
scripts/replay.sh out              # build, axioms, export, compare, six kernels (~5 min)
scripts/negative-controls.sh out   # each control must be rejected
```

On Linux with [bubblewrap](https://github.com/containers/bubblewrap), the sandboxed Comparator
run is:

```bash
scripts/comparator.sh out/comparator-report.json   # lake comparator --paranoid --json
```

Run it in a clone where nothing has been built yet (only `lake exe cache get`). On macOS
`lake comparator` refuses to start because bubblewrap needs Linux namespaces. There,
`scripts/replay.sh` runs the same comparison code and the same six kernel command lines
without the sandbox.

The manuscript builds with Tectonic 0.17.0:

```bash
cd manuscript && tectonic --bundle https://relay.fullyjustified.net/default_bundle_v33.tar manuscript.tex
```

## Licence

Lean sources and scripts: Apache License 2.0 ([`LICENSE`](LICENSE)). Manuscript, certification
documents and other prose: Creative Commons Attribution 4.0 International
([`LICENSE-CC-BY-4.0.txt`](LICENSE-CC-BY-4.0.txt)). Citation metadata: [`CITATION.cff`](CITATION.cff).

## Provenance

The statement was frozen in the Reed research repository (commit
`52b926ca24ffec9eb2cdbf0ac9c337755d5a3d0e`, `originaux/LeanWebDownload.lean` and registry
§8.1) before the proof was written. This repository is a standalone extract. The research
repository itself was not modified.
