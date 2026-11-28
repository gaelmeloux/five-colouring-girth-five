# End-to-end Lean proof of R-000: complete

**`ReedR000.reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal`** is proved. Build: Lean 4.37.0-rc1 and Mathlib 31ce06e, the project's own installation. The proof is 1,908 lines in 5 modules. It contains no `sorry` and no `axiom`, and its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

```sh
./replay.sh     # compile the 5 modules, #print axioms, leanchecker, external nanoda check
```

| Check | Result |
|---|---|
| Lean elaborator and kernel, `#print axioms` | `[propext, Classical.choice, Quot.sound]` |
| `leanchecker` (kernel replay of the 5 modules) | exit 0 |
| `nanoda` 0.4.31, an external type checker in Rust, on a `lean4export` 3.1.0 export of the closure | "Checked 9644 declarations with no errors". Only the 3 axioms above are permitted, and an unpermitted axiom is a hard error. |
| Target statement | `NoTriangle`, `NoFourCycle`, `neighborsIn`, `deg`, `ColorableOn` and `ReedGirthFiveGoal` are textually identical to `originaux/LeanWebDownload.lean` (lines 9–35) and registry §8.1 at 52b926c. This was checked by a diff. |

## Modules and their R-141 counterparts

| Module | Lines | Content | R-141 |
|---|---|---|---|
| `R000Basic.lean` | 891 | Frozen target. Slices, `Opt` (M then m), the cycle lemma `tight_component`, connectivity of C−w (parity), rotations and their reversibility, uniqueness of the closing vertex (`closes_unique`, C₄), the label invariant `label_step`, the orbit `ReachIn`, ranks `rho`/`tau`, identity (1) `first_exposure_rank`, and the reduction `reedGirthFiveGoal_of_mainClaim`. | §1–3 |
| `R000Orbit.lean` | 117 | Label contents and the covering invariant `covered_reach`. | §2 |
| `R000Max.lean` | 317 | Φ, maximal states, rank-sum identity for a rotation, swap symmetry, **K1** `tight_max` (both slices), and **(2)** `residual_le_one`. | §3 |
| `R000Product.lean` | 303 | Free moves at constant Φ, preservation of the status of the other holes, and the **full product** `product`. | §4 |
| `R000Final.lean` | 280 | A partner site per free hole, disjoint paths, `stable_pairs` (copied from `lean/R141.lean`), the stable residual `mainClaim_holds`, and **`reedGirthFiveGoal`**. | §5 |

## Deviation from R-141's wording (same mathematics, simpler bookkeeping)

R-141 §4 chooses a connected component K of Φ-constant moves and its "mobile" labels. The formal proof does not need K. It fixes **one** maximal state t and its *free* holes, meaning those with a tight slice. `move_step` shows that moving a free hole within its initial path keeps the state maximal. It also keeps every other hole a hole, free on the same side, or blocked. The product is then an induction on the finite set of free holes of t. Blocked holes have no residual neighbour (degree 6). This gives R-141's fixed holes with no reference to K. Labels are not kept in the state either: their contents are read off the components of the slices (`Content`, `covered_reach`).
