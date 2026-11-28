# R-141: independent adversarial audit (blind phase)

Written on 2026-11-28, before opening `5_SEALED_reviews_and_validation/`. Package: `R141-review-52b926c` (commit `52b926c`). Sources read: `1_proof/R141.md`, `1_proof/definitions/*`, `3_lean/lean/R141.lean`, the registry entry, and FRONTIER.md for context only. No `reed` instrument was used.

## Verdict

**No gap found. The proof of R-141 is valid as written,** apart from one sentence that overstates what it means (§4, item 1). That sentence is never used. Every decisive step checks out with the quantifiers in the right order. No counterexample turned up for any intermediate claim, by hand or by computer (§5).

**Calibration.** If the proof is right, it settles the girth-5 case of a problem listed as open: Kostochka–Reed, *"Does there exist a 6-chromatic triangle-free graph of maximum degree 6?"* (Open Problem Garden). Kostochka's general bound for triangle-free graphs, 2⌈(Δ+2)/3⌉, gives only 6 at Δ = 6. The argument has a natural k-slice version: girth ≥ 5 and Δ ≤ 3k imply χ ≤ 2k+1. At Δ = 3 that is Brooks's bound. For 3 | Δ it is exactly one less than Kostochka's bound. This contradicts no known lower bound. Even so, a short proof of an open case deserves an outside specialist's reading and a complete formal proof before anyone claims it. The Lean work in `lean/` was started for that reason.

## 1. Dependency chain

* R-141 cites only R-000, for the target statement. `dependances.json` has no edge touching R-141. The proof uses none of R-136 to R-140. **Self-containedness confirmed.**
* The textbook facts (a)–(f) in DEPENDENCIES.md are correct and are used correctly. Facts (b) and (c) are needed only in a weak form: a connected 2-regular finite set minus one vertex stays connected. The Lean file proves this by parity (`two_regular_erase_connected`), with no theory of cycles.
* The Lean target definitions match the standard notions. `NoFourCycle` forbids every 4-cycle subgraph: a ≠ c and b ≠ d, and adjacency gives the remaining inequalities. `deg` is the full degree, and `ColorableOn G univ 5` means 5-colourable. `ReedGirthFiveGoal` is exactly R-000, stated for `V : Type`. It now compiles in `lean/R000Basic.lean`; it had never been compiled before.

## 2. Claim-by-claim check (with quantifiers)

Notation: a state is an ordered pair (A, B) of disjoint induced bipartite slices with |A|+|B| = M (maximum) and e(A)+e(B) = m (minimum at order M). U is the residual.

| # | Claim | Verdict | Remarks |
|---|---|---|---|
| C0 | ∀ state, ∀ hole h, ∀ slice S: d_S(h) ≥ 2 | ✔ | Otherwise S+h is bipartite and the order exceeds M. |
| C1 | d_S(h)=2 ⇒ the component C of h in G[S+h] is 2-regular, every w∈C can replace h at the same (M, m), and C−h is a component of G[S] | ✔ | The induction from h is sound. For w valid, minimality of m gives d_{S+h}(w) ≤ 2, and C0 applied in the new state gives ≥ 2. A neighbour u of w is then valid because w becomes pendant in S+h−u. Formal proof: `tight_component`, `Tight.comp_erase`. |
| Rot | Rotations preserve (M, m), replace the component C−h by C−w, and are reversible | ✔ | Formal proof: `RotA.opt`, `Rot.symm`. |
| L1 | At the first use of label P its content is P, and the entering hole a_P is the unique common neighbour of the ends of P, outside S_init(P) | ✔ | Needs |P| ≥ 2. Here |C| ≥ 5. |
| L2 | The content of a used label is always C_P−z, and its next hole is z | ✔ | The ends of C_P−z are the two C_P-neighbours of z. A second common neighbour would close a C₄. Holds whatever the other moves are, in either slice. |
| L0 | A vertex of P leaves S only through a rotation of label P | ✔ | Other rotations of S act on other components, and rotations of T remove vertices of T. This is what makes (1) hold. |
| (1) | ρ(x)=τ(P) for every x∈P, and ρ(a_P)<τ(P) | ✔ | Upper bound: at the first use any x∈P may be chosen. Lower bound: by L0. a_P is a hole just before step τ(P). |
| K1 | In K, a hole that can rotate in label P lies in P | ✔ | Otherwise it is a_P and the content is P. The rotation a_P→x is legal and raises Φ by τ(P)−ρ(a_P) > 0. This uses only that K has no Φ-increasing exit, so it also holds in "terminal" components. |
| K2 | In K, a hole has at most one tight slice | ✔ | K1, plus the disjointness of the initial label sets across slices. |
| (2) | In every state of K, Δ(G[U]) ≤ 1 | ✔ | d_A+d_B ≥ 2+3, and the degree is at most 6. |
| K3 | Every move of K replaces a site of P by a site of P | ✔ | The target a_P would lower Φ. |
| K4/K5 | In every state of K, each mobile P has exactly one hole z_P∈P and content C_P−z_P. Vertices outside the mobile P never move | ✔ | True at one state and preserved by every move of K, forwards and backwards. K is connected. |
| K4b | The mobile cycles C_P are pairwise disjoint | ✔ | The case a_Q ∈ P is excluded slice by slice. |
| K7 | Within K, N_S(x) does not depend on the state where x∈P is the hole, and equals the two C_P-neighbours of x | ✔ | Only mobile Q of the same slice change S. Q has no edge to P (distinct initial components). The opposite slice deposits nothing in S. |
| K6 | Every tuple of ∏P is realised in K | ✔ | From any state the current P-hole rotates to any y∈P at constant Φ. Coordinates are set one at a time and do not interfere. |
| F | Fixed holes are isolated in every state of K | ✔ | A residual neighbour forces a tight slice (degree 6). K1 then puts the hole in a mobile P. |
| Mt | Conflict edges between consecutive pairs form a matching, and one side of each alternating component gives a stable transversal | ✔ | Each site meets at most one other mobile path, by (2) applied to a realised triple. Within one pair it meets at most one vertex (no triangle). |
| End | A stable residual at order M gives χ ≤ 5, and e(G−F)=0 answers the lexicographic objective | ✔ | Formal proof: `colorable_of_stable_residual`, `reedGirthFiveGoal_of_mainClaim`. |

Quantifier order. M and m are global. The initial state, the orbit O, ρ, τ, a_P and C_P depend only on the initial state. K is **one** component chosen after Φ is fixed. Every later "in every state of K" refers to that same K, and "mobile" is relative to that K. No representative is borrowed from another component, so there is no hidden ∀∃ swap.

## 3. Termination

O is finite: a labelled state is a triple of finite sets, and labels are determined by the bipartition, since for an initial component P the content is the component of the slice that contains P∖U. So a Φ-maximum exists. K is finite. The final repair takes at most #mobile ≤ ν steps, but it is not even needed once K6 holds.

## 4. Defects found (not decisive)

1. §1 "Tout trou peut effectuer une rotation, y compris un isolé" is false as written. A hole with d_A ≥ 3 and d_B ≥ 3 cannot rotate. The intended meaning is "every hole that has a tight slice, even one isolated in G[U]". The sentence is never used.
2. The cycle being odd and of length ≥ 5 is not used anywhere. What is used is 2-regularity, connectivity of C−w, and |P| ≥ 2. Triangle-freeness is used only in the matching step.
3. The "diagnostic à neuf cycles" section plays no part in the validity of the proof.
4. The 8 Lean lemmas of `R141.lean` are abstract interface statements, as the package says. None of their hypotheses is derived from the graph. They do not certify any step of R-000.

## 5. Computational counterexample search (independent code)

Code: `r141_check.py`, `run_suite.py`, `run_crit.py`. It uses only the standard library, plus OR-Tools CP-SAT to prove M and m. It builds the labelled orbit, ρ, τ, Φ, every Φ-maximum component and every terminal component, and checks every claim in the table, including the explicit matching construction for every choice of consecutive pairs. Instances with holes need χ > 2s, so two families were used:

* **s = 1** (one bipartite slice). R-141's arguments up to K6/K7 do not depend on the number of slices. Test set: 2,500 girth-5 graphs made of odd cycles plus random links (Δ ≤ 5), 60 random girth-5 graphs, generalised Petersen graphs, and small C₄-free graphs. **42,114 components K checked, 13,928 with mobile paths, products of up to 2,048 tuples: 0 failures.** For Δ ≤ 3 (the analogue of Δ ≤ 6), all 34,797 components contain a stable residual. A second run with a different seed (600 graphs, 9,655 components K, 2,949 non-trivial, 0 failures) recorded the ranks. They form genuine chains: τ goes up to 5, and 1,035 labels have τ ≥ 2, which means their entering hole was freed by an earlier rotation.
* **s = 2 (R-141 proper): no informative instance.** On 5-critical C₄-free subgraphs of the polarity graph ER₇ (49–50 vertices, Δ = 8), m was proved optimal only when run alone: m = 50 on `crit_4`, in 419 s. Three parallel runs hit the 30-minute limit. The optimal state has a single hole with ≥ 3 neighbours in each slice, so the orbit is trivial. A second route used girth-5 graphs with Δ ≤ 6 and "orbit-locally optimal" states: optimality is used only through properties C0 and C1 on the whole orbit, and the local search applies the proof's own improving moves. That route did not produce a non-trivial orbit either, because the local search absorbs the holes (`run_local.py`, 0 failures on 63 trivial instances). **The cross-slice mechanism (a_P initially in the other slice) was therefore not exercised by my code.** It is covered by the hand check (§2), and in Lean by `first_exposure_rank`: its orbit `ReachIn` includes arbitrary rotations of the second slice, and the entering hole may come from either slice.
* **Controls.** In non-terminal components, which the proof never uses, K1 fails regularly. On graphs with C₄, L1 fails. So the checker does catch violations when the hypotheses do not hold.
* **First-run false alarm** (own fault): K9 was tested without the degree hypothesis Δ ≤ 3s. Once the hypothesis was gated, the failures disappeared. This matches the proof, which really does use degree 6 at that point.

Finite tests check mechanisms on specific instances. They do not prove the general statement.

## 6. Comparison with the sealed counter-review (read after this verdict)

`R141-relecture.md` lists refutation attempts that match mine: the label/cycle uniqueness (it gives the square 0,4,3,5 as the failure without C₄-freeness), shorter histories through the other slice, products assembled across two different terminal components (its counter-test with 9 states and 2×4 states), and degree 2 in the residual. It reports no gap. My verdict above does not change.

## 7. Lean formalization of R-000: complete

**R-000 is proved in Lean**: `ReedR000.reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal`. See `lean/`, 5 modules, 1,908 lines, and `lean/replay.sh`. The proof has no `sorry` and no `axiom`. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Three independent checks accept it:
* the Lean 4.37.0-rc1 kernel (Mathlib 31ce06e);
* `leanchecker`, a kernel replay of the five modules, exit 0;
* the external Rust checker `nanoda` 0.4.31, on the `lean4export` export of the closure: 9,644 declarations, no errors, only those 3 axioms permitted.

The target definitions and `ReedGirthFiveGoal` are textually identical to the project's frozen files at 52b926c.

The formal proof follows R-141 step by step: cycle lemma, labels, identity (1), K1, (2), product, matching. The one change is in §4. It works at one fixed maximal state and its free holes, without the component K and its mobile labels (see `lean/BLUEPRINT.md`). This confirms the verdict of §§1–5. It also discharges the point §5 had left open: the cross-slice mechanism is now covered by the formal proof.

What remains trusted: Lean and Mathlib, the toolchain build, and the fidelity of the frozen statement to R-000 as stated in the registry (§1, which I checked by reading). The mathematical caveat stands: this is the girth-5 case of a problem listed as open (Kostochka–Reed). An outside specialist should look at it before any public claim.
