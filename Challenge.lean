import Mathlib

/-!
# R-000: Comparator challenge

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (31ce06eaadf4a200c0e1407c5f10953cf606b8f8).

The `ReedResearch` block is a verbatim copy of the frozen target:
`verification/originaux/LeanWebDownload.lean`, lines 5–34, and registry §8.1
(`ReedGirthFiveGoal`) at commit 52b926c. `VertexCritical5` and the
`set_option` are omitted because the goal does not use them.
The block is identical to lines 30–66 of `R000_Playground.lean`.
-/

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

namespace ReedR000

/-- **R-000**: every finite simple graph with no triangle, no 4-cycle and maximum degree
at most six is 5-colourable. The frozen target statement of the registry (§8.1). -/
theorem reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal := by
  sorry

end ReedR000
