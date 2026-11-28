import Mathlib

/-!
# R-000 formalization, layer 1: slices, optimal states, the cycle lemma

Independent formalization effort started during the audit of R-141.
No `sorry`, no `axiom`.

Contents
* `Bip G S`: `S` induces a bipartite subgraph.
* `sdeg G S`: sum of internal degrees (twice the number of internal edges).
* `Opt G A B`: `(A, B)` is a pair of disjoint induced bipartite slices of maximum
  total order and, at that order, of minimum total internal edge count.
* `opt_exists`: optimal pairs exist.
* `two_le_dg_of_hole`: a hole has at least two neighbours in each slice (R-141 §1).
* `tight_component`: the cycle lemma of R-141 §1, in the form actually used later:
  if a hole `h` has exactly two neighbours in `A`, every vertex `w` reachable from `h`
  inside `insert h A` can be omitted instead of `h`: the result is again optimal
  and `w` has exactly two neighbours in `insert h A`.
-/

set_option linter.unusedSectionVars false

/-! ## The frozen target (verbatim from `originaux/LeanWebDownload.lean` lines 9-35 and
registry §8.1 at commit 52b926c) -/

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

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `S`. -/
def nbr (S : Finset V) (v : V) : Finset V := S.filter (fun w => G.Adj v w)

/-- Number of neighbours of `v` inside `S`. -/
def dg (S : Finset V) (v : V) : ℕ := (nbr G S v).card

/-- `S` induces a bipartite subgraph. -/
def Bip (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

/-- Sum of internal degrees of `S` (twice its number of edges). -/
def sdeg (S : Finset V) : ℕ := ∑ v ∈ S, dg G S v

/-- Twice `e(A) + e(B)`. -/
def cost (A B : Finset V) : ℕ := sdeg G A + sdeg G B

/-- Two disjoint induced bipartite slices. -/
def Feas (A B : Finset V) : Prop := Disjoint A B ∧ Bip G A ∧ Bip G B

/-- Maximum total order, then minimum cost at that order. -/
def Opt (A B : Finset V) : Prop :=
  Feas G A B ∧ ∀ A' B', Feas G A' B' →
    A'.card + B'.card ≤ A.card + B.card ∧
      (A'.card + B'.card = A.card + B.card → cost G A B ≤ cost G A' B')

variable {G}

lemma noloop (v : V) : ¬ G.Adj v v := fun a => G.ne_of_adj a rfl

lemma mem_nbr {S : Finset V} {v w : V} : w ∈ nbr G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nbr]

lemma nbr_subset (S : Finset V) (v : V) : nbr G S v ⊆ S := filter_subset _ _

lemma not_mem_nbr_self (S : Finset V) (v : V) : v ∉ nbr G S v := by
  simp [nbr]

lemma nbr_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nbr G S v ⊆ nbr G T v := by
  intro w hw
  rw [mem_nbr] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

lemma nbr_insert_self (S : Finset V) (v : V) : nbr G (insert v S) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_insert]
  constructor
  · rintro ⟨rfl | h, a⟩
    · exact absurd a (noloop _)
    · exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨Or.inr h, a⟩

lemma nbr_erase_self (S : Finset V) (v : V) : nbr G (S.erase v) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, a⟩
    exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨⟨fun e => noloop _ (e ▸ a), h⟩, a⟩

lemma dg_insert_self (S : Finset V) (v : V) : dg G (insert v S) v = dg G S v := by
  simp [dg, nbr_insert_self]

lemma dg_erase_self (S : Finset V) (v : V) : dg G (S.erase v) v = dg G S v := by
  simp [dg, nbr_erase_self]

lemma dg_mono {S T : Finset V} (h : S ⊆ T) (v : V) : dg G S v ≤ dg G T v :=
  card_le_card (nbr_mono h v)

/-! ### Bipartite slices -/

lemma bip_mono {S T : Finset V} (hS : Bip G S) (h : T ⊆ S) : Bip G T := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨c, fun x hx y hy hxy => hc x (h hx) y (h hy) hxy⟩

/-- A vertex with at most one neighbour in a bipartite slice can be added. -/
lemma bip_insert {S : Finset V} {v : V} (hS : Bip G S) (hd : dg G S v ≤ 1) :
    Bip G (insert v S) := by
  classical
  by_cases hv : v ∈ S
  · simpa [Finset.insert_eq_of_mem hv] using hS
  obtain ⟨c, hc⟩ := hS
  have one : ∀ y ∈ nbr G S v, ∀ z ∈ nbr G S v, y = z := card_le_one.mp hd
  let b : Bool := if h : (nbr G S v).Nonempty then !(c h.choose) else false
  have key : ∀ y ∈ S, G.Adj v y → b ≠ c y := by
    intro y hy a
    have ny : y ∈ nbr G S v := mem_nbr.mpr ⟨hy, a⟩
    have ne : (nbr G S v).Nonempty := ⟨y, ny⟩
    have eq : ne.choose = y := one _ ne.choose_spec _ ny
    simp only [b, dite_cond_eq_true (eq_true ne), eq]
    cases c y <;> simp
  refine ⟨fun x => if x = v then b else c x, ?_⟩
  intro x hx y hy hxy
  have inS : ∀ z ∈ insert v S, z ≠ v → z ∈ S := fun z hz hne => (mem_insert.mp hz).resolve_left hne
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact absurd hxy (by rw [hxv, hyv]; exact noloop v)
  · simp only [if_pos hxv, if_neg hyv]
    exact key y (inS y hy hyv) (by rw [← hxv]; exact hxy)
  · simp only [if_neg hxv, if_pos hyv]
    exact (key x (inS x hx hxv) (by rw [← hyv]; exact hxy.symm)).symm
  · simp only [if_neg hxv, if_neg hyv]
    exact hc x (inS x hx hxv) y (inS y hy hyv) hxy

/-! ### Internal degree sums and the swap identity -/

lemma nbr_insert_other {S : Finset V} {v x : V} :
    nbr G (insert v S) x = if G.Adj x v then insert v (nbr G S x) else nbr G S x := by
  unfold nbr
  rw [filter_insert]

lemma dg_insert_other {S : Finset V} {v x : V} (hv : v ∉ S) :
    dg G (insert v S) x = dg G S x + if G.Adj x v then 1 else 0 := by
  unfold dg
  rw [nbr_insert_other]
  split_ifs with a
  · rw [card_insert_of_notMem (fun m => hv (nbr_subset S x m))]
  · simp

lemma filter_adj_eq_nbr (S : Finset V) (v : V) :
    S.filter (fun x => G.Adj x v) = nbr G S v := by
  unfold nbr
  exact filter_congr (fun x _ => G.adj_comm x v)

lemma sdeg_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    sdeg G (insert v S) = sdeg G S + 2 * dg G S v := by
  unfold sdeg
  rw [sum_insert hv, dg_insert_self]
  have : ∑ x ∈ S, dg G (insert v S) x = ∑ x ∈ S, dg G S x + dg G S v := by
    rw [sum_congr rfl (fun x _ => dg_insert_other (G := G) (x := x) hv), sum_add_distrib, sum_boole,
      filter_adj_eq_nbr]
    rfl
  rw [this]
  ring

lemma sdeg_erase {S : Finset V} {w : V} (hw : w ∈ S) :
    sdeg G S = sdeg G (S.erase w) + 2 * dg G S w := by
  have h := sdeg_insert (G := G) (S := S.erase w) (v := w) (notMem_erase w S)
  rw [insert_erase hw, dg_erase_self] at h
  exact h

/-- Replacing the hole `h` by `w` in a slice changes twice its edge count by
`2 d_S(h) - 2 d_{S+h}(w)`. -/
lemma swap_identity {S : Finset V} {h w : V} (hh : h ∉ S) (hw : w ∈ insert h S) :
    sdeg G ((insert h S).erase w) + 2 * dg G (insert h S) w = sdeg G S + 2 * dg G S h := by
  rw [← sdeg_erase hw, sdeg_insert hh]

/-! ### Optimal pairs -/

lemma bip_empty : Bip G (∅ : Finset V) := ⟨fun _ => false, by simp⟩

lemma Feas.symm {A B : Finset V} (h : Feas G A B) : Feas G B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma Opt.symm {A B : Finset V} (h : Opt G A B) : Opt G B A := by
  refine ⟨h.1.symm, fun A' B' hf => ?_⟩
  have := h.2 B' A' hf.symm
  refine ⟨by omega, fun e => ?_⟩
  have := this.2 (by omega)
  unfold cost at this ⊢
  omega

theorem opt_exists : ∃ A B : Finset V, Opt G A B := by
  classical
  let F : Finset (Finset V × Finset V) := univ.filter (fun p => Feas G p.1 p.2)
  have hne : F.Nonempty := ⟨(∅, ∅), by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨disjoint_empty_left _, bip_empty, bip_empty⟩⟩
  obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => p.1.card + p.2.card) hne
  let F2 := F.filter (fun q => q.1.card + q.2.card = p.1.card + p.2.card)
  have hne2 : F2.Nonempty := ⟨p, by simp [F2, hp]⟩
  obtain ⟨q, hq, hmin⟩ := F2.exists_min_image (fun q => cost G q.1 q.2) hne2
  have hqF : q ∈ F := (mem_filter.mp hq).1
  have hqc : q.1.card + q.2.card = p.1.card + p.2.card := (mem_filter.mp hq).2
  refine ⟨q.1, q.2, (mem_filter.mp hqF).2, fun A' B' hf => ?_⟩
  have hA'F : (A', B') ∈ F := by simp [F, hf]
  have le := hmax _ hA'F
  refine ⟨by simp only at le; omega, fun e => ?_⟩
  exact hmin _ (by simp only [F2, mem_filter]; exact ⟨hA'F, by simp only; omega⟩)

/-- A feasible pair with the same order and cost as an optimal pair is optimal. -/
lemma opt_of_eq {A B A' B' : Finset V} (hO : Opt G A B) (hf : Feas G A' B')
    (hc : A'.card + B'.card = A.card + B.card) (hk : cost G A' B' = cost G A B) :
    Opt G A' B' := by
  refine ⟨hf, fun A'' B'' hf'' => ?_⟩
  have := hO.2 A'' B'' hf''
  exact ⟨by omega, fun e => by have := this.2 (by omega); omega⟩

/-- Adding a hole to a slice never keeps it bipartite. -/
lemma not_bip_insert_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    ¬ Bip G (insert h A) := by
  intro hbip
  have hfeas : Feas G (insert h A) B :=
    ⟨disjoint_insert_left.mpr ⟨hB, hO.1.1⟩, hbip, hO.1.2.2⟩
  have := (hO.2 _ _ hfeas).1
  rw [card_insert_of_notMem hA] at this
  omega

/-- R-141 §1: a hole has at least two neighbours in each slice. -/
lemma two_le_dg_of_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    2 ≤ dg G A h := by
  by_contra hlt
  push_neg at hlt
  exact not_bip_insert_hole hO hA hB (bip_insert hO.1.2.1 (by omega))

/-! ### The tight component (cycle lemma of R-141 §1) -/

/-- Reachability inside `X` (every vertex after the first lies in `X`). -/
def Reach (X : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => b ∈ X ∧ G.Adj a b)

theorem tight_component {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B)
    (h2 : dg G A h = 2) {w : V} (hw : Reach (G := G) (insert h A) h w) :
    w ∈ insert h A ∧ Opt G ((insert h A).erase w) B ∧ dg G (insert h A) w = 2 := by
  induction hw with
  | refl =>
    refine ⟨mem_insert_self _ _, ?_, ?_⟩
    · rw [erase_insert hA]; exact hO
    · rw [dg_insert_self]; exact h2
  | @tail b c _ step ih =>
    obtain ⟨hbX, hOb, hdb⟩ := ih
    obtain ⟨hcX, hbc⟩ := step
    have hcb : c ≠ b := fun e => noloop b (e ▸ hbc)
    have hdisj : Disjoint ((insert h A).erase c) B :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_insert_left.mpr ⟨hB, hO.1.1⟩)
    have hbip : Bip G ((insert h A).erase c) := by
      have e1 : (insert h A).erase c = insert b (((insert h A).erase b).erase c) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxc, hx⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hxc, hxb, hx⟩
        · rintro (rfl | ⟨hxc, _, hx⟩)
          · exact ⟨fun e => hcb e.symm, mem_insert.mp hbX⟩
          · exact ⟨hxc, hx⟩
      rw [e1]
      apply bip_insert (bip_mono hOb.1.2.1 (erase_subset _ _))
      have sub : nbr G (((insert h A).erase b).erase c) b ⊆ (nbr G (insert h A) b).erase c := by
        intro x hx
        rw [mem_nbr] at hx
        rw [mem_erase, mem_nbr]
        exact ⟨(mem_erase.mp hx.1).1, (mem_erase.mp (mem_erase.mp hx.1).2).2, hx.2⟩
      have hc_in : c ∈ nbr G (insert h A) b := mem_nbr.mpr ⟨hcX, hbc⟩
      have := card_le_card sub
      rw [card_erase_of_mem hc_in] at this
      unfold dg at hdb ⊢
      omega
    have hfeas : Feas G ((insert h A).erase c) B := ⟨hdisj, hbip, hO.1.2.2⟩
    have hcard : ((insert h A).erase c).card = A.card := by
      rw [card_erase_of_mem hcX, card_insert_of_notMem hA]
      simp
    have hle := (hO.2 _ _ hfeas).2 (by rw [hcard])
    have swap := swap_identity (G := G) hA hcX
    unfold cost at hle
    have hge : 2 ≤ dg G (insert h A) c := by
      by_contra hlt
      push_neg at hlt
      apply not_bip_insert_hole hO hA hB
      rw [← insert_erase hcX]
      apply bip_insert hbip
      rw [dg_erase_self]
      omega
    refine ⟨hcX, opt_of_eq hO hfeas (by rw [hcard]) (by unfold cost; omega), by omega⟩

/-! ### Reachability inside a set -/

lemma reach_mem {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) : v ∈ X := by
  induction hr with
  | refl => exact hu
  | tail _ st _ => exact st.1

lemma reach_symm {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) :
    Reach (G := G) X v u := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    have hb : b ∈ X := reach_mem hub hu
    exact Relation.ReflTransGen.head ⟨hb, st.2.symm⟩ ih

lemma reach_trans {X : Finset V} {u v w : V} (h1 : Reach (G := G) X u v) (h2 : Reach (G := G) X v w) :
    Reach (G := G) X u w := Relation.ReflTransGen.trans h1 h2

lemma reach_mono {X Y : Finset V} (hXY : X ⊆ Y) {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) Y u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih => exact Relation.ReflTransGen.tail ih ⟨hXY st.1, st.2⟩

/-- A path inside `X` that starts in a set `D ⊆ X` closed in `X` stays in `D`. -/
lemma reach_stays {X D : Finset V} (hclosed : ∀ x ∈ D, ∀ y ∈ X, G.Adj x y → y ∈ D)
    {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ D) : v ∈ D := by
  induction hr with
  | refl => exact hu
  | tail _ st ih => exact hclosed _ ih _ st.1 st.2

open Classical in
/-- Restrict a path to the set of vertices reachable from its origin. -/
lemma reach_filter {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) (X.filter (fun z => Reach (G := G) X u z)) u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    exact Relation.ReflTransGen.tail ih ⟨mem_filter.mpr ⟨st.1, Relation.ReflTransGen.tail hub st⟩, st.2⟩

/-! ### Components -/

/-- `P` is a connected component of `G[S]`. -/
def IsComp (S P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ S ∧ (∀ x ∈ P, ∀ y ∈ S, G.Adj x y → y ∈ P) ∧
    ∀ x ∈ P, ∀ y ∈ P, Reach (G := G) P x y

/-- Two components of `G[S]` that meet are equal. -/
lemma IsComp.eq_of_mem {S P Q : Finset V} (hP : IsComp (G := G) S P) (hQ : IsComp (G := G) S Q)
    {x : V} (hxP : x ∈ P) (hxQ : x ∈ Q) : P = Q := by
  have sub : ∀ {P Q : Finset V}, IsComp (G := G) S P → IsComp (G := G) S Q → x ∈ P → x ∈ Q → P ⊆ Q := by
    intro P Q hP hQ hxP hxQ y hy
    have r := reach_mono hP.2.1 (hP.2.2.2 x hxP y hy)
    exact reach_stays hQ.2.2.1 r hxQ
  exact Subset.antisymm (sub hP hQ hxP hxQ) (sub hQ hP hxQ hxP)

/-- Twice the number of edges is even. -/
lemma sdeg_even (S : Finset V) : 2 ∣ sdeg G S := by
  induction S using Finset.induction_on with
  | empty => simp [sdeg]
  | @insert v S hv ih =>
    rw [sdeg_insert hv]
    exact dvd_add ih (dvd_mul_right 2 _)

/-- In a connected set `C` where every vertex has exactly two neighbours, deleting
one vertex leaves a connected set (parity argument; no cycle theory needed). -/
theorem two_regular_erase_connected {C : Finset V} (hreg : ∀ x ∈ C, dg G C x = 2)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Reach (G := G) C x y) {w : V} (hw : w ∈ C) :
    ∀ x ∈ C.erase w, ∀ y ∈ C.erase w, Reach (G := G) (C.erase w) x y := by
  classical
  -- the component of `x` in `C - w` contains both neighbours of `w`
  have key : ∀ x ∈ C.erase w, nbr G C w ⊆ (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) := by
    intro x hx
    set D := (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) with hD
    have hDsub : D ⊆ C.erase w := filter_subset _ _
    have hxD : x ∈ D := mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    -- neighbours in C of a vertex of D lie in D or equal w
    have hnb : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ≠ w → z ∈ D := by
      intro y hy z hz a hzw
      have hyr := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, hz⟩, Relation.ReflTransGen.tail hyr ⟨mem_erase.mpr ⟨hzw, hz⟩, a⟩⟩
    have hdy : ∀ y ∈ D, dg G C y = dg G D y + if G.Adj y w then 1 else 0 := by
      intro y hy
      have e : nbr G C y = if G.Adj y w then insert w (nbr G D y) else nbr G D y := by
        ext z
        split_ifs with a
        · rw [mem_insert, mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hnb y hy z hz b hzw, b⟩
          · rintro (rfl | ⟨hz, b⟩)
            · exact ⟨hw, a⟩
            · exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
        · rw [mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            have hzw : z ≠ w := fun e => a (e ▸ b)
            exact ⟨hnb y hy z hz b hzw, b⟩
          · rintro ⟨hz, b⟩
            exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
      unfold dg
      rw [e]
      split_ifs with a
      · rw [card_insert_of_notMem (fun m => (mem_erase.mp (hDsub (nbr_subset D y m))).1 rfl)]
      · simp
    have hsum : 2 * D.card = sdeg G D + dg G D w := by
      have h1 : ∑ y ∈ D, dg G C y = 2 * D.card := by
        rw [sum_congr rfl (fun y hy => hreg y (mem_erase.mp (hDsub hy)).2)]
        simp [mul_comm]
      have h2 : ∑ y ∈ D, dg G C y = sdeg G D + dg G D w := by
        rw [sum_congr rfl hdy, sum_add_distrib, sum_boole, filter_adj_eq_nbr]
        rfl
      omega
    have heven : 2 ∣ dg G D w := by
      have := sdeg_even (G := G) D
      omega
    have hle : dg G D w ≤ 2 := (dg_mono (hDsub.trans (erase_subset _ _)) w).trans (hreg w hw).le
    -- dg D w ≠ 0, else D is closed in C and misses w
    have hne0 : dg G D w ≠ 0 := by
      intro h0
      have hclosed : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ∈ D := by
        intro y hy z hz a
        by_cases hzw : z = w
        · subst hzw
          have : y ∈ nbr G D z := mem_nbr.mpr ⟨hy, a.symm⟩
          unfold dg at h0
          rw [card_eq_zero] at h0
          rw [h0] at this
          exact absurd this (notMem_empty _)
        · exact hnb y hy z hz a hzw
      have := reach_stays hclosed (hconn x (mem_erase.mp hx).2 w hw) hxD
      exact (mem_erase.mp (hDsub this)).1 rfl
    have h2 : dg G D w = 2 := by omega
    have hsub : nbr G D w ⊆ nbr G C w := nbr_mono (hDsub.trans (erase_subset _ _)) w
    have heq : nbr G D w = nbr G C w :=
      eq_of_subset_of_card_le hsub (by unfold dg at h2; rw [h2, ← hreg w hw]; rfl)
    rw [← heq]
    exact nbr_subset D w
  intro x hx y hy
  have hn : (nbr G C w).Nonempty := by
    rw [← card_pos]
    have := hreg w hw
    unfold dg at this
    omega
  obtain ⟨n, hn⟩ := hn
  have rx := (mem_filter.mp (key x hx hn)).2
  have ry := (mem_filter.mp (key y hy hn)).2
  exact reach_trans rx (reach_symm ry hy)

/-! ### The tight cycle `Cyc A h` and rotations -/

open Classical in
/-- Vertices reachable from the hole `h` inside `insert h A`: the cycle `C` of R-141 §1. -/
noncomputable def Cyc (A : Finset V) (h : V) : Finset V :=
  (insert h A).filter (fun w => Reach (G := G) (insert h A) h w)

lemma mem_Cyc {A : Finset V} {h w : V} :
    w ∈ Cyc (G := G) A h ↔ w ∈ insert h A ∧ Reach (G := G) (insert h A) h w := by
  classical
  unfold Cyc
  rw [mem_filter]

lemma self_mem_Cyc (A : Finset V) (h : V) : h ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨mem_insert_self _ _, Relation.ReflTransGen.refl⟩

lemma Cyc_subset (A : Finset V) (h : V) : Cyc (G := G) A h ⊆ insert h A :=
  fun _ hw => (mem_Cyc.mp hw).1

lemma Cyc_closed {A : Finset V} {h w y : V} (hw : w ∈ Cyc (G := G) A h) (hy : y ∈ insert h A)
    (a : G.Adj w y) : y ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨hy, Relation.ReflTransGen.tail (mem_Cyc.mp hw).2 ⟨hy, a⟩⟩

lemma nbr_Cyc {A : Finset V} {h w : V} (hw : w ∈ Cyc (G := G) A h) :
    nbr G (Cyc (G := G) A h) w = nbr G (insert h A) w := by
  apply Subset.antisymm (nbr_mono (Cyc_subset A h) w)
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨Cyc_closed hw hy.1 hy.2, hy.2⟩

lemma Cyc_conn (A : Finset V) (h : V) :
    ∀ x ∈ Cyc (G := G) A h, ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) x y := by
  classical
  have fromh : ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) h y := by
    intro y hy
    have := reach_filter (mem_Cyc.mp hy).2
    unfold Cyc
    convert this using 2
  intro x hx y hy
  exact reach_trans (reach_symm (fromh x hx) (self_mem_Cyc A h)) (fromh y hy)

section tight

variable {A B : Finset V} {h : V}

/-- Standing hypotheses: `(A,B)` optimal, `h` a hole with exactly two neighbours in `A`. -/
structure Tight (A B : Finset V) (h : V) : Prop where
  opt : Opt G A B
  notA : h ∉ A
  notB : h ∉ B
  two : dg G A h = 2

lemma Tight.reg (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    dg G (Cyc (G := G) A h) w = 2 := by
  unfold dg
  rw [nbr_Cyc hw]
  exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2

lemma Tight.opt_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Opt G ((insert h A).erase w) B :=
  (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.1

/-- R-141 §1: after omitting `w`, the rest of the cycle is a whole component of the slice. -/
lemma Tight.comp_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    IsComp (G := G) ((insert h A).erase w) ((Cyc (G := G) A h).erase w) := by
  refine ⟨?_, erase_subset_erase _ (Cyc_subset A h), ?_, ?_⟩
  · have := t.reg hw
    unfold dg at this
    obtain ⟨y, hy⟩ : (nbr G (Cyc (G := G) A h) w).Nonempty := by rw [← card_pos]; omega
    rw [mem_nbr] at hy
    exact ⟨y, mem_erase.mpr ⟨fun e => noloop w (e ▸ hy.2), hy.1⟩⟩
  · intro x hx y hy a
    rw [mem_erase] at hx hy ⊢
    exact ⟨hy.1, Cyc_closed hx.2 hy.2 a⟩
  · exact two_regular_erase_connected (fun x hx => t.reg hx) (Cyc_conn A h) hw

/-- The reverse rotation: `w` is a tight hole of the new state with the same cycle. -/
lemma Tight.reverse (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Tight (G := G) ((insert h A).erase w) B w ∧
      insert w ((insert h A).erase w) = insert h A ∧
      Cyc (G := G) ((insert h A).erase w) w = Cyc (G := G) A h := by
  have hwX := Cyc_subset A h hw
  have hX : insert w ((insert h A).erase w) = insert h A := insert_erase hwX
  have hwB : w ∉ B := fun m =>
    (disjoint_left.mp (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩)) hwX m
  refine ⟨⟨t.opt_erase hw, notMem_erase w _, hwB, ?_⟩, hX, ?_⟩
  · rw [dg_erase_self]
    exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2
  · ext z
    rw [mem_Cyc, mem_Cyc, hX]
    have hwh : Reach (G := G) (insert h A) h w := (mem_Cyc.mp hw).2
    constructor
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans hwh r⟩
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans (reach_symm hwh (mem_insert_self _ _)) r⟩

end tight

/-- A rotation in the first slice: the hole `h` is tight there and is replaced by
any other vertex `w` of its cycle. -/
def RotA (A B A' : Finset V) : Prop :=
  ∃ h, Tight (G := G) A B h ∧ ∃ w ∈ Cyc (G := G) A h, w ≠ h ∧ A' = (insert h A).erase w

/-- A rotation in either slice. -/
def Rot (s t : Finset V × Finset V) : Prop :=
  (RotA (G := G) s.1 s.2 t.1 ∧ t.2 = s.2) ∨ (RotA (G := G) s.2 s.1 t.2 ∧ t.1 = s.1)

lemma Tight.symm_slice {A B : Finset V} {h : V} (hO : Opt G A B) (hA : h ∉ A) (hB : h ∉ B)
    (h2 : dg G B h = 2) : Tight (G := G) B A h := ⟨hO.symm, hB, hA, h2⟩

lemma RotA.opt {A B A' : Finset V} (r : RotA (G := G) A B A') : Opt G A' B := by
  obtain ⟨h, t, w, hw, _, rfl⟩ := r
  exact t.opt_erase hw

lemma RotA.reverse {A B A' : Finset V} (r : RotA (G := G) A B A') : RotA (G := G) A' B A := by
  obtain ⟨h, t, w, hw, hwh, rfl⟩ := r
  obtain ⟨t', hX, hC⟩ := t.reverse hw
  refine ⟨w, t', h, ?_, fun e => hwh e.symm, ?_⟩
  · rw [hC]; exact self_mem_Cyc A h
  · rw [hX, erase_insert t.notA]

lemma Rot.opt {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Opt G t.1 t.2 := by
  rcases r with ⟨r, e⟩ | ⟨r, e⟩
  · rw [e]; exact r.opt
  · rw [e]; exact r.opt.symm

lemma Rot.symm {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Rot (G := G) t s := by
  rcases r with ⟨r, e⟩ | ⟨r, e⟩
  · exact Or.inl ⟨by rw [e]; exact r.reverse, e.symm⟩
  · exact Or.inr ⟨by rw [e]; exact r.reverse, e.symm⟩

/-! ### One physical cycle per label (R-141 §2) -/

/-- `h` closes `X` into a set where every vertex has exactly two neighbours. -/
def Closes (X : Finset V) (h : V) : Prop :=
  h ∉ X ∧ ∀ x ∈ insert h X, dg G (insert h X) x = 2

/-- Square-freeness in the form used by R-141. -/
def SquareFree : Prop :=
  ∀ {p q a b : V}, p ≠ q → G.Adj a p → G.Adj a q → G.Adj b p → G.Adj b q → a = b

/-- R-141 §2: the vertex closing a set is unique (two of them would close a 4-cycle). -/
lemma closes_unique (sq : SquareFree (G := G)) {X : Finset V} {h₁ h₂ : V}
    (c₁ : Closes (G := G) X h₁) (c₂ : Closes (G := G) X h₂) : h₁ = h₂ := by
  have same : ∀ x ∈ X, (G.Adj x h₁ ↔ G.Adj x h₂) := by
    intro x hx
    have e₁ := c₁.2 x (mem_insert_of_mem hx)
    have e₂ := c₂.2 x (mem_insert_of_mem hx)
    rw [dg_insert_other c₁.1] at e₁
    rw [dg_insert_other c₂.1] at e₂
    constructor
    · intro a
      by_contra b
      rw [if_pos a] at e₁
      rw [if_neg b] at e₂
      omega
    · intro a
      by_contra b
      rw [if_pos a] at e₂
      rw [if_neg b] at e₁
      omega
  have two : (nbr G X h₁).card = 2 := by
    have := c₁.2 h₁ (mem_insert_self _ _)
    unfold dg at this
    rwa [nbr_insert_self] at this
  obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp two
  have hp : p ∈ nbr G X h₁ := by rw [hpq_eq]; simp
  have hq : q ∈ nbr G X h₁ := by rw [hpq_eq]; simp
  rw [mem_nbr] at hp hq
  exact sq hpq hp.2 hq.2 ((same p hp.1).mp hp.2.symm).symm ((same q hq.1).mp hq.2.symm).symm

lemma Tight.closes {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    Closes (G := G) ((Cyc (G := G) A h).erase h) h := by
  refine ⟨notMem_erase _ _, ?_⟩
  rw [insert_erase (self_mem_Cyc A h)]
  exact fun x hx => t.reg hx

lemma Tight.comp_hole {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    IsComp (G := G) A ((Cyc (G := G) A h).erase h) := by
  have := t.comp_erase (self_mem_Cyc A h)
  rwa [erase_insert t.notA] at this

/-- A component of `A` that the rotation does not touch is still a component afterwards. -/
lemma IsComp.untouched {A B X : Finset V} {h w : V} (t : Tight (G := G) A B h)
    (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) (hX : IsComp (G := G) A X)
    (hdisj : Disjoint X ((Cyc (G := G) A h).erase h)) :
    IsComp (G := G) ((insert h A).erase w) X := by
  have hwX : w ∉ X := fun m => disjoint_left.mp hdisj m (mem_erase.mpr ⟨hwh, hw⟩)
  refine ⟨hX.1, fun x hx => mem_erase.mpr ⟨fun e => hwX (e ▸ hx), mem_insert_of_mem (hX.2.1 hx)⟩,
    ?_, hX.2.2.2⟩
  intro x hx y hy a
  rcases mem_insert.mp (mem_erase.mp hy).2 with rfl | hyA
  · -- `x` would be a neighbour of the hole, hence on its cycle
    have hxC : x ∈ Cyc (G := G) A y :=
      Cyc_closed (self_mem_Cyc A y) (mem_insert_of_mem (hX.2.1 hx)) a.symm
    have hxy : x ≠ y := fun e => t.notA (by rw [← e]; exact hX.2.1 hx)
    exact absurd (mem_erase.mpr ⟨hxy, hxC⟩) (disjoint_left.mp hdisj hx)
  · exact hX.2.2.1 x hx y hyA a

/-- R-141 §2, the invariant of a used label: its content is always `R - z` for one fixed
2-regular set `R`, whatever rotations happen elsewhere. One rotation step. -/
theorem label_step (sq : SquareFree (G := G)) {A B R : Finset V} {z h w : V}
    (hR : ∀ x ∈ R, dg G R x = 2) (hzR : z ∈ R) (hzA : z ∉ A)
    (hc : IsComp (G := G) A (R.erase z))
    (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) :
    ∃ z' ∈ R, z' ∉ (insert h A).erase w ∧ IsComp (G := G) ((insert h A).erase w) (R.erase z') ∧
      (((Cyc (G := G) A h).erase h = R.erase z) → h = z ∧ Cyc (G := G) A h = R ∧ z' = w) ∧
      (((Cyc (G := G) A h).erase h ≠ R.erase z) → z' = z) := by
  by_cases heq : (Cyc (G := G) A h).erase h = R.erase z
  · have cz : Closes (G := G) (R.erase z) z := by
      refine ⟨notMem_erase _ _, ?_⟩
      rw [insert_erase hzR]
      exact hR
    have ch : Closes (G := G) (R.erase z) h := heq ▸ t.closes
    have hz : h = z := closes_unique sq ch cz
    have hC : Cyc (G := G) A h = R := by
      rw [← insert_erase (self_mem_Cyc A h), heq, hz, insert_erase hzR]
    refine ⟨w, hC ▸ hw, notMem_erase _ _, ?_, fun _ => ⟨hz, hC, rfl⟩, fun h' => absurd heq h'⟩
    have := t.comp_erase hw
    rwa [hC] at this
  · have hdisj : Disjoint (R.erase z) ((Cyc (G := G) A h).erase h) := by
      rw [disjoint_left]
      intro x hx hx'
      exact heq (IsComp.eq_of_mem t.comp_hole hc hx' hx)
    refine ⟨z, hzR, ?_, IsComp.untouched t hw hwh hc hdisj, fun h' => absurd h' heq, fun _ => rfl⟩
    intro m
    rcases mem_insert.mp (mem_erase.mp m).2 with e | e
    · -- z = h: then the neighbours of z in R - z are neighbours of the hole, on its cycle
      have two := hR z hzR
      unfold dg at two
      obtain ⟨y, hy⟩ : (nbr G R z).Nonempty := by rw [← card_pos]; omega
      rw [mem_nbr] at hy
      have hyz : y ≠ z := fun e' => noloop z (e' ▸ hy.2)
      have hyX : y ∈ R.erase z := mem_erase.mpr ⟨hyz, hy.1⟩
      have hyA : y ∈ A := hc.2.1 hyX
      have hyC : y ∈ Cyc (G := G) A h :=
        Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem hyA) (e ▸ hy.2)
      have hyh : y ≠ h := fun e' => t.notA (by rw [← e']; exact hyA)
      exact disjoint_left.mp hdisj hyX (mem_erase.mpr ⟨hyh, hyC⟩)
    · exact hzA e

/-! ### Orbit, first exposure and identity (1) of R-141 §3 -/

section orbit

variable (s0 : Finset V × Finset V)

/-- `t` is reachable from `s0` in exactly `n` rotations. -/
def ReachIn : ℕ → Finset V × Finset V → Prop
  | 0, t => t = s0
  | n + 1, t => ∃ u, ReachIn n u ∧ Rot (G := G) u t

/-- `v` is a hole of the state `t`. -/
def Hole (t : Finset V × Finset V) (v : V) : Prop := v ∉ t.1 ∧ v ∉ t.2

/-- At some state reachable in `n` steps, a tight hole of the first slice has a cycle
meeting `P`: the rotation from that state uses the label `P`. -/
def TouchA (P : Finset V) (n : ℕ) : Prop :=
  ∃ t h, ReachIn (G := G) s0 n t ∧ Tight (G := G) t.1 t.2 h ∧
    ((Cyc (G := G) t.1 h).erase h ∩ P).Nonempty

variable {s0}

lemma ReachIn.opt (h0 : Opt G s0.1 s0.2) : ∀ {n t}, ReachIn (G := G) s0 n t → Opt G t.1 t.2
  | 0, t, h => by rw [show t = s0 from h]; exact h0
  | n + 1, t, ⟨_, hu, r⟩ => r.opt

/-- L0: until the label `P` is used, `P` stays a component of the first slice. -/
lemma untouched_comp {P : Finset V} (hP : IsComp (G := G) s0.1 P) :
    ∀ n, (∀ k < n, ¬ TouchA (G := G) s0 P k) → ∀ t, ReachIn (G := G) s0 n t →
      IsComp (G := G) t.1 P
  | 0, _, t, h => by rw [show t = s0 from h]; exact hP
  | n + 1, hk, t, ⟨u, hu, r⟩ => by
    have ihu := untouched_comp hP n (fun k hk' => hk k (Nat.lt_succ_of_lt hk')) u hu
    rcases r with ⟨⟨h, ht, w, hw, hwh, e⟩, _⟩ | ⟨_, e⟩
    · rw [e]
      apply IsComp.untouched ht hw hwh ihu
      rw [disjoint_left]
      intro x hxP hxC
      exact hk n (Nat.lt_succ_self n) ⟨u, h, hu, ht, ⟨x, mem_inter.mpr ⟨hxC, hxP⟩⟩⟩
    · rw [e]; exact ihu

open Classical in
/-- First-exposure time of the label `P` (R-141's τ(P)). -/
noncomputable def tau (P : Finset V) : ℕ :=
  if hT : ∃ n, TouchA (G := G) s0 P n then Nat.find hT + 1 else 0

open Classical in
/-- Rank of a vertex: least number of rotations after which it is a hole (R-141's ρ). -/
noncomputable def rho (v : V) : ℕ :=
  if hv : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v then Nat.find hv else 0

/-- Identity (1) of R-141: all sites of a used label have rank τ(P), and the entering
hole, which closes `P`, has a strictly smaller rank. -/
theorem first_exposure_rank (h0 : Opt G s0.1 s0.2) {P : Finset V}
    (hP : IsComp (G := G) s0.1 P) (hT : ∃ n, TouchA (G := G) s0 P n) :
    ∃ a, Closes (G := G) P a ∧ rho (G := G) (s0 := s0) a < tau (G := G) (s0 := s0) P ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = tau (G := G) (s0 := s0) P := by
  classical
  have htau : tau (G := G) (s0 := s0) P = Nat.find hT + 1 := by
    unfold tau; rw [dif_pos hT]
  set n0 := Nat.find hT with hn0
  obtain ⟨t, h, hreach, ht, ⟨y, hy⟩⟩ := Nat.find_spec hT
  have before : ∀ k < n0, ¬ TouchA (G := G) s0 P k := fun k hk => Nat.find_min hT hk
  have hcomp := untouched_comp hP n0 before t hreach
  have heq : (Cyc (G := G) t.1 h).erase h = P :=
    IsComp.eq_of_mem ht.comp_hole hcomp (mem_inter.mp hy).1 (mem_inter.mp hy).2
  -- every site of `P` can be the hole after `n0 + 1` steps
  have reach_x : ∀ x ∈ P, ReachIn (G := G) s0 (n0 + 1) ((insert h t.1).erase x, t.2) ∧
      Hole ((insert h t.1).erase x, t.2) x := by
    intro x hx
    have hxC : x ∈ Cyc (G := G) t.1 h := (mem_erase.mp (heq ▸ hx : x ∈ (Cyc (G := G) t.1 h).erase h)).2
    have hxh : x ≠ h := (mem_erase.mp (heq ▸ hx : x ∈ (Cyc (G := G) t.1 h).erase h)).1
    refine ⟨⟨t, hreach, Or.inl ⟨⟨h, ht, x, hxC, hxh, rfl⟩, rfl⟩⟩, notMem_erase _ _, ?_⟩
    have hxA : x ∈ t.1 := hcomp.2.1 hx
    exact fun m => disjoint_left.mp (ReachIn.opt h0 hreach).1.1 hxA m
  -- no site of `P` is a hole before step `n0 + 1`
  have late : ∀ x ∈ P, ∀ n t', ReachIn (G := G) s0 n t' → Hole t' x → n0 + 1 ≤ n := by
    intro x hx n t' hr hh
    by_contra hlt
    push_neg at hlt
    have c := untouched_comp hP n (fun k hk => before k (by omega)) t' hr
    exact hh.1 (c.2.1 hx)
  refine ⟨h, heq ▸ ht.closes, ?_, ?_⟩
  · have hex : ∃ n, ∃ t', ReachIn (G := G) s0 n t' ∧ Hole t' h :=
      ⟨n0, t, hreach, ht.notA, ht.notB⟩
    unfold rho
    rw [dif_pos hex, htau]
    have := Nat.find_min' hex ⟨t, hreach, ht.notA, ht.notB⟩
    omega
  · intro x hx
    have hex : ∃ n, ∃ t', ReachIn (G := G) s0 n t' ∧ Hole t' x :=
      ⟨n0 + 1, _, (reach_x x hx).1, (reach_x x hx).2⟩
    unfold rho
    rw [dif_pos hex, htau]
    have le1 := Nat.find_min' hex ⟨_, (reach_x x hx).1, (reach_x x hx).2⟩
    obtain ⟨t', hr', hh'⟩ := Nat.find_spec hex
    have le2 := late x hx _ t' hr' hh'
    omega

end orbit

/-! ## Assembly: a stable residual gives five colours; reduction of R-000 -/

/-- Two slices and a stable residual give a proper 5-colouring. -/
theorem colorable_of_stable_residual {A B : Finset V} (hf : Feas G A B)
    (hU : ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨hd, ⟨cA, hA⟩, ⟨cB, hB⟩⟩ := hf
  refine ⟨fun v => if v ∈ A then (if cA v then 0 else 1)
    else if v ∈ B then (if cB v then 2 else 3) else 4, ?_⟩
  intro x _ y _ a
  by_cases xA : x ∈ A <;> by_cases yA : y ∈ A
  · have := hA x xA y yA a
    simp only [if_pos xA, if_pos yA]
    cases hx : cA x <;> cases hy : cA y <;> simp_all
  · have yB' : True := trivial
    simp only [if_pos xA, if_neg yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_pos yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_neg yA]
    by_cases xB : x ∈ B <;> by_cases yB : y ∈ B
    · have := hB x xB y yB a
      simp only [if_pos xB, if_pos yB]
      cases hx : cB x <;> cases hy : cB y <;> simp_all
    · simp only [if_pos xB, if_neg yB]; split_ifs <;> simp
    · simp only [if_neg xB, if_pos yB]; split_ifs <;> simp
    · exact absurd a (hU x y xA xB yA yB)

/-- `NoFourCycle` as uniqueness of common neighbours. -/
lemma square_of_noFourCycle (hG : ReedResearch.NoFourCycle G) {p q a b : V} (hpq : p ≠ q)
    (ap : G.Adj a p) (aq : G.Adj a q) (bp : G.Adj b p) (bq : G.Adj b q) : a = b := by
  by_contra hab
  exact hG a p b q hab hpq ap bp.symm bq aq.symm

lemma dg_le_deg (S : Finset V) (v : V) : dg G S v ≤ ReedResearch.deg G v := by
  classical
  unfold dg ReedResearch.deg ReedResearch.neighborsIn
  apply card_le_card
  intro w hw
  rw [mem_nbr] at hw
  simp [hw.2]

end ReedR000

namespace ReedR000

/-- The combinatorial statement that R-141 proves (still to be formalized):
some optimal pair of slices leaves a stable residual. -/
def MainClaim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ReedResearch.NoTriangle G → ReedResearch.NoFourCycle G → (∀ v : V, ReedResearch.deg G v ≤ 6) →
      ∃ A B : Finset V, Opt G A B ∧ ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y

/-- R-000 follows from `MainClaim` (end-to-end chain, hypothesis explicit, no axiom). -/
theorem reedGirthFiveGoal_of_mainClaim (h : MainClaim) : ReedResearch.ReedGirthFiveGoal := by
  intro V _ _ G tri sq deg
  classical
  obtain ⟨A, B, hO, hU⟩ := h V G tri sq deg
  exact colorable_of_stable_residual hO.1 hU

end ReedR000
