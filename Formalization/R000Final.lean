import R000Product

/-!
# R-000 formalization, layer 5: two consecutive sites per path, stable residual, R-000

* `stable_pairs`: copied verbatim from the project's `lean/R141.lean` (commit 52b926c),
  `ReedVerification.RotationRank.stable_pairs`. It is proved there via Hall's theorem.
  Here its hypotheses are derived from the graph.
* `mainClaim_holds`: R-141's conclusion, a maximal state with a stable residual.
* `reedGirthFiveGoal`: **R-000**.
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

/-- Verbatim copy of `ReedVerification.RotationRank.stable_pairs` (lean/R141.lean). -/
theorem stable_pairs {I : Type*} [Fintype I] (G : SimpleGraph (I × Bool))
    (triangle : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (pair : ∀ i, G.Adj (i,false) (i,true))
    (tuples : ∀ (f : I → Bool) i j k, G.Adj (i,f i) (j,f j) →
      G.Adj (i,f i) (k,f k) → j = k) :
    ∃ f : I → Bool, ∀ i j, ¬ G.Adj (i,f i) (j,f j) := by
  classical
  let E (x y : I × Bool) := x.1 ≠ y.1 ∧ G.Adj x y
  have sym {x y} (e : E x y) : E y x := ⟨e.1.symm, e.2.symm⟩
  have unique {x y z} (ey : E x y) (ez : E x z) : y = z := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    obtain ⟨k,c⟩ := z
    obtain ⟨ij, eb⟩ := ey
    obtain ⟨ik, ec⟩ := ez
    change i ≠ j at ij
    change i ≠ k at ik
    by_cases jk : j = k
    · subst k
      cases b <;> cases c
      · rfl
      · exact False.elim (triangle eb (pair j) ec)
      · exact False.elim (triangle ec (pair j) eb)
      · rfl
    · let f (l : I) := if l = i then a else if l = j then b else c
      exact False.elim (jk (tuples f i j k (by simpa [f, ij.symm] using eb)
        (by simpa [f, ik.symm, Ne.symm jk] using ec)))
  let tag (x : I × Bool) : Finset (I × Bool) := insert x (Finset.univ.filter (E x))
  have member (x y) : y ∈ tag x ↔ y = x ∨ E x y := by simp [tag]
  have sameTag {x y} (e : E x y) : tag x = tag y := by
    ext z
    rw [member, member]
    constructor
    · rintro (rfl | ez)
      · exact Or.inr (sym e)
      · exact Or.inl (unique ez e)
    · rintro (rfl | ez)
      · exact Or.inr e
      · exact Or.inl (unique ez (sym e))
  have small (x) : (tag x).card ≤ 2 := by
    have one : (Finset.univ.filter (E x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro y hy z hz
      exact unique (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    exact (Finset.card_insert_le _ _).trans (by omega)
  let tags (i : I) : Finset (Finset (I × Bool)) := {tag (i,false), tag (i,true)}
  have distinct (i : I) : tag (i,false) ≠ tag (i,true) := by
    intro eq
    have h := (member (i,false) (i,false)).2 (Or.inl rfl)
    rw [eq, member] at h
    rcases h with diff | edge
    · cases diff
    · exact edge.1 rfl
  have covers (i : I) {t} (h : t ∈ tags i) : ∃ b, tag (i,b) = t := by
    rcases Finset.mem_insert.mp h with eq | eq
    · exact ⟨false, eq.symm⟩
    · exact ⟨true, (Finset.mem_singleton.mp eq).symm⟩
  have hall (s : Finset I) : s.card ≤ (s.biUnion tags).card := by
    let union := s.biUnion tags
    let R (i : I) (t : Finset (I × Bool)) := t ∈ tags i
    have left (i) (hi : i ∈ s) : 2 ≤ (union.bipartiteAbove R i).card := by
      have sub : tags i ⊆ union.bipartiteAbove R i := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, ht⟩, ht⟩
      simpa [tags, distinct i] using Finset.card_le_card sub
    have right (t) (ht : t ∈ union) : (s.bipartiteBelow R t).card ≤ 2 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨b, rfl⟩ := covers j hj
      have sub : s.bipartiteBelow R (tag (j,b)) ⊆ (tag (j,b)).image Prod.fst := by
        intro i hi
        obtain ⟨a, eq⟩ := covers i (Finset.mem_filter.mp hi).2
        apply Finset.mem_image.mpr
        exact ⟨(i,a), eq ▸ ((member _ _).mpr (Or.inl rfl)), rfl⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (small _))
    have := Finset.card_mul_le_card_mul R left right
    change s.card ≤ union.card
    omega
  obtain ⟨pick, inj, hp⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tags).mp hall
  choose f hf using fun i => covers i (hp i)
  refine ⟨f, fun i j adj => ?_⟩
  have ne : i ≠ j := by rintro rfl; exact adj.ne rfl
  exact ne (inj ((hf i).symm.trans ((sameTag ⟨ne, adj⟩).trans (hf j))))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma reach_first_step {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (huv : u ≠ v) :
    ∃ y ∈ X, G.Adj u y := by
  rcases Relation.ReflTransGen.cases_head hr with e | ⟨c, hc, -⟩
  · exact absurd e huv
  · exact ⟨c, hc.1, hc.2⟩

section

variable (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} (h0 : Opt G s0.1 s0.2)
include sq h0

lemma self_mem_path {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : z ∈ path (G := G) s0 z := by
  rcases hz with h1 | h2
  · obtain ⟨hs, hpe, -⟩ := path_spec₁ sq h0 hmax h1
    rw [hpe]; exact self_mem_compOf hs
  · obtain ⟨hs, hpe, -⟩ := path_spec₂ sq h0 hmax h2
    rw [hpe]; exact self_mem_compOf hs

/-- Every free hole has a neighbour on its own path: the pair of consecutive sites. -/
lemma partner_exists {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : ∃ y ∈ path (G := G) s0 z, G.Adj z y := by
  rcases hz with h1 | h2
  · obtain ⟨P, hP, hzP, -, -, a, ha⟩ := tight_max_full sq h0 hmax h1
    obtain ⟨hs, hpe, -⟩ := path_spec₁ sq h0 hmax h1
    have e : compOf (G := G) s0.1 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩
  · obtain ⟨P, hP, hzP, a, ha⟩ := tight_max₂_full sq h0 hmax h2
    obtain ⟨hs, hpe, -⟩ := path_spec₂ sq h0 hmax h2
    have e : compOf (G := G) s0.2 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩

/-- Paths of distinct free holes are disjoint. -/
lemma paths_disjoint {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Hole t y) (fy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y)
    (hz : Hole t z) (fz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) (hyz : y ≠ z) :
    Disjoint (path (G := G) s0 y) (path (G := G) s0 z) := by
  rw [disjoint_left]
  intro w wy wz
  rcases fy with y1 | y2 <;> rcases fz with z1 | z2
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁ sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₁ sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.1 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₁ sq h0 hmax y1 hz this).symm
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁ sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₂ sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsy).2.1 wy) ((compOf_isComp hsz).2.1 wz)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂ sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₁ sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsz).2.1 wz) ((compOf_isComp hsy).2.1 wy)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂ sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₂ sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.2 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₂ sq h0 hmax y2 hz this).symm

end

/-- **R-141's conclusion** (formal): some optimal pair of slices leaves a stable residual. -/
theorem mainClaim_holds : MainClaim := by
  intro V _ _ G _ tri sq4 deg
  classical
  have sq : SquareFree (G := G) := fun hpq ap aq bp bq => square_of_noFourCycle sq4 hpq ap aq bp bq
  have deg6 : ∀ v, dg G univ v ≤ 6 := fun v => (dg_le_deg (G := G) univ v).trans (deg v)
  obtain ⟨A0, B0, h0⟩ := opt_exists (G := G)
  obtain ⟨t, hmax⟩ := isMax_exists (G := G) (A0, B0)
  have h0' : Opt G (A0, B0).1 (A0, B0).2 := h0
  let Z : Finset V := (holes t).filter (fun z => Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
  have hZ : ∀ z ∈ Z, Hole t z ∧ (Free₁ (G := G) t z ∨ Free₂ (G := G) t z) := fun z hz =>
    ⟨mem_holes.mp (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have partner : ∀ z ∈ Z, ∃ y ∈ path (G := G) (A0, B0) z, G.Adj z y :=
    fun z hz => partner_exists sq h0' hmax (hZ z hz).2
  choose! q hqP hqA using partner
  let site : {z // z ∈ Z} × Bool → V := fun p => if p.2 then q p.1.1 else p.1.1
  have site_path : ∀ p : {z // z ∈ Z} × Bool, site p ∈ path (G := G) (A0, B0) p.1.1 := by
    rintro ⟨⟨z, hz⟩, b⟩
    cases b
    · exact self_mem_path sq h0' hmax (hZ z hz).2
    · exact hqP z hz
  have site_ne : ∀ p p' : {z // z ∈ Z} × Bool, p.1 ≠ p'.1 → site p ≠ site p' := by
    intro p p' hne e
    have hd := paths_disjoint sq h0' hmax (hZ _ p.1.2).1 (hZ _ p.1.2).2 (hZ _ p'.1.2).1
      (hZ _ p'.1.2).2 (fun e' => hne (Subtype.ext e'))
    exact disjoint_left.mp hd (site_path p) (e ▸ site_path p')
  -- the realisation of a choice of one site per free hole
  have realise : ∀ f : {z // z ∈ Z} → Bool, ∃ t', IsMax (G := G) (A0, B0) t' ∧
      holes t' = (holes t \ Z) ∪ Z.image (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) ∧
      (∀ f', Hole t f' → f' ∉ Z →
        (Free₁ (G := G) t f' → Free₁ (G := G) t' f') ∧ (Free₂ (G := G) t f' → Free₂ (G := G) t' f') ∧
        (¬ Free₁ (G := G) t f' → ¬ Free₂ (G := G) t f' →
          ¬ Free₁ (G := G) t' f' ∧ ¬ Free₂ (G := G) t' f')) := by
    intro f
    obtain ⟨t', hM', hH', -, hK'⟩ := product sq h0' hmax
      (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) Z hZ
      (fun z hz => by simp only [dif_pos hz]; exact site_path _)
    exact ⟨t', hM', hH', hK'⟩
  have site_hole : ∀ (f : {z // z ∈ Z} → Bool) (t' : Finset V × Finset V),
      holes t' = (holes t \ Z) ∪ Z.image (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) →
      ∀ l, site (l, f l) ∈ holes t' := by
    intro f t' hH' l
    rw [hH']
    exact mem_union_right _ (mem_image.mpr ⟨l.1, l.2, by simp [dif_pos l.2]⟩)
  -- hypotheses of `stable_pairs`
  have tuples : ∀ (f : {z // z ∈ Z} → Bool) (i j k : {z // z ∈ Z}),
      (G.comap site).Adj (i, f i) (j, f j) → (G.comap site).Adj (i, f i) (k, f k) → j = k := by
    intro f i j k aij aik
    by_contra hjk
    obtain ⟨t', hM', hH', -⟩ := realise f
    have hle := (residual_le_one sq deg6 h0' hM' (mem_holes.mp (site_hole f t' hH' i))).1
    have sub : ({site (j, f j), site (k, f k)} : Finset V) ⊆ nbr G (holes t') (site (i, f i)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_nbr.mpr ⟨site_hole f t' hH' j, aij⟩
      · rw [mem_singleton.mp hw]; exact mem_nbr.mpr ⟨site_hole f t' hH' k, aik⟩
    have ne : site (j, f j) ≠ site (k, f k) := site_ne _ _ hjk
    have := card_le_card sub
    rw [card_pair ne] at this
    unfold dg at hle
    omega
  obtain ⟨f, hf⟩ := stable_pairs (G.comap site)
    (fun {x y z} a b c => tri (site x) (site y) (site z) a b c)
    (fun i => by
      show G.Adj (site (i, false)) (site (i, true))
      simp only [site, Bool.false_eq_true, if_false, if_true]
      exact hqA i.1 i.2)
    tuples
  obtain ⟨t', hM', hH', hK'⟩ := realise f
  refine ⟨t'.1, t'.2, ReachIn.opt h0' hM'.1.choose_spec, ?_⟩
  intro x y hx1 hx2 hy1 hy2 a
  have hx : x ∈ holes t' := mem_holes.mpr ⟨hx1, hx2⟩
  have hy : y ∈ holes t' := mem_holes.mpr ⟨hy1, hy2⟩
  -- a blocked hole has no neighbour among the holes
  have blocked : ∀ v ∈ holes t', v ∈ holes t \ Z → ∀ w ∈ holes t', ¬ G.Adj v w := by
    intro v hv hvZ w hw avw
    have hvt := mem_holes.mp (mem_sdiff.mp hvZ).1
    have hnZ : ¬ (Free₁ (G := G) t v ∨ Free₂ (G := G) t v) := fun h =>
      (mem_sdiff.mp hvZ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hvZ).1, h⟩)
    obtain ⟨-, -, n⟩ := hK' v hvt (mem_sdiff.mp hvZ).2
    obtain ⟨n1, n2⟩ := n (fun h => hnZ (Or.inl h)) (fun h => hnZ (Or.inr h))
    have z0 := (residual_le_one sq deg6 h0' hM' (mem_holes.mp hv)).2 n1 n2
    have hw' : w ∈ nbr G (holes t') v := mem_nbr.mpr ⟨hw, avw⟩
    unfold dg at z0
    rw [card_eq_zero] at z0
    rw [z0] at hw'
    exact notMem_empty _ hw'
  have hx' := hx
  have hy' := hy
  rw [hH'] at hx' hy'
  rcases mem_union.mp hx' with hxZ | hxI
  · exact blocked x hx hxZ y hy a
  rcases mem_union.mp hy' with hyZ | hyI
  · exact blocked y hy hyZ x hx a.symm
  obtain ⟨z1, hz1, e1⟩ := mem_image.mp hxI
  obtain ⟨z2, hz2, e2⟩ := mem_image.mp hyI
  simp only [dif_pos hz1] at e1
  simp only [dif_pos hz2] at e2
  apply hf ⟨z1, hz1⟩ ⟨z2, hz2⟩
  show G.Adj (site (⟨z1, hz1⟩, f ⟨z1, hz1⟩)) (site (⟨z2, hz2⟩, f ⟨z2, hz2⟩))
  rw [e1, e2]
  exact a

/-- **R-000**: every finite simple graph with no triangle, no 4-cycle and maximum degree
at most six is 5-colourable. The frozen target statement of the registry (§8.1). -/
theorem reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal :=
  reedGirthFiveGoal_of_mainClaim mainClaim_holds

end ReedR000
