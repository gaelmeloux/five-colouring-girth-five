import R000Max

/-!
# R-000 formalization, layer 4: free moves and the full product (R-141 §4)

Fix a maximal state. A *free* hole is tight in one slice. Its *path* is its component
in the initial slice (static, `path s0 v`).

* `free_move₁`, `free_move₂`: moving a free hole to any other site of its path keeps the
  state maximal and the new hole free on the same side.
* `preserve₁`, `preserve₂`: such a move keeps every other hole a hole, free on the same
  side, or blocked (free on neither side).
* `product`: from a maximal state, any choice of one site per free hole (in its path) is
  realised simultaneously by a maximal state (R-141's "tout le produit ∏P").
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Tight in the first slice. -/
abbrev Free₁ (t : Finset V × Finset V) (h : V) : Prop := Tight (G := G) t.1 t.2 h
/-- Tight in the second slice. -/
abbrev Free₂ (t : Finset V × Finset V) (h : V) : Prop := Tight (G := G) t.2 t.1 h

/-- The static path of a vertex: its component in the initial slice containing it. -/
noncomputable def path (s0 : Finset V × Finset V) (v : V) : Finset V :=
  if v ∈ s0.1 then compOf (G := G) s0.1 v else compOf (G := G) s0.2 v

lemma nbr_move_eq {S : Finset V} {f h x : V} (nh : ¬ G.Adj f h) (nx : ¬ G.Adj f x) :
    nbr G ((insert h S).erase x) f = nbr G S f := by
  ext y
  simp only [mem_nbr, mem_erase, mem_insert]
  constructor
  · rintro ⟨⟨hyx, rfl | hy⟩, a⟩
    · exact absurd a nh
    · exact ⟨hy, a⟩
  · rintro ⟨hy, a⟩
    exact ⟨⟨fun e => nx (e ▸ a), Or.inr hy⟩, a⟩

lemma nbr_move_sup {S : Finset V} {f h x : V} (nx : ¬ G.Adj f x) :
    nbr G S f ⊆ nbr G ((insert h S).erase x) f := by
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨mem_erase.mpr ⟨fun e => nx (e ▸ hy.2), mem_insert_of_mem hy.1⟩, hy.2⟩

section

variable (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} (h0 : Opt G s0.1 s0.2)
include sq h0

/-- K1 restated with the static path. -/
lemma path_spec₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₁ (G := G) t h) :
    h ∈ s0.1 ∧ path (G := G) s0 h = compOf (G := G) s0.1 h ∧
      compOf (G := G) s0.1 h ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ compOf (G := G) s0.1 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_max sq h0 hmax ht
  have hs : h ∈ s0.1 := hP.2.1 hhP
  have hPe : compOf (G := G) s0.1 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_pos hs], hPe ▸ hsub, hPe ▸ hall⟩

lemma path_spec₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₂ (G := G) t h) :
    h ∈ s0.2 ∧ path (G := G) s0 h = compOf (G := G) s0.2 h ∧
      compOf (G := G) s0.2 h ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ compOf (G := G) s0.2 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_max₂ sq h0 hmax ht
  have hs : h ∈ s0.2 := hP.2.1 hhP
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hPe : compOf (G := G) s0.2 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_neg hs1], hPe ▸ hsub, hPe ▸ hall⟩

/-- The only hole on the path of a free hole is that hole. -/
lemma hole_on_path₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₁ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.1 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₁ sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.1 this

lemma hole_on_path₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₂ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.2 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₂ sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.2 this

/-- R-141 §4: a free hole moves to any site of its path, at constant `Phi`. -/
lemma free_move₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 ((insert h t.1).erase x, t.2) ∧
      Free₁ (G := G) ((insert h t.1).erase x, t.2) x := by
  obtain ⟨-, -, hsub, hall⟩ := path_spec₁ sq h0 hmax ht
  have hxC := hsub hx
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  have key := phi_rot (s0 := s0) ht hxC hxh
  rw [hall x hx, Prod.mk.eta] at key
  refine ⟨⟨⟨n + 1, reach_rot hr ht hxC hxh⟩, fun u hu => ?_⟩, (ht.reverse hxC).1⟩
  have := hm u hu
  omega

lemma free_move₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 (t.1, (insert h t.2).erase x) ∧
      Free₂ (G := G) (t.1, (insert h t.2).erase x) x := by
  have hs := (path_spec₂ sq h0 hmax ht).1
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hx' : x ∈ compOf (G := G) s0.swap.1 h := hx
  obtain ⟨hM, hF⟩ := free_move₁ (s0 := s0.swap) sq h0.symm (isMax_swap hmax) ht hx' hxh
  have := isMax_swap hM
  simp only [Prod.swap_swap] at this
  exact ⟨this, hF⟩

/-- A move of a free hole of the first slice preserves the status of every other hole. -/
lemma preserve₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole ((insert h t.1).erase x, t.2) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) ((insert h t.1).erase x, t.2) f ∧
          ¬ Free₂ (G := G) ((insert h t.1).erase x, t.2) f) := by
  obtain ⟨hM', -⟩ := free_move₁ sq h0 hmax ht hx hxh
  obtain ⟨n', hr'⟩ := hM'.1
  have hO' := ReachIn.opt h0 hr'
  obtain ⟨hs, -, hsub, -⟩ := path_spec₁ sq h0 hmax ht
  have hhole : Hole ((insert h t.1).erase x, t.2) f :=
    ⟨fun m => (mem_insert.mp (mem_erase.mp m).2).elim hfh hf.1, hf.2⟩
  -- a hole of the first initial slice adjacent to the path of `h` would lie on it
  have far : f ∈ s0.1 → ¬ G.Adj f h ∧ ¬ G.Adj f x := by
    intro hf1
    have onpath : ∀ y ∈ compOf (G := G) s0.1 h, ¬ G.Adj f y := by
      intro y hy a
      have : f ∈ compOf (G := G) s0.1 h :=
        (compOf_isComp hs).2.2.1 y hy f hf1 a.symm
      exact hfh (hole_on_path₁ sq h0 hmax ht hf this)
    exact ⟨onpath h (self_mem_compOf hs), onpath x hx⟩
  refine ⟨hhole, fun h1 => ?_, fun h2 => ?_, fun n1 n2 => ⟨fun h1' => ?_, fun h2' => ?_⟩⟩
  · obtain ⟨nh, nx⟩ := far (path_spec₁ sq h0 hmax h1).1
    refine ⟨hO', hhole.1, hhole.2, ?_⟩
    unfold dg
    rw [nbr_move_eq nh nx]
    exact h1.two
  · exact ⟨hO'.symm, hhole.2, hhole.1, h2.two⟩
  · obtain ⟨hf1, -⟩ := path_spec₁ sq h0 (hM') h1'
    obtain ⟨-, nx⟩ := far hf1
    have ge := card_le_card (nbr_move_sup (S := t.1) (h := h) nx)
    have two := h1'.two
    have hge2 := two_le_dg_of_hole (ReachIn.opt h0 hmax.1.choose_spec) hf.1 hf.2
    have ne : dg G t.1 f ≠ 2 := fun e => n1 ⟨ReachIn.opt h0 hmax.1.choose_spec, hf.1, hf.2, e⟩
    unfold dg at two hge2 ne
    simp only at two
    omega
  · exact n2 ⟨ReachIn.opt h0 hmax.1.choose_spec |>.symm, hf.2, hf.1, h2'.two⟩

lemma preserve₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole (t.1, (insert h t.2).erase x) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) (t.1, (insert h t.2).erase x) f ∧
          ¬ Free₂ (G := G) (t.1, (insert h t.2).erase x) f) := by
  obtain ⟨H, F1, F2, N⟩ := preserve₁ (s0 := s0.swap) sq h0.symm (isMax_swap hmax) (t := t.swap)
    ht hx hxh (hole_swap.mpr hf) hfh
  exact ⟨⟨H.2, H.1⟩, F2, F1, fun a b => (N b a).symm⟩

/-- One move of a free hole, either slice. -/
lemma move_step {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z x : V}
    (hz : Hole t z) (hfree : Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
    (hx : x ∈ path (G := G) s0 z) (hxz : x ≠ z) :
    ∃ t', IsMax (G := G) s0 t' ∧ holes t' = insert x ((holes t).erase z) ∧
      (Free₁ (G := G) t z → Free₁ (G := G) t' x) ∧ (Free₂ (G := G) t z → Free₂ (G := G) t' x) ∧
      ∀ f, Hole t f → f ≠ z →
        (Free₁ (G := G) t f → Free₁ (G := G) t' f) ∧ (Free₂ (G := G) t f → Free₂ (G := G) t' f) ∧
        (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
          ¬ Free₁ (G := G) t' f ∧ ¬ Free₂ (G := G) t' f) := by
  rcases hfree with h1 | h2
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₁ sq h0 hmax h1
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₁ sq h0 hmax h1 hx hxz
    refine ⟨_, hM, ?_, fun _ => hF, fun h2 => absurd h2 (fun h2 => not_tight_both sq h0 hmax h1 h2),
      fun f hf hfz => preserve₁ sq h0 hmax h1 hx hxz hf hfz |>.2⟩
    have := holes_rot h1 (hsub hx) hxz
    simpa using this
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₂ sq h0 hmax h2
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₂ sq h0 hmax h2 hx hxz
    refine ⟨_, hM, ?_, fun h1 => absurd h1 (fun h1 => not_tight_both sq h0 hmax h1 h2), fun _ => hF,
      fun f hf hfz => preserve₂ sq h0 hmax h2 hx hxz hf hfz |>.2⟩
    have := holes_rot h2 (hsub hx) hxz
    have e2 : holes (t.2, t.1) = holes t := holes_swap t
    rw [e2] at this
    rw [← holes_swap (t.1, (insert z t.2).erase x)]
    exact this

/-- Distinct free holes: the chosen site of one is never the other hole. -/
lemma not_mem_path_of_hole {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y) (hz : Hole t z) (hyz : y ≠ z) :
    z ∉ path (G := G) s0 y := by
  intro m
  rcases hy with h1 | h2
  · rw [(path_spec₁ sq h0 hmax h1).2.1] at m
    exact hyz (hole_on_path₁ sq h0 hmax h1 hz m).symm
  · rw [(path_spec₂ sq h0 hmax h2).2.1] at m
    exact hyz (hole_on_path₂ sq h0 hmax h2 hz m).symm

/-- R-141 §4, "tout le produit ∏P est réalisé": every choice of one site per free hole is
realised by a single maximal state. -/
theorem product {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) (g : V → V) :
    ∀ Z : Finset V, (∀ z ∈ Z, Hole t z ∧ (Free₁ (G := G) t z ∨ Free₂ (G := G) t z)) →
    (∀ z ∈ Z, g z ∈ path (G := G) s0 z) →
    ∃ t', IsMax (G := G) s0 t' ∧ holes t' = (holes t \ Z) ∪ Z.image g ∧
      (∀ z ∈ Z, (Free₁ (G := G) t z → Free₁ (G := G) t' (g z)) ∧
        (Free₂ (G := G) t z → Free₂ (G := G) t' (g z))) ∧
      (∀ f, Hole t f → f ∉ Z →
        (Free₁ (G := G) t f → Free₁ (G := G) t' f) ∧ (Free₂ (G := G) t f → Free₂ (G := G) t' f) ∧
        (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
          ¬ Free₁ (G := G) t' f ∧ ¬ Free₂ (G := G) t' f)) := by
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨t, hmax, by simp, by simp, fun f _ _ => ⟨id, id, fun a b => ⟨a, b⟩⟩⟩
  | @insert z Z hzZ ih =>
    intro hZ hg
    obtain ⟨t1, hM1, hH1, hF1, hK1⟩ :=
      ih (fun y hy => hZ y (mem_insert_of_mem hy)) (fun y hy => hg y (mem_insert_of_mem hy))
    obtain ⟨hzt, hzfree⟩ := hZ z (mem_insert_self _ _)
    obtain ⟨k1, k2, -⟩ := hK1 z hzt hzZ
    have hz1 : Hole t1 z := by
      rw [← mem_holes, hH1]
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_holes.mpr hzt, hzZ⟩)
    have hzfree1 : Free₁ (G := G) t1 z ∨ Free₂ (G := G) t1 z := hzfree.imp k1 k2
    have gz_ne : ∀ y ∈ Z, g y ≠ z := by
      intro y hy e
      have hyz : y ≠ z := fun e' => hzZ (e' ▸ hy)
      exact not_mem_path_of_hole sq h0 hmax (hZ y (mem_insert_of_mem hy)).2 hzt hyz (e ▸ hg y (mem_insert_of_mem hy))
    have hholes1 : ∀ y ∈ Z, Hole t1 (g y) := fun y hy => by
      rw [← mem_holes, hH1]; exact mem_union_right _ (mem_image_of_mem g hy)
    by_cases hgz : g z = z
    · refine ⟨t1, hM1, ?_, ?_, fun f hf hfZ => hK1 f hf (fun m => hfZ (mem_insert_of_mem m))⟩
      · rw [hH1, image_insert, hgz]
        ext v
        simp only [mem_union, mem_sdiff, mem_insert, mem_image]
        constructor
        · rintro (⟨hvt, hvZ⟩ | ⟨y, hy, e⟩)
          · by_cases hvz : v = z
            · exact Or.inr (Or.inl hvz)
            · exact Or.inl ⟨hvt, fun h => h.elim hvz hvZ⟩
          · exact Or.inr (Or.inr ⟨y, hy, e⟩)
        · rintro (⟨hvt, hvn⟩ | e | ⟨y, hy, e⟩)
          · exact Or.inl ⟨hvt, fun m => hvn (Or.inr m)⟩
          · exact Or.inl ⟨by rw [e]; exact mem_holes.mpr hzt, by rw [e]; exact hzZ⟩
          · exact Or.inr ⟨y, hy, e⟩
      · intro y hy
        by_cases hyz : y = z
        · rw [hyz, hgz]; exact ⟨k1, k2⟩
        · exact hF1 y ((mem_insert.mp hy).resolve_left hyz)
    · obtain ⟨t', hM', hH', hx1, hx2, hkeep⟩ :=
        move_step sq h0 hM1 hz1 hzfree1 (hg z (mem_insert_self _ _)) hgz
      refine ⟨t', hM', ?_, ?_, ?_⟩
      · rw [hH', hH1, image_insert]
        ext v
        simp only [mem_insert, mem_erase, mem_union, mem_sdiff, mem_image]
        constructor
        · rintro (e | ⟨hvz, (⟨hvt, hvZ⟩ | ⟨y, hy, e⟩)⟩)
          · exact Or.inr (Or.inl e)
          · exact Or.inl ⟨hvt, fun h => h.elim hvz hvZ⟩
          · exact Or.inr (Or.inr ⟨y, hy, e⟩)
        · rintro (⟨hvt, hvn⟩ | e | ⟨y, hy, e⟩)
          · exact Or.inr ⟨fun e => hvn (Or.inl e), Or.inl ⟨hvt, fun m => hvn (Or.inr m)⟩⟩
          · exact Or.inl e
          · exact Or.inr ⟨fun e' => gz_ne y hy (e.trans e'), Or.inr ⟨y, hy, e⟩⟩
      · intro y hy
        by_cases hyz : y = z
        · rw [hyz]; exact ⟨fun h => hx1 (k1 h), fun h => hx2 (k2 h)⟩
        · have hy' := (mem_insert.mp hy).resolve_left hyz
          obtain ⟨a1, a2⟩ := hF1 y hy'
          obtain ⟨b1, b2, -⟩ := hkeep (g y) (hholes1 y hy') (gz_ne y hy')
          exact ⟨fun h => b1 (a1 h), fun h => b2 (a2 h)⟩
      · intro f hf hfZ
        have hfz : f ≠ z := fun e => hfZ (e ▸ mem_insert_self _ _)
        have hfZ' : f ∉ Z := fun m => hfZ (mem_insert_of_mem m)
        obtain ⟨a1, a2, a3⟩ := hK1 f hf hfZ'
        have hf1 : Hole t1 f := by
          rw [← mem_holes, hH1]; exact mem_union_left _ (mem_sdiff.mpr ⟨mem_holes.mpr hf, hfZ'⟩)
        obtain ⟨b1, b2, b3⟩ := hkeep f hf1 hfz
        exact ⟨fun h => b1 (a1 h), fun h => b2 (a2 h), fun n1 n2 => b3 (a3 n1 n2).1 (a3 n1 n2).2⟩

end

end ReedR000
