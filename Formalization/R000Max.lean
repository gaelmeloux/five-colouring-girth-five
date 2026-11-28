import R000Orbit

/-!
# R-000 formalization, layer 3: the rank sum Φ, maximal states, (2) (R-141 §3)

* `Phi s0 t`: sum of the ranks of the holes of `t`.
* `IsMax s0 t`: `t` is reachable from `s0` and maximises `Phi` among reachable states.
* `tight_max`: at a maximal state, a hole that is tight in the first slice lies in its
  initial path `P`, and every site of `P` has the rank of `h` (R-141, claim K1).
* the same for the second slice, by swapping the two slices.
* `residual_le_one`: at a maximal state, with degree at most six, every hole has at most
  one residual neighbour, and none if it has no tight slice (R-141 (2)).
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Basic facts on ranks -/

lemma rho_le {s0 t : Finset V × Finset V} {n : ℕ} {v : V} (hr : ReachIn (G := G) s0 n t)
    (hh : Hole t v) : rho (G := G) (s0 := s0) v ≤ n := by
  classical
  have hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v := ⟨n, t, hr, hh⟩
  unfold rho
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨t, hr, hh⟩

lemma rho_attained {s0 : Finset V × Finset V} {v : V}
    (hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v) :
    ∃ t, ReachIn (G := G) s0 (rho (G := G) (s0 := s0) v) t ∧ Hole t v := by
  classical
  unfold rho
  rw [dif_pos hex]
  exact Nat.find_spec hex

/-! ### Swapping the two slices -/

lemma rot_swap {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Rot (G := G) s.swap t.swap := by
  rcases r with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma reachIn_swap {s0 : Finset V × Finset V} :
    ∀ {n t}, ReachIn (G := G) s0 n t → ReachIn (G := G) s0.swap n t.swap
  | 0, t, h => by rw [show t = s0 from h]; rfl
  | n + 1, t, ⟨u, hu, r⟩ => ⟨u.swap, reachIn_swap hu, rot_swap r⟩

lemma reachIn_swap_iff {s0 t : Finset V × Finset V} {n : ℕ} :
    ReachIn (G := G) s0.swap n t.swap ↔ ReachIn (G := G) s0 n t := by
  constructor
  · intro h
    simpa using reachIn_swap (s0 := s0.swap) (t := t.swap) h
  · exact reachIn_swap

lemma hole_swap {t : Finset V × Finset V} {v : V} : Hole t.swap v ↔ Hole t v := by
  simp [Hole, and_comm]

lemma rho_swap {s0 : Finset V × Finset V} (v : V) :
    rho (G := G) (s0 := s0.swap) v = rho (G := G) (s0 := s0) v := by
  classical
  by_cases hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v
  · have hex' : ∃ n, ∃ t, ReachIn (G := G) s0.swap n t ∧ Hole t v := by
      obtain ⟨n, t, hr, hh⟩ := hex
      exact ⟨n, t.swap, reachIn_swap hr, hole_swap.mpr hh⟩
    obtain ⟨t, hr, hh⟩ := rho_attained hex
    obtain ⟨t', hr', hh'⟩ := rho_attained hex'
    have le1 := rho_le (s0 := s0.swap) (reachIn_swap hr) (hole_swap.mpr hh)
    have hr2 : ReachIn (G := G) s0 _ t'.swap :=
      reachIn_swap_iff.mp (by rw [Prod.swap_swap]; exact hr')
    have le2 := rho_le (s0 := s0) hr2 (hole_swap.mpr hh')
    omega
  · have hex' : ¬ ∃ n, ∃ t, ReachIn (G := G) s0.swap n t ∧ Hole t v := by
      rintro ⟨n, t, hr, hh⟩
      exact hex ⟨n, t.swap, reachIn_swap_iff.mp (by simpa using hr), hole_swap.mp (by simpa using hh)⟩
    unfold rho
    rw [dif_neg hex, dif_neg hex']

/-! ### The rank sum -/

open Classical in
/-- The holes of a state. -/
noncomputable def holes (t : Finset V × Finset V) : Finset V := univ.filter (fun v => Hole t v)

lemma mem_holes {t : Finset V × Finset V} {v : V} : v ∈ holes t ↔ Hole t v := by
  classical
  unfold holes
  simp

lemma holes_swap (t : Finset V × Finset V) : holes t.swap = holes t := by
  ext v
  rw [mem_holes, mem_holes, hole_swap]

/-- R-141's Φ: the sum of the ranks of the holes. -/
noncomputable def Phi (s0 t : Finset V × Finset V) : ℕ :=
  ∑ v ∈ holes t, rho (G := G) (s0 := s0) v

lemma phi_swap (s0 t : Finset V × Finset V) :
    Phi (G := G) s0.swap t.swap = Phi (G := G) s0 t := by
  unfold Phi
  rw [holes_swap]
  exact sum_congr rfl (fun v _ => rho_swap v)

/-- Holes after a rotation of the first slice. -/
lemma holes_rot {A B : Finset V} {h w : V} (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h)
    (hwh : w ≠ h) :
    holes ((insert h A).erase w, B) = insert w ((holes (A, B)).erase h) := by
  have hwX := Cyc_subset A h hw
  have hwB : w ∉ B := fun m =>
    (disjoint_left.mp (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩)) hwX m
  ext v
  simp only [mem_holes, Hole, mem_insert, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hvw : v = w
    · exact Or.inl hvw
    · refine Or.inr ⟨fun e => h1 ⟨hvw, Or.inl e⟩, fun m => h1 ⟨hvw, Or.inr m⟩, h2⟩
  · rintro (rfl | ⟨hvh, hvA, hvB⟩)
    · exact ⟨fun m => m.1 rfl, hwB⟩
    · refine ⟨fun m => ?_, hvB⟩
      rcases m.2 with e | e
      · exact hvh e
      · exact hvA e

lemma phi_rot {s0 : Finset V × Finset V} {A B : Finset V} {h w : V}
    (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) :
    Phi (G := G) s0 ((insert h A).erase w, B) + rho (G := G) (s0 := s0) h =
      Phi (G := G) s0 (A, B) + rho (G := G) (s0 := s0) w := by
  unfold Phi
  rw [holes_rot t hw hwh]
  have hwX := Cyc_subset A h hw
  have hwA : w ∈ A := (mem_insert.mp hwX).resolve_left hwh
  have hw' : w ∉ (holes (A, B)).erase h := fun m => (mem_holes.mp (mem_erase.mp m).2).1 hwA
  have hh : h ∈ holes (A, B) := mem_holes.mpr ⟨t.notA, t.notB⟩
  rw [sum_insert hw', ← add_sum_erase _ _ hh]
  ring

/-! ### Maximal states -/

/-- Reachable from `s0`. -/
def Reachable (s0 t : Finset V × Finset V) : Prop := ∃ n, ReachIn (G := G) s0 n t

/-- Reachable and maximising `Phi` among reachable states. -/
def IsMax (s0 t : Finset V × Finset V) : Prop :=
  Reachable (G := G) s0 t ∧ ∀ u, Reachable (G := G) s0 u → Phi (G := G) s0 u ≤ Phi (G := G) s0 t

theorem isMax_exists (s0 : Finset V × Finset V) : ∃ t, IsMax (G := G) s0 t := by
  classical
  have hne : (univ.filter (fun t => Reachable (G := G) s0 t)).Nonempty :=
    ⟨s0, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ (fun t => Phi (G := G) s0 t) hne
  exact ⟨t, (mem_filter.mp ht).2, fun u hu => hmax u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩

lemma isMax_swap {s0 t : Finset V × Finset V} (h : IsMax (G := G) s0 t) :
    IsMax (G := G) s0.swap t.swap := by
  obtain ⟨⟨n, hn⟩, hm⟩ := h
  refine ⟨⟨n, reachIn_swap hn⟩, fun u ⟨k, hk⟩ => ?_⟩
  have := hm u.swap ⟨k, reachIn_swap_iff.mp (by simpa using hk)⟩
  rw [phi_swap, show u = u.swap.swap by simp, phi_swap]
  simpa using this

/-- The rotation of a tight hole at a reachable state gives a reachable state. -/
lemma reach_rot {s0 t : Finset V × Finset V} {n : ℕ} (hr : ReachIn (G := G) s0 n t) {h w : V}
    (ht : Tight (G := G) t.1 t.2 h) (hw : w ∈ Cyc (G := G) t.1 h) (hwh : w ≠ h) :
    ReachIn (G := G) s0 (n + 1) ((insert h t.1).erase w, t.2) :=
  ⟨t, hr, Or.inl ⟨⟨h, ht, w, hw, hwh, rfl⟩, rfl⟩⟩

lemma closes_erase_of_closes {P : Finset V} {a z : V} (ha : Closes (G := G) P a)
    (hz : z ∈ insert a P) : Closes (G := G) ((insert a P).erase z) z := by
  refine ⟨notMem_erase _ _, ?_⟩
  rw [insert_erase hz]
  exact ha.2

lemma two_le_card_of_closes {P : Finset V} {a : V} (ha : Closes (G := G) P a) : 2 ≤ P.card := by
  have := ha.2 a (mem_insert_self _ _)
  unfold dg at this
  rw [nbr_insert_self] at this
  rw [← this]
  exact card_le_card (nbr_subset P a)

/-- R-141, claim K1: at a maximal state, a hole tight in the first slice belongs to its
initial path `P`, the cycle contains `P`, and all sites of `P` have the rank of `h`. -/
theorem tight_max_full (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      (∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h) ∧
      ∃ a, Closes (G := G) P a := by
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  set X := (Cyc (G := G) t.1 h).erase h with hXdef
  have hXc : IsComp (G := G) t.1 X := ht.comp_hole
  obtain ⟨y, hy⟩ := hXc.1
  obtain ⟨P, X0, hP, hX0, hyX0⟩ := covered_reach sq n t hr y (hXc.2.1 hy)
  have hXX0 : X0 = X := IsComp.eq_of_mem hX0.1 hXc hyX0 hy
  have hCyc : insert h X = Cyc (G := G) t.1 h := insert_erase (self_mem_Cyc _ h)
  -- if the hole closes `P` itself, rotating it into `P` would raise `Phi`
  have no_entry : X ≠ P := by
    intro hXP
    have hT : ∃ k, TouchA (G := G) s0 P k := by
      obtain ⟨p, hp⟩ := hP.1
      exact ⟨n, t, h, hr, ht, ⟨p, mem_inter.mpr ⟨by rw [← hXdef, hXP]; exact hp, hp⟩⟩⟩
    obtain ⟨a, ha, hlt, hall⟩ := first_exposure_rank h0 hP hT
    have hha : h = a := closes_unique sq (by rw [← hXP]; exact ht.closes) ha
    obtain ⟨p, hp⟩ := hP.1
    have hpX : p ∈ X := by rw [hXP]; exact hp
    have hpC : p ∈ Cyc (G := G) t.1 h := (mem_erase.mp hpX).2
    have hph : p ≠ h := (mem_erase.mp hpX).1
    have hreach := reach_rot hr ht hpC hph
    have key := phi_rot (s0 := s0) ht hpC hph
    have le := hm _ ⟨n + 1, hreach⟩
    rw [hall p hp, Prod.mk.eta] at key
    have hlt' : rho (G := G) (s0 := s0) h < tau (G := G) (s0 := s0) P := by rw [hha]; exact hlt
    omega
  rcases hX0.2 with e | ⟨a, ha, z, hzR, hzt, e⟩
  · exact absurd (hXX0 ▸ e) no_entry
  · have hhz : h = z := by
      have c1 : Closes (G := G) X h := ht.closes
      have c2 : Closes (G := G) X z := hXX0 ▸ e ▸ closes_erase_of_closes ha hzR
      exact closes_unique sq c1 c2
    have hhP : h ∈ P := by
      rcases mem_insert.mp (hhz ▸ hzR) with e' | e'
      · exfalso
        apply no_entry
        rw [← hXX0, e, hhz.symm, e', erase_insert ha.1]
      · exact e'
    have hCR : Cyc (G := G) t.1 h = insert a P := by
      rw [← hCyc, ← hXX0, e, ← hhz, insert_erase (hhz ▸ hzR)]
    refine ⟨P, hP, hhP, hCR ▸ subset_insert _ _, ?_, a, ha⟩
    have hT : ∃ k, TouchA (G := G) s0 P k := by
      obtain ⟨p, hp, hph⟩ := exists_mem_ne (two_le_card_of_closes ha) h
      exact ⟨n, t, h, hr, ht, ⟨p, mem_inter.mpr ⟨mem_erase.mpr ⟨hph, hCR ▸ mem_insert_of_mem hp⟩, hp⟩⟩⟩
    obtain ⟨_, _, _, hall⟩ := first_exposure_rank h0 hP hT
    intro x hx
    rw [hall x hx, hall h hhP]

/-- Claim K1 without the closing vertex. -/
theorem tight_max (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, a, b, c, d, -⟩ := tight_max_full sq h0 hmax ht
  exact ⟨P, a, b, c, d⟩

/-- Claim K1 for the second slice, with the closing vertex. -/
theorem tight_max₂_full (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ ∃ a, Closes (G := G) P a := by
  obtain ⟨P, hP, hhP, -, -, hcl⟩ :=
    tight_max_full (s0 := s0.swap) (t := t.swap) sq h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hcl⟩

/-- Claim K1 for the second slice, by swapping the slices. -/
theorem tight_max₂ (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ :=
    tight_max (s0 := s0.swap) (t := t.swap) sq h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hsub, fun x hx => by rw [← rho_swap x, ← rho_swap h]; exact hall x hx⟩

lemma dg_union {S T : Finset V} (hST : Disjoint S T) (v : V) :
    dg G (S ∪ T) v = dg G S v + dg G T v := by
  unfold dg nbr
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hST)]

/-- Every vertex is in a slice or a hole. -/
lemma dg_univ_split {t : Finset V × Finset V} (hd : Disjoint t.1 t.2) (v : V) :
    dg G univ v = dg G t.1 v + dg G t.2 v + dg G (holes t) v := by
  have hU : (univ : Finset V) = (t.1 ∪ t.2) ∪ holes t := by
    ext x
    simp only [mem_univ, mem_union, mem_holes, Hole, true_iff]
    tauto
  have hd2 : Disjoint (t.1 ∪ t.2) (holes t) := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.mp hx with m | m
    · exact (mem_holes.mp hx').1 m
    · exact (mem_holes.mp hx').2 m
  rw [hU, dg_union hd2, dg_union hd]

/-- A hole tight in both slices is impossible at a maximal state. -/
lemma not_tight_both (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (h1 : Tight (G := G) t.1 t.2 h) (h2 : Tight (G := G) t.2 t.1 h) : False := by
  obtain ⟨P, hP, hhP, -⟩ := tight_max sq h0 hmax h1
  obtain ⟨Q, hQ, hhQ, -⟩ := tight_max₂ sq h0 hmax h2
  exact disjoint_left.mp h0.1.1 (hP.2.1 hhP) (hQ.2.1 hhQ)

/-- R-141 (2): at a maximal state, with degree at most six, each hole has at most one
neighbour among the holes, and none when it has no tight slice. -/
theorem residual_le_one (sq : SquareFree (G := G)) (deg6 : ∀ v, dg G univ v ≤ 6)
    {s0 t : Finset V × Finset V} (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (hh : Hole t h) :
    dg G (holes t) h ≤ 1 ∧
      (¬ Tight (G := G) t.1 t.2 h → ¬ Tight (G := G) t.2 t.1 h → dg G (holes t) h = 0) := by
  obtain ⟨n, hr⟩ := hmax.1
  have hO : Opt G t.1 t.2 := ReachIn.opt h0 hr
  have ha := two_le_dg_of_hole hO hh.1 hh.2
  have hb := two_le_dg_of_hole hO.symm hh.2 hh.1
  have hsplit := dg_univ_split (G := G) hO.1.1 h
  have h6 := deg6 h
  have notboth : ¬ (dg G t.1 h = 2 ∧ dg G t.2 h = 2) := fun ⟨e1, e2⟩ =>
    not_tight_both sq h0 hmax ⟨hO, hh.1, hh.2, e1⟩ ⟨hO.symm, hh.2, hh.1, e2⟩
  refine ⟨by omega, fun n1 n2 => ?_⟩
  have e1 : dg G t.1 h ≠ 2 := fun e => n1 ⟨hO, hh.1, hh.2, e⟩
  have e2 : dg G t.2 h ≠ 2 := fun e => n2 ⟨hO.symm, hh.2, hh.1, e⟩
  omega

end ReedR000
