import R000Basic

/-!
# R-000 formalization, layer 2: label contents along the orbit (R-141 §2)

Every vertex of the first slice of a reachable state lies in the current content of an
initial label `P` (a component of the initial first slice). That content is either `P`
itself, still untouched, or `insert a P` minus one vertex, where `a` closes `P`.
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The component of `v` in `G[S]`. -/
noncomputable def compOf (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => Reach (G := G) S v w)

lemma mem_compOf {S : Finset V} {v w : V} :
    w ∈ compOf (G := G) S v ↔ w ∈ S ∧ Reach (G := G) S v w := by
  classical
  unfold compOf
  rw [mem_filter]

lemma self_mem_compOf {S : Finset V} {v : V} (hv : v ∈ S) : v ∈ compOf (G := G) S v :=
  mem_compOf.mpr ⟨hv, Relation.ReflTransGen.refl⟩

lemma compOf_isComp {S : Finset V} {v : V} (hv : v ∈ S) :
    IsComp (G := G) S (compOf (G := G) S v) := by
  classical
  refine ⟨⟨v, self_mem_compOf hv⟩, fun w hw => (mem_compOf.mp hw).1, ?_, ?_⟩
  · intro x hx y hy a
    exact mem_compOf.mpr ⟨hy, Relation.ReflTransGen.tail (mem_compOf.mp hx).2 ⟨hy, a⟩⟩
  · have fromv : ∀ y ∈ compOf (G := G) S v, Reach (G := G) (compOf (G := G) S v) v y := by
      intro y hy
      have := reach_filter (mem_compOf.mp hy).2
      unfold compOf
      convert this using 2
    intro x hx y hy
    exact reach_trans (reach_symm (fromv x hx) (self_mem_compOf hv)) (fromv y hy)

/-- `X` is the current content, in the slice `S`, of the initial label `P`. -/
def Content (S P X : Finset V) : Prop :=
  IsComp (G := G) S X ∧
    (X = P ∨ ∃ a, Closes (G := G) P a ∧ ∃ z ∈ insert a P, z ∉ S ∧ X = (insert a P).erase z)

/-- One rotation of the slice updates the content of every label. -/
theorem content_step (sq : SquareFree (G := G)) {A B P X : Finset V} {h w : V}
    (hX : Content (G := G) A P X) (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h)
    (hwh : w ≠ h) :
    ∃ X', Content (G := G) ((insert h A).erase w) P X' ∧ (∀ v ∈ X, v ≠ w → v ∈ X') ∧
      (X = (Cyc (G := G) A h).erase h → h ∈ X') := by
  obtain ⟨hc, hform⟩ := hX
  have hCyc : insert h ((Cyc (G := G) A h).erase h) = Cyc (G := G) A h :=
    insert_erase (self_mem_Cyc A h)
  rcases hform with rfl | ⟨a, ha, z, hzR, hzA, rfl⟩
  · by_cases heq : (Cyc (G := G) A h).erase h = X
    · refine ⟨(Cyc (G := G) A h).erase w, ⟨t.comp_erase hw, Or.inr ⟨h, heq ▸ t.closes, w, ?_,
        notMem_erase _ _, ?_⟩⟩, ?_, fun _ => mem_erase.mpr ⟨fun e => hwh e.symm, self_mem_Cyc A h⟩⟩
      · rw [← heq, hCyc]; exact hw
      · rw [← heq, hCyc]
      · intro v hv hvw
        exact mem_erase.mpr ⟨hvw, (mem_erase.mp (heq ▸ hv : v ∈ (Cyc (G := G) A h).erase h)).2⟩
    · have hdisj : Disjoint X ((Cyc (G := G) A h).erase h) := by
        rw [disjoint_left]
        intro x hx hx'
        exact heq (IsComp.eq_of_mem t.comp_hole hc hx' hx)
      exact ⟨X, ⟨IsComp.untouched t hw hwh hc hdisj, Or.inl rfl⟩, fun v hv _ => hv,
        fun e => absurd e.symm heq⟩
  · obtain ⟨z', hz'R, hz'A, hc', hsame, hdiff⟩ := label_step sq ha.2 hzR hzA hc t hw hwh
    refine ⟨(insert a P).erase z', ⟨hc', Or.inr ⟨a, ha, z', hz'R, hz'A, rfl⟩⟩, ?_, ?_⟩
    · intro v hv hvw
      by_cases heq : (Cyc (G := G) A h).erase h = (insert a P).erase z
      · rw [(hsame heq).2.2]
        exact mem_erase.mpr ⟨hvw, (mem_erase.mp hv).2⟩
      · rw [hdiff heq]; exact hv
    · intro heq
      obtain ⟨_, hC, hz'⟩ := hsame heq.symm
      rw [hz', ← hC]
      exact mem_erase.mpr ⟨fun e => hwh e.symm, self_mem_Cyc A h⟩

/-- Covering invariant: every vertex of the first slice lies in the content of an initial label. -/
def Covered (s0 t : Finset V × Finset V) : Prop :=
  ∀ v ∈ t.1, ∃ P X, IsComp (G := G) s0.1 P ∧ Content (G := G) t.1 P X ∧ v ∈ X

theorem covered_reach (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} :
    ∀ n t, ReachIn (G := G) s0 n t → Covered (G := G) s0 t
  | 0, t, h => by
    rw [show t = s0 from h]
    intro v hv
    exact ⟨compOf (G := G) s0.1 v, compOf (G := G) s0.1 v, compOf_isComp hv,
      ⟨compOf_isComp hv, Or.inl rfl⟩, self_mem_compOf hv⟩
  | n + 1, t, ⟨u, hu, r⟩ => by
    have ih := covered_reach sq n u hu
    rcases r with ⟨⟨h, ht, w, hw, hwh, e⟩, _⟩ | ⟨_, e⟩
    · intro v hv
      rw [e] at hv ⊢
      have hvw : v ≠ w := (mem_erase.mp hv).1
      rcases mem_insert.mp (mem_erase.mp hv).2 with rfl | hvu
      · obtain ⟨y, hy⟩ := ht.comp_hole.1
        obtain ⟨P, X, hP, hX, hyX⟩ := ih y (ht.comp_hole.2.1 hy)
        have hXeq : X = (Cyc (G := G) u.1 v).erase v := IsComp.eq_of_mem hX.1 ht.comp_hole hyX hy
        obtain ⟨X', hX', _, hin⟩ := content_step sq hX ht hw hwh
        exact ⟨P, X', hP, hX', hin hXeq⟩
      · obtain ⟨P, X, hP, hX, hvX⟩ := ih v hvu
        obtain ⟨X', hX', hkeep, _⟩ := content_step sq hX ht hw hwh
        exact ⟨P, X', hP, hX', hkeep v hvX hvw⟩
    · rw [Covered, e]
      exact ih

end ReedR000
