import OMAStatements.S_mo_103053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103053.main := by
  classical
  intro X _ K hK stations hst D hD
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (half_pos hD)
  refine ⟨htf.toFinset \ stations, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_sdiff, Set.Finite.coe_toFinset, Set.mem_diff] at hx
    exact htK hx.1
  · exact Finset.disjoint_coe.mpr Finset.disjoint_sdiff
  · intro sites cell
    have hmem : ∀ y ∈ t, y ∈ sites := by
      intro y hy
      by_cases h : y ∈ stations
      · exact Or.inl h
      · right
        simp [h, hy]
    have hrad : ∀ s ∈ sites, ∀ x ∈ cell s, dist x s < D / 2 := by
      intro s hs x hx
      obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, x ∈ Metric.ball y (D / 2) := by
        simpa using hcov hx.1
      exact lt_of_le_of_lt (hx.2 y (hmem y hy)) (by rwa [Metric.mem_ball] at hxy)
    refine ⟨?_, fun s hs x hx => (hrad s hs x hx).le, ?_⟩
    · intro x hx
      obtain ⟨y, hy, -⟩ : ∃ y ∈ t, x ∈ Metric.ball y (D / 2) := by
        simpa using hcov hx
      have hF : ((stations ∪ (htf.toFinset \ stations) : Finset X) : Set X) = sites := by
        simp only [Finset.coe_union, sites]
      obtain ⟨s, hs, hmin⟩ := (stations ∪ (htf.toFinset \ stations)).exists_min_image
        (fun s => dist x s) ⟨y, by rw [← Finset.mem_coe, hF]; exact hmem y hy⟩
      refine ⟨s, by rw [← hF]; exact hs, hx, fun u hu => hmin u ?_⟩
      rw [← Finset.mem_coe, hF]
      exact hu
    · intro s hs x hx y hy
      calc dist x y ≤ dist x s + dist y s := dist_triangle_right _ _ _
        _ ≤ D / 2 + D / 2 := add_le_add (hrad s hs x hx).le (hrad s hs y hy).le
        _ = D := by ring
