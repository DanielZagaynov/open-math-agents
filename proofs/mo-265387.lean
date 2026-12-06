import OMAStatements.S_mo_265387
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f h
  by_contra hf
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h'; push_neg at h'; exact hf (LinearMap.ext h')
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 (h Set.univ)
  have := hC ⟨((|C| + 1) / f v) • v, trivial, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Real.norm_eq_abs] at this
  linarith [le_abs_self (|C| + 1), le_abs_self C]
