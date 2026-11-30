import OMAStatements.S_arxiv_1909_04872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_04872.main := by
  intro E _ _ _ _ _ _ _ _ e he u
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp he)
  have hn : 0 ≤ ‖u‖ := norm_nonneg u
  set t : ℝ := r / (2 * (‖u‖ + 1)) with ht_def
  have ht : 0 < t := by positivity
  have htu : t * ‖u‖ < r := by
    have h1 : t * (‖u‖ + 1) = r / 2 := by
      rw [ht_def]; field_simp
    nlinarith
  have hmem : e - t • u ∈ Metric.ball e r := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htu
  have h0 : (0 : E) ≤ e - t • u := hball hmem
  refine ⟨t⁻¹, inv_pos.mpr ht, ?_⟩
  have heq : t⁻¹ • e - u = t⁻¹ • (e - t • u) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  show (0 : E) ≤ t⁻¹ • e - u
  rw [heq]
  exact smul_nonneg (inv_nonneg.mpr ht.le) h0
