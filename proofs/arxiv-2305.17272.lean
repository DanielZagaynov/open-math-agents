import OMAStatements.S_arxiv_2305_17272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_17272.main := by
  intro n C hC hne hconv
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩, Metric.lipschitz_infDist_pt C⟩
  obtain ⟨p, hp, hpx⟩ := hC.exists_infDist_eq_dist hne x
  obtain ⟨q, hq, hqy⟩ := hC.exists_infDist_eq_dist hne y
  have hm : a • p + b • q ∈ C := hconv hp hq ha hb hab
  calc Metric.infDist (a • x + b • y) C
      ≤ dist (a • x + b • y) (a • p + b • q) := Metric.infDist_le_dist_of_mem hm
    _ = ‖a • (x - p) + b • (y - q)‖ := by
        rw [dist_eq_norm]; congr 1; simp only [smul_sub]; abel
    _ ≤ ‖a • (x - p)‖ + ‖b • (y - q)‖ := norm_add_le _ _
    _ = a • Metric.infDist x C + b • Metric.infDist y C := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          hpx, hqy, dist_eq_norm, dist_eq_norm, smul_eq_mul, smul_eq_mul]
