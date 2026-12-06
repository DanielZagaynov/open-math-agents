import OMAStatements.S_mo_513505
import Mathlib

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_513505.main := by
  intro a b C r h x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩ u v hu hv huv
  refine ⟨u * s + v * t, ?_, ?_⟩
  · exact (convex_Icc a b) hs ht hu hv huv
  · rw [mem_closedBall, dist_eq_norm] at *
    have key := h s hs t ht u v hu hv huv
    have e : u • x + v • y - C (u * s + v * t) =
        (u • (x - C s) + v • (y - C t)) + (u • C s + v • C t - C (u * s + v * t)) := by
      simp only [smul_sub]; abel
    rw [e]
    calc _ ≤ ‖u • (x - C s) + v • (y - C t)‖ + ‖u • C s + v • C t - C (u * s + v * t)‖ := norm_add_le _ _
      _ ≤ (u * ‖x - C s‖ + v * ‖y - C t‖) + _ := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
