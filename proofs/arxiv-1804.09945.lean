import OMAStatements.S_arxiv_1804_09945
import Mathlib

open OMA.S_arxiv_1804_09945 in
theorem OMA.normsq_eq {n : ℕ} (p μ : ℝ) (ξ : EuclideanSpace ℝ (Fin n × Fin n))
    (hs : 0 ≤ μ + ‖ξ‖ ^ 2) :
    ‖strainMap p μ ξ‖ ^ 2 = (μ + ‖ξ‖ ^ 2) ^ ((p - 2) / 2) * ‖ξ‖ ^ 2 := by
  unfold strainMap
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs _), mul_pow,
    ← Real.rpow_mul_natCast hs]
  congr 2
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_09945.main := by
  intro p hp
  refine ⟨?_, ?_⟩
  · intro n ξ
    rw [OMA.normsq_eq p 0 ξ (by positivity), zero_add]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h | h
    · rw [← h]
      simp
      rw [Real.zero_rpow (by linarith)]
    · have hr := h
      rw [← Real.rpow_natCast_mul (norm_nonneg ξ)]
      rw [show ((‖ξ‖ ^ 2 : ℝ)) = ‖ξ‖ ^ ((2:ℕ):ℝ) by rw [Real.rpow_natCast]]
      rw [← Real.rpow_add hr]
      congr 1
      push_cast
      ring
  · refine ⟨2 + 2 ^ (p / 2), by positivity, ?_⟩
    intro n μ hμ ξ
    set r := ‖ξ‖ with hrdef
    have hs : 0 < μ + r ^ 2 := by positivity
    have hV := OMA.normsq_eq p μ ξ hs.le
    rw [← hrdef] at hV
    rw [hV]
    have hid : (μ + r ^ 2) ^ (p / 2) = (μ + r ^ 2) ^ (p / 2 - 1) * (μ + r ^ 2) := by
      conv_lhs => rw [show p / 2 = (p / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hs, Real.rpow_one]
    have he : (p - 2) / 2 = p / 2 - 1 := by ring
    rw [he]
    have hA : 0 ≤ (μ + r ^ 2) ^ (p / 2 - 1) := Real.rpow_nonneg hs.le _
    have hM : 0 ≤ μ ^ (p / 2) := Real.rpow_nonneg hμ.le _
    have h2 : 0 ≤ (2:ℝ) ^ (p / 2) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hid]; nlinarith
    · rw [hid]; ring
    · have hVn : 0 ≤ (μ + r ^ 2) ^ (p / 2 - 1) * r ^ 2 := by positivity
      rcases le_or_gt μ (r ^ 2) with hc | hc
      · rw [hid]
        have : (μ + r ^ 2) ^ (p / 2 - 1) * (μ + r ^ 2) ≤ 2 * ((μ + r ^ 2) ^ (p / 2 - 1) * r ^ 2) := by
          nlinarith
        nlinarith
      · have hle : (μ + r ^ 2) ^ (p / 2) ≤ (2 * μ) ^ (p / 2) :=
          Real.rpow_le_rpow hs.le (by linarith) (by linarith)
        rw [Real.mul_rpow (by norm_num) hμ.le] at hle
        nlinarith
