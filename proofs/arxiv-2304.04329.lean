import OMAStatements.S_arxiv_2304_04329
import Mathlib

open OMA.S_arxiv_2304_04329 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04329.main := by
  intro ε ρ μ hε hρ hμ
  obtain ⟨he0, he1⟩ := hε
  have hsr : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
  have hsm : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hdet : (diffusionMatrix ε ρ μ).det =
      (1 + ε)^2 -
        (cutoff (1 / ε) (Real.sqrt ρ) * cutoff (1 / ε) (Real.sqrt μ) /
          (Real.sqrt ρ * Real.sqrt μ)) * (cutoff 1 (Real.sqrt (ρ * μ)))^2 := by
    unfold diffusionMatrix
    rw [Matrix.det_fin_two_of]
    field_simp
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have hA0 : 0 ≤ cutoff (1 / ε) (Real.sqrt ρ) := by
    unfold cutoff
    exact le_min (by positivity) (le_max_left _ _)
  have hA1 : cutoff (1 / ε) (Real.sqrt ρ) ≤ Real.sqrt ρ := by
    unfold cutoff
    rw [max_eq_right (Real.sqrt_nonneg _)]
    exact min_le_right _ _
  have hB0 : 0 ≤ cutoff (1 / ε) (Real.sqrt μ) := by
    unfold cutoff
    exact le_min (by positivity) (le_max_left _ _)
  have hB1 : cutoff (1 / ε) (Real.sqrt μ) ≤ Real.sqrt μ := by
    unfold cutoff
    rw [max_eq_right (Real.sqrt_nonneg _)]
    exact min_le_right _ _
  have hC0 : 0 ≤ cutoff 1 (Real.sqrt (ρ * μ)) := by
    unfold cutoff
    exact le_min (by norm_num) (le_max_left _ _)
  have hC1 : cutoff 1 (Real.sqrt (ρ * μ)) ≤ 1 := by
    unfold cutoff
    exact min_le_left _ _
  have hX0 : 0 ≤ cutoff (1 / ε) (Real.sqrt ρ) * cutoff (1 / ε) (Real.sqrt μ) /
          (Real.sqrt ρ * Real.sqrt μ) := by positivity
  have hX1 : cutoff (1 / ε) (Real.sqrt ρ) * cutoff (1 / ε) (Real.sqrt μ) /
          (Real.sqrt ρ * Real.sqrt μ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact mul_le_mul hA1 hB1 hB0 hsr.le
  have hC2 : (cutoff 1 (Real.sqrt (ρ * μ)))^2 ≤ 1 := by nlinarith
  have hC20 : 0 ≤ (cutoff 1 (Real.sqrt (ρ * μ)))^2 := by positivity
  nlinarith [mul_le_mul hX1 hC2 hC20 zero_le_one]
