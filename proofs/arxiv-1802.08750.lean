import OMAStatements.S_arxiv_1802_08750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1802_08750.main := by
  intro A B c hA hAB hB hc
  apply csSup_le
  · exact ⟨_, ⟨(0, c), ⟨le_refl 0, by simp [abs_of_pos hc]⟩, rfl⟩⟩
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [OMA.S_arxiv_1802_08750.spectralRatio]
    have hs : 0 < |y| := lt_of_lt_of_le hc hy
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ x + |y| := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [sq_abs y, abs_nonneg y, mul_nonneg hx (abs_nonneg y)]
    have ht : 1 ≤ |y| / c := (one_le_div hc).mpr hy
    have hden : 0 < (1 + B * x) * |y| := by positivity
    rw [div_le_iff₀ hden]
    have key : (A + 1 / c) * ((1 + B * x) * |y|)
        = A * |y| + A * (B * x * |y|) + (1 + B * x) * (|y| / c) := by
      field_simp
    rw [key]
    have h1 : A * Real.sqrt (x ^ 2 + y ^ 2) ≤ A * (x + |y|) :=
      mul_le_mul_of_nonneg_left hsq hA
    have h2 : 0 ≤ A * (B * x * |y|) := by positivity
    have h3 : (1 + B * x) * 1 ≤ (1 + B * x) * (|y| / c) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    have h4 : A * x ≤ B * x := mul_le_mul_of_nonneg_right hAB hx
    nlinarith
