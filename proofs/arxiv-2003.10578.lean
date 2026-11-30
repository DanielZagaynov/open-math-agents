import OMAStatements.S_arxiv_2003_10578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_10578.main := by
  intro n _ μ δ p _ _ hp
  unfold OMA.S_arxiv_2003_10578.gammaS OMA.S_arxiv_2003_10578.gammaF
  set s := √δ
  have key : (2 + ((n : ℝ) + μ + 1) * p - ((n : ℝ) + μ - 1) * p ^ 2)
      - 2 * p * (2 - ((n : ℝ) + (μ - 1 - s) / 2) * (p - 1))
      = (p - 1) * (((n : ℝ) - s) * p - 2) := by ring
  have hp1 : 0 < p - 1 := by linarith
  constructor
  · intro h
    have h2 : ((n : ℝ) - s) * p < 2 := by
      by_contra hc
      rw [not_lt] at hc
      have : 0 ≤ (p - 1) * (((n : ℝ) - s) * p - 2) := mul_nonneg hp1.le (by linarith)
      linarith
    rcases le_or_gt (n : ℝ) s with hm | hm
    · exact Or.inl hm
    · right
      have hm' : 0 < (n : ℝ) - s := by linarith
      refine ⟨?_, hm, ?_⟩
      · nlinarith
      · rw [lt_div_iff₀ hm']; linarith
  · intro h
    have h2 : ((n : ℝ) - s) * p < 2 := by
      rcases h with hm | ⟨_, hm, hlt⟩
      · nlinarith
      · have hm' : 0 < (n : ℝ) - s := by linarith
        rw [lt_div_iff₀ hm'] at hlt; linarith
    have : (p - 1) * (((n : ℝ) - s) * p - 2) < 0 := mul_neg_of_pos_of_neg hp1 (by linarith)
    linarith
