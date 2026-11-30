import OMAStatements.S_arxiv_2607_04575
import Mathlib

open OMA.S_arxiv_2607_04575 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_04575.main := by
  intro n hn μ hμ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set N : ℝ := (n : ℝ) with hN
  set d : ℝ := N + μ with hd
  have hd1 : 0 < d - 1 := by rw [hd]; linarith
  have hQ : 0 ≤ d ^ 2 + 10 * d - 7 := by nlinarith
  set s := Real.sqrt (d ^ 2 + 10 * d - 7) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = d ^ 2 + 10 * d - 7 := Real.sq_sqrt hQ
  have hfu : fujita N = (N + 2) / N := by
    unfold fujita; field_simp
  have hst : strauss d = (d + 1 + s) / (2 * (d - 1)) := rfl
  have key : N ^ 2 * s ^ 2 - (d * (N + 4) - 3 * N - 4) ^ 2
      = 8 * (d - 1) * ((2 * N ^ 2 + 3 * N + 2) - d * (N + 2)) := by
    rw [hs2]; ring
  have hc : crossover N = (N ^ 2 + N + 2) / (N + 2) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · apply max_eq_left
    rw [hfu, hst, div_le_div_iff₀ hnpos (by linarith)]
    rw [hc, le_div_iff₀ (by linarith)] at h
    have hT : 0 ≤ (2 * N ^ 2 + 3 * N + 2) - d * (N + 2) := by rw [hd]; nlinarith
    have hk : 0 ≤ N ^ 2 * s ^ 2 - (d * (N + 4) - 3 * N - 4) ^ 2 := by
      rw [key]; have := mul_nonneg hd1.le hT; nlinarith
    by_contra hcon
    push_neg at hcon
    have h1 : N * s < d * (N + 4) - 3 * N - 4 := by nlinarith
    have h2 : 0 ≤ N * s := mul_nonneg hnpos.le hs0
    nlinarith [mul_pos (by linarith : (0:ℝ) < d * (N + 4) - 3 * N - 4 - N * s)
      (by linarith : (0:ℝ) < d * (N + 4) - 3 * N - 4 + N * s)]
  · apply max_eq_right
    rw [hfu, hst, div_le_div_iff₀ (by linarith) hnpos]
    rw [hc, div_le_iff₀ (by linarith)] at h
    have hT : (2 * N ^ 2 + 3 * N + 2) - d * (N + 2) ≤ 0 := by rw [hd]; nlinarith
    have hk : N ^ 2 * s ^ 2 - (d * (N + 4) - 3 * N - 4) ^ 2 ≤ 0 := by
      rw [key]; have := mul_nonpos_of_nonneg_of_nonpos hd1.le hT; nlinarith
    have hR : 0 < d * (N + 4) - 3 * N - 4 := by
      have hdT : (2 * N ^ 2 + 3 * N + 2) ≤ d * (N + 2) := by linarith
      nlinarith
    by_contra hcon
    push_neg at hcon
    have h1 : d * (N + 4) - 3 * N - 4 < N * s := by nlinarith
    nlinarith [mul_pos (by linarith : (0:ℝ) < N * s - (d * (N + 4) - 3 * N - 4))
      (by linarith : (0:ℝ) < N * s + (d * (N + 4) - 3 * N - 4))]
