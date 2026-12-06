import OMAStatements.S_arxiv_1901_02140
import Mathlib

open OMA.S_arxiv_1901_02140 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1901_02140.main := by
  intro r d t m μ hr hmu hd ht htd h1 h2 avg
  refine ⟨by exact_mod_cast ht, by positivity, ?_⟩
  have hr0 : (0:ℝ) < r := by have : (10:ℝ) ≤ r := by exact_mod_cast hr
                             linarith
  have hμ : 0 < μ := (Real.sqrt_nonneg _).trans_lt hmu
  have hμr : (r:ℝ) < μ ^ 2 := by
    have := Real.sq_sqrt hr0.le
    nlinarith [Real.sqrt_nonneg (r:ℝ)]
  set s := Real.sqrt (μ ^ 2 - r) with hs
  have hs2 : s ^ 2 = μ ^ 2 - r := Real.sq_sqrt (by linarith)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set M := ∑ i, (m i : ℝ) with hM
  set Sq := ∑ i, (m i : ℝ) ^ 2 with hSq
  have hsum : ∑ i, (m i : ℝ) * ((m i : ℝ) + 1) = Sq + M := by
    rw [hSq, hM, ← Finset.sum_add_distrib]; congr 1; ext i; ring
  rw [hsum] at h2
  have ht0 : (0:ℝ) < t := by exact_mod_cast ht
  have hCS : M ^ 2 ≤ r * Sq := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin r))) (f := fun i => (m i : ℝ))
    simpa using this
  have h1' : μ * d - M ≤ t * s := by
    rw [div_le_iff₀ ht0] at h1; linarith
  have h2' : (t:ℝ) * (t + 1) - 4 < (d + 2) * (d + 1) - (Sq + M) := lt_of_le_of_lt (le_max_left _ _) h2
  have hd0 : (0:ℝ) ≤ d := by positivity
  set X := (M + t * s) / μ with hX
  have hdX : (d:ℝ) ≤ X := by rw [hX, le_div_iff₀ hμ]; linarith
  have hmono : ((d:ℝ) + 2) * (d + 1) ≤ (X + 2) * (X + 1) := by nlinarith
  have hA : r * avg ^ 2 ≤ Sq := by
    show (r:ℝ) * (M / r) ^ 2 ≤ Sq
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hB : r * avg = M := by show (r:ℝ) * (M / r) = M; field_simp
  have key : quadratic r μ avg t = (X + 1) * (X + 2) - (t ^ 2 + t - 4) - r * avg ^ 2 - r * avg := by
    unfold quadratic
    rw [← hs, hX]
    rw [← hB]
    field_simp
    linear_combination (-(t:ℝ)^2) * hs2
  rw [key]
  nlinarith
