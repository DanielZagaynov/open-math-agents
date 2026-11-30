import OMAStatements.S_arxiv_2611_01260
import Mathlib

open OMA.S_arxiv_2611_01260 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_01260.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun q ε δ L h h1 h2 => ?_, fun k => ?_⟩
  · simp only [Nat.add_sub_cancel] at h
    rw [div_eq_div_iff h1 h2]
    have hs : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have e1 : ((-1 : ℂ) ^ (m+1)) = -((-1) ^ m) := by rw [pow_succ]; ring
    rw [e1]
    generalize ((-1 : ℂ) ^ m) = s at *
    linear_combination s * h - ε ^ (m+1) * hs
  · ext d
    rcases d with _ | d
    · simp [signedPolylog]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [signedPolylog, PowerSeries.coeff_mk]
      simp
      ring
