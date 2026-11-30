import OMAStatements.S_mo_53542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
  intro n A hA I J
  have hI : (I.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ I).trans (by simp)
  have hJ : (J.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ J).trans (by simp)
  have h0I : (0 : ℝ) ≤ I.card := by positivity
  have h0J : (0 : ℝ) ≤ J.card := by positivity
  calc |∑ i ∈ I, ∑ j ∈ J, (A i j - 1/2)|
      ≤ ∑ i ∈ I, ∑ j ∈ J, |A i j - 1/2| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ I, ∑ j ∈ J, (1/2 : ℝ) := by
        gcongr with i _ j _
        rw [abs_le]
        constructor <;> linarith [(hA i j).1, (hA i j).2]
    _ = (I.card * J.card) / 2 := by simp; ring
    _ ≤ (n : ℝ)^2/2 := by nlinarith
