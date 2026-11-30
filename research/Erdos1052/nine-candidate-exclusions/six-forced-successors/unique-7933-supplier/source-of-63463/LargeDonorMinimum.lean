import Mathlib

/-! A lower bound for a finite collection of ordinary prime sources. -/

namespace Erdos1052LargeDonor

/-- Successively descending to a smaller entry must end at a vertex whose successor
reaches the cutoff or has z as a divisor. Every vertex inherits the resulting lower bound. -/
theorem minimum_of_descent {Q : Finset ℕ} {z M : ℕ}
    (step : ∀ q ∈ Q, M ≤ q+1 ∨ z ∣ q+1 ∨ ∃ d ∈ Q, d<q)
    {q : ℕ} (hq : q∈Q) : min M z ≤ q+1 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases step q hq with high | divides | ⟨d,hd,lt⟩
    · exact (min_le_left _ _).trans high
    · exact (min_le_right _ _).trans (Nat.le_of_dvd (by omega) divides)
    · exact (ih d lt hd).trans (by omega)

end Erdos1052LargeDonor

#print axioms Erdos1052LargeDonor.minimum_of_descent
