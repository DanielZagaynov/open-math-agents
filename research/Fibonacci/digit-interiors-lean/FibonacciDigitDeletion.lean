import FibUnitApplication
import DiophantineApproximation.UnitEquationSeveral

namespace FibonacciDigitDeletion

open scoped BigOperators

/-- The finite-term cover for a finitely generated subgroup follows from
Stephan's formalization of the several-variable number-field unit equation. -/
theorem number_field_cover (F : Type) [Field F] [NumberField F] : coverProperty F := by
  intro k Γ fg
  obtain ⟨S, hS⟩ := NumberField.exists_finset_le_unit fg
  obtain ⟨V, finite, covers⟩ :=
    NumberField.exists_finite_forall_exists_mul_mem (K := F) S (fun _ : Fin k => (1 : Fˣ))
  refine ⟨V, finite, ?_⟩
  intro x hx hsum
  obtain ⟨i, hi⟩ := covers x (fun i => hS (hx i)) (by simpa only [Units.val_one, one_mul] using hsum)
  exact ⟨i, by simpa only [Units.val_one, one_mul] using hi⟩

/-- The full decimal finiteness conjecture of OEIS A077371. -/
theorem finite_fibonacci_interiors :
    {n : ℕ | (∃ i : ℕ, Nat.fib i = n) ∧
      ∃ j : ℕ, Nat.fib j = (n % 10 ^ ((Nat.digits 10 n).length - 1)) / 10}.Finite := by
  obtain ⟨h₀,h₁⟩ := decimal_hypotheses (number_field_cover K)
  exact OMA.R_oeis_a077371_R1.main h₀ h₁

/-- Decimal integers with both Fibonacci interior and Fibonacci exterior,
as in the formal statement of OEIS A077373. -/
theorem finite_fibonacci_interiors_and_exteriors :
    {n : ℕ | (∃ i : ℕ, Nat.fib i = n) ∧
      (∃ j : ℕ, Nat.fib j =
        if n < 10 then n else 10 * (n / 10 ^ ((Nat.digits 10 n).length - 1)) + n % 10) ∧
      ∃ j : ℕ, Nat.fib j = (n % 10 ^ ((Nat.digits 10 n).length - 1)) / 10}.Finite := by
  apply finite_fibonacci_interiors.subset
  rintro n ⟨hf, _, hi⟩
  exact ⟨hf, hi⟩

end FibonacciDigitDeletion

#print axioms FibonacciDigitDeletion.finite_fibonacci_interiors
#print axioms FibonacciDigitDeletion.finite_fibonacci_interiors_and_exteriors
