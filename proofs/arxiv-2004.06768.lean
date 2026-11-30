import OMAStatements.S_arxiv_2004_06768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06768.main := by
  intro d _
  have h1 : (∑ p ∈ d.divisorsAntidiagonal, 48 * ((p.1 : ℤ) ^ 4 - 1) * (p.2 : ℤ)) =
      ∑ p ∈ d.divisorsAntidiagonal, (48 * (d : ℤ) * (p.1 : ℤ) ^ 3 - 48 * (p.2 : ℤ)) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have : ((p.1 * p.2 : ℕ) : ℤ) = (d : ℤ) := by rw [hp.1]
    push_cast at this
    rw [← this]; ring
  have h3 : (∑ p ∈ d.divisorsAntidiagonal, (p.1 : ℤ) ^ 3) = (ArithmeticFunction.sigma 3 d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (fun a _ => (a : ℤ) ^ 3), ArithmeticFunction.sigma_apply]
    push_cast; rfl
  have h4 : (∑ p ∈ d.divisorsAntidiagonal, (p.2 : ℤ)) = (ArithmeticFunction.sigma 1 d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ b => (b : ℤ)), ArithmeticFunction.sigma_apply]
    push_cast; simp
  rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h4]
  ring
