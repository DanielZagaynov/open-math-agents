import OMAStatements.S_mo_466094
import Mathlib

theorem OMA.coeff_eq (k : ℕ) :
    (1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 +
      Polynomial.X ^ 4 : Polynomial ℕ).coeff k =
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 2 else
        if k = 3 then 2 else if k = 4 then 1 else 0 := by
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_pow,
    Polynomial.coeff_ofNat_mul, Polynomial.coeff_X]
  split_ifs <;> first | omega | rfl | simp_all

theorem OMA.ball_univ : ∀ k, 4 ≤ k → OMA.S_mo_466094.ball 2 k = Finset.univ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [OMA.S_mo_466094.ball, ih]
    exact Finset.eq_univ_of_forall (fun x => Finset.mem_union_left _ (Finset.mem_univ x))

theorem OMA.solution : type_of% @OMA.S_mo_466094.main := by
  intro k
  rw [OMA.coeff_eq]
  by_cases h : k ≤ 4
  · interval_cases k <;> decide +kernel
  · have h1 : OMA.S_mo_466094.ball 2 k = Finset.univ := OMA.ball_univ k (by omega)
    have h2 : OMA.S_mo_466094.ball 2 (k-1) = Finset.univ := OMA.ball_univ (k-1) (by omega)
    unfold OMA.S_mo_466094.sphere
    rw [if_neg (by omega), h1, h2]
    have e0 : ¬ k = 0 := by omega
    have e1 : ¬ k = 1 := by omega
    have e2 : ¬ k = 2 := by omega
    have e3 : ¬ k = 3 := by omega
    have e4 : ¬ k = 4 := by omega
    simp [e0, e1, e2, e3, e4]
