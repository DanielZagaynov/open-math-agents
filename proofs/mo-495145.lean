import OMAStatements.S_mo_495145
import Mathlib

theorem OMA.sin_half (a : ℝ) (h : Real.sin a = 1/2) : ∃ m : ℤ, a * 6 = Real.pi * (2*m+1) := by
  rw [← Real.sin_pi_div_six, Real.sin_eq_sin_iff] at h
  obtain ⟨k, hk | hk⟩ := h
  · refine ⟨-6*k, ?_⟩
    push_cast
    linarith
  · refine ⟨6*k+2, ?_⟩
    push_cast
    linarith

theorem OMA.no_sol (a b : ℝ) (ha : Real.sin a = 1/2) (hb : Real.sin b = 1/2)
    (h : a^2 = 2*b^2) : False := by
  obtain ⟨m, hm⟩ := OMA.sin_half a ha
  obtain ⟨l, hl⟩ := OMA.sin_half b hb
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (Real.pi * (2*m+1))^2 = 2 * (Real.pi * (2*l+1))^2 := by
    rw [← hm, ← hl]; nlinarith [h]
  have h2 : ((2*m+1:ℤ):ℝ)^2 = 2 * ((2*l+1 : ℤ):ℝ)^2 := by
    push_cast
    have hp2 : Real.pi^2 ≠ 0 := pow_ne_zero 2 hpi
    apply mul_left_cancel₀ hp2
    linear_combination h1
  have h3 : (2*m+1)^2 = 2*(2*l+1)^2 := by exact_mod_cast h2
  have h4 := congrArg (· % 2) h3
  simp [pow_two, Int.add_emod, Int.mul_emod] at h4

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495145.main) := by
  intro H
  set p : MvPolynomial (Fin 2 ⊕ Fin 2) ℤ :=
    4 * (MvPolynomial.X (Sum.inl 0) ^ 2 - 2 * MvPolynomial.X (Sum.inl 1) ^ 2) ^ 2
      + (2 * MvPolynomial.X (Sum.inr 0) - 1) ^ 2 + (2 * MvPolynomial.X (Sum.inr 1) - 1) ^ 2 with hp
  have ev : ∀ f : Fin 2 ⊕ Fin 2 → ℝ, MvPolynomial.aeval f p =
      4 * (f (Sum.inl 0) ^ 2 - 2 * f (Sum.inl 1) ^ 2) ^ 2
        + (2 * f (Sum.inr 0) - 1) ^ 2 + (2 * f (Sum.inr 1) - 1) ^ 2 := by
    intro f
    simp [hp]
  obtain ⟨R, hR⟩ := H 2 p (by
    intro x
    rw [ev]
    simp only [Sum.elim_inl, Sum.elim_inr]
    by_contra hneg
    push Not at hneg
    have e1 : (x 0 ^ 2 - 2 * x 1 ^ 2) = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 - 2 * x 1 ^ 2), sq_nonneg (2 * Real.sin (x 0) - 1), sq_nonneg (2 * Real.sin (x 1) - 1)]
    have e2 : 2 * Real.sin (x 0) - 1 = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 - 2 * x 1 ^ 2), sq_nonneg (2 * Real.sin (x 0) - 1), sq_nonneg (2 * Real.sin (x 1) - 1)]
    have e3 : 2 * Real.sin (x 1) - 1 = 0 := by nlinarith [sq_nonneg (x 0 ^ 2 - 2 * x 1 ^ 2), sq_nonneg (2 * Real.sin (x 0) - 1), sq_nonneg (2 * Real.sin (x 1) - 1)]
    exact OMA.no_sol (x 0) (x 1) (by linarith) (by linarith) (by linarith))
  set t : ℝ := |R| + 1 with ht
  have htpos : 0 < t := by positivity
  have key := hR ![Real.sqrt 2 * t, t] ![1/2, 1/2] (by
    have : ‖(![Real.sqrt 2 * t, t] : Fin 2 → ℝ) 1‖ ≤ ‖(![Real.sqrt 2 * t, t] : Fin 2 → ℝ)‖ :=
      norm_le_pi_norm _ 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs, abs_of_pos htpos] at this
    have : R < t := by rw [ht]; linarith [le_abs_self R]
    linarith) (by
    intro i
    fin_cases i <;> simp <;> norm_num)
  rw [ev] at key
  simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, hs] at key
  norm_num at key
