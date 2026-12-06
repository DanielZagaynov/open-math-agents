import OMAStatements.S_mo_424042
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424042.main := by
  intro n u v w hu hv hw hs
  have e : ∀ i, (u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2
      = 3 * ((u i)^2 + (v i)^2 + (w i)^2) - (u i + v i + w i)^2 := fun i => by ring
  have key : ∑ i, ((u i - v i)^2 + (v i - w i)^2 + (w i - u i)^2) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hu, hv, hw, hs]
    norm_num
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp key
  have hi : ∀ i, u i = v i ∧ v i = w i := by
    intro i
    have := h0 i (Finset.mem_univ i)
    have a : (u i - v i)^2 = 0 := by nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
    have b : (v i - w i)^2 = 0 := by nlinarith [sq_nonneg (u i - v i), sq_nonneg (v i - w i), sq_nonneg (w i - u i)]
    constructor
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp a; linarith
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp b; linarith
  exact ⟨funext fun i => (hi i).1, funext fun i => (hi i).2⟩
