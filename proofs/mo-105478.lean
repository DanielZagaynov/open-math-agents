import OMAStatements.S_mo_105478
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105478.main) := by
  intro h
  let m : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y => ![x 0 * y 0 - x 1 * y 1, -(x 0 * y 1 + x 1 * y 0)])
      (by intros; ext i; fin_cases i <;> simp <;> ring)
      (by intros; ext i; fin_cases i <;> simp <;> ring)
      (by intros; ext i; fin_cases i <;> simp <;> ring)
      (by intros; ext i; fin_cases i <;> simp <;> ring)
  have hc : ∀ x y, m x y = m y x := by
    intro x y; ext i; fin_cases i <;> simp [m] <;> ring
  have hz : ∀ x y, m x y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [m] at h0 h1
    have key : (x 0 ^ 2 + x 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp key with hx | hy
    · left; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    · right; ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  obtain ⟨_, e, he⟩ := h 2 m hc hz
  have a := congrFun (he ![1, 0]).1 0
  have b := congrFun (he ![0, 1]).1 1
  simp [m] at a b
  linarith
