import OMAStatements.S_mo_307496
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307496.main := by
  intro x y
  have h := sq_abs x
  refine ⟨by ring, fun h1 => ?_, fun h1 => ?_⟩
  · have : x^2 ≤ 1 := by nlinarith [abs_nonneg x]
    nlinarith [sq_nonneg x]
  · have : 1 ≤ x^2 := by nlinarith [abs_nonneg x]
    nlinarith [sq_nonneg x]
