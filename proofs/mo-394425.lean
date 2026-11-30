import OMAStatements.S_mo_394425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394425.main := by
  intro K _ n x y b
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, ← pow_mul, mul_comm]
  · rw [h, ← pow_mul, mul_comm]
    ring
