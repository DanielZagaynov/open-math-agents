import OMAStatements.S_mo_301947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301947.main := by
  have h : ModularGroup.S = OMA.S_mo_301947.S := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h2 : ModularGroup.T = OMA.S_mo_301947.T := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [← h, ← h2]
  exact SpecialLinearGroup.SL2Z_generators
