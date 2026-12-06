import OMAStatements.S_mo_138630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x h0 h1
  have h2 : (1 - u) ≠ 0 := by linarith
  have h3 : u ≠ 0 := by linarith
  constructor <;> field_simp <;> ring
