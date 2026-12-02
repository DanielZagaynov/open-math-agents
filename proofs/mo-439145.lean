import OMAStatements.S_mo_439145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439145.main := by
  intro d h0 h
  exact Pell.exists_of_not_isSquare h0 h
