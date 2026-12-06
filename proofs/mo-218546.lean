import OMAStatements.S_mo_218546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hne : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    subst this; simp at hz
  rw [Complex.div_im]
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  simp [Complex.normSq_apply] at hz hpos ⊢
  exact div_lt_div_of_pos_right (by nlinarith) hpos
