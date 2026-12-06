import OMAStatements.S_mo_488551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488551.main := by
  intro K _
  refine ⟨?_, by simp [Matrix.det_fin_two], ?_⟩
  · ext g
    constructor
    · rintro ⟨⟨a, b, c⟩, rfl⟩
      simp [Matrix.det_fin_two]
    · rintro ⟨hd, h11⟩
      refine ⟨⟨g 0 1, 0, g 1 0⟩, ?_⟩
      rw [Matrix.det_fin_two, h11] at hd
      have h00 : g 0 0 = 1 + g 0 1 * g 1 0 := by linear_combination hd
      ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h00]
  · intro a b c h
    have := congrFun (congrFun h 1) 1
    simp at this
