import OMAStatements.S_mo_220359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  constructor
  · intro u v h
    have hu : u ≠ 0 := by rintro rfl; simp at h
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im]
    have hp := Complex.normSq_pos.mpr hu
    rw [div_sub_div_same]; apply div_pos _ hp; linarith
  · intro u τ hu hτ
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    have hp := Complex.normSq_pos.mpr hu
    simp [Complex.normSq_apply] at hp ⊢
    nlinarith
