import OMAStatements.S_mo_310913
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_310913.main := by
  intro p D hp hp1 hD
  refine ⟨?_, ?_⟩
  · intro a b c d h
    obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4⟩ := h
    apply mul_le_mul_of_nonneg_left _ hD
    rw [abs_le]
    constructor <;> linarith
  · rcases le_total p (1/2) with h | h
    · refine ⟨p, 1/2 - p, 0, 1/2, ?_, ?_⟩
      · refine ⟨hp, ?_, le_refl _, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [abs_of_nonpos (by linarith)]
        ring
    · refine ⟨1/2, 0, p - 1/2, 1 - p, ?_, ?_⟩
      · refine ⟨?_, le_refl _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
      · rw [abs_of_nonneg (by linarith)]
        ring
