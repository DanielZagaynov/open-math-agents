import OMAStatements.S_mo_424653
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_424653.main := by
  intro K _ n m hn hm ζ η s t hζ hη
  have h1 : ζ ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hζ
  have h2 : η ≠ 0 := by
    rintro rfl
    simp [zero_pow hm.ne'] at hη
  refine ⟨by rw [mul_pow, mul_pow, hζ, hη, one_mul, one_mul], by field_simp, by field_simp⟩
