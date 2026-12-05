import OMAStatements.S_mo_392907
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := by
  intro f K hf x h hh
  have hp : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ hp]
  have h1 := hf (x - h) x
  have h2 := hf (x + h) x
  simp only [sub_sub_cancel_left, add_sub_cancel_left, abs_neg] at h1 h2
  calc |f (x - h) + f (x + h) - 2 * f x|
      = |(f (x - h) - f x) + (f (x + h) - f x)| := by ring_nf
    _ ≤ |f (x - h) - f x| + |f (x + h) - f x| := abs_add_le _ _
    _ ≤ 2 * K * |h| := by linarith
