import OMAStatements.S_mo_403543
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403543.main := by
  intro a b c d A B M hA hB ha hc hb hd hsize hcong
  have h1 : |a * d| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hd (abs_nonneg _) hA
  have h2 : |c * b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hc hb (abs_nonneg _) hA
  have h3 : |a * d - c * b| ≤ |a * d| + |c * b| := abs_sub _ _
  have h4 : |a * d - c * b| < M := by linarith
  have h5 := Int.eq_zero_of_abs_lt_dvd hcong h4
  linarith
