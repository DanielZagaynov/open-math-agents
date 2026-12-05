import OMAStatements.S_mo_371771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ Δ a b c d e f u v w z A B hcurv
  have h01 := hcurv 0 1
  have h11 := hcurv 1 1
  simp only [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const] at h01 h11
  have key : E*(u*N - w*M) + F*(v*N - z*M) = L*N - M^2 := by
    simp only [u, v, w, z, Δ]
    field_simp
    ring
  congr 1
  linear_combination E*h01 + F*h11 + key
