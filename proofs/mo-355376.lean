import OMAStatements.S_mo_355376
import Mathlib

open scoped Matrix.Norms.Frobenius

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355376.main) := by
  intro h
  have hH : OMA.S_mo_355376.hessianMatrix
      (0 : OMA.S_mo_355376.Coordinates 1 →L[ℝ] OMA.S_mo_355376.Coordinates 1 →L[ℝ] ℝ) = 0 := by
    ext i j
    simp [OMA.S_mo_355376.hessianMatrix]
  have := h 1 Set.univ (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 1 one_ne_zero
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (fun x _ => hasFDerivWithinAt_const _ _ _)
    (fun x _ => by rw [hH]; simpa using Matrix.PosSemidef.one)
    0 (Set.mem_univ _)
  rw [hH] at this
  simp at this
  linarith
