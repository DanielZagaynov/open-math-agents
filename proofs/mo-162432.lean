import OMAStatements.S_mo_162432
import Mathlib

theorem OMA.redA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_neg, map_one]

theorem OMA.redB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem OMA.sixth : ∀ e : Matrix (Fin 2) (Fin 2) (ZMod 2), e * e = e →
        e * !![0, 1; 1, 0] = !![0, 1; 1, 0] * e → e = 0 ∨ e = 1 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], !![1, -1; 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [OMA.redA]
    refine ⟨!![1, 0; 0, 0], ?_, ?_, ?_, ?_⟩ <;> decide
  · rw [OMA.redB]; exact OMA.sixth
