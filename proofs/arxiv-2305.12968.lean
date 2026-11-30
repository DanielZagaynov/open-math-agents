import OMAStatements.S_arxiv_2305_12968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12968.main := by
  intro r
  simp only []
  generalize star r = s
  refine ⟨?_, fun hd => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · have hd' : 1 - s * r ≠ 0 := by rwa [mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
