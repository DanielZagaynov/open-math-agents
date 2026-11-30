import OMAStatements.S_arxiv_2105_06472
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06472.main := by
  intro a b c d M h
  have hdet : (1 + a) * (1 + d) - b * c = 1 := by
    have h' := h
    simp only [M, Matrix.det_fin_two_of] at h'
    exact h'
  refine ⟨?_, by linarith⟩
  rw [Matrix.inv_def, h, Ring.inverse_one, one_smul]
  simp only [M, Matrix.adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
