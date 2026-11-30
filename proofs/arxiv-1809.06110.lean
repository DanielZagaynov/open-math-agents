import OMAStatements.S_arxiv_1809_06110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_06110.main := by
  intro Q hS hT ⟨c, h⟩
  have e : ∀ i j, (35:ℝ) * (OMA.S_arxiv_1809_06110.firstProjection * Q * OMA.S_arxiv_1809_06110.firstProjection) i j - 10 * (OMA.S_arxiv_1809_06110.firstProjection * Q) i j - 10 * (Q * OMA.S_arxiv_1809_06110.firstProjection) i j + 2 * Q i j = c * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    intro i j
    have := congrFun (congrFun h i) j
    simpa using this
  simp only [OMA.S_arxiv_1809_06110.firstProjection, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] at e
  have hs : ∀ i j, Q i j = Q j i := fun i j => (hS.apply j i)
  simp [Matrix.trace, Fin.sum_univ_three] at hT
  have e00 := e 0 0
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e11 := e 1 1
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have e22 := e 2 2
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hs 0 1, hs 0 2, hs 1 2]
