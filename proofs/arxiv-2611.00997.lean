import OMAStatements.S_arxiv_2611_00997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_00997.main := by
  intro h a b f
  constructor
  · intro x
    simp only [OMA.S_arxiv_2611_00997.mulExp, OMA.S_arxiv_2611_00997.shift]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro x
    simp only [OMA.S_arxiv_2611_00997.mulExp, OMA.S_arxiv_2611_00997.shift]
    rw [← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
