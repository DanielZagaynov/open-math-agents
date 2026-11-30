import OMAStatements.S_arxiv_2509_03045
import Mathlib

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_03045.main := by
  intro d _ p q x y _ _ _ _
  have h1 : ⟪x, OMA.S_arxiv_2509_03045.transport q p y⟫ =
      ⟪OMA.S_arxiv_2509_03045.transport p q x, y⟫ := by
    simp only [OMA.S_arxiv_2509_03045.transport, inner_sub_right, inner_sub_left,
      real_inner_smul_right, real_inner_smul_left]
    rw [real_inner_comm p q, real_inner_comm x q]
    ring
  refine ⟨h1, ?_⟩
  rw [norm_sub_sq_real, h1, real_inner_comm y]
  ring
