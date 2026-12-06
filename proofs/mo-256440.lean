import OMAStatements.S_mo_256440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256440.main := by
  intro n k A
  refine ⟨geom_sum_mul A (k+1), ?_⟩
  rw [← neg_sub, neg_mul, mul_neg_geom_sum, neg_sub]
