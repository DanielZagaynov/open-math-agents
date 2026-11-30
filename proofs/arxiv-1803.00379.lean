import OMAStatements.S_arxiv_1803_00379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00379.main := by
  intro R ι _ L A hc s t hp
  apply hp.foldl_eq'
  intro x _ y _ z
  have h : A x * A y = A y * A x := (hc x y).eq
  simp only [OMA.S_arxiv_1803_00379.rightCommutator, mul_sub, sub_mul, mul_assoc]
  rw [h]
  rw [← mul_assoc (A x) (A y) z, ← mul_assoc (A y) (A x) z, h]
  abel
