import OMAStatements.S_arxiv_2410_22259
import Mathlib

open OMA.S_arxiv_2410_22259 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22259.main := by
  have h : (20 : ZMod 20) = 0 := by decide
  refine ⟨⟨1, 0, by decide⟩, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, ⟨1, 0, by decide⟩, ?_⟩
  intro i j
  simp only [reflectionA, reflectionB, discrClass, Prod.neg_mk, Prod.mk.injEq]
  constructor
  · linear_combination (10 * i + 8 * j) * h
  · linear_combination (14 * i + 11 * j) * h
