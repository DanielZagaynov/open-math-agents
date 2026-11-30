import OMAStatements.S_arxiv_2202_03361
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_03361.main := by
  intro m c r _ hinv d k l
  unfold OMA.S_arxiv_2202_03361.mulQSeries
  refine tsum_congr fun j => ?_
  congr 1
  have := hinv (d - j) k l
  rw [← this]; congr 1; ring
