import OMAStatements.S_arxiv_1911_12787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12787.main := by
  intro N r n _ _ X hX i
  refine LinearMap.ext fun v => ?_
  apply hX.1 i
  have h := LinearMap.congr_fun (X.zeroComposition i) v
  simpa using h
