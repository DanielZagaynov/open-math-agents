import OMAStatements.S_mo_393468
import Mathlib

open Finset
open scoped BigOperators NNRat

theorem OMA.solution : type_of% @OMA.S_mo_393468.main := by
  intro K _ _ d A Q p hpQ hp
  refine le_trans ?_ (MvPolynomial.schwartz_zippel_sup_sum hp A)
  gcongr
  exact fun h => h p hpQ
