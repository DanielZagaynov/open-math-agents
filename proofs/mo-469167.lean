import OMAStatements.S_mo_469167
import Mathlib

open OMA.S_mo_469167 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.big_empty :
    (Finset.univ.filter (fun T : Finset (ZMod 3 × ZMod 3) => IsCap T ∧ 5 ≤ T.card)).card = 0 := by
  decide

open OMA.S_mo_469167 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.count54 :
    ((Finset.univ : Finset (Finset (ZMod 3 × ZMod 3))).filter
      (fun S => IsCap S ∧ S.card = 4)).card = 54 := by
  decide

open OMA.S_mo_469167 in
theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  refine ⟨?_, OMA.count54⟩
  intro S hS
  have h := OMA.big_empty
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  have := h (Finset.mem_univ S)
  by_contra hc
  exact this ⟨hS, by omega⟩
