import OMAStatements.S_mo_78405
import Mathlib

open OMA.S_mo_78405

def OMA.curl : Diagram where
  n := 1
  outside := Equiv.swap ((0 : Fin 1), (0 : Fin 4)) (0, 1) * Equiv.swap ((0 : Fin 1), (2 : Fin 4)) (0, 3)
  incoming := ![false, true, true, false] ∘ Prod.snd
  overInfo := fun _ => true
  resolution := fun _ => none

theorem OMA.curl_h1 : OMA.curl.planarKnot := by
  unfold Diagram.planarKnot Diagram.oriented Diagram.knot faceCount
  decide

theorem OMA.curl_h2 : (OMA.curl.smooth ⟨0, by decide⟩ true).oriented := by
  unfold Diagram.oriented; decide

theorem OMA.curl_h3 : ¬ (OMA.curl.smooth ⟨0, by decide⟩ true).knot := by
  unfold Diagram.knot; decide

theorem OMA.solution : type_of% @OMA.S_mo_78405.main := by
  rintro ⟨C, _, diagram, hk, hs, hm⟩
  obtain ⟨X, hX⟩ := hs OMA.curl OMA.curl_h1
  have h := hm X
  generalize diagram X = E at h hX
  subst hX
  obtain ⟨Y, hY, -⟩ := h ⟨0, by decide⟩ true rfl OMA.curl_h2
  exact OMA.curl_h3 (hY ▸ hk Y)
