import OMAStatements.S_mo_309672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309672.main := by
  intro a b f hab hm hi ha
  have ha' : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hfa := hm a ha'
  refine ⟨(a + f a) / 2, ⟨by linarith [hfa.1], by linarith [hfa.2]⟩, ?_⟩
  rw [ha a ha' (f a) hfa, hi a ha']
  ring
