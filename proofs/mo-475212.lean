import OMAStatements.S_mo_475212
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_475212.main := by
  intro R _ hfg
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := (⊥ : Ideal R)) (le_of_eq rfl) hfg
  have hN' : nilradical R ^ N = ⊥ := le_bot_iff.mp hN
  refine ⟨⟨N, hN'⟩, ?_⟩
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    specialize hx N
    rw [hN', Submodule.bot_smul, SModEq.bot] at hx
    simpa using hx
  · intro f hf
    refine ⟨f N, fun m => ?_⟩
    by_cases h : m ≤ N
    · exact hf h
    · have := hf (show N ≤ m by omega)
      rw [hN', Submodule.bot_smul, SModEq.bot] at this
      rw [this]
