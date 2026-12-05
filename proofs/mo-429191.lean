import OMAStatements.S_mo_429191
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_429191.main := by
  intro C _ _ X
  exact small_of_injective (f := fun S : Sieve X => {p : Σ Y : C, (Y ⟶ X) | S.arrows p.2}) (by
    intro S T h
    ext Y f
    have := congrArg (fun s => (⟨Y, f⟩ : Σ Y : C, (Y ⟶ X)) ∈ s) h
    simpa using this)
