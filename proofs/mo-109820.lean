import OMAStatements.S_mo_109820
import Mathlib

open OMA.S_mo_109820 in
theorem OMA.solution : type_of% @OMA.S_mo_109820.main := by
  intro s
  let C : CategoryTheory.Category.{0} GroupSubset :=
    { Hom := fun A B => {f : A.carrier → B.carrier // Preserves s f},
      id := fun A => ⟨id, fun _ _ _ h => h⟩,
      comp := fun f g => ⟨g.1 ∘ f.1, fun sg x y h => g.2 sg _ _ (f.2 sg x y h)⟩ }
  exact ⟨C, fun A B => Equiv.refl _, fun A => rfl, fun _ _ _ _ _ => rfl⟩
