import OMAStatements.S_mo_132900
import Mathlib

open CategoryTheory

theorem OMA.key {C U : Type*} [Category C] [Category U] {T X Y : C} (r : C ⥤ U)
    (f : X ⟶ Y) (hX : Function.Bijective (fun g : T ⟶ X => r.map g))
    (hY : Function.Bijective (fun g : T ⟶ Y => r.map g)) (hf : IsIso (r.map f)) :
    Function.Bijective (fun g : T ⟶ X => g ≫ f) := by
  have h2 : Function.Bijective (fun h : r.obj T ⟶ r.obj X => h ≫ r.map f) := by
    refine ⟨fun a b hab => ?_, fun b => ⟨b ≫ inv (r.map f), by simp⟩⟩
    simpa using congrArg (· ≫ inv (r.map f)) hab
  have hc : (fun g : T ⟶ Y => r.map g) ∘ (fun g : T ⟶ X => g ≫ f) =
      (fun h : r.obj T ⟶ r.obj X => h ≫ r.map f) ∘ (fun g : T ⟶ X => r.map g) := by
    funext g
    simp
  have h3 : Function.Bijective ((fun g : T ⟶ Y => r.map g) ∘ (fun g : T ⟶ X => g ≫ f)) := by
    rw [hc]
    exact h2.comp hX
  exact (Function.Bijective.of_comp_iff' hY _).mp h3

theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  have h1 : ∀ X, IsIso (a.unit.app X) := fun X =>
    hp (a.unit.app X) (fun i => OMA.key (r i) _ (hr i _) (hr i _) (hu i X))
  have h2 : ∀ Y, IsIso (a.counit.app Y) := fun Y =>
    hq (a.counit.app Y) (fun j => OMA.key (s j) _ (hs j _) (hs j _) (hc j Y))
  exact a.toEquivalence.isEquivalence_functor
