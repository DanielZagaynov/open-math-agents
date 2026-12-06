import OMAStatements.S_mo_269769
import Mathlib

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_269769.main := by
  intro E _ _ _ A B hA hB hAne hBne
  constructor
  · intro h0
    obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point ((hA.sub hB).closure) isClosed_closure h0
    rw [map_zero] at hu
    have key : ∀ a ∈ A, ∀ b ∈ B, f a - f b < u := fun a ha b hb => by
      have := hfu (a - b) (subset_closure (Set.sub_mem_sub ha hb)); simpa using this
    obtain ⟨b0, hb0⟩ := hBne
    obtain ⟨a0, ha0⟩ := hAne
    have hbdd : BddAbove (f '' A) := ⟨f b0 + u, by rintro _ ⟨a, ha, rfl⟩; linarith [key a ha b0 hb0]⟩
    refine ⟨f, sSup (f '' A), -u, ?_, by linarith, fun a ha => le_csSup hbdd ⟨a, ha, rfl⟩, fun b hb => ?_⟩
    · rintro rfl; have := key a0 ha0 b0 hb0; simp at this; linarith
    · have : sSup (f '' A) ≤ f b + u := csSup_le ⟨f a0, a0, ha0, rfl⟩ (by rintro _ ⟨a, ha, rfl⟩; linarith [key a ha b hb])
      linarith
  · rintro ⟨f, c, ε, -, hε, hA', hB'⟩ h0
    have hcl : closure (A - B) ⊆ {x | f x ≤ -ε} := by
      apply closure_minimal _ (isClosed_le f.continuous continuous_const)
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_setOf_eq, map_sub]; linarith [hA' a ha, hB' b hb]
    have := hcl h0; simp at this; linarith
