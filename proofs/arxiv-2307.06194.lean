import OMAStatements.S_arxiv_2307_06194
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06194.main := by
  intro C _ _ G H F V hVF hex f fTwist hF hV hfTwist
  subst hfTwist
  simp only [comp_zero, zero_comp] at hF hV
  have hepi : Epi (kernel.lift F V hVF) := hex.epi_kernelLift
  have hk : kernel.ι F ≫ f = 0 := by
    rw [← cancel_epi (kernel.lift F V hVF)]
    simp [← Category.assoc, kernel.lift_ι, hV]
  have h0 : kernel.ι F ≫ kernel.lift F f hF = 0 := by
    ext
    simp [hk]
  refine ⟨⟨cokernel.desc (kernel.ι F) (kernel.lift F f hF) h0, ?_⟩, ?_⟩
  · simp
  · calc f ≫ f = (kernel.lift F f hF ≫ kernel.ι F) ≫ f := by rw [kernel.lift_ι]
      _ = 0 := by rw [Category.assoc, hk, comp_zero]
