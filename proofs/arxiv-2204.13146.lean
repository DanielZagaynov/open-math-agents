import OMAStatements.S_arxiv_2204_13146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_13146.main := by
  intro V _ _ _ N₁ N₂ h _ _
  have hc : ∀ v : V, N₁ (N₂ v) = N₂ (N₁ v) := fun v => DFunLike.congr_fun h.eq v
  refine ⟨?_, ?_⟩
  · ext v
    simp [OMA.S_arxiv_2204_13146.secondDifferential,
      OMA.S_arxiv_2204_13146.firstDifferential, hc]
  · rintro ⟨y, v, rfl⟩
    refine ⟨(⟨N₁ v, v, rfl⟩, 0), ?_⟩
    ext
    simp [OMA.S_arxiv_2204_13146.secondDifferential, hc]
