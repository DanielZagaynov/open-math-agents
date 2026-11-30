import OMAStatements.S_arxiv_2005_01534
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_01534.main := by
  refine ⟨fun a b x y z t => by simp only [OMA.S_arxiv_2005_01534.pencil]; ring, ?_⟩
  intro x y z t _
  constructor
  · intro h
    have h1 := h 1 0
    have h2 := h 0 1
    simp [OMA.S_arxiv_2005_01534.pencil] at h1 h2
    subst h1
    simp at h2
    tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) a b <;> simp [OMA.S_arxiv_2005_01534.pencil]
