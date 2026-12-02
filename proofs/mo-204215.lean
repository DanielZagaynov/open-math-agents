import OMAStatements.S_mo_204215
import Mathlib

open OMA.S_mo_204215 in
theorem OMA.solution : type_of% @OMA.S_mo_204215.main := by
  refine ⟨?_, ?_⟩
  · intro A _ _ phi h a0 a1 a2 a3
    have h1 := h a0 a1 a2 a3
    have h2 := h a0 a1 a3 a2
    have h3 := h a0 a2 a1 a3
    have h4 := h a0 a2 a3 a1
    have h5 := h a0 a3 a1 a2
    simp only [hoch2, anti2] at *
    linear_combination (norm := ring_nf) h1 - (1/2:ℂ)*h2 - (1/2:ℂ)*h3 + (1/2:ℂ)*h4 + (1/2:ℂ)*h5
  · intro A _ _ phi h a0 a1 a2 a3 a4
    have e01234 := h a0 a1 a2 a3 a4
    have e01243 := h a0 a1 a2 a4 a3
    have e01324 := h a0 a1 a3 a2 a4
    have e01342 := h a0 a1 a3 a4 a2
    have e01423 := h a0 a1 a4 a2 a3
    have e01432 := h a0 a1 a4 a3 a2
    have e02134 := h a0 a2 a1 a3 a4
    have e02143 := h a0 a2 a1 a4 a3
    have e02314 := h a0 a2 a3 a1 a4
    have e02341 := h a0 a2 a3 a4 a1
    have e02413 := h a0 a2 a4 a1 a3
    have e02431 := h a0 a2 a4 a3 a1
    have e03124 := h a0 a3 a1 a2 a4
    have e03142 := h a0 a3 a1 a4 a2
    have e03214 := h a0 a3 a2 a1 a4
    have e03241 := h a0 a3 a2 a4 a1
    have e03412 := h a0 a3 a4 a1 a2
    have e03421 := h a0 a3 a4 a2 a1
    have e04123 := h a0 a4 a1 a2 a3
    have e04132 := h a0 a4 a1 a3 a2
    have e04213 := h a0 a4 a2 a1 a3
    have e04231 := h a0 a4 a2 a3 a1
    have e04312 := h a0 a4 a3 a1 a2
    simp only [hoch3, anti3] at *
    linear_combination (norm := ring_nf) (1/2:ℂ)*e01234 - (1/3:ℂ)*e01243 - (1/3:ℂ)*e01324
      + (1/3:ℂ)*e01342 + (1/3:ℂ)*e01423 - (1/6:ℂ)*e01432 - (1/3:ℂ)*e02134 + (1/6:ℂ)*e02143
      + (1/3:ℂ)*e02314 - (1/3:ℂ)*e02341 - (1/6:ℂ)*e02413 + (1/6:ℂ)*e02431 + (1/3:ℂ)*e03124
      - (1/3:ℂ)*e03142 - (1/6:ℂ)*e03214 + (1/6:ℂ)*e03241 + (1/3:ℂ)*e03412 - (1/6:ℂ)*e03421
      - (1/3:ℂ)*e04123 + (1/6:ℂ)*e04132 + (1/6:ℂ)*e04213 - (1/6:ℂ)*e04231 - (1/6:ℂ)*e04312
