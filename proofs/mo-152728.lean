import OMAStatements.S_mo_152728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152728.main := by
  constructor
  · intro h H _ _ _ hinf
    exact h H hinf (fun x y => inner ℂ x y)
      ⟨H, inferInstance, inferInstance, inferInstance, ContinuousLinearEquiv.refl ℂ H,
        ContinuousLinearMap.id ℂ H, fun x => rfl, fun x y => rfl, fun x y => rfl⟩
  · intro h E _ _ hinf B hB
    obtain ⟨H, i1, i2, i3, e, J, -, -, -⟩ := hB
    letI := i1
    letI := i2
    haveI := i3
    have hH : ¬ FiniteDimensional ℂ H := by
      intro hf
      exact hinf (LinearEquiv.finiteDimensional e.symm.toLinearEquiv)
    intro T
    obtain ⟨M', h1, h2, h3, h4⟩ :=
      h H hH (e.toContinuousLinearMap ∘L T ∘L e.symm.toContinuousLinearMap)
    refine ⟨M'.comap (e.toLinearEquiv.toLinearMap), ?_, ?_, ?_, ?_⟩
    · intro hM
      apply h1
      rw [Submodule.eq_bot_iff] at hM ⊢
      intro y hy
      have : e.symm y ∈ M'.comap (e.toLinearEquiv.toLinearMap) := by
        simpa using hy
      have := hM _ this
      simpa using congrArg e this
    · intro hM
      apply h2
      rw [Submodule.eq_top_iff'] at hM ⊢
      intro y
      have := hM (e.symm y)
      simpa using this
    · exact h3.preimage e.continuous
    · intro x hx
      have := h4 (e x) hx
      simpa using this
