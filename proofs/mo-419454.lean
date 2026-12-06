import OMAStatements.S_mo_419454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  refine ⟨?_, by decide, ?_⟩
  · have : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by decide
    rw [this]; exact Ideal.subset_span rfl
  · intro h
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 h
    have h2 := congrArg Zsqrtd.norm hw
    rw [Zsqrtd.norm_mul] at h2
    have e1 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by decide
    have e2 : Zsqrtd.norm (((Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) : GaussianInt) - (Zsqrtd.norm (1 : GaussianInt) : GaussianInt))) = 144 := by decide
    rw [e1, e2] at h2
    omega
