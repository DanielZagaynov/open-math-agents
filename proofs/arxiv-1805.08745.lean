import OMAStatements.S_arxiv_1805_08745
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_08745.main := by
  intro H G O _ _ _ _ _ _ f _ hf
  have h1 : ∀ x, f x = MulOpposite.op x • f 1 := by
    intro x
    have := hf 1 x
    rwa [one_mul] at this
  let K : Subgroup (Hᵐᵒᵖ × G) :=
    { carrier := {k | f k = f 1}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        rw [hf, ha, ← h1, hb]
      one_mem' := rfl
      inv_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq] at *
        have e1 : f 1 = MulOpposite.op a • f a⁻¹ := by
          rw [← hf, inv_mul_cancel]
        have e2 := h1 a
        rw [ha] at e2
        apply MulAction.injective (MulOpposite.op a)
        show MulOpposite.op a • f a⁻¹ = MulOpposite.op a • f 1
        rw [← e1, ← e2] }
  refine ⟨K, ?_, ?_⟩
  · rintro ⟨k, hk⟩ x
    change f k = f 1 at hk
    rw [hf, hk, ← h1]
  · intro x y hxy
    have hk : f (y * x⁻¹) = f 1 := by
      rw [hf, ← hxy, ← hf, mul_inv_cancel]
    refine ⟨⟨y * x⁻¹, hk⟩, ?_, ?_⟩
    · simp
    · rintro ⟨k', hk'⟩ h
      apply Subtype.ext
      change k' = y * x⁻¹
      change k' * x = y at h
      rw [← h, mul_inv_cancel_right]
