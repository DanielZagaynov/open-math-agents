import OMAStatements.S_arxiv_2603_21457
import Mathlib

open Matrix OMA.S_arxiv_2603_21457

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_21457.main := by
  intro N H Dp Dm a b E L hH hSBP hdiss H₂ C P Q
  have hHt : Hᵀ = H := by
    have := hH.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hH2t : H₂ᵀ = H₂ := by
    simp only [H₂, twoBlocks, fromBlocks_transpose, hHt, transpose_zero]
  have hdet : IsUnit H₂.det := by
    simp only [H₂, twoBlocks, det_fromBlocks_zero₁₂]
    exact (mul_pos hH.det_pos hH.det_pos).ne'.isUnit
  have hEt : Eᵀ = E := by
    simp [E, endpoint, transpose_sub]
  have hLt : Lᵀ = -L := by
    simp [L, endpoint, transpose_sub]
  have h1 : (H₂⁻¹)ᵀ = H₂⁻¹ := by rw [transpose_nonsing_inv, hH2t]
  have h2 : H₂⁻¹ * H₂ = 1 := nonsing_inv_mul _ hdet
  have h3 : H₂ * H₂⁻¹ = 1 := mul_nonsing_inv _ hdet
  have hC : Cᵀ * H₂ + H₂ * C = (1/2:ℝ) • ((fromBlocks (-E) L L (-E))ᵀ + fromBlocks (-E) L L (-E)) := by
    simp only [C, transpose_smul, transpose_mul, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, h2, h3, Matrix.mul_one, Matrix.one_mul, smul_add]
    rw [← Matrix.mul_assoc H₂ H₂⁻¹, h3, Matrix.one_mul]
  have hkey : Pᵀ * H₂ + H₂ * Q = 0 := by
    have e1 : Pᵀ * H₂ + H₂ * Q = ((twoBlocks Dp)ᵀ * H₂ + H₂ * twoBlocks Dm) + (Cᵀ * H₂ + H₂ * C) := by
      simp only [P, Q, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
    rw [e1, hC]
    simp only [H₂, twoBlocks, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hEt, hLt, transpose_zero, transpose_neg, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hSBP, fromBlocks_smul]
    rw [show E + (1/2:ℝ) • (-E + -E) = 0 by module, show (1/2:ℝ) • (-L + L) = 0 by simp, fromBlocks_zero]
  have hPQ : P - Q = twoBlocks Dp - twoBlocks Dm := by
    simp only [P, Q]; abel
  refine ⟨fun u v => ?_, fun u => ⟨by rw [hPQ], ?_⟩⟩
  · rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, mulVec_mulVec,
      mulVec_mulVec, ← dotProduct_add, ← add_mulVec, hkey, zero_mulVec, dotProduct_zero]
  · rw [mulVec_mulVec]
    have e : H₂ * (twoBlocks Dp - twoBlocks Dm) = fromBlocks (H * (Dp - Dm)) 0 0 (H * (Dp - Dm)) := by
      simp only [H₂, twoBlocks, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply, neg_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, sub_zero]
    rw [e, fromBlocks_mulVec]
    have := add_nonpos (hdiss (u ∘ Sum.inl)) (hdiss (u ∘ Sum.inr))
    simpa [dotProduct, Fintype.sum_sum_type] using this
