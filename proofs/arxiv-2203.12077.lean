import OMAStatements.S_arxiv_2203_12077
import Mathlib

open OMA.S_arxiv_2203_12077 in
theorem OMA.key {R : Type*} [CommSemiring R] (shift : Point → Bool) (θ₀ θ₁ : R) :
    thetaOfTranslate shift θ₀ θ₁ = ∑ b ∈ Finset.univ.image (weight shift),
      (Finset.univ.filter (fun a => weight shift a = b)).card • (θ₀ ^ (16 - b) * θ₁ ^ b) := by
  unfold thetaOfTranslate
  exact Finset.sum_comp (fun w => θ₀ ^ (16 - w) * θ₁ ^ w) (weight shift)

open OMA.S_arxiv_2203_12077 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  have i0 : Finset.univ.image (weight (fun _ => false)) = {0, 8, 16} := by decide
  have i1 : Finset.univ.image (weight plane₁) = {4, 8, 12} := by decide
  have i2 : Finset.univ.image (weight (fun p ↦ plane₁ p ^^ plane₂ p)) = {6, 10} := by decide
  have c00 : (Finset.univ.filter (fun a => weight (fun _ => false) a = 0)).card = 1 := by decide
  have c08 : (Finset.univ.filter (fun a => weight (fun _ => false) a = 8)).card = 30 := by decide
  have c016 : (Finset.univ.filter (fun a => weight (fun _ => false) a = 16)).card = 1 := by decide
  have c14 : (Finset.univ.filter (fun a => weight plane₁ a = 4)).card = 4 := by decide
  have c18 : (Finset.univ.filter (fun a => weight plane₁ a = 8)).card = 24 := by decide
  have c112 : (Finset.univ.filter (fun a => weight plane₁ a = 12)).card = 4 := by decide
  have c26 : (Finset.univ.filter (fun a => weight (fun p ↦ plane₁ p ^^ plane₂ p) a = 6)).card
      = 16 := by decide
  have c210 : (Finset.univ.filter (fun a => weight (fun p ↦ plane₁ p ^^ plane₂ p) a = 10)).card
      = 16 := by decide
  rw [OMA.key, OMA.key, OMA.key, i0, i1, i2]
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      c00, c08, c016]
    simp only [nsmul_eq_mul]
    norm_num
    ring
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_singleton, c14, c18, c112, c26, c210]
    simp only [nsmul_eq_mul]
    norm_num
    ring
