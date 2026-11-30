import OMAStatements.S_arxiv_2506_06457
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06457.main := by
  intro F _ _ g hg _ _ f h hf hh hne hiso
  obtain ⟨u, hu, hE⟩ := hiso
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  have hcoef : ∀ n, algebraMap F (AlgebraicClosure F) (h.coeff n) =
      u ^ (2 * (k + 2) + 1) * (algebraMap F (AlgebraicClosure F) (f.coeff n) * u⁻¹ ^ n) := by
    intro n
    rw [← Polynomial.coeff_map, hE, Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff,
      Polynomial.coeff_map]
  have e1 : 2 * (k + 2) - 1 = 2 * k + 3 := by omega
  have e2 : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
  obtain ⟨_, _, _, _, hf1, hf2⟩ := hf
  obtain ⟨_, _, _, _, hh1, _⟩ := hh
  rw [e1, e2] at hf1 hh1
  rw [e1] at hf2
  have c1 := hcoef (2 * k + 3)
  have c2 := hcoef (2 * k + 2)
  rw [hh1, c2, hf1] at c1
  set c := algebraMap F (AlgebraicClosure F) (f.coeff (2 * k + 2)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← hf1]
    exact (map_ne_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hf2
  have hu1 : u = 1 := by
    have key2 : u ^ (2 * k + 2) * u⁻¹ ^ (2 * k + 2) = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu)]
    have key3 : u ^ (2 * k + 3) * u⁻¹ ^ (2 * k + 3) = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hu)]
    have p3 : u ^ (2 * (k + 2) + 1) = u ^ 3 * u ^ (2 * k + 2) := by ring
    have p2 : u ^ (2 * (k + 2) + 1) = u ^ 2 * u ^ (2 * k + 3) := by ring
    have h3 : u ^ (2 * (k + 2) + 1) * (c * u⁻¹ ^ (2 * k + 2)) = u ^ 3 * c := by
      rw [p3]
      linear_combination (u ^ 3 * c) * key2
    have h4 : u ^ (2 * (k + 2) + 1) * (c * u⁻¹ ^ (2 * k + 3)) = u ^ 2 * c := by
      rw [p2]
      linear_combination (u ^ 2 * c) * key3
    rw [h3, h4] at c1
    have : u ^ 2 * c * (u - 1) = 0 := by linear_combination c1
    rcases mul_eq_zero.mp this with h5 | h5
    · exact absurd h5 (mul_ne_zero (pow_ne_zero _ hu) hc0)
    · exact sub_eq_zero.mp h5
  subst hu1
  simp at hE
  exact hne (Polynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective hE).symm
