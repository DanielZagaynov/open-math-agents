import OMAStatements.S_arxiv_1907_05253
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_05253.main := by
  intro n g U hsym hg i
  intro s ν r D
  have hpos : 0 < ∑ j, g j ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (g j))) (Ne.symm hg)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hkey : s * (∑ k, ν k * D i k) = r i - ν i * ∑ k, r k * ν k := by
    have h1 : ∀ k, s * (ν k * D i k) = U k i * ν k - ν i * (r k * ν k) := by
      intro k
      show s * (ν k * ((U i k - r k * ν i) / s)) = U k i * ν k - ν i * (r k * ν k)
      rw [hsym i k]
      rw [mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hs]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hsplit : (∑ k, (r k * ν k * ν i + s * (D k k * ν i + ν k * D i k)))
      = (∑ k, r k * ν k) * ν i + s * (∑ k, D k k) * ν i + s * (∑ k, ν k * D i k) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul]
    ring
  rw [hsplit, hkey]
  ring
