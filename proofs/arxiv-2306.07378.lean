import OMAStatements.S_arxiv_2306_07378
import Mathlib

open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378.main := by
  intro r Q P g₀ t X ω _
  funext i
  congr 2
  simp only [Matrix.mulVec, dotProduct, OMA.S_arxiv_2306_07378.poleMatrix]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j ≤ i.val then Q (r - i.val + j) else 0) * P (j+1)) r]
  have hi : i.val + 1 ≤ r := i.isLt
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  have h2 : ∑ k ∈ Finset.Ico (i.val + 1) r, (if k ≤ i.val then Q (r - i.val + k) else 0) * P (k+1) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [if_neg (by omega), zero_mul]
  rw [h2, add_zero]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [if_pos (by omega), mul_comm]
