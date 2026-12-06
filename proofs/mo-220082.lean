import OMAStatements.S_mo_220082
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E ho hR hw hE
  have h1 : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ho.inner_sum]
    simp [sq]
  rw [h1, le_div_iff₀ hR, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun i hi => ?_) hE
  nlinarith [hw i hi, sq_nonneg (a i)]
