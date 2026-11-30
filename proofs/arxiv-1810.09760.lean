import OMAStatements.S_arxiv_1810_09760
import Mathlib

open OMA.S_arxiv_1810_09760 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09760.main := by
  intro n R H u hR j k
  refine ⟨?_, ?_, ?_⟩
  · simp only [ricci, liCurvature, metric, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [ricci, wyCurvature, metric, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have hr : ricci R j k = ∑ i, R j i i k := by
      simp only [ricci]; exact Finset.sum_congr rfl (fun i _ => (hR i j k).symm)
    rw [hr]
    simp only [wyCurvature, metric, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs with h
    · subst h; simp [sq, Finset.sum_mul]; ring
    · simp
