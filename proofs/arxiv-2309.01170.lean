import OMAStatements.S_arxiv_2309_01170
import Mathlib

open OMA.S_arxiv_2309_01170 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01170.main := by
  intro n p q s _ h
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := q
  simp only [multiply, dilate, Prod.neg_mk, Pi.neg_apply] at h ⊢
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [Prod.smul_mk, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring
  · funext i
    simp only [Prod.smul_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    ring
  · simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, h, mul_zero, add_zero]
    have key : ∑ i, (a i * (s * (-b i + b' i)) - s * (-a i + a' i) * b i)
        = -(s * ∑ i, (-(a i) * b' i - a' i * -(b i))) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [key]
    linear_combination (-s) * h
