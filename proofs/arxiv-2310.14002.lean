import OMAStatements.S_arxiv_2310_14002
import Mathlib

open scoped BigOperators ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_14002.main := by
  intro n T h
  have part1 : ∀ i j k l, ∑ r, (T i r j * conj (T l r k) - T k r l * conj (T j r i)) = 0 := by
    intro i j k l
    have h1 := h i j k l
    have h2 := congrArg (starRingEnd ℂ) (h j i l k)
    rw [map_sum, map_zero] at h2
    have e : ∑ r, (T i r j * conj (T l r k) - T k r l * conj (T j r i)) =
        ∑ r, (T i r j * conj (T l r k) - T k r j * conj (T l r i) + T i k r * conj (T j l r)) -
        ∑ r, (starRingEnd ℂ) (T j r i * conj (T k r l) - T l r i * conj (T k r j) +
          T j l r * conj (T i k r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro r _
      simp only [map_sub, map_add, map_mul, Complex.conj_conj]
      ring
    rw [e, h1, h2, sub_zero]
  refine ⟨part1, ?_⟩
  intro i j
  have h3 := part1 i j j i
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * conj z := fun z => (Complex.mul_conj z).symm
  simp only [key]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact h3
