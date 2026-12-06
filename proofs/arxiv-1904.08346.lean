import OMAStatements.S_arxiv_1904_08346
import Mathlib

open OMA.S_arxiv_1904_08346

theorem OMA.gen_sq_1904 {n : ℕ} (i : Fin n) :
    generator i ^ 2 = -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) := by
  have h : MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j ∈ relations n :=
    Ideal.subset_span ⟨i, rfl⟩
  have h2 := (Ideal.Quotient.eq_zero_iff_mem).2 h
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h2
  exact eq_neg_of_add_eq_zero_left h2

theorem OMA.gen_mul_mem_1904 {n : ℕ} : ∀ (k : ℕ) (i : Fin n), i.val = k →
    ∀ w ∈ Submodule.span ℂ (Set.range (squarefree (n := n))),
      generator i * w ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i hi w hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    by_cases his : i ∈ s
    · have hs : squarefree s = generator i * squarefree (s.erase i) :=
        (Finset.mul_prod_erase s _ his).symm
      have key : generator i * squarefree s =
          -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
        rw [← Finset.sum_mul, hs]
        linear_combination squarefree (s.erase i) * OMA.gen_sq_1904 i
      rw [key]
      apply Submodule.neg_mem
      rw [two_mul]
      apply Submodule.add_mem <;>
      · apply Submodule.sum_mem
        intro j hj
        have hj' : j < i := (Finset.mem_filter.1 hj).2
        exact ih j.val (hi ▸ hj') j rfl _ (Submodule.subset_span ⟨s, rfl⟩)
    · rw [squarefree, ← Finset.prod_insert his]
      exact Submodule.subset_span ⟨insert i s, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have hspan : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk (relations n) (MvPolynomial.C a) = a • squarefree ∅ := by
        rw [squarefree, Finset.prod_empty, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap, Algebra.algebraMap_eq_smul_one]
      rw [this]
      exact Submodule.smul_mem _ a (Submodule.subset_span ⟨∅, rfl⟩)
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, mul_comm]
      exact OMA.gen_mul_mem_1904 i.val i rfl _ hp
  refine ⟨hspan, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (b := squarefree (n := n))
  rw [Set.finrank, hspan, finrank_top, Fintype.card_finset, Fintype.card_fin] at h
  exact h
