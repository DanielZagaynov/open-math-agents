import OMAStatements.S_arxiv_2203_02843
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02843.main := by
  intro n r p hp j
  set J : ℕ := (j : ℕ) with hJ
  have hJn : J < n := j.isLt
  set S := (range J).filter (fun i => (p J : ℤ) - p i < r) with hS
  apply le_antisymm
  · -- LHS ≤ sup'
    by_cases hne : S.Nonempty
    · set i0 := S.min' hne with hi0
      have hi0S : i0 ∈ S := S.min'_mem hne
      have hi0J : i0 < J := by
        have := (mem_filter.mp hi0S).1; exact mem_range.mp this
      have hi0c : (p J : ℤ) - p i0 < r := (mem_filter.mp hi0S).2
      have hSeq : S = Ico i0 J := by
        ext l
        constructor
        · intro hl
          have hlJ : l < J := mem_range.mp (mem_filter.mp hl).1
          have : i0 ≤ l := S.min'_le l hl
          exact mem_Ico.mpr ⟨this, hlJ⟩
        · intro hl
          obtain ⟨h1, h2⟩ := mem_Ico.mp hl
          have hmono : p i0 ≤ p l := hp (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) h1
          refine mem_filter.mpr ⟨mem_range.mpr h2, ?_⟩
          have : (p i0 : ℤ) ≤ p l := by exact_mod_cast hmono
          linarith
      rw [hSeq]
      exact Finset.le_sup' (f := OMA.S_arxiv_2203_02843.suffixSum p r J) (mem_range.mpr (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      have h : OMA.S_arxiv_2203_02843.suffixSum p r J J ≤ _ :=
        Finset.le_sup' (f := OMA.S_arxiv_2203_02843.suffixSum p r J) (mem_range.mpr (Nat.lt_succ_self J))
      simpa [OMA.S_arxiv_2203_02843.suffixSum] using h
  · apply Finset.sup'_le
    intro i hi
    have hiJ : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
    unfold OMA.S_arxiv_2203_02843.suffixSum
    rw [Finset.sum_filter]
    calc ∑ l ∈ Ico i J, ((r : ℤ) - p J + p l)
        ≤ ∑ l ∈ Ico i J, (if (p J : ℤ) - p l < r then ((r : ℤ) - p J + p l) else 0) := by
          apply Finset.sum_le_sum
          intro l _
          split_ifs with h
          · exact le_refl _
          · linarith
      _ ≤ ∑ l ∈ range J, (if (p J : ℤ) - p l < r then ((r : ℤ) - p J + p l) else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro l hl
            exact mem_range.mpr (mem_Ico.mp hl).2
          · intro l _ _
            split_ifs with h
            · linarith
            · exact le_refl _
