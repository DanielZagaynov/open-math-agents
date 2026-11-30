import OMAStatements.S_arxiv_2610_31826
import Mathlib

open scoped BigOperators Classical

theorem OMA.factor_range (N : ℕ) :
    ∑ m ∈ Finset.range (N + 2), OMA.S_arxiv_2610_31826.signedMultiplicity m = 0 := by
  induction N with
  | zero => simp [Finset.sum_range_succ, OMA.S_arxiv_2610_31826.signedMultiplicity]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [OMA.S_arxiv_2610_31826.signedMultiplicity]

theorem OMA.factor (N : ℕ) :
    ∑ m : Fin (N + 1), OMA.S_arxiv_2610_31826.signedMultiplicity m.val
      = if N = 0 then 1 else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun m => OMA.S_arxiv_2610_31826.signedMultiplicity m)]
  rcases N with _ | k
  · simp [OMA.S_arxiv_2610_31826.signedMultiplicity]
  · simpa using OMA.factor_range k

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_31826.main := by
  intro α ξ
  have h := (Fintype.prod_sum
    (fun (i : ξ.support) (j : Fin (ξ i.val + 1)) =>
      OMA.S_arxiv_2610_31826.signedMultiplicity j.val)).symm
  convert h using 1
  simp only [OMA.factor]
  split_ifs with hξ
  · subst hξ
    simp
  · obtain ⟨a, ha⟩ := Finsupp.ne_iff.mp hξ
    have hmem : a ∈ ξ.support := by simpa using ha
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨a, hmem⟩)
    simp [Finsupp.mem_support_iff.mp hmem]
