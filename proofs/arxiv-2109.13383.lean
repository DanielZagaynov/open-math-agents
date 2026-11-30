import OMAStatements.S_arxiv_2109_13383
import Mathlib

open OMA.S_arxiv_2109_13383 in
theorem OMA.two_le_syl (m : ℕ) : 2 ≤ sylvester m := by
  induction m with
  | zero => simp [sylvester]
  | succ n ih =>
    simp only [sylvester]
    have : 1 ≤ sylvester n - 1 := by omega
    nlinarith

open OMA.S_arxiv_2109_13383 in
theorem OMA.syl_cast (m : ℕ) :
    (sylvester (m+1) : ℚ) = (sylvester m : ℚ) * ((sylvester m : ℚ) - 1) + 1 := by
  have h := OMA.two_le_syl m
  simp only [sylvester]
  push_cast [Nat.cast_sub (by omega : 1 ≤ sylvester m)]
  ring

open OMA.S_arxiv_2109_13383 in
theorem OMA.syl_prod (m : ℕ) :
    (∏ j ∈ Finset.range m, (sylvester j : ℚ)) = (sylvester m : ℚ) - 1 := by
  induction m with
  | zero => simp [sylvester]; norm_num
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, OMA.syl_cast]
    ring

open OMA.S_arxiv_2109_13383 in
theorem OMA.syl_sum (m : ℕ) :
    (∑ j ∈ Finset.range m, 1 / (sylvester j : ℚ)) = 1 - 1 / ((sylvester m : ℚ) - 1) := by
  induction m with
  | zero => simp [sylvester]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, OMA.syl_cast]
    have h := OMA.two_le_syl n
    have h2 : (2 : ℚ) ≤ (sylvester n : ℚ) := by exact_mod_cast h
    have h0 : (sylvester n : ℚ) ≠ 0 := by linarith
    have h1 : (sylvester n : ℚ) - 1 ≠ 0 := by linarith
    have h3 : (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) + 1 - 1 ≠ 0 := by
      have : (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) + 1 - 1
          = (sylvester n : ℚ) * ((sylvester n : ℚ) - 1) := by ring
      rw [this]; exact mul_ne_zero h0 h1
    field_simp
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13383.main := by
  intro m
  refine ⟨OMA.syl_sum m, ?_⟩
  rw [OMA.syl_prod, OMA.syl_sum]
