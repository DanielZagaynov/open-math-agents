import OMAStatements.S_arxiv_2401_00066
import Mathlib
open Finset

theorem OMA.rhsRec (n e : ℕ) :
    ∑ k ∈ range (n + 2), e ^ k * Nat.stirlingFirst (n + 2) (k + 1) =
      (n + 1 + e) * ∑ k ∈ range (n + 1), e ^ k * Nat.stirlingFirst (n + 1) (k + 1) := by
  have h1 : ∀ k, e ^ k * Nat.stirlingFirst (n + 2) (k + 1) =
      (n + 1) * (e ^ k * Nat.stirlingFirst (n + 1) (k + 1)) + e ^ k * Nat.stirlingFirst (n + 1) k := by
    intro k
    rw [Nat.stirlingFirst_succ_succ]; ring
  simp only [h1, sum_add_distrib, ← mul_sum]
  rw [sum_range_succ (fun k => e ^ k * Nat.stirlingFirst (n + 1) (k + 1)),
    Nat.stirlingFirst_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1)]
  rw [sum_range_succ' (fun k => e ^ k * Nat.stirlingFirst (n + 1) k)]
  simp only [Nat.stirlingFirst_succ_zero, mul_zero, add_zero, add_mul, pow_succ]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl; intro k _; ring

theorem OMA.lhsRec (n e : ℕ) :
    (n + 1).factorial * (n + 1 + e).choose e = (n + 1 + e) * (n.factorial * (n + e).choose e) := by
  have h := Nat.add_one_mul_choose_eq (n + e) n
  rw [← Nat.choose_symm_add, ← Nat.choose_symm_add]
  rw [Nat.factorial_succ]
  have : n + 1 + e = n + e + 1 := by omega
  rw [this]
  have h2 : (n + e + 1).choose (n + 1) = (n + 1 + e).choose (n + 1) := by rw [this]
  rw [h2] at h ⊢
  calc (n + 1) * n.factorial * (n + 1 + e).choose (n + 1)
      = n.factorial * ((n + 1 + e).choose (n + 1) * (n + 1)) := by ring
    _ = n.factorial * ((n + e + 1) * (n + e).choose n) := by rw [h]
    _ = _ := by ring

theorem OMA.key (e : ℕ) : ∀ n : ℕ,
    n.factorial * (n + e).choose e =
      ∑ k ∈ range (n + 1), e ^ k * Nat.stirlingFirst (n + 1) (k + 1) := by
  intro n
  induction n with
  | zero => simp [Nat.stirlingFirst_self]
  | succ n ih =>
    rw [OMA.lhsRec, OMA.rhsRec, ih]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_00066.main := by
  intro b e hb _
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  have : n + 1 + e - 1 = n + e := by omega
  rw [this, Nat.add_sub_cancel]
  exact OMA.key e n
