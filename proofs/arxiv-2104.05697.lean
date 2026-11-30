import OMAStatements.S_arxiv_2104_05697
import Mathlib

open Function

theorem OMA.hS : ∀ d k : ℕ, OMA.S_arxiv_2104_05697.homogeneousAtConsecutive d k = Nat.stirlingSecond (d + k) k
  | 0, k => by simp [OMA.S_arxiv_2104_05697.homogeneousAtConsecutive, Nat.stirlingSecond_self]
  | d + 1, 0 => by simp [OMA.S_arxiv_2104_05697.homogeneousAtConsecutive, Nat.stirlingSecond_succ_zero]
  | d + 1, k + 1 => by
    rw [OMA.S_arxiv_2104_05697.homogeneousAtConsecutive, OMA.hS (d + 1) k, OMA.hS d (k + 1)]
    have e1 : d + 1 + (k + 1) = (d + k + 1) + 1 := by omega
    have e2 : d + 1 + k = d + k + 1 := by omega
    have e3 : d + (k + 1) = d + k + 1 := by omega
    rw [e1, e2, e3, Nat.stirlingSecond_succ_succ (d + k + 1) k]
    ring

theorem OMA.leib (g : ℤ → ℤ) : ∀ (m : ℕ) (y : ℤ),
    (fwdDiff (1 : ℤ))^[m + 1] (fun x => x * g x) y
      = (y + m + 1) * (fwdDiff (1 : ℤ))^[m + 1] g y + (m + 1) * (fwdDiff (1 : ℤ))^[m] g y
  | 0, y => by
    rw [Function.iterate_succ_apply', Function.iterate_zero_apply, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    simp only [fwdDiff]
    push_cast; ring
  | m + 1, y => by
    have hf : (fwdDiff (1 : ℤ))^[m + 1] (fun x => x * g x)
        = fun y => (y + m + 1) * (fwdDiff (1 : ℤ))^[m + 1] g y + (m + 1) * (fwdDiff (1 : ℤ))^[m] g y :=
      funext (OMA.leib g m)
    rw [Function.iterate_succ_apply', hf, Function.iterate_succ_apply' _ (m + 1),
      Function.iterate_succ_apply' _ m]
    simp only [fwdDiff]
    push_cast; ring

theorem OMA.D : ∀ n ν : ℕ, (fwdDiff (1 : ℤ))^[ν] (fun x : ℤ ↦ x ^ n) 1
    = (ν.factorial : ℤ) * (Nat.stirlingSecond (n + 1) (ν + 1) : ℤ)
  | 0, 0 => by simp [Nat.stirlingSecond_self]
  | 0, ν + 1 => by
    rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega : 0 < ν + 1),
      Nat.stirlingSecond_eq_zero_of_lt (by omega : 0 + 1 < ν + 1 + 1)]
    simp
  | n + 1, 0 => by simp [Nat.stirlingSecond_one_right]
  | n + 1, ν + 1 => by
    have h1 : (fun x : ℤ ↦ x ^ (n + 1)) = fun x => x * x ^ n := funext fun x => pow_succ' x n
    rw [h1, OMA.leib, OMA.D n (ν + 1), OMA.D n ν, Nat.stirlingSecond_succ_succ (n + 1) (ν + 1),
      Nat.factorial_succ]
    push_cast; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_05697.main := by
  intro n ν h
  have e : n - ν + (ν + 1) = n + 1 := by omega
  refine ⟨?_, ?_⟩
  · rw [OMA.D, OMA.hS, e]
  · rw [OMA.hS, e]
