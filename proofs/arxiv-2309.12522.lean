import OMAStatements.S_arxiv_2309_12522
import Mathlib

theorem OMA.key_bound (t : ℚ) (ht : 0 ≤ t) : ∀ k : ℕ,
    1 + ((k : ℚ) + 2) * t ^ (k + 1) + t ^ (k + 2) ≤ (1 + t) ^ (k + 2) := by
  intro k
  induction k with
  | zero => norm_num; nlinarith
  | succ k ih =>
    have h1 : 0 ≤ t ^ (k + 1) := pow_nonneg ht _
    have h2 : (1 + t) ^ (k + 1 + 2) = (1 + t) * (1 + t) ^ (k + 2) := by ring
    rw [h2]
    push_cast
    have h3 : 0 ≤ 1 + t := by linarith
    have h4 := mul_le_mul_of_nonneg_left ih h3
    have e1 : t ^ (k + 1 + 1) = t * t ^ (k + 1) := by ring
    have e2 : t ^ (k + 1 + 2) = t * t * t ^ (k + 1) := by ring
    have e3 : t ^ (k + 2) = t * t ^ (k + 1) := by ring
    rw [e1, e2]
    rw [e3] at h4
    nlinarith [mul_nonneg ht h1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_12522.main := by
  intro n r h1 h2 h3
  intro a
  have hr : (0 : ℚ) < r := by linarith
  have ha1 : 1 < a := by
    show 1 < (n : ℚ) / r
    rw [one_lt_div hr]; exact_mod_cast h3
  have ha2 : a < 2 := by
    show (n : ℚ) / r < 2
    rw [div_lt_iff₀ hr]; linarith
  have hn : (2 : ℚ) < n := by linarith
  set t := a - 1 with ht
  have ht0 : 0 ≤ t := by linarith
  have hat : a = 1 + t := by linarith
  have hn1 : 1 ≤ n := by exact_mod_cast (show (1 : ℚ) ≤ n by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have key := OMA.key_bound t ht0 k
  rw [← hat] at key
  push_cast at *
  have hapos : 0 < a ^ (k + 1) := pow_pos (by linarith) _
  have htn : 0 ≤ t ^ (k + 1) := pow_nonneg ht0 _
  have hD : 0 < ((k : ℚ) + 1 + 1 - a) * a ^ (k + 1) + t ^ (k + 1 + 1) := by
    have : 0 < (k : ℚ) + 1 + 1 - a := by linarith
    have := mul_pos this hapos
    have : 0 ≤ t ^ (k + 1 + 1) := pow_nonneg ht0 _
    linarith
  rw [one_lt_div hD]
  have e1 : a ^ (k + 1 + 1) = a * a ^ (k + 1) := by ring
  have e2 : t ^ (k + 1 + 1) = t * t ^ (k + 1) := by ring
  have e3 : a ^ (k + 2) = a * a ^ (k + 1) := by ring
  have e4 : t ^ (k + 2) = t * t ^ (k + 1) := by ring
  rw [e3, e4] at key
  rw [e2]
  rw [e2] at hD
  nlinarith
