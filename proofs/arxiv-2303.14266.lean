import OMAStatements.S_arxiv_2303_14266
import Mathlib

open Polynomial

theorem OMA.key (a m : ℕ) (x : ℤ) :
    (descPochhammer ℤ a).eval x * (descPochhammer ℤ m).eval (x - a) =
      (descPochhammer ℤ m).eval x * (descPochhammer ℤ a).eval (x - m) := by
  have h1 := congrArg (fun p => p.eval x) (descPochhammer_mul (R := ℤ) a m)
  have h2 := congrArg (fun p => p.eval x) (descPochhammer_mul (R := ℤ) m a)
  simp only [eval_mul, eval_comp, eval_sub, eval_X, eval_natCast] at h1 h2
  rw [h1, h2, add_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_14266.main := by
  intro n N k r hn hN hk _
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, n * N = m + 1 := ⟨n * N - 1, by
    have := Nat.mul_pos hn hN; omega⟩
  rw [hm]
  simp only [Nat.add_sub_cancel]
  have hmz : ((n : ℤ) * N) = (m : ℤ) + 1 := by exact_mod_cast hm
  have e1 : (n : ℤ) * r - ((a + 1 : ℕ) : ℤ) = ((n : ℤ) * r - 1) - (a : ℤ) := by push_cast; ring
  have e2 : (n : ℤ) * (r - N) = ((n : ℤ) * r - 1) - (m : ℤ) := by linear_combination (-1 : ℤ) * hmz
  rw [e1, e2]
  set x := (n : ℤ) * r - 1
  have hf : (m.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ hf
  have c1 := Ring.descPochhammer_eq_factorial_smul_choose (x - a) m
  have c2 := Ring.descPochhammer_eq_factorial_smul_choose x m
  rw [nsmul_eq_mul] at c1 c2
  have := OMA.key a m x
  simp only [← eval_eq_smeval] at c1 c2 ⊢
  calc (m.factorial : ℤ) * ((descPochhammer ℤ a).eval x * Ring.choose (x - a) m)
      = (descPochhammer ℤ a).eval x * (descPochhammer ℤ m).eval (x - a) := by rw [c1]; ring
    _ = (descPochhammer ℤ m).eval x * (descPochhammer ℤ a).eval (x - m) := this
    _ = _ := by rw [c2]; ring
