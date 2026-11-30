import OMAStatements.S_arxiv_1812_06588
import Mathlib

theorem OMA.step_lemma (m C x0 : ℝ) (hm : m - 1 ≠ 0) (k : ℕ) :
    m * ((C / (m - 1) + x0) * m ^ k - C / (m - 1)) + C
      = (C / (m - 1) + x0) * m ^ (k + 1) - C / (m - 1) := by
  have h : C / (m - 1) * (m - 1) = C := div_mul_cancel₀ C hm
  rw [pow_succ]
  linear_combination (-1 : ℝ) * h

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06588.main := by
  intro n r ρ p q hp hq a α b β ha hα hb hβ A A' B B' k
  have hpq : p * q - 1 ≠ 0 := by nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha (2 * k + 1), hα (2 * k), h1, ← OMA.step_lemma (p * q) A (a 0) hpq k]
      simp only [A]; ring
    · rw [hα (2 * k + 1), ha (2 * k), h2, ← OMA.step_lemma (p * q) A' (α 0) hpq k]
      simp only [A']; ring
    · rw [hb (2 * k + 1), hβ (2 * k), h3, ← OMA.step_lemma (p * q) B (b 0) hpq k]
      simp only [B]; ring
    · rw [hβ (2 * k + 1), hb (2 * k), h4, ← OMA.step_lemma (p * q) B' (β 0) hpq k]
      simp only [B']; ring
