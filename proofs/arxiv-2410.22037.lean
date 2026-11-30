import OMAStatements.S_arxiv_2410_22037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_22037.main := by
  intro F _ q hq x y hx hy
  obtain ⟨m, rfl⟩ : ∃ m, q = 4 * m + 1 := ⟨q / 4, by omega⟩
  have e1 : (3 * (4 * m + 1) + 1) / 2 = 6 * m + 2 := by omega
  have e2 : (4 * m + 1 - 1) / 2 = 2 * m := by omega
  have e3 : 4 * m + 1 - (4 * m + 1 - 1) / 4 = 3 * m + 1 := by omega
  simp only [OMA.S_arxiv_2410_22037.curve, OMA.S_arxiv_2410_22037.theta, e1, e2, e3]
  refine ⟨?_, ?_⟩
  · simp only [div_pow, ← pow_mul]
    field_simp
    ring
  · ext <;> simp only [div_pow, ← pow_mul] <;> field_simp <;> ring
