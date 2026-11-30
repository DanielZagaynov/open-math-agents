import OMAStatements.S_mo_231960
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_231960.main := by
  intro T a b c h0 hb hc
  rcases le_total T b with h1 | h1 <;> rcases le_total T c with h2 | h2 <;> simp only [min_def] <;> split_ifs <;> linarith
