import OMAStatements.S_oeis_a136092
import Mathlib

theorem OMA.a0 : OMA.S_oeis_a136092.a 0 = 1 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a136092.main) := by
  rintro ⟨h, -⟩
  have := h 0
  rw [OMA.a0] at this
  simp [Finset.sum_range_succ, Nat.factorial] at this
  norm_num at this
