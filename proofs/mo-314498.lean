import OMAStatements.S_mo_314498
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314498.main := by
  refine ⟨fun x ⟨h, _⟩ => ?_, ?_⟩
  · funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).1 h i (Finset.mem_univ _)
    simpa using this
  · refine ⟨?_, ?_, ?_⟩
    · simp [Fin.sum_univ_five]
    · simp [Fin.sum_univ_five, pow_three]
    · simp
