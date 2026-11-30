import OMAStatements.S_mo_411871
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_411871.main := by
  intro k p
  have h : ∀ j : Fin k, Set.Finite {t : ℝ | p j ≠ 0 ∧ (p j).eval t = 0} := by
    intro j
    by_cases hj : p j = 0
    · simp [hj]
    · exact (Polynomial.finite_setOf_isRoot hj).subset (fun t ht => ht.2)
  refine (Set.finite_iUnion h).subset ?_
  rintro t ⟨j, hj⟩
  exact Set.mem_iUnion.2 ⟨j, hj⟩
