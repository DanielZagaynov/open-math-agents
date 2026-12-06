import OMAStatements.S_mo_498843
import Mathlib

open OMA.S_mo_498843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  classical
  intro h
  have h2 := congrArg (Polynomial.eval 1) (h 2).2
  have hov : Polynomial.eval 1 (overlapPolynomial 2) = 0 := by
    unfold overlapPolynomial
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro F hF
    have : F.card ≠ 0 := by
      rw [Finset.mem_erase] at hF
      exact Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hF.1)
    simp [zero_pow this]
  have hdist : Polynomial.eval 1 (distributionPolynomial 2) = ((connectedGraphs 2).card : ℤ) - 1 := by
    unfold distributionPolynomial
    simp [Polynomial.eval_finsetSum]
  have hcard : 2 ≤ (connectedGraphs 2).card := by
    have h1 : (⊤ : SimpleGraph (Fin 3)) ∈ connectedGraphs 2 := by
      unfold connectedGraphs; simpa using SimpleGraph.connected_top
    have h2' : SimpleGraph.pathGraph 3 ∈ connectedGraphs 2 := by
      unfold connectedGraphs; simpa using SimpleGraph.pathGraph_connected 2
    have hne : (⊤ : SimpleGraph (Fin 3)) ≠ SimpleGraph.pathGraph 3 := by
      intro he
      have : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
      rw [he] at this
      simp [SimpleGraph.pathGraph_adj] at this
    calc 2 = ({⊤, SimpleGraph.pathGraph 3} : Finset (SimpleGraph (Fin 3))).card := by
            rw [Finset.card_pair hne]
      _ ≤ _ := Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
  rw [hov, hdist] at h2
  omega
