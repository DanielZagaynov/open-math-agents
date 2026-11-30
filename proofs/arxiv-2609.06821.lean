import OMAStatements.S_arxiv_2609_06821
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_06821.main := by
  intro V _ T _ hT
  classical
  intro leaves internal
  have h1 := T.sum_degrees_eq_twice_card_edges
  have h2 := hT.card_edgeFinset
  have hsum : (∑ v, ((T.degree v : ℤ) - 2)) = -2 := by
    rw [Finset.sum_sub_distrib]
    have : (∑ v, (T.degree v : ℤ)) = ((∑ v, T.degree v : ℕ) : ℤ) := by push_cast; rfl
    rw [this, h1, Finset.sum_const, Finset.card_univ, ← h2]
    simp
    ring
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => T.degree v = 1)
    (fun v => (T.degree v : ℤ) - 2)
  have hleaf : (∑ v ∈ Finset.univ.filter (fun v => T.degree v = 1), ((T.degree v : ℤ) - 2))
      = -(leaves.card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ))]
    · simp [leaves]
    · intro v hv
      simp only [Finset.mem_filter] at hv
      rw [hv.2]; norm_num
  have hP1 : (leaves.card : ℤ) = 2 + ∑ v ∈ internal, ((T.degree v : ℤ) - 2) := by
    have : (∑ v ∈ internal, ((T.degree v : ℤ) - 2)) =
      ∑ v ∈ Finset.univ.filter (fun v => ¬ T.degree v = 1), ((T.degree v : ℤ) - 2) := rfl
    rw [this]
    linarith
  refine ⟨hP1, ?_⟩
  intro h
  have : (∑ v ∈ internal, ((T.degree v : ℤ) - 2)) = internal.card := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ))]
    · simp
    · intro v hv
      rw [h v hv]; norm_num
  linarith
