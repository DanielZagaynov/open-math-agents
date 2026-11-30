import OMAStatements.S_arxiv_2009_07381
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_07381.main := by
  intro k _ _ n d r _ M _ L hL a ha
  refine ⟨⟨fun l j => a (L l j), ?_⟩, fun l j => rfl, ?_⟩
  · intro l l' h
    apply L.injective
    funext j
    exact ha (congrFun h j)
  · intro l i
    obtain ⟨j, hj⟩ := (hL (L l)).1 ⟨l, rfl⟩ i
    unfold OMA.S_arxiv_2009_07381.distractedGenerator
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    apply Finset.prod_eq_zero (i := L l j)
    · simp [hj]
    · exact sub_self _
