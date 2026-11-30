import OMAStatements.S_arxiv_2608_29400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29400.main := by
  intro ι E _ _ s t U V W _ _ _ _ _ _ _ _ _ B₁ B₂ B₃ I J₂ J₃ α
  constructor
  · intro h S hinv hI
    have key := h S true hinv (fun _ => hI) (fun h => absurd h (by simp))
    simp only [if_true, one_mul] at key
    have hle : ∀ i ∈ (Finset.univ : Finset ι),
        Module.finrank ℂ (S i) ≤ Module.finrank ℂ (U i) :=
      fun i _ => Submodule.finrank_le (S i)
    have hsum : ∑ i, Module.finrank ℂ (S i) = ∑ i, Module.finrank ℂ (U i) :=
      le_antisymm (Finset.sum_le_sum hle) (by omega)
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
    intro i
    exact Submodule.eq_top_of_finrank_eq (heq i (Finset.mem_univ i))
  · intro h S framed hinv hI _
    cases framed with
    | false => simp
    | true =>
      have hS := h S hinv (hI rfl)
      simp only [if_true, one_mul]
      have : ∀ i, Module.finrank ℂ (S i) = Module.finrank ℂ (U i) := by
        intro i; rw [hS i]; exact finrank_top ℂ (U i)
      simp only [this]
      exact le_refl _
