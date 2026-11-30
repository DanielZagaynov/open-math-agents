import OMAStatements.S_arxiv_2408_10728
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_10728.main := by
  intro G _ _ H K hHK
  let φ : G ⧸ H → G ⧸ K := Quotient.map' id (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢; exact hHK h)
  have hφ : Function.Surjective φ := by
    intro x; induction x using QuotientGroup.induction_on with
    | H g => exact ⟨(g : G ⧸ H), rfl⟩
  refine ⟨LinearMap.funLeft ℚ ℚ φ, LinearMap.funLeft_injective_of_surjective _ _ _ hφ, ?_⟩
  intro g f; funext x
  induction x using QuotientGroup.induction_on with
  | H a => rfl
