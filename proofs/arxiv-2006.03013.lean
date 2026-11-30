import OMAStatements.S_arxiv_2006_03013
import Mathlib

open OMA.S_arxiv_2006_03013 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  set ee : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩ with hee
  have key : ∀ x : (rightMul e).range, ((x : H) • ee) = x := by
    rintro ⟨x, y, rfl⟩
    apply Subtype.ext
    show (y * e) * e = y * e
    rw [mul_assoc, he]
  have hfix : ∀ g : (rightMul e).range →ₗ[H] M, e • g ee = g ee := by
    intro g
    rw [← map_smul]
    congr 1
    exact key ee
  let φ : ((rightMul e).range →ₗ[H] M) →+ idemImage (M := M) e :=
    { toFun := fun g => ⟨g ee, ⟨g ee, hfix g⟩⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective φ.toIntLinearMap ⟨?_, ?_⟩, fun g => rfl⟩
  · intro g g' h
    have h' : g ee = g' ee := congrArg Subtype.val h
    apply LinearMap.ext
    intro x
    rw [← key x, map_smul, map_smul, h']
  · rintro ⟨v, y, hy⟩
    refine ⟨(LinearMap.toSpanSingleton H M v).comp (rightMul e).range.subtype, ?_⟩
    apply Subtype.ext
    show e • v = v
    have hy' : e • y = v := hy
    rw [← hy', smul_smul, he]
