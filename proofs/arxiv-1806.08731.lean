import OMAStatements.S_arxiv_1806_08731
import Mathlib

open OMA.S_arxiv_1806_08731 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_08731.main := by
  intro m hm l
  refine ⟨{ toFun := fun p => ⟨(l - p.val.1 - p.val.2.1 - 1, p.val.1, 1 + p.val.2.1 + p.val.2.2), ?_⟩
            invFun := fun q => ⟨(q.val.2.1, l - 1 - q.val.1 - q.val.2.1, q.val.1 + q.val.2.1 + q.val.2.2 - l), ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun p => rfl, fun p => rfl, ?_⟩
  · obtain ⟨⟨a, b, c⟩, h⟩ := p
    simp only at h ⊢
    omega
  · obtain ⟨⟨a, b, c⟩, h⟩ := q
    simp only at h ⊢
    omega
  · rintro ⟨⟨a, b, c⟩, h⟩
    simp only at h
    apply Subtype.ext
    dsimp only
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor <;> omega
  · rintro ⟨⟨a, b, c⟩, h⟩
    simp only at h
    apply Subtype.ext
    dsimp only
    simp only [Prod.mk.injEq, true_and, and_true]
    constructor <;> omega
  · rintro ⟨⟨a, b, c⟩, h⟩
    simp only at h
    show l - a - b - 1 + 2 * a + 3 * (1 + b + c) = a + 2 * b + 3 * c + 3 * m
    omega

