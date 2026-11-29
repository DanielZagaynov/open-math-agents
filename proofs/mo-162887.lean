import OMAStatements.S_mo_162887
import Mathlib

open Module Submodule
open scoped InnerProductSpace
open InnerProductSpace

theorem OMA.fwd (N M : ℕ)
    (A : Fin M → OMA.S_mo_162887.Space N →ₗ[ℂ] OMA.S_mo_162887.Space N)
    (q : OrthonormalBasis (Fin N) ℂ (OMA.S_mo_162887.Space N))
    (hq : ∀ k (i j : Fin N), i.val + 1 < j.val ∨ j.val + 1 < i.val → ⟪q i, A k (q j)⟫_ℂ = 0) :
    ∃ b : Basis (Fin N) ℂ (OMA.S_mo_162887.Space N), ∀ k (j l : Fin N), l.val = j.val + 1 →
        OMA.S_mo_162887.initialSpan b j ≤ (OMA.S_mo_162887.initialSpan b l).comap (A k) := by
  refine ⟨q.toBasis, ?_⟩
  intro k j l hl
  unfold OMA.S_mo_162887.initialSpan
  rw [Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, OrthonormalBasis.coe_toBasis]
  rw [← OrthonormalBasis.sum_repr' q (A k (q m))]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i ≤ l
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · have h0 : ⟪q i, A k (q m)⟫_ℂ = 0 := by
      apply hq k i m
      right
      have h1 : (l : ℕ) < (i : ℕ) := not_le.mp hi
      have h2 : (m : ℕ) ≤ (j : ℕ) := hm
      omega
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

theorem OMA.bwd (N M : ℕ)
    (A : Fin M → OMA.S_mo_162887.Space N →ₗ[ℂ] OMA.S_mo_162887.Space N)
    (hA : ∀ k x y, ⟪A k x, y⟫_ℂ = ⟪x, A k y⟫_ℂ)
    (b : Basis (Fin N) ℂ (OMA.S_mo_162887.Space N))
    (hb : ∀ k (j l : Fin N), l.val = j.val + 1 →
        OMA.S_mo_162887.initialSpan b j ≤ (OMA.S_mo_162887.initialSpan b l).comap (A k)) :
    ∃ q : OrthonormalBasis (Fin N) ℂ (OMA.S_mo_162887.Space N), ∀ k (i j : Fin N),
        i.val + 1 < j.val ∨ j.val + 1 < i.val → ⟪q i, A k (q j)⟫_ℂ = 0 := by
  have hfr : finrank ℂ (OMA.S_mo_162887.Space N) = Fintype.card (Fin N) :=
    finrank_euclideanSpace
  let f : Fin N → OMA.S_mo_162887.Space N := fun i => b i
  have hf : LinearIndependent ℂ f := b.linearIndependent
  let q : OrthonormalBasis (Fin N) ℂ (OMA.S_mo_162887.Space N) :=
    gramSchmidtOrthonormalBasis hfr f
  have hqi : ∀ i, q i = gramSchmidtNormed ℂ f i := by
    intro i
    apply gramSchmidtOrthonormalBasis_apply
    have h1 := gramSchmidtNormed_unit_length (𝕜 := ℂ) i hf
    intro h0
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hspan : ∀ i : Fin N,
      span ℂ ((fun j => q j) '' Set.Iic i) = span ℂ (f '' Set.Iic i) := by
    intro i
    have h1 : (fun j => q j) = gramSchmidtNormed ℂ f := funext hqi
    rw [h1, span_gramSchmidtNormed, span_gramSchmidt_Iic]
  have hL : ∀ k (m l i : Fin N), l.val = m.val + 1 → l.val < i.val →
      ⟪q i, A k (q m)⟫_ℂ = 0 := by
    intro k m l i hl hi
    have h1 : q m ∈ OMA.S_mo_162887.initialSpan b m := by
      show q m ∈ span ℂ (f '' Set.Iic m)
      rw [← hspan m]
      exact Submodule.subset_span ⟨m, le_refl m, rfl⟩
    have h2 : A k (q m) ∈ span ℂ (f '' Set.Iic l) := hb k m l hl h1
    rw [← hspan l] at h2
    have h3 : ∀ x ∈ span ℂ ((fun j => q j) '' Set.Iic l), ⟪q i, x⟫_ℂ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m', hm', rfl⟩ := hx
        have hne : i ≠ m' := by
          intro h
          subst h
          have h4 : (i : ℕ) ≤ (l : ℕ) := hm'
          omega
        exact q.orthonormal.2 hne
      | zero => exact inner_zero_right _
      | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]
    exact h3 _ h2
  refine ⟨q, ?_⟩
  intro k i j hij
  rcases hij with h | h
  · rw [← hA k (q i) (q j), inner_eq_zero_symm]
    have hj := j.isLt
    exact hL k i ⟨i.val + 1, by omega⟩ j rfl h
  · have hi := i.isLt
    exact hL k j ⟨j.val + 1, by omega⟩ i rfl h

theorem OMA.solution : type_of% @OMA.S_mo_162887.main := by
  intro N M A hA
  constructor
  · rintro ⟨q, hq⟩
    exact OMA.fwd N M A q hq
  · rintro ⟨b, hb⟩
    exact OMA.bwd N M A hA b hb
