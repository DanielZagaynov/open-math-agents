import OMAStatements.S_mo_428596
import Mathlib

open OMA.S_mo_428596

def OMA.e (x y : QuaternionGroup 2) : Fin 4 ⊕ Fin 4 → QuaternionGroup 2
  | .inl i => (x * y) ^ (i : ℕ)
  | .inr i => x * (x * y) ^ (i : ℕ)

set_option maxRecDepth 100000 in
lemma OMA.inj : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    Function.Injective (OMA.e x y) := by decide +kernel

set_option maxRecDepth 100000 in
lemma OMA.adj : ∀ x y : QuaternionGroup 2, x ^ 2 ≠ 1 → y ^ 2 ≠ 1 → y ≠ x → y ≠ x⁻¹ →
    ∀ a b, (OMA.e x y a ≠ OMA.e x y b ∧
      (((OMA.e x y a)⁻¹ * OMA.e x y b = x ∨ (OMA.e x y a)⁻¹ * OMA.e x y b = x⁻¹ ∨
        (OMA.e x y a)⁻¹ * OMA.e x y b = y ∨ (OMA.e x y a)⁻¹ * OMA.e x y b = y⁻¹) ∨
       ((OMA.e x y b)⁻¹ * OMA.e x y a = x ∨ (OMA.e x y b)⁻¹ * OMA.e x y a = x⁻¹ ∨
        (OMA.e x y b)⁻¹ * OMA.e x y a = y ∨ (OMA.e x y b)⁻¹ * OMA.e x y a = y⁻¹))) ↔
      ((a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)) := by decide +kernel

lemma OMA.sq (x : QuaternionGroup 2) (hx : orderOf x = 4) : x ^ 2 ≠ 1 := by
  intro h2
  have := orderOf_dvd_of_pow_eq_one h2
  rw [hx] at this
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_mo_428596.main := by
  intro x y hx hy hxy hxy'
  have hx2 := OMA.sq x hx
  have hy2 := OMA.sq y hy
  have hbij : Function.Bijective (OMA.e x y) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨OMA.inj x y hx2 hy2 hxy hxy', by simp [QuaternionGroup.card]⟩
  let φ := Equiv.ofBijective (OMA.e x y) hbij
  let ψ : completeBipartiteGraph (Fin 4) (Fin 4) ≃g cayley x y :=
    { toEquiv := φ
      map_rel_iff' := by
        intro a b
        have h := OMA.adj x y hx2 hy2 hxy hxy' a b
        simp only [cayley, SimpleGraph.fromRel_adj, completeBipartiteGraph_adj]
        exact h }
  exact ⟨ψ.symm⟩
