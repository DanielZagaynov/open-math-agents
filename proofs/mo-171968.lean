import OMAStatements.S_mo_171968
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  intro k S _ z h X hX hcl
  classical
  have hzl : ∀ b : S, z * b = z := fun b => by
    calc z * b = z * z * z * b := by rw [h z z z]
      _ = z := h (z * z) z b
  have hzr : ∀ b : S, b * z = z := fun b => by
    calc b * z = b * (z * z * z) := by rw [h z z z]
      _ = b * (z * z) * z := (mul_assoc _ _ _).symm
      _ = z := h b (z * z) z
  let T : Finset S := X ∪ (X ×ˢ X).image (fun p => p.1 * p.2) ∪ {z}
  have hmem : ∀ a : S, a ∈ T ↔ (a ∈ X ∨ (∃ u ∈ X, ∃ v ∈ X, u * v = a) ∨ a = z) := by
    intro a
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_singleton, Prod.exists]
    aesop
  have key : ∀ a b : S, a ∈ T → b ∈ T → a * b ∈ T := by
    intro a b ha hb
    rw [hmem] at ha hb
    rw [hmem]
    rcases ha with ha | ⟨u, hu, v, hv, rfl⟩ | rfl
    · rcases hb with hb | ⟨u, hu, v, hv, rfl⟩ | rfl
      · exact Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)
      · right; right; rw [← mul_assoc]; exact h a u v
      · right; right; exact hzr a
    · right; right; exact h u v b
    · right; right; exact hzl b
  let U : Subsemigroup S := { carrier := (T : Set S), mul_mem' := fun ha hb => key _ _ ha hb }
  have hle : Subsemigroup.closure (X : Set S) ≤ U := by
    rw [Subsemigroup.closure_le]
    intro x hx
    show x ∈ T
    rw [hmem]; exact Or.inl hx
  have hall : ∀ s : S, s ∈ T := by
    intro s
    have : s ∈ Subsemigroup.closure (X : Set S) := by rw [hcl]; trivial
    exact hle this
  let _ : Fintype S := ⟨T, hall⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hc : Fintype.card S = T.card := rfl
  rw [hc]
  have h1 : T.card ≤ X.card + X.card * X.card + 1 := by
    calc T.card ≤ (X ∪ (X ×ˢ X).image (fun p => p.1 * p.2)).card + ({z} : Finset S).card :=
          Finset.card_union_le _ _
      _ ≤ (X.card + ((X ×ˢ X).image (fun p => p.1 * p.2)).card) + 1 := by
          rw [Finset.card_singleton]
          exact Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ X.card + X.card * X.card + 1 := by
          have := Finset.card_image_le (s := X ×ˢ X) (f := fun p : S × S => p.1 * p.2)
          rw [Finset.card_product] at this
          omega
  have h2 : X.card * X.card ≤ k * k := Nat.mul_le_mul hX hX
  nlinarith
