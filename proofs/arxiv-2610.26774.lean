import OMAStatements.S_arxiv_2610_26774
import Mathlib

open OMA.S_arxiv_2610_26774 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_26774.main := by
  intro κ a b c hκ ha hb hc h
  have hk : 0 < κ := by omega
  have key : ∀ x y : ℕ, y < κ → (x * κ + y) / κ = x ∧ (x * κ + y) % κ = y := by
    intro x y hy
    constructor
    · rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hy, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have sh : ∀ x, x % κ ≠ κ - 1 →
      shifted κ x / κ = x / κ + 1 ∧ shifted κ x % κ = κ - 2 - x % κ := by
    intro x hx
    have := Nat.mod_lt x hk
    unfold shifted
    rw [if_neg hx]
    exact key _ _ (by omega)
  obtain ⟨q, r, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hma := Nat.mod_lt a hk
  have hmb := Nat.mod_lt b hk
  have hr : r < κ := by split_ifs at h6 <;> omega
  obtain ⟨hcq, hcr⟩ := key q r hr
  subst h7
  have hsc : shifted κ (q * κ + r) = (q + 1) * κ + (κ - 2 - r) := by
    unfold shifted
    rw [if_neg hc, hcq, hcr]
  rw [hcr] at hc
  rintro ⟨q', r', -, -, h3', -, -, h6', h7'⟩
  obtain ⟨ha1, ha2⟩ := sh a ha
  obtain ⟨hb1, hb2⟩ := sh b hb
  rw [ha1, hb1] at h3'
  rw [ha2, hb2] at h6'
  have hr' : r' < κ := by split_ifs at h6' <;> omega
  rw [hsc] at h7'
  have := key (q + 1) (κ - 2 - r) (by omega)
  rw [h7', (key q' r' hr').1] at this
  omega
