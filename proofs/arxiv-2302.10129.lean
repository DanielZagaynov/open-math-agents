import OMAStatements.S_arxiv_2302_10129
import Mathlib

open Finset

theorem OMA.key (a b n : ℕ) (hd : ∀ x ∈ range n, a ∣ x + 1 → ¬ b ∣ x + 1) :
    ((range n).filter fun m ↦ ¬ a ∣ m + 1 ∧ ¬ b ∣ m + 1).card = n - n / a - n / b := by
  have h1 := Finset.card_filter_add_card_filter_not (s := range n)
    (fun m ↦ a ∣ m + 1 ∨ b ∣ m + 1)
  have h2 : ((range n).filter fun m ↦ a ∣ m + 1 ∨ b ∣ m + 1) =
      ((range n).filter fun m ↦ a ∣ m + 1) ∪ ((range n).filter fun m ↦ b ∣ m + 1) :=
    Finset.filter_or _ _ _
  have h3 : Disjoint ((range n).filter fun m ↦ a ∣ m + 1) ((range n).filter fun m ↦ b ∣ m + 1) :=
    Finset.disjoint_filter.mpr hd
  rw [h2, Finset.card_union_of_disjoint h3, Nat.card_multiples, Nat.card_multiples] at h1
  simp only [card_range, not_or] at h1
  omega

theorem OMA.divlem (c w : ℕ) (hc : 0 < c) (hw : 0 < w) : (c * w - 1) / c = w - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
  have e : c * (k + 1) = k * c + c := by ring
  rw [e]
  apply Nat.div_eq_of_lt_le
  · simp only [Nat.add_sub_cancel]; omega
  · simp only [Nat.add_sub_cancel]; rw [add_mul, one_mul]; omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10129.main := by
  intro δ w₁ w₂ hδ h1 h2 hc
  intro d
  have dA : d = (δ * w₂) * w₁ := by simp only [d]; ring
  have dB : d = (δ * w₁) * w₂ := rfl
  have e1 : ∀ x, d ∣ x * w₁ ↔ δ * w₂ ∣ x := by
    intro x
    rw [dA]; exact Nat.mul_dvd_mul_iff_right h1
  have e2 : ∀ x, d ∣ x * w₂ ↔ δ * w₁ ∣ x := by
    intro x
    rw [dB]; exact Nat.mul_dvd_mul_iff_right h2
  simp only [e1, e2]
  rw [OMA.key]
  · have hd1 : (d - 1) / (δ * w₂) = w₁ - 1 := by
      rw [dA]; exact OMA.divlem _ _ (Nat.mul_pos hδ h2) h1
    have hd2 : (d - 1) / (δ * w₁) = w₂ - 1 := by
      rw [dB]; exact OMA.divlem _ _ (Nat.mul_pos hδ h1) h2
    rw [hd1, hd2]
    have a : w₁ + w₂ ≤ w₁ * w₂ + 1 := by
      nlinarith [Nat.mul_le_mul (Nat.sub_le w₁ 1) (Nat.sub_le w₂ 1)]
    have b : w₁ * w₂ ≤ d := by
      simp only [d]; rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hδ
    omega
  · intro x hx ha hb
    rw [mem_range] at hx
    obtain ⟨k, hk⟩ := ha
    have : w₁ ∣ k := by
      rw [hk] at hb
      have : δ * w₁ ∣ δ * (w₂ * k) := by rw [← mul_assoc]; exact hb
      have := (Nat.mul_dvd_mul_iff_left hδ).mp this
      exact hc.dvd_of_dvd_mul_left this
    obtain ⟨j, hj⟩ := this
    have hdj : d ∣ x + 1 := ⟨j, by rw [hk, hj]; simp only [d]; ring⟩
    have := Nat.le_of_dvd (by omega) hdj
    omega
