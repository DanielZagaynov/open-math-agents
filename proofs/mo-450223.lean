import OMAStatements.S_mo_450223
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_450223.main := by
  intro F _ _ h
  classical
  have hc : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hdvd : 3 ∣ Fintype.card Fˣ := by
    rw [hc]; omega
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hdvd
  have h3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have h1 : u ≠ 1 := by
    intro hu1
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  set ω : F := (u : F) with hωdef
  have hω3 : ω ^ 3 = 1 := by
    rw [hωdef, ← Units.val_pow_eq_pow_val, h3, Units.val_one]
  have hω1 : ω - 1 ≠ 0 := by
    intro h0
    apply h1
    ext
    rw [Units.val_one]
    exact sub_eq_zero.mp h0
  have hω : ω ^ 2 + ω + 1 = 0 := by
    have hprod : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination hω3
    rcases mul_eq_zero.mp hprod with h0 | h0
    · exact absurd h0 hω1
    · exact h0
  exact ⟨12 * (2 * ω + 1), by linear_combination (-576 : F) * hω⟩
