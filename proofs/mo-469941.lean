import OMAStatements.S_mo_469941
import Mathlib

theorem OMA.red469941 (p : ℕ) (hp : 0 < p) :
    (∃ x : ℕ, x ^ 3 ≡ 3 [MOD p]) ↔ ∃ x < p, x ^ 3 % p = 3 % p := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x % p, Nat.mod_lt _ hp, ?_⟩
    rw [← Nat.pow_mod]
    exact hx
  · rintro ⟨x, -, hx⟩
    exact ⟨x, hx⟩

theorem OMA.fin469941 : ∀ L : ℕ, L < 29 → ∀ M : ℕ, M < 6 → (L ^ 2 + 27 * M ^ 2) % 4 = 0 →
    (∀ a : ℕ, a < (L ^ 2 + 27 * M ^ 2) / 4 + 1 → a ∣ (L ^ 2 + 27 * M ^ 2) / 4 →
      a = 1 ∨ a = (L ^ 2 + 27 * M ^ 2) / 4) →
    1 < (L ^ 2 + 27 * M ^ 2) / 4 →
    ((∃ x : ℕ, x < (L ^ 2 + 27 * M ^ 2) / 4 ∧
      x ^ 3 % ((L ^ 2 + 27 * M ^ 2) / 4) = 3 % ((L ^ 2 + 27 * M ^ 2) / 4)) ↔ 3 ∣ M) := by
  intro L hL M hM
  interval_cases L <;> interval_cases M <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_469941.main := by
  intro p hp _ _ L M h
  have hp1 := hp.one_lt
  have hM : M < 6 := by nlinarith
  have hL : L < 29 := by nlinarith
  have h4 : (L ^ 2 + 27 * M ^ 2) % 4 = 0 := by omega
  have hpe : p = (L ^ 2 + 27 * M ^ 2) / 4 := by omega
  rw [OMA.red469941 p (by omega)]
  have := OMA.fin469941 L hL M hM h4
    (by rw [← hpe]; intro a _ ha; exact hp.eq_one_or_self_of_dvd a ha) (by omega)
  rw [← hpe] at this
  exact this
