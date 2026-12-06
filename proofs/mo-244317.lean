import OMAStatements.S_mo_244317
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at h8
  have key : ∀ a : ℕ, a < y → IsSquare ((a : ℕ) : ZMod p) := by
    intro a
    induction a using Nat.recOnMul with
    | zero => intro _; exact ⟨0, by simp⟩
    | one => intro _; exact ⟨1, by simp⟩
    | prime q hq =>
      intro hqy
      by_cases hq2 : q = 2
      · subst hq2; exact_mod_cast (ZMod.exists_sq_eq_two_iff hp2).2 (Or.inl h8)
      · haveI := Fact.mk hq
        rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hq2]
        have : ((p : ℕ) : ZMod q) = 1 := by
          rw [← ZMod.natCast_mod, hr q hq hq2 hqy]; simp
        rw [this]; exact ⟨1, by simp⟩
    | mul a b ha hb =>
      intro hab
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · exact ⟨0, by simp⟩
      rcases Nat.eq_zero_or_pos b with rfl | hb0
      · exact ⟨0, by simp⟩
      push_cast
      exact (ha (lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb0) hab)).mul
        (hb (lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha0) hab))
  exact key
