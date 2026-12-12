import OMAStatements.S_oeis_a281900
import Mathlib

open OMA.S_oeis_a281900 in
theorem OMA.ones_prop : HasRunProperty (fun _ => 1) := by
  refine ⟨fun _ => Nat.one_pos, fun n => ⟨Nat.one_pos, 1, ?_, ?_⟩⟩
  · intro i hi
    have : i = 0 := by simp only at hi; omega
    subst this; simp
  · simp

open OMA.S_oeis_a281900 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281900.main) := by
  rintro ⟨a, ⟨⟨hpos, _⟩, hmin⟩, hall⟩
  have ha : a = fun _ => 1 := by
    rcases hmin _ OMA.ones_prop with h | ⟨k, hk, _⟩
    · exact h.symm
    · have := hpos k; simp at hk; omega
  obtain ⟨i, hi⟩ := hall 2 le_rfl
  rw [ha] at hi; simp at hi
