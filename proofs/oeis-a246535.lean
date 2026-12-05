import OMAStatements.S_oeis_a246535
import Mathlib

open OMA.S_oeis_a246535 in
theorem OMA.part1 (n m : ℕ) (_hn : 0 < n) :
    (Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n) := by
  constructor
  · intro h b hb _
    exact h b hb
  · intro h b hb
    by_cases hbm : b ^ n ≤ m
    · exact h b hb hbm
    · have hlt : m < b ^ n := Nat.lt_of_not_le hbm
      have hlen : (Nat.digits b m).length ≤ n :=
        (Nat.digits_length_le_iff (k := n) (by omega : 1 < b) m).2 hlt
      unfold distinct
      exact le_trans (List.toFinset_card_le _) hlen

open OMA.S_oeis_a246535 in
theorem OMA.check : ∀ b ∈ Finset.Icc 2 37, distinct b 2610787117 ≤ 6 := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  refine ⟨fun n m hn => OMA.part1 n m hn, ?_, ?_, ?_, ?_⟩
  · rw [OMA.part1 6 2610787117 (by norm_num)]
    intro b hb hbm
    have hb37 : b ≤ 37 := by
      by_contra hc
      have h38 : 38 ≤ b := by omega
      have : 38 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left h38 6
      norm_num at this
      omega
    exact OMA.check b (Finset.mem_Icc.2 ⟨hb, hb37⟩)
  · intro h
    have h8 := h 8 (by norm_num)
    have : OMA.S_oeis_a246535.distinct 8 2610787118 = 7 := by decide +kernel
    omega
  · decide +kernel
  · decide +kernel
