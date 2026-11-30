import OMAStatements.S_arxiv_2401_09497
import Mathlib

open OMA.S_arxiv_2401_09497 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_09497.main := by
  intro p hp
  have h2 := hp.two_le
  unfold WeaklyConsecutive oneInversion
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i hi
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi ⊢
    split_ifs <;> omega
  · intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    simp only at hij
    split_ifs at hij <;> omega
  · intro y hy
    simp only [Finset.coe_Icc, Set.mem_Icc] at hy
    by_cases hy1 : y = 1
    · refine ⟨p - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · simp [hy1]
    · refine ⟨y - 1, ?_, ?_⟩
      · simp only [Finset.coe_Icc, Set.mem_Icc]; omega
      · simp only
        rw [if_neg (by omega)]
        omega
  · intro i hi j hj m hmi hmij
    simp only [Finset.mem_Icc] at hi hj
    by_cases hik : i = p - 1
    · rw [if_pos hik] at hmi
      exact dvd_trans hmi (one_dvd _)
    · rw [if_neg hik] at hmi
      by_cases hjk : j = p - 1
      · rw [if_pos hjk]
        have hp1 : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
          have : p - 1 + 1 = p := by omega
          exact_mod_cast this
        have hmp : m ∣ (p : ℤ) := by
          have h := dvd_sub hmi hmij
          have e : ((i + 1 : ℕ) : ℤ) - ((i : ℤ) - (j : ℤ)) = (p : ℤ) := by
            rw [hjk]; push_cast; rw [← hp1]; ring
          rwa [e] at h
        have hn : m.natAbs ∣ p := by
          have := Int.natAbs_dvd_natAbs.mpr hmp
          simpa using this
        rcases (Nat.Prime.eq_one_or_self_of_dvd hp _ hn) with h1 | h1
        · have : m.natAbs ∣ (1 : ℤ).natAbs := by rw [h1, Int.natAbs_one]
          exact_mod_cast Int.natAbs_dvd_natAbs.mp this
        · exfalso
          have := Int.natAbs_dvd_natAbs.mpr hmi
          rw [h1] at this
          simp only [Int.natAbs_natCast] at this
          have := Nat.le_of_dvd (by omega) this
          omega
      · rw [if_neg hjk]
        have h := dvd_sub hmi hmij
        have e : ((i + 1 : ℕ) : ℤ) - ((i : ℤ) - (j : ℤ)) = ((j + 1 : ℕ) : ℤ) := by
          push_cast; ring
        rwa [e] at h
