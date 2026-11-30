import LargeDonorFourthCore
import LargeDonorBounds

/-! The six-case witness excludes the 144909383383 divisor when w is 17839. -/

namespace Erdos1052LargeDonor.Fourth

theorem fourth_donor_excluded : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    ∀ z0 w : ℕ, (S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → w=17839 → ¬144909383383∣n := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  obtain ⟨hs, hz3, hzd, he, hz, hw⟩ := witness


  have modw : w%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hz10 := (Erdos1052SeedCutoff.nine_candidate_lower_bound hu
    (fun q hp h2 h5' hm hd => (hres q hp h2 h5' hm hd).1) ha hs modw hzd hz).2.2
  have epos : 0<padicValNat 2 n := by
    by_contra! hle
    have heq : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero hle
    have dvd : z∣2 := by simpa [heq] using hzd
    have tooSmall := Nat.le_of_dvd (by decide : 0<2) dvd
    exact (by decide : ¬ 2097153≤2) (hz.trans tooSmall)
  have v64 : 64≤n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.le_of_dvd epos ha
  intro eqw
  subst w
  have tail := UnitaryPerfectTail17839.outside_tail_for_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd hsmall hz10 hz3
  exact exclude_of_interval hu hz3 (hs ▸ hS) (product_interval hu hz10 hz3 (hs ▸ hS) v64 hpow tail h3 h5 h7 h19 h31 h223 h607)

end Erdos1052LargeDonor.Fourth

#print axioms Erdos1052LargeDonor.Fourth.fourth_donor_excluded
