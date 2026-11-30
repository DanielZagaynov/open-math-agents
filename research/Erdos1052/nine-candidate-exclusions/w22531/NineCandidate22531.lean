import SeedCutoff
import BranchInputs22531

/-! Assemble the nine-candidate branch exclusion from a bound on the sum of
reciprocals of its outside prime divisors. -/

namespace Erdos1052Outside22531

/-- The reciprocal tail estimate for the actual prime divisors in the branch. -/
def OutsideTailBound : Prop :=
  ∀ {n z : ℕ}, Branch n z → 10000000 ≤ z → z % 3 = 2 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∑ p ∈ outside n z, 1 / (p : ℚ)) ≤ 185 / 10^9

/-- Remove 22531 from the witnesses of the nine-candidate reduction when the
binary valuation exceeds 64. The hypotheses follow the order used in H2. -/
theorem ne_22531_of_nine_candidate (tail : OutsideTailBound) {n z w : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (residue : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q)
    (hodd : n.factorization 3967 % 2 = 1) (h3967 : 7 ≤ n.factorization 3967)
    (ha : 64 ∣ padicValNat 2 n)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (h19423 : 19423 ∣ n)
    (hset : S = {3967, z, w}) (hz3 : z % 3 = 2)
    (hd : z ∣ 2 ^ padicValNat 2 n + 1) (hz : 2097153 ≤ z)
    (hlarge : 64 < padicValNat 2 n) : w ≠ 22531 := by
  rintro rfl
  have hz10 : 10000000 ≤ z :=
    (Erdos1052SeedCutoff.nine_candidate_lower_bound h
      (fun q hq h2 h5' hmod hqn => (residue q hq h2 h5' hmod hqn).1)
      ha hset (by decide) hd hz).2.2
  have B := branch_of_nine h hz hS hset h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd
  have htail := tail B hz10 hz3 small
  rw [outside_eq_outside22531] at htail
  exact UnitaryPerfectCandidateBounds.false_of_unitaryPerfect_tail h hz10 hz3
    (hset ▸ hS) (by rw [Nat.factorization_def n Nat.prime_two]; exact hlarge.le) h3967 htail

end Erdos1052Outside22531

#print axioms Erdos1052Outside22531.ne_22531_of_nine_candidate
