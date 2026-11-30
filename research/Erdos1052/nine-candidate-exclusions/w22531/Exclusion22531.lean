import ActualTail22531
import NineCandidate22531

/-! A complete exclusion of 22531 under the nine-candidate hypotheses of Erdős 1052. -/

namespace Erdos1052Outside22531

/-- In the large binary-valuation branch the repeated prime cannot be 22531. -/
theorem nine_candidate_excludes_22531 {n z w : ℕ} {S : Finset ℕ}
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
    (hlarge : 64 < padicValNat 2 n) : w ≠ 22531 :=
  ne_22531_of_nine_candidate (fun B hb hm hs => UnitaryPerfectTail22531.outside_tail B hb hm hs)
    h hS h3 h5 h7 h19 h31 h223 h607 small residue hodd h3967 ha h8191 h16381 h19423
    hset hz3 hd hz hlarge

end Erdos1052Outside22531

#print axioms Erdos1052Outside22531.nine_candidate_excludes_22531
