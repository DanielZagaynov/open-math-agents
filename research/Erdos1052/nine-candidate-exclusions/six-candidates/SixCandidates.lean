import Exclusion16519
import Exclusion21031
import Exclusion22531

/-! The three branch exclusions reduce the nine possibilities for the repeated
prime to six in the large binary-valuation case. -/

namespace Erdos1052SixCandidates

theorem six_candidates {n z w : ℕ} {S : Finset ℕ}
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
    (hlarge : 64 < padicValNat 2 n)
    (hw : w ∈ ({15391,15619,16519,16651,17029,17839,18121,21031,22531} : Finset ℕ)) :
    w ∈ ({15391,15619,16651,17029,17839,18121} : Finset ℕ) := by
  have h16519 := Erdos1052Outside16519.nine_candidate_excludes_16519 h hS h3 h5 h7 h19 h31 h223 h607 small residue hodd h3967 ha h8191 h16381 h19423 hset hz3 hd hz hlarge
  have h21031 := Erdos1052Outside21031.nine_candidate_excludes_21031 h hS h3 h5 h7 h19 h31 h223 h607 small residue hodd h3967 ha h8191 h16381 h19423 hset hz3 hd hz hlarge
  have h22531 := Erdos1052Outside22531.nine_candidate_excludes_22531 h hS h3 h5 h7 h19 h31 h223 h607 small residue hodd h3967 ha h8191 h16381 h19423 hset hz3 hd hz hlarge
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  simpa only [h16519,h21031,h22531,false_or,or_false] using hw

end Erdos1052SixCandidates

#print axioms Erdos1052SixCandidates.six_candidates
