import PriorBounds
import CaseLifts

/-!
# Exponent divisibility under the six-prime alternative in Erdős 1052

This applies the earlier table in KevinBigham and The HOMIES BOARD's PR
110002 and the additional exclusions in CaseLifts to each actual H2
witness in PR 147041. The public divisors, in order of increasing w, are
256, 512, 2048, 16384, 2048 and 16384.
-/

namespace Erdos1052WitnessLifts

def exponentDivisor (w : ℕ) : ℕ :=
  if w=15391 then 256 else if w=15619 then 512 else if w=16651 then 2048
  else if w=17839 then 2048 else 16384

theorem divisibility_of_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → exponentDivisor w ∣ n.factorization w := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  obtain ⟨hs, hz3, hzd, he, hz, hw⟩ := witness

  have before := Erdos1052PriorBounds.NineValuations.case_bounds hu (hs ▸ hS) hz hz3 ha hzd
    h3 h5 h7 h19 h223 h607 hsmall hw
  by_cases old : w=15391
  · subst w
    exact before
  have smaller : w∈({15619,16651,17029,17839,18121} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    exact hw.resolve_left old
  have baseEq : (if w=15619 then 256 else if w=17029 then 64 else if w=17839 then 32 else 512) = Erdos1052PriorBounds.priorFloor w := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at smaller
    rcases smaller with rfl|rfl|rfl|rfl|rfl <;> decide
  have result := Erdos1052CaseLifts.strengthened_exponents hu (hs ▸ hS) hz hz3 hsmall
    (fun q pq h2 h5' hmod hd => hs ▸ (hres q pq h2 h5' hmod hd).1) smaller (baseEq ▸ before)
  simpa only [exponentDivisor, if_neg old] using result

end Erdos1052WitnessLifts

#print axioms Erdos1052WitnessLifts.divisibility_of_witness
