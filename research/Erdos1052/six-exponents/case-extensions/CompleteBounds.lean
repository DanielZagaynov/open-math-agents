import WitnessLifts
import LastCase

/-!
# Divisibility for all six witnesses and the final primality obligation

This shows exactly how the primality of (15391^256+1)/2 supplies the
sixth increase and packages all six implications under the H2 hypotheses.
-/

namespace Erdos1052CompleteLifts

def completedDivisor (w : ℕ) : ℕ :=
  if w=15391 then 512 else Erdos1052WitnessLifts.exponentDivisor w

theorem all_witnesses_of_primality (hP : Nat.Prime ((15391^256+1)/2)) : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → completedDivisor w ∣ n.factorization w := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness

  have earlier := Erdos1052WitnessLifts.divisibility_of_witness n hu hn S hS hcap
    h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow hforbid hnocross ha
    h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191 e16381 e19423 z w witness
  by_cases eq : w=15391
  · subst w
    obtain ⟨hs,hz3,hd,he,hz,hw⟩ := witness
    exact Erdos1052SixExponentsLast.multiple_512_of_prime hu (hs ▸ hS) hz3 hsmall earlier hP
  · simpa only [completedDivisor,if_neg eq] using earlier

/-- The arithmetic certificate may exclude possible proper factors from the
congruence found by the Pocklington argument. -/
theorem prime_of_small_factor_exclusion {P F : ℕ} (hP : 2≤P)
    (order : ∀ q : ℕ, q.Prime → q∣P → F∣q-1)
    (exclude : ∀ q : ℕ, 1<q → q∣P → q*q≤P → F∣q-1 → False) : P.Prime := by
  by_contra no
  let q := P.minFac
  have prime : q.Prime := Nat.minFac_prime (by omega)
  have divides : q∣P := Nat.minFac_dvd P
  have small : q^2≤P := Nat.minFac_sq_le_self (by omega) no
  exact exclude q prime.one_lt divides (by simpa only [sq] using small) (order q prime divides)

end Erdos1052CompleteLifts

#print axioms Erdos1052CompleteLifts.all_witnesses_of_primality
#print axioms Erdos1052CompleteLifts.prime_of_small_factor_exclusion
