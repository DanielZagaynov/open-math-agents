import SeedPrime596
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! For a binary exponent congruent to 596 modulo 1192, two disjoint
sets each contain a repeated odd prime. The short chain starts at 17.
The longer chain starts at a prime dividing the same binary component. -/

namespace Erdos1052Seed596

abbrev P : ℕ := (2^596+1)/17

private theorem component {n p d : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d ∣ 1+p^n.factorization p)
    (odd : d.Coprime 2) : d ∣ n := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  apply odd.dvd_of_dvd_mul_left
  rw [←bal]
  exact hd.trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q)
    (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩))

private theorem next {n p d : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d ∣ 1+p) (odd : d.Coprime 2) :
    p^2 ∣ n ∨ d ∣ n := by
  by_cases hs : p^2 ∣ n
  · exact Or.inl hs
  right
  have pos := hp.factorization_pos_of_dvd hu.2.ne' hpn
  have small : ¬ 2 ≤ n.factorization p := fun h => hs ((hp.pow_dvd_iff_le_factorization hu.2.ne').mpr h)
  have one : n.factorization p = 1 := by omega
  exact component hu hp hpn (by simpa [one] using hd) odd

private theorem binary_seed {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (residue : padicValNat 2 n % 1192 = 596) : (2^596+1 : ℕ) ∣ n := by
  have e : n.factorization 2 % 1192 = 596 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact residue
  have epos : 0 < n.factorization 2 := by omega
  have two : 2 ∣ n := Nat.dvd_of_factorization_pos epos.ne'
  have exp : n.factorization 2 = 596*(2*(n.factorization 2/1192)+1) := by omega
  have h := Odd.nat_add_dvd_pow_add_pow ((2:ℕ)^596) 1
    (n:=2*(n.factorization 2/1192)+1) ⟨_,rfl⟩
  rw [one_pow,←pow_mul,←exp] at h
  exact component hu Nat.prime_two two (by simpa only [Nat.add_comm] using h) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
/-- Both disjoint collections must include a prime whose square divides n. -/
theorem disjoint_square_obstructions {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (residue : padicValNat 2 n % 1192 = 596) :
    (17^2 ∣ n ∨ 3^2 ∣ n) ∧
    (P^2 ∣ n ∨ 116208137^2 ∣ n ∨ 19368023^2 ∣ n ∨ 2699^2 ∣ n ∨ 5^2 ∣ n) := by
  have seed := binary_seed hu residue
  have h17 : 17 ∣ n := (by decide +kernel : 17 ∣ 2^596+1).trans seed
  have hP : P ∣ n := (by decide +kernel : P ∣ 2^596+1).trans seed
  constructor
  · exact next hu (by norm_num1) h17 (by decide : 3^2 ∣ 1+17) (by decide)
  have primeP : P.Prime := seed_prime
  have divP : 116208137 ∣ 1+P := by decide +kernel
  rcases next (p:=P) (d:=116208137) hu primeP hP divP (by decide) with sq|first
  · exact Or.inl sq
  right
  rcases next hu (by norm_num1) first (by decide : 19368023 ∣ 1+116208137) (by decide) with sq|second
  · exact Or.inl sq
  right
  rcases next hu (by norm_num1) second (by decide : 2699 ∣ 1+19368023) (by decide) with sq|third
  · exact Or.inl sq
  right
  exact next hu (by norm_num1) third (by decide : 5^2 ∣ 1+2699) (by decide)

/-- Two distinct odd primes divide n to at least the second power. -/
theorem two_repeated_odd_primes {n : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (residue : padicValNat 2 n % 1192 = 596) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p^2 ∣ n ∧ q^2 ∣ n := by
  obtain ⟨first,second⟩ := disjoint_square_obstructions hu residue
  obtain ⟨p,ph,ps⟩ : ∃ p : ℕ, (p=17 ∨ p=3) ∧ p^2 ∣ n := by
    rcases first with h|h
    · exact ⟨17,Or.inl rfl,h⟩
    · exact ⟨3,Or.inr rfl,h⟩
  have small : p.Prime ∧ p≠2 := by rcases ph with rfl|rfl <;> decide
  have large (q : ℕ) (hq : q.Prime) (odd : q≠2) (e17 : q≠17) (e3 : q≠3) (sq : q^2∣n) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≠ q ∧ p^2 ∣ n ∧ q^2 ∣ n := by
    have diff : p≠q := by rcases ph with rfl|rfl <;> exact Ne.symm (by assumption)
    exact ⟨p,q,small.1,hq,small.2,odd,diff,ps,sq⟩
  rcases second with h|h|h|h|h
  · exact large P seed_prime (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  · exact large 116208137 (by norm_num1) (by decide) (by decide) (by decide) h
  · exact large 19368023 (by norm_num1) (by decide) (by decide) (by decide) h
  · exact large 2699 (by norm_num1) (by decide) (by decide) (by decide) h
  · exact large 5 (by norm_num1) (by decide) (by decide) (by decide) h

end Erdos1052Seed596

#print axioms Erdos1052Seed596.disjoint_square_obstructions
#print axioms Erdos1052Seed596.two_repeated_odd_primes

