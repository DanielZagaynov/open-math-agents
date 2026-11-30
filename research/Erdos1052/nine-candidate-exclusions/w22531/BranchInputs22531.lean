import OutsideFactors
import FinalIdentity

/-! Compatibility of the two outside-prime sets and inputs inherited from the nine-candidate branch. -/

namespace Erdos1052Outside22531

open UnitaryPerfectCandidateBounds

set_option maxRecDepth 12000 in
theorem outside_eq_outside22531 (n z : ℕ) : outside n z = outside22531 n z := by
  ext q
  change q ∈ n.primeFactors \ (({2,3,5,7,19,31,223,607} : Finset ℕ) ∪ {3967,22531,z} ∪ b22531.toFinset) ↔
    q ∈ n.primeFactors \ (b22531.toFinset ∪ {3,5,7,19,31,223,607} ∪ {2,3967,22531,z})
  simp only [Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  simp only [or_assoc,or_left_comm,or_comm]

set_option maxRecDepth 12000 in
/-- Construct the successor-factor branch from the nine-candidate hypotheses
after the chosen ordinary repeated prime has been specialized to 22531. -/
theorem branch_of_nine {n z : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : 2097153 ≤ z) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hset : S = {3967,z,22531})
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (h223 : 223∣n) (h607 : 607∣n) (h8191 : 8191∣n)
    (h16381 : 16381∣n) (h19423 : 19423∣n)
    (hodd : n.factorization 3967 % 2 = 1) : Branch n z := by
  refine ⟨h,hz,?_,?_,Nat.odd_iff.mpr hodd⟩
  · intro q
    rw [←hS q,hset]
    simp only [repeated,Finset.mem_insert,Finset.mem_singleton]
    simp only [or_left_comm,or_comm]
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem outside_prime_lower {n z : ℕ}
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    {q : ℕ} (hq : q ∈ outside n z) : q.Prime ∧ q∣n ∧ 2224≤q := by
  obtain ⟨mem,exc⟩ := Finset.mem_sdiff.mp hq
  have prime := Nat.prime_of_mem_primeFactors mem
  have bound : 2224≤q := by
    by_contra! tooSmall
    have cases := small q prime (Nat.dvd_of_mem_primeFactors mem) tooSmall
    apply exc
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    simpa only [smallCore,Finset.mem_insert,Finset.mem_singleton] using cases
  exact ⟨prime,Nat.dvd_of_mem_primeFactors mem,bound⟩

/-- The two exclusions in the nine-candidate statement suffice on their own. -/
theorem outside_bounds_of_nine_exclusions {n z : ℕ} {S : Finset ℕ} (hset : S={3967,z,22531})
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (residue : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n →
      q∈S ∧ Even (n.factorization q) ∧ 7756≤q)
    {q : ℕ} (hq : q ∈ outside n z) : 2224≤q ∧ q%3=1 := by
  obtain ⟨prime,dvd,bound⟩ := outside_prime_lower small hq
  have n3 : ¬3∣q := by
    intro divides
    have := (Nat.dvd_prime prime).mp divides
    omega
  have n2 : q%3 ≠ 2 := by
    intro mod2
    have hs := (residue q prime (by omega) (by omega) mod2 dvd).1
    rw [hset] at hs
    apply (Finset.mem_sdiff.mp hq).2
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp only [repeated,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    rcases hs with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  exact ⟨bound,by omega⟩

/-- The modulo-three conclusion also follows from the previously supplied factor 3. -/
theorem outside_size_mod_three {n z : ℕ} (B : Branch n z)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    {q : ℕ} (hq : q ∈ outside n z) : 2224≤q ∧ q%3=1 := by
  obtain ⟨prime,_,bound⟩ := outside_prime_lower small hq
  have h3 : ¬3∣q := by
    intro divides
    have := (Nat.dvd_prime prime).mp divides
    omega
  have hnext := excluded_factors B hq 3 (by decide)
  exact ⟨bound,by omega⟩

theorem outside22531_size_mod_three {n z : ℕ} (B : Branch n z)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    {q : ℕ} (hq : q ∈ outside22531 n z) : 2224≤q ∧ q%3=1 :=
  outside_size_mod_three B small ((outside_eq_outside22531 n z) ▸ hq)

end Erdos1052Outside22531

#print axioms Erdos1052Outside22531.outside_eq_outside22531
#print axioms Erdos1052Outside22531.branch_of_nine
#print axioms Erdos1052Outside22531.outside_bounds_of_nine_exclusions
#print axioms Erdos1052Outside22531.outside_size_mod_three
#print axioms Erdos1052Outside22531.outside22531_size_mod_three
