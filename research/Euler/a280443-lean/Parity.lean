import Corollaries

namespace EulerPrimeAvoidance

open EulerCoefficientScaling

private theorem binary_table (v : ℕ → ZMod 2) (h1 : v 1 = 1) (n j : ℕ) :
    table v n j = if j = n then 1 else 0 := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      rw [table, if_pos rfl, if_pos rfl, Finset.sum_eq_single 1]
      · simp [ih, h1]
      · intro i hi hne
        have := Finset.mem_Icc.mp hi
        rw [ih, if_neg (by omega), mul_zero]
      · simp
    · simp [table, h, show (2 : ZMod 2) = 0 by decide]

/-- Every reduced numerator of the defining rational series is odd. -/
theorem two_avoids_numerator {E c : ℕ → ℚ} (H : Recurrences E c) (n : ℕ) :
    ¬ (2 : ℤ) ∣ (c n).num := by
  classical
  choose u hu _ using EulerFiniteMoments.moment_congruence E H.e0 H.e 1 (by decide)
  have he := H.e 1 le_rfl
  norm_num [Finset.sum_range_succ,H.e0] at he
  have hu1 : u 1 = -1 := by exact_mod_cast (show ((u 1 : ℤ) : ℚ) = -1 by rw [← hu 1]; linarith)
  have hr : Recurs (fun i => ((u i : ℤ) : ℚ)) c := by
    rw [show (fun i => ((u i : ℤ) : ℚ)) = E from funext (fun i => (hu i).symm)]
    exact recurs_of_registered H.c0 H.cstep
  let z := table u n n
  have hz : (z : ZMod 2) = 1 := by
    change (Int.castRingHom (ZMod 2)) (table u n n) = 1
    rw [map_table, binary_table _ (by change ((u 1 : ℤ) : ZMod 2) = 1; rw [hu1]; decide)]
    simp
  have heq : (z : ℚ) = (scale n : ℚ)*c n := by
    change (Int.castRingHom ℚ) (table u n n) = _
    rw [map_table]
    exact table_recurs hr n n le_rfl
  have hk : (scale n : ℚ) ≠ 0 := by rw [scale_eq]; positivity
  have hx : c n = Rat.divInt z (scale n : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    exact (eq_div_iff hk).2 (by rw [heq]; ring)
  have hd : (c n).num ∣ z := by
    rw [hx]
    exact Rat.num_dvd _ (by exact_mod_cast hk)
  intro even
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).2 (even.trans hd)
  rw [hz] at zero
  exact one_ne_zero zero

/-- No fixed finite list of primes covers all sufficiently late terms. -/
theorem sequence_avoids_all_finite_prime_families {E c : ℕ → ℚ} (H : Recurrences E c)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ term (c n) n := by
  classical
  obtain ⟨n,hn,ha⟩ := sequence_avoids_finite_family H (P.erase 2) (fun p hp => by
    obtain ⟨hn2,hp'⟩ := Finset.mem_erase.mp hp
    exact ⟨hP p hp', (hP p hp').odd_of_ne_two hn2⟩) (max 1 N)
  refine ⟨n,(le_max_right _ _).trans hn,?_⟩
  intro p hp
  by_cases h2 : p = 2
  · subst p
    intro hd
    have hle : 2 ≤ 2*n := by omega
    exact two_avoids_numerator H n ((EulerOddSquares.dvd_numerator_quotient _ _ _
      (Nat.factorial_pos _) (Nat.dvd_factorial (by decide : 0 < 2) hle)).1 hd)
  · exact ha p (Finset.mem_erase.mpr ⟨h2,hp⟩)

end EulerPrimeAvoidance

#print axioms EulerPrimeAvoidance.sequence_avoids_all_finite_prime_families
