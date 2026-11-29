import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# A forced square from the binary exponent 556 modulo 1112

For a unitary perfect n in this progression, the square of 47, 6673, 80651, or
77764617112817456421627629713 divides n. FactorDB entries 1000000000012150580
and 1100000014842062026 identified the factors of 2^556 + 1 and of the successor
of its 29-digit prime factor. The Lucas certificates and divisibilities are checked
here. The imported project reduction by Adam Carter provides the unitary divisor
product formula.

Factor tables: https://factordb.com/index.php?id=1000000000012150580 and
https://factordb.com/index.php?id=1100000014842062026.
 -/

namespace Case556Cert

theorem prime_379133 : Nat.Prime 379133 := by
  refine lucas_primality 379133 (2 : ZMod 379133) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 379133 - 1 = [2^2, 13^1, 23^1, 317^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_112087 : Nat.Prime 112087 := by
  refine lucas_primality 112087 (3 : ZMod 112087) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 112087 - 1 = [2^1, 3^2, 13^1, 479^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_212292779 : Nat.Prime 212292779 := by
  refine lucas_primality 212292779 (2 : ZMod 212292779) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 212292779 - 1 = [2^1, 947^1, 112087^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_112087).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_3265021 : Nat.Prime 3265021 := by
  refine lucas_primality 3265021 (6 : ZMod 3265021) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3265021 - 1 = [2^2, 3^2, 5^1, 11^1, 17^1, 97^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_137130883 : Nat.Prime 137130883 := by
  refine lucas_primality 137130883 (2 : ZMod 137130883) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 137130883 - 1 = [2^1, 3^1, 7^1, 3265021^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_3265021).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_3291141193 : Nat.Prime 3291141193 := by
  refine lucas_primality 3291141193 (5 : ZMod 3291141193) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 3291141193 - 1 = [2^3, 3^1, 137130883^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_137130883).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_13164564773 : Nat.Prime 13164564773 := by
  refine lucas_primality 13164564773 (2 : ZMod 13164564773) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 13164564773 - 1 = [2^2, 3291141193^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_3291141193).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_77764617112817456421627629713 : Nat.Prime 77764617112817456421627629713 := by
  refine lucas_primality 77764617112817456421627629713 (5 : ZMod 77764617112817456421627629713) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 77764617112817456421627629713 - 1 = [2^4, 3^1, 11^1, 139^1, 379133^1, 212292779^1, 13164564773^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_379133).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_212292779).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq prime_13164564773).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

theorem prime_80651 : Nat.Prime 80651 := by
  refine lucas_primality 80651 (2 : ZMod 80651) (by reduce_mod_char) (fun q hq hd => ?_)
  have fac : 80651 - 1 = [2^1, 5^2, 1613^1].prod := by norm_num
  rw [fac] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide
  · rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)]
    reduce_mod_char
    decide

end Case556Cert

namespace Case556

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
private theorem odd_index_factor {a d : ℕ} (ha : a % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ a + 1 := by
  have split := Nat.mod_add_div a (2 * d)
  rw [ha] at split
  have index : a = d * (2 * (a / (2 * d)) + 1) := by
    calc
      a = d + (2 * d) * (a / (2 * d)) := split.symm
      _ = _ := by ring
  rw [index, pow_mul]
  simpa using (show Odd (2 * (a / (2 * d)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ d) 1

private theorem exp_one {n : ℕ} (hn0 : n ≠ 0) (p : ℕ) (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn0 hd
  have lt : ¬ 2 ≤ n.factorization p := fun le => hs ((hp.pow_dvd_iff_le_factorization hn0).mpr le)
  omega

/-- An odd multiple of 556 as binary exponent forces an explicit repeated odd prime. -/
theorem forces_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 1112 = 556) :
    6673 ^ 2 ∣ n ∨ 77764617112817456421627629713 ^ 2 ∣ n ∨ 80651 ^ 2 ∣ n ∨ 47 ^ 2 ∣ n := by
  let U : ℕ := 77764617112817456421627629713
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsig := prod_eq_two_mul hn
  have component (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← hsig]
    exact Finset.dvd_prod_of_mem _ hp
  have evenN : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    omega)
  have twoN := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, evenN, hn0⟩
  have binary := component 2 twoN
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at binary
  have seed := (odd_index_factor (d := 556) ha).trans binary
  have d6673 : 6673 ∣ n := (by decide : Nat.Coprime 6673 2).dvd_of_dvd_mul_left
    ((by decide +kernel : (6673 : ℕ) ∣ 2 ^ 556 + 1).trans seed)
  have dU : U ∣ n := (by decide : Nat.Coprime U 2).dvd_of_dvd_mul_left
    ((by decide +kernel : U ∣ 2 ^ 556 + 1).trans seed)
  by_cases h6673 : 6673 ^ 2 ∣ n
  · exact Or.inl h6673
  by_cases hU : U ^ 2 ∣ n
  · exact Or.inr (Or.inl hU)
  have one6673 := exp_one hn0 6673 (by norm_num) d6673 h6673
  have oneU := exp_one hn0 U Case556Cert.prime_77764617112817456421627629713 dU hU
  have uterm := component U (Nat.mem_primeFactors.mpr ⟨Case556Cert.prime_77764617112817456421627629713, dU, hn0⟩)
  rw [oneU, pow_one] at uterm
  have d80651 : 80651 ∣ n := (by decide : Nat.Coprime 80651 2).dvd_of_dvd_mul_left
    ((by decide : (80651 : ℕ) ∣ 1 + U).trans uterm)
  by_cases h80651 : 80651 ^ 2 ∣ n
  · exact Or.inr (Or.inr (Or.inl h80651))
  have one80651 := exp_one hn0 80651 Case556Cert.prime_80651 d80651 h80651
  have hsub : ({6673, 80651} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by norm_num, d6673, hn0⟩
    · exact Nat.mem_primeFactors.mpr ⟨Case556Cert.prime_80651, d80651, hn0⟩
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [hsig] at hpair
  simp only [Finset.prod_insert (by decide : (6673 : ℕ) ∉ {80651}), Finset.prod_singleton,
    one6673, one80651, pow_one] at hpair
  exact Or.inr (Or.inr (Or.inr ((by decide : Nat.Coprime (47 ^ 2) 2).dvd_of_dvd_mul_left
    ((by decide : (47 : ℕ) ^ 2 ∣ (1 + 6673) * (1 + 80651)).trans hpair))))

end Case556

#print axioms Case556.forces_square
