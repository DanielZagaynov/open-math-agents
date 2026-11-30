import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
# An ordinary prime source for 63463

The unitary-divisor product supplies each prime divisor of n. For 63463, neither 2 nor 3967
can supply it, since both are quadratic residues and -1 is a nonresidue. An exceptional
prime with even exponent is excluded for the same reason. This leaves a source of exponent one.
-/

namespace Erdos1052LargeDonor

private theorem not_square_minus_one (a : ZMod 63463) : a^2 ≠ -1 := by
  let : Fact (Nat.Prime 63463) := ⟨by norm_num1⟩
  exact fun h => ZMod.mod_four_ne_three_of_sq_eq_neg_one h (by decide)

private theorem power_not_negative {p e : ℕ} (hd : 63463 ∣ 1+p^e) :
    ¬∃ a : ZMod 63463, a^2=(p:ZMod 63463)^e := by
  rintro ⟨a,ha⟩
  have cast := (ZMod.natCast_eq_zero_iff (1+p^e) 63463).mpr hd
  push_cast at cast
  apply not_square_minus_one a
  rw [ha]
  linear_combination cast

/-- A source of 63463 is a simple prime p with 63463 dividing p+1. The starting hypotheses
only classify the repeated odd primes and require even exponents for the two exceptional ones. -/
theorem exists_ordinary_source {n z w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ r, r∈({3967,z,w}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (zEven : Even (n.factorization z)) (wEven : Even (n.factorization w)) (h : 63463∣n) :
    ∃ p ∈ n.primeFactors, n.factorization p=1 ∧ 63463∣p+1 := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have dp : 63463 ∣ ∏ r∈n.primeFactors, (1+r^n.factorization r) := by
    rw [bal]; exact h.trans (dvd_mul_left _ _)
  have pp : Nat.Prime 63463 := by norm_num1
  obtain ⟨p,hp,hd⟩ := (pp.prime.dvd_finsetProd_iff (fun r : ℕ => 1+r^n.factorization r)).mp dp
  have no := power_not_negative hd
  have noSquare (a : ZMod 63463) (ha : a^2=(p:ZMod 63463)) : False := by
    apply no
    exact ⟨a^n.factorization p,by rw [←ha,←pow_mul,←pow_mul,Nat.mul_comm]⟩
  have ne2 : p≠2 := by
    rintro rfl
    exact noSquare 38820 (by decide +kernel)
  have ne3967 : p≠3967 := by
    rintro rfl
    exact noSquare 15865 (by decide +kernel)
  have odd : ¬Even (n.factorization p) := by
    rintro ⟨k,hk⟩
    exact no ⟨(p:ZMod 63463)^k,by rw [hk,←pow_mul]; congr 1; omega⟩
  have prime := Nat.prime_of_mem_primeFactors hp
  have ep := prime.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have one : n.factorization p=1 := by
    by_contra fail
    have sq := (prime.pow_dvd_iff_le_factorization hn.ne').mpr (show 2≤n.factorization p by omega)
    have mem := (supp p).mpr ⟨prime,ne2,sq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with eq|eq|eq
    · exact ne3967 eq
    · exact odd (eq ▸ zEven)
    · exact odd (eq ▸ wEven)
  refine ⟨p,hp,one,?_⟩
  simpa only [one,pow_one,add_comm] using hd

end Erdos1052LargeDonor

#print axioms Erdos1052LargeDonor.exists_ordinary_source

