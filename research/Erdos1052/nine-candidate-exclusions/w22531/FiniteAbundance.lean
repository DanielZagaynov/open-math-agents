import Candidate22531Data

/-! Incompatible simple successors bound the finite abundancy in the 22531 case. -/

namespace UnitaryPerfectCandidateBounds

private def weight22531 (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

/-- Finite simple divisors that another ordinary shift is allowed to supply. -/
def available22531 : Finset ℕ :=
  insert 223 b22531.toFinset \ {3, 5, 7, 19, 31, 607, 8191}

private def corrected (bad : Finset ℕ) : ℚ :=
  (∏ q ∈ b22531.toFinset \ bad, weight22531 q) * (1 + 190/10^9)

set_option maxRecDepth 12000 in
private theorem absent63463 : corrected {63463} < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem absent1769281 : corrected {1015423,1769281} < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem present11535487 : corrected {180241} < 4196191/4194304 := by decide +kernel

set_option maxRecDepth 12000 in
private theorem absent11535487 :
    corrected {1015423,7077127,8123383,8662657,11535487,17325313,23070973} < 4196191/4194304 := by
  decide +kernel

set_option maxRecDepth 12000 in
/-- Four covers suffice: split successively on the simple primes 63463, 1769281
and 11535487, and exclude primes whose successors would use a simple divisor twice. -/
theorem finiteAbundance22531 (P : Finset ℕ) (subset : P ⊆ b22531.toFinset)
    (closed : ∀ q ∈ P, ∀ d ∈ b22531.toFinset, d.Prime → d ∣ q+1 → d ∈ P)
    (unique : ∀ d ∈ available22531, d.Prime → ∀ q ∈ P, ∀ r ∈ P, d ∣ q+1 → d ∣ r+1 → q=r) :
    (∏ q ∈ P, (1 + 1/(q:ℚ))) * (1+190/10^9) < 4196191/4194304 := by
  have run (bad : Finset ℕ) (h : ∀ q ∈ bad, q ∉ P)
      (bound : corrected bad < 4196191/4194304) :
      (∏ q ∈ P, (1 + 1/(q:ℚ))) * (1+190/10^9) < 4196191/4194304 := by
    have sub : P ⊆ b22531.toFinset \ bad := fun q hq =>
      Finset.mem_sdiff.mpr ⟨subset hq,fun hb => h q hb hq⟩
    have one (q : ℕ) : 1 ≤ weight22531 q := le_add_of_nonneg_right (by positivity)
    have le := Finset.prod_le_prod_of_subset_of_one_le (f:=weight22531) sub
      (fun q _ => (zero_le_one.trans (one q))) (fun q _ _ => one q)
    exact (mul_le_mul_of_nonneg_right le (by norm_num : 0≤(1+190/10^9:ℚ))).trans_lt bound
  by_cases h63 : 63463 ∈ P
  · have n101 : 1015423 ∉ P := fun h =>
      (by decide : 63463 ≠ 1015423)
        (unique 7933 (by decide) (by norm_num) 63463 h63 1015423 h (by decide) (by decide))
    by_cases h17 : 1769281 ∈ P
    · have n70 : 7077127 ∉ P := fun h =>
        (by decide : 1769281 ≠ 7077127)
          (unique 223 (by decide) (by norm_num) 1769281 h17 7077127 h (by decide) (by decide))
      have n86 : 8662657 ∉ P := fun h =>
        (by decide : 1769281 ≠ 8662657)
          (unique 223 (by decide) (by norm_num) 1769281 h17 8662657 h (by decide) (by decide))
      by_cases h11 : 11535487 ∈ P
      · have n18 : 180241 ∉ P := fun h =>
          (by decide : 11535487 ≠ 180241)
            (unique 90121 (by decide) (by norm_num) 11535487 h11 180241 h (by decide) (by decide))
        exact run _ (by simpa using n18) present11535487
      · have n81 : 8123383 ∉ P := fun h =>
          n101 (closed 8123383 h 1015423 (by decide) (by norm_num) (by decide))
        have n173 : 17325313 ∉ P := fun h =>
          n86 (closed 17325313 h 8662657 (by decide) (by norm_num) (by decide))
        have n230 : 23070973 ∉ P := fun h =>
          h11 (closed 23070973 h 11535487 (by decide) (by norm_num) (by decide))
        apply run _ _ absent11535487
        intro q h
        simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · exact run _ (by simpa using And.intro n101 h17) absent1769281
  · exact run _ (by simpa using h63) absent63463

set_option maxRecDepth 12000 in
private theorem candidate_residues :
    ∀ q ∈ b22531, 2 < q ∧ q % 3 = 1 ∧ q ≠ 3967 ∧ q ≠ 22531 := by decide +kernel

/-- The finite bound applies to the actual prime factors of a unitary perfect
number on the 22531 branch. The unitary divisor product supplies the successor
of every simple candidate. Its factorization allows each simple odd prime to
occur at most once among those successors (cf. the supplier argument in PR 110002). -/
theorem ordinaryAbundance22531 {n z : ℕ} (hn : n ≠ 0) (hz : z%3=2)
    (support : ∀ d : ℕ, d ∈ ({3967,z,22531} : Finset ℕ) ↔ d.Prime ∧ d≠2 ∧ d^2∣n)
    (balance : (∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q)) = 2 * n) :
    (∏ q ∈ n.primeFactors ∩ b22531.toFinset, (1 + 1/(q:ℚ))) * (1+190/10^9) < 4196191/4194304 := by
  have no_square (d : ℕ) (p : d.Prime) (many : 2 < d ∧ d%3=1 ∧ d≠3967 ∧ d≠22531) :
      ¬d^2 ∣ n := by
    intro hd
    have mem := (support d).mpr ⟨p,by omega,hd⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    omega
  have simple (q : ℕ) (hq : q ∈ n.primeFactors ∩ b22531.toFinset) : n.factorization q=1 := by
    obtain ⟨hqn,hqb⟩ := Finset.mem_inter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hqn
    have hno := no_square q hprime (candidate_residues q (List.mem_toFinset.mp hqb))
    have hlow : 0 < n.factorization q := by
      have hf := (hprime.pow_dvd_iff_le_factorization hn).mp
        (by simpa using Nat.dvd_of_mem_primeFactors hqn : q^1∣n)
      omega
    have hhigh : ¬2 ≤ n.factorization q := fun hh => hno ((hprime.pow_dvd_iff_le_factorization hn).mpr hh)
    omega
  apply finiteAbundance22531 _ Finset.inter_subset_right
  · intro q hq d hdb pd hd
    have qn := (Finset.mem_inter.mp hq).1
    have h := Finset.dvd_prod_of_mem (fun i => 1+i^n.factorization i) qn
    rw [balance,simple q hq,pow_one,Nat.add_comm] at h
    have hm := candidate_residues d (List.mem_toFinset.mp hdb)
    have prime := (pd.dvd_mul.mp (hd.trans h)).resolve_left
      (fun ht => (by omega : d≠2) ((Nat.prime_dvd_prime_iff_eq pd Nat.prime_two).mp ht))
    exact Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pd,prime,hn⟩,hdb⟩
  · intro d ha pd q hq r hr hdiv hdiv'
    by_contra ne
    have ds := (Finset.mem_sdiff.mp ha).1
    have hm : 2 < d ∧ d%3=1 ∧ d≠3967 ∧ d≠22531 := by
      rcases Finset.mem_insert.mp ds with rfl | h
      · decide
      · exact candidate_residues d (List.mem_toFinset.mp h)
    have sub : ({q,r} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset (Finset.mem_inter.mp hq).1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hr).1)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun i => 1+i^n.factorization i) sub
    rw [Finset.prod_pair ne,balance,simple q hq,simple r hr,pow_one,pow_one,
      Nat.add_comm 1 q,Nat.add_comm 1 r] at both
    have sq : d^2∣2*n := (pow_two d ▸ Nat.mul_dvd_mul hdiv hdiv').trans both
    exact no_square d pd hm ((((Nat.coprime_primes pd Nat.prime_two).mpr (by omega)).pow_left 2).dvd_of_dvd_mul_left sq)

end UnitaryPerfectCandidateBounds

#print axioms UnitaryPerfectCandidateBounds.finiteAbundance22531
#print axioms UnitaryPerfectCandidateBounds.ordinaryAbundance22531
