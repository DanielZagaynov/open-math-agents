import RootedCut
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Rooted cuts of the prime-shift product for unitary-perfect numbers.
Daniel Zagaynov with OpenAI Codex. -/
namespace UnitaryCut
def shift (n x : ℕ) := 1+x^n.factorization x
def ordinary (n : ℕ) (K : Finset ℕ) := n.primeFactors \ K
noncomputable def forest (n r : ℕ) (K : Finset ℕ) :=
  RootedCut.descendants (ordinary n K) (shift n) r
noncomputable def incoming (n r : ℕ) (K : Finset ℕ) (k : ℕ) :=
  ∑x∈insert r (forest n r K),(shift n x).factorization k

theorem cap {n : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K)
    (simple : ∀q∈ordinary n K,n.factorization q=1) {q : ℕ} (qs : q∈ordinary n K) :
    q.Prime ∧ ¬q^2∣∏x∈n.primeFactors,shift n x := by
  obtain ⟨qu,qk⟩ := Finset.mem_sdiff.mp qs
  have qp := Nat.prime_of_mem_primeFactors qu
  have q2 : q≠2 := fun eq => qk (eq ▸ two)
  obtain ⟨np,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod np.ne'] at bal
  refine ⟨qp,fun sq => ?_⟩
  change q^2∣∏x∈n.primeFactors,(1+x^n.factorization x) at sq
  rw [bal] at sq
  have dn := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).pow_left 2 |>.dvd_of_dvd_mul_left sq
  have h := (qp.pow_dvd_iff_le_factorization np.ne').mp dn
  rw [simple q qs] at h
  omega

theorem transfer {n p q r : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (rm : r∈n.primeFactors)
    (qs : q∈ordinary n K) (pm : p∈n.primeFactors) (d : q∣shift n p) :
    q∈forest n r K ↔ p∈insert r (forest n r K) :=
  RootedCut.membership_transfer rm Finset.sdiff_subset qs pm d (cap hu two simple qs).2

theorem product {n r : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (rm : r∈n.primeFactors) (rk : r∈K) :
    (shift n r) * (∏q∈forest n r K,(1+q)) =
      (∏q∈forest n r K,q) * ∏k∈K,k^incoming n r K k := by
  classical
  obtain ⟨np,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod np.ne'] at bal
  have cover (q : ℕ) (hp : q.Prime) (d : q∣∏x∈n.primeFactors,shift n x) (qk : q∉K) :
      q∈ordinary n K := by
    change q∣∏x∈n.primeFactors,(1+x^n.factorization x) at d
    rw [bal] at d
    have dn := (hp.dvd_mul.mp d).resolve_left fun h => qk (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) ▸ two)
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dn,np.ne'⟩,qk⟩
  have eq := RootedCut.cut_product (K:=K) (S:=ordinary n K) (f:=shift n) rm Finset.sdiff_subset
    Finset.sdiff_disjoint (fun x _ => by dsimp [shift]; omega) (fun _ h => cap hu two simple h) cover
  change (∏x∈insert r (forest n r K),shift n x)=
    (∏q∈forest n r K,q) * ∏k∈K,k^incoming n r K k at eq
  have ds {q : ℕ} (qd : q∈forest n r K) : q∈ordinary n K := (Finset.mem_filter.mp qd).1
  have rn : r∉forest n r K := fun h => (Finset.mem_sdiff.mp (ds h)).2 rk
  rw [Finset.prod_insert rn] at eq
  rw [←eq]
  congr 1
  exact Finset.prod_congr rfl fun q h => by rw [shift,simple q (ds h),pow_one]

theorem ratio {n r : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (rm : r∈n.primeFactors) (rk : r∈K) :
    (1 + 1 / (r:ℚ)^n.factorization r) * ∏q∈forest n r K,(1+1/(q:ℚ)) =
      (∏k∈K,(k:ℚ)^incoming n r K k)/(r:ℚ)^n.factorization r := by
  classical
  let D := forest n r K
  have rr : (r:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors rm).ne_zero
  have qq {q : ℕ} (qd : q∈D) : (q:ℚ)≠0 := by
    have qs : q∈ordinary n K := (Finset.mem_filter.mp qd).1
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp qs).1).ne_zero
  have dp : ∏q∈D,(q:ℚ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ h => qq h
  have hp := congrArg (fun m : ℕ => (m:ℚ)) (product hu two simple rm rk)
  dsimp [shift] at hp
  push_cast at hp
  change (1+1/(r:ℚ)^_) * ∏q∈D,(1+1/(q:ℚ)) = _
  have prod : (∏q∈D,(1+1/(q:ℚ))) = (∏q∈D,(1+(q:ℚ)))/(∏q∈D,(q:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun q h => by field_simp [qq h]; ring
  rw [prod]
  field_simp [dp,rr]
  change (1+(r:ℚ)^n.factorization r) * (∏q∈D,(1+(q:ℚ))) =
      (∏q∈D,(q:ℚ)) * ∏k∈K,(k:ℚ)^incoming n r K k at hp
  linear_combination hp

end UnitaryCut
#print axioms UnitaryCut.transfer
#print axioms UnitaryCut.product
#print axioms UnitaryCut.ratio
