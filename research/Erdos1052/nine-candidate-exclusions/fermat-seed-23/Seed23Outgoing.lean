import Seed23Repeat

/-! The odd part of the exceptional shift is a squarefree unitary divisor.
The order argument and the distinct-source product argument generalize the
corresponding lemmas in upstream PR 110002 (The HOMIES BOARD). -/
namespace Seed23Outgoing

private theorem order_bound {p z e k : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (power : 2^k ∣ e) (hit : p ∣ 1+z^e) : 2^(k+1) ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,rfl⟩ := power
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at h
  let x := (z : ZMod p)^j
  have half : x^(2^k) = -1 := by
    unfold x
    rw [← pow_mul,Nat.mul_comm]
    linear_combination h
  have two : (2 : ZMod p) ≠ 0 := by
    intro eq
    exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp eq))
  have endpow : x^(2^(k+1))=1 := by rw [pow_succ 2 k,pow_mul,half]; ring
  have order := orderOf_eq_of_pow_and_pow_div_prime (by positivity : 0<2^(k+1)) endpow (by
    intro r hr hd
    have eq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd)
    subst r
    rw [pow_succ 2 k,Nat.mul_div_cancel _ (by decide : 0<2),half]
    intro eq
    exact two (by linear_combination -eq))
  have nz : x≠0 := by
    intro bad
    rw [bad,zero_pow (by positivity : 2^(k+1) ≠ 0)] at endpow
    exact zero_ne_one endpow
  rw [←order]
  exact ZMod.orderOf_dvd_card_sub_one nz

theorem outgoing {n w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,167772161,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (six : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ))
    (unique : ∀ q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (even : Even (n.factorization 167772161)) :
    let z := 167772161
    let e := n.factorization z
    let M := (1+z^e)/2
    M∣n ∧ Squarefree M ∧ M.Coprime (n/M) ∧
      ∀ p, p.Prime → p∣M → n.factorization p=1 ∧ 768∣p-1 ∧
        (∀ k, 2^k∣e → 3*2^(k+1)∣p-1) ∧
        ∀ r∈n.primeFactors, r≠z → ¬p∣1+r^n.factorization r := by
  dsimp only
  let z : ℕ := 167772161
  let e := n.factorization z
  let M := (1+z^e)/2
  change M∣n ∧ Squarefree M ∧ M.Coprime (n/M) ∧ _
  have wz : w<167772161 ∧ ¬256∣w-1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at six
    rcases six with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have d128 : 128∣e := Seed23Repeat.divisor_128 hu supp wz.1 unique even
  have h4 : z^e%4=1 := by
    calc z^e%4 = (z%4)^e%4 := Nat.pow_mod z e 4
         _ = 1 := by rw [show z%4=1 by decide]; simp
  have half : 1+z^e=2*M := by dsimp [M]; omega
  have oddM : ¬2∣M := by omega
  obtain ⟨zp,_,zs⟩ := (supp z).mp (by simp [z])
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self z (by decide : 2≠0)).trans zs, hu.2.ne'⟩
  obtain ⟨hn,balance⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at balance
  have pay : (1+z^e)∣2*n := balance ▸ Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) zmem
  rw [half] at pay
  have md : M∣n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) pay
  have prime_data (p : ℕ) (hp : p.Prime) (hit : p∣M) :
      n.factorization p=1 ∧ 768∣p-1 ∧ (∀ k,2^k∣e → 3*2^(k+1)∣p-1) := by
    have p2 : p≠2 := fun h => oddM (h ▸ hit)
    have ps : p∣1+z^e := half ▸ hit.trans (dvd_mul_left M 2)
    have ord := fun (k : ℕ) (d : 2^k∣e) => order_bound hp p2 d ps
    have h256 : 256∣p-1 := ord 7 d128
    have pz : p≠z := by
      intro eq
      subst p
      have ez : e ≠ 0 := (zp.factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors zmem)).ne'
      have dz := dvd_pow_self z ez
      have one := (Nat.dvd_add_left dz).mp ps
      exact zp.not_dvd_one one
    have simple : ¬p^2∣n := by
      intro d
      have mem := (supp p).mpr ⟨hp,p2,d⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl
      · exact (by decide : ¬256∣3967-1) h256
      · exact pz rfl
      · exact wz.2 h256
    have ep := hp.factorization_pos_of_dvd hu.2.ne' (hit.trans md)
    have cap := mt (hp.pow_dvd_iff_le_factorization hu.2.ne').mpr simple
    have p3 : p≠3 := by intro eq; subst p; exact (by decide : ¬256∣3-1) h256
    have nzmod := mt (Nat.dvd_prime hp).mp (by
      intro h
      rcases h with h|h <;> omega : ¬(3=1 ∨ 3=p))
    have p5 : p≠5 := by intro eq; subst p; exact (by decide : ¬256∣5-1) h256
    have n2 : p%3≠2 := fun h => pz (unique p hp p2 p5 h (hit.trans md))
    have d3 : 3∣p-1 := by
      have h0 : p%3 ≠ 0 := fun h => nzmod (Nat.dvd_iff_mod_eq_zero.mpr h)
      have ht := hp.two_le
      have h1 : p%3=1 := by omega
      have ident := Nat.mod_add_div p 3
      exact ⟨p/3,by omega⟩
    have full (k : ℕ) (d : 2^k∣e) := (show Nat.Coprime 3 (2^(k+1)) from
      (show Nat.Coprime 3 2 by decide).pow_right _).mul_dvd_of_dvd_of_dvd d3 (ord k d)
    exact ⟨by omega,full 7 d128,full⟩
  have nosq (p : ℕ) (hp : p.Prime) (hit : p∣M) : ¬p*p∣n := by
    intro sq
    have ge := (hp.pow_dvd_iff_le_factorization hu.2.ne').mp (show p^2∣n by simpa [pow_two] using sq)
    have eq := (prime_data p hp hit).1
    omega
  refine ⟨md,Nat.squarefree_iff_prime_squarefree.mpr (fun p hp sq =>
    nosq p hp ((dvd_mul_right p p).trans sq) (sq.trans md)),?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp hm hd
    exact nosq p hp hm (by simpa [Nat.mul_div_cancel' md] using Nat.mul_dvd_mul hm hd)
  · intro p hp hit
    obtain ⟨ep,cong,general⟩ := prime_data p hp hit
    refine ⟨ep,cong,general,?_⟩
    intro r hr ne other
    have sub : ({r,z}:Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset hr (Finset.singleton_subset_iff.mpr zmem)
    have both := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^n.factorization i) sub
    rw [Finset.prod_pair ne,balance] at both
    have pd : p∣1+z^e := half ▸ hit.trans (dvd_mul_left M 2)
    have in2 := (Nat.mul_dvd_mul other pd).trans both
    have cp := (Nat.coprime_primes hp Nat.prime_two).mpr (show p≠2 from fun h => oddM (h ▸ hit))
    exact nosq p hp hit ((cp.mul_left cp).dvd_of_dvd_mul_left in2)

end Seed23Outgoing
#print axioms Seed23Outgoing.outgoing
