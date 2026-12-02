import Suppliers14
import SmallCore

/-! Support lemmas for the case of at most six repeated odd prime factors. -/

namespace Erdos1052SevenSupport

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle

/-- A simple prime outside the four specified primes would have an Euler factor
larger than the entire allowed product if its base were below two million. -/
theorem extra_repeat {n p : ℕ} (hp : p∈n.primeFactors.erase 2)
    (hc : p∉({3,5,7,13}:Finset ℕ)) (hsmall : p<2000000)
    (low : (∏ q∈(((n.primeFactors.erase 2).filter (fun t => n.factorization t=1)) \
      {3,5,7,13}), (1+(q:ℚ)⁻¹)) ≤ 1+1/2000000) :
    2 ≤ n.factorization p := by
  classical
  have hpm := Finset.mem_of_mem_erase hp
  have hpos : n.factorization p ≠ 0 := by
    rwa [←Finsupp.mem_support_iff, Nat.support_factorization]
  by_contra! hl
  have he : n.factorization p=1 := by omega
  let S := ((n.primeFactors.erase 2).filter (fun t => n.factorization t=1)) \ {3,5,7,13}
  have hS : p ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hp,he⟩,hc⟩
  have sub : ({p} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hS
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+(q:ℚ)⁻¹) sub
    (fun q _ => by positivity) (fun q _ _ => by exact le_add_of_nonneg_right (by positivity))
  rw [Finset.prod_singleton] at hprod
  have hbound : (1+(p:ℚ)⁻¹) ≤ 1+1/2000000 := hprod.trans low
  have ppos : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpm).pos
  have plim : (p:ℚ)<2000000 := by exact_mod_cast hsmall
  have invlt := one_div_lt_one_div_of_lt ppos plim
  simp only [one_div] at hbound invlt
  exact (not_lt_of_ge (le_of_add_le_add_left hbound)) invlt

/-- Odd prime factors of a square component's successor divide the number. -/
theorem square_successor {n r d : ℕ}
    (hb : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (hd : d.Prime) (hodd : d≠2) (hdiv : d∣1+r^2) :
    d∈n.primeFactors.erase 2 := by
  have hrn := Finset.mem_of_mem_erase hr
  have unit := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hrn
  rw [hb,er] at unit
  have not_two : ¬d∣2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp h)
  have dvd := (hd.dvd_mul.mp (hdiv.trans unit)).resolve_left not_two
  exact Finset.mem_erase.mpr ⟨hodd, Nat.mem_primeFactors.mpr ⟨hd,dvd,(Nat.mem_primeFactors.mp hrn).2.2⟩⟩

/-- The successors of 17² and 23² cannot both supply the simple factor 5. -/
theorem no_23_square {n : ℕ} (hn : 0<n)
    (hb : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      (n.primeFactors.erase 2).filter (fun q => n.factorization q=1))
    (e17 : n.factorization 17=2) : n.factorization 23≠2 := by
  intro e23
  have mem {p : ℕ} (h : n.factorization p=2) : p∈n.primeFactors := by
    rw [←Nat.support_factorization, Finsupp.mem_support_iff, h]
    decide
  have h5 := (Finset.mem_filter.mp (hcore (by decide : 5∈({3,5,7,13}:Finset ℕ)))).2
  exact component_exhausts hn hb (mem e17) (mem e23) (by decide : (23:ℕ)≠17)
    (by decide : Nat.Prime 5) (by decide) h5 (by rw [e17]; decide) (by rw [e23]; decide)

end Erdos1052SevenSupport

#print axioms Erdos1052SevenSupport.extra_repeat
#print axioms Erdos1052SevenSupport.square_successor
#print axioms Erdos1052SevenSupport.no_23_square
