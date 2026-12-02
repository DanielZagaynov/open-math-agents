import SevenProduct

/-! Divisibility of the binary exponent in the 173-square branch. -/

namespace Erdos1052CubeData
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2.FourCycle

/-- The shifts of 5 and 173 exhaust the single factors of 3 and 5. -/
theorem binary_four {n : ℕ} (h : Context n) (hr : 173 ∈ odds n)
    (er : n.factorization 173 = 2) : 4 ∣ n.factorization 2 := by
  obtain ⟨_,e3⟩ := Finset.mem_filter.mp (h.simple_core (by decide : 3 ∈ core))
  obtain ⟨m5,e5⟩ := Finset.mem_filter.mp (h.simple_core (by decide : 5 ∈ core))
  have m2 : 2∈n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    have := h.binary
    omega
  have no3 : ¬ 3 ∣ 1+2^n.factorization 2 :=
    component_exhausts h.pos h.balance (Finset.mem_of_mem_erase m5) m2 (by decide)
      (by decide) (by decide) e3 (by rw [e5]; decide)
  have no5 : ¬ 5 ∣ 1+2^n.factorization 2 :=
    component_exhausts h.pos h.balance (Finset.mem_of_mem_erase hr) m2 (by decide)
      (by decide) (by decide) e5 (by rw [er]; decide)
  have even2 : Even (n.factorization 2) := by
    by_contra odd
    have ho := Nat.not_even_iff_odd.mp odd
    exact no3 (by simpa using ho.nat_add_dvd_pow_add_pow 1 2)
  obtain ⟨k,hk⟩ := even2
  have half : Even k := by
    by_contra odd
    have ho := Nat.not_even_iff_odd.mp odd
    have hk' : n.factorization 2=2*k := by omega
    apply no5
    rw [hk',pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow 1 4
  obtain ⟨l,hl⟩ := half
  exact ⟨l,by omega⟩

#print axioms binary_four
end Erdos1052CubeData
