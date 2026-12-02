import SevenProduct
import SevenSupport

/-! Lower bounds on the prime powers outside the known repeated primes. -/

namespace Erdos1052Eight
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle

theorem exclude_second_square {n r p : ℕ} (h : Context n)
    (hr : r∈odds n) (er : n.factorization r=2) (_hp : p.Prime)
    (distinct : p≠r) (fr : 5∣1+r^2) (fp : 5∣1+p^2) : n.factorization p≠2 := by
  intro ep
  have pm : p∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,ep]; decide
  have e5 := (Finset.mem_filter.mp (h.simple_core (by decide : 5∈core))).2
  exact component_exhausts h.pos h.balance (Finset.mem_of_mem_erase hr) pm distinct (by decide : Nat.Prime 5)
    (by decide) e5 (by simpa [er] using fr) (by simpa [ep] using fp)

theorem tail_bound {n X : ℕ} (h : Context n) {A B : Finset ℕ} (xpos : 0<X)
    (not_squares : ∀ p∈B, n.factorization p≠2)
    (classify : ∀ p∈Finset.range X, p.Prime → p≠2 → p∉core → p∉A → p∈B ∧ X^2≤p^3) :
    ∀ p∈repeats n \ A, factor n p ≤ bump (X^2) := by
  intro p hp
  obtain ⟨pm,pa⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨po,pe⟩ := Finset.mem_filter.mp pm
  by_cases big : X≤p
  · exact degree_bound xpos big pe
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
  have unc : p∉core := fun c => by have := (Finset.mem_filter.mp (h.simple_core c)).2; omega
  obtain ⟨member,cube⟩ := classify p (Finset.mem_range.mpr (by omega)) prime (Finset.mem_erase.mp po).1 unc pa
  have ne2 := not_squares p member
  exact factor_bound (pow_pos xpos 2) (cube.trans (Nat.pow_le_pow_right prime.pos (by omega)))

theorem packet_contradiction {n X k : ℕ} (h : Context n) (cap : (repeats n).card≤7)
    {A : Finset ℕ} (sub : A⊆repeats n) (slots : 7≤A.card+k)
    {C : ℚ} (base : (∏p∈A, factor n p) ≤ C)
    (tail : ∀p∈repeats n \ A, factor n p ≤ bump (X^2)) (numeric : limit*(C*(bump (X^2))^k) <2) : False := by
  have extra : (repeats n \ A).card ≤ k := by rw [Finset.card_sdiff_of_subset sub]; omega
  exact numeric.not_ge (upper_packet h sub base (le_add_of_nonneg_right (by positivity)) tail extra)

end Erdos1052Eight
