import SaturationRefined
import LowGain

/-! A low-gain unitary-perfect number has a square supplier of five on
this list of fourteen primes. The finite enumeration from #150900 is
combined with the refined tail and the saturated valuations at 17 and 37. -/
namespace Erdos1052SaturationRefined

def candidates : List ℕ :=
  [17,23,37,53,67,97,103,113,127,137,163,167,173,197]

theorem low_gain_suppliers {n : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24 ≤ n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000) :
    ∃ r ∈ n.primeFactors.erase 2, r ∈ candidates ∧
        n.factorization r = 2 ∧ 5 ∣ 1+r^2 := by
  obtain ⟨r,hr,hs,er,h5⟩ := Erdos1052LowGain.low_gain_suppliers hn hb hcore h24 low
  have hcap := base_le_222 hn hb hcore h24 low hr er (by simpa [er] using h5)
  have sub : Erdos1052LowGain.candidates.filter (· ≤ 222) = candidates := by decide
  refine ⟨r,hr,?_,er,h5⟩
  rw [←sub,List.mem_filter]
  exact ⟨hs,decide_eq_true hcap⟩

end Erdos1052SaturationRefined

#print axioms Erdos1052SaturationRefined.low_gain_suppliers
