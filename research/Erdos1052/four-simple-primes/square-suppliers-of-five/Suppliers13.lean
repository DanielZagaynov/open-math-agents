import Suppliers14
import Close197

/-! Thirteen possible square suppliers of five in the low-gain branch of Erdős 1052.
This combines the earlier list of fourteen with the valuation contradiction
for the supplier 197. The finite head and normalized balance are based on
Fiorenzo Parascandolo's #91026, and the antecedent classification on #150900. -/
namespace Erdos1052Suppliers13

def candidates : List ℕ :=
  [17,23,37,53,67,97,103,113,127,137,163,167,173]

theorem low_gain_suppliers {n : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24 ≤ n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000) :
    ∃ r ∈ n.primeFactors.erase 2, r ∈ candidates ∧
        n.factorization r = 2 ∧ 5 ∣ 1+r^2 := by
  obtain ⟨r,hr,hs,er,h5⟩ :=
    Erdos1052SaturationRefined.low_gain_suppliers hn hb hcore h24 low
  have different : r≠197 := by
    intro eq
    subst r
    exact Erdos1052Data197.no_197 hn hb hcore h24 low hr er
  have remove : Erdos1052SaturationRefined.candidates.filter (· != 197) = candidates := by decide
  refine ⟨r,hr,?_,er,h5⟩
  rw [←remove,List.mem_filter]
  exact ⟨hs,by simpa using different⟩

end Erdos1052Suppliers13

#print axioms Erdos1052Data197.no_197
#print axioms Erdos1052Suppliers13.low_gain_suppliers
