import SeventeenPositiveTree
import SeventeenDeficits
import Supplier23Twelve
import SeventeenNo19

/-! Every low-gain solution with the four prescribed simple primes has at least twelve repeated odd primes. -/

namespace Erdos1052SeventeenStates
open Erdos1052Seven

theorem positive19_closed {n : ℕ} (h : Context n) (cap : (repeats n).card ≤ 11)
    (hr : 17 ∈ odds n) (er : n.factorization 17 = 2) (e19 : n.factorization 19 = 2) : False := by
  apply contradict_positive19 h cap hr er e19
  constructor
  · exact deficit45 h cap
  · exact deficit120 h cap
  · exact deficit121 h cap
  · exact deficit165 h cap
  · exact deficit191 h cap
  · exact deficit213 h cap
  · exact deficit215 h cap
  · exact deficit227 h cap
  · exact deficit229 h cap
  · exact deficit231 h cap
  · exact deficit233 h cap
  · exact deficit235 h cap
  · exact deficit237 h cap
  · exact deficit239 h cap
  · exact deficit241 h cap
  · exact deficit243 h cap
  · exact deficit245 h cap
  · exact deficit246 h cap
  · exact deficit256 h cap
  · exact deficit258 h cap
  · exact deficit260 h cap
  · exact deficit262 h cap
  · exact deficit263 h cap
  · exact deficit288 h cap
  · exact deficit304 h cap
  · exact deficit308 h cap
  · exact deficit310 h cap
  · exact deficit311 h cap
  · exact deficit314 h cap
  · exact deficit315 h cap
  · exact deficit317 h cap
  · exact deficit318 h cap
  · exact deficit321 h cap
  · exact deficit322 h cap
  · exact deficit323 h cap

theorem twelve_repeated_odd_primes {n : ℕ} (h : Context n) : 12 ≤ (repeats n).card := by
  obtain ⟨r,hr,_,er,five⟩ := Erdos1052SaturationRefined.low_gain_suppliers h.pos h.balance
    h.simple_core h.binary h.low
  by_cases is17 : r = 17
  · subst r
    by_contra! few
    have cap : (repeats n).card ≤ 11 := by omega
    exact positive19_closed h cap hr er (Erdos1052SeventeenNo19.nineteen_forced h cap hr er)
  · exact Erdos1052Supplier23.twelve_repeated_unless_seventeen h hr er five is17

#print axioms twelve_repeated_odd_primes

end Erdos1052SeventeenStates
