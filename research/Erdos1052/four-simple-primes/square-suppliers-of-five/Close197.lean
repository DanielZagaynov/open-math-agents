import Cost197
import Rows197
import Legal197
import Tree197

/-! Exclusion of the square supplier 197 in the low-gain branch of Erdős 1052.
The odd unitary balance and the finite-head estimate use the work of
Fiorenzo Parascandolo in #91026. -/
namespace Erdos1052Data197

private theorem term_le_total {x : ℕ} (xs : List ℕ) (hx : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · have := ih hm
      omega

theorem no_197 {n : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : 197∈n.primeFactors.erase 2) (er : n.factorization 197=2)
    : False := by
  classical
  let omitted := fun p : ℕ => if n.factorization p=k p then 0 else weight p
  have upper : (slots.map omitted).sum < 23564000 :=
    Erdos1052Cost197.loss_bound hn hb hcore h24 low hr er slots k j weight basics.2.1 valid_slots
  have forced (p : ℕ) (hp : p∈expensive) : n.factorization p=k p := by
    by_contra ne
    have hlist : p∈expensiveList := hp
    have hslot : p∈slots := List.mem_append.mpr (Or.inr hlist)
    have term := term_le_total (slots.map omitted) (List.mem_map_of_mem hslot (f:=omitted))
    have equal : omitted p=weight p := if_neg ne
    rw [equal] at term
    exact (not_lt_of_ge ((basics.2.2 p hp).trans term)) upper
  have hr5 : 5∣1+197^n.factorization 197 := by rw [er]; decide
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by decide) hr5
  let S : Finset ℕ := {3,5,7,13}
  let Q : Finset ℕ := {29,31,41}
  have partition : ∀ p∈constants, p∈S ∨ p∈Q ∨ p=197 ∨ p∈expensive := by decide +kernel
  have sc : ∀ p∈S, k p=1 := by decide +kernel
  have qc : ∀ p∈Q, k p=2 := by decide +kernel
  have target : k 197=2 := by decide +kernel
  have allfixed (p : ℕ) (hp : p∈constants) : n.factorization p=k p := by
    rcases partition p hp with hs|hq|rfl|he
    · exact (Finset.mem_filter.mp (hcore hs)).2.trans (sc p hs).symm
    · exact (fixed p hq).trans (qc p hq).symm
    · exact er.trans target.symm
    · exact forced p he
  have lower : 23564000 ≤ (columnsList.map omitted).sum :=
    tree_lower hn hb hcore h24 low hr er allfixed
  have separated : (slots.map omitted).sum =
      (columnsList.map omitted).sum + (expensiveList.map omitted).sum := by
    rw [slots,List.map_append,List.sum_append]
  rw [separated] at upper
  exact (not_lt_of_ge (lower.trans (Nat.le_add_right _ _))) upper

end Erdos1052Data197
#print axioms Erdos1052Data197.no_197
