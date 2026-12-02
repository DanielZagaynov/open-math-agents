import MatrixRow
import Rows197
import Leaf197_0
import Leaf197_1
import Leaf197_2
import Leaf197_3

/-! Four dual leaves check all branches for the retained valuations of 37, 17
and 53. Each row is obtained from the unitary divisor product. -/
set_option maxRecDepth 120000
namespace Erdos1052Data197
open Erdos1052DonorCertificate

private theorem tree_bound (x : ℕ → ℕ) (b : ∀p, x p≤1)
    (r : ∀q∈donorRowIds, demand q ≤ ∑p∈columns, coeff q p*x p) :
    23564000 ≤ ∑p∈columns, weight p*x p := by
  by_cases h37 : x 37=0
  · by_cases h17 : x 17=0
    · apply weighted_bound donorRowIds columns fixedZero0 fixedOne0 coeff demand weight multipliers0 x 23564000 (fun q _ => b q) ?_ ?_ r dual0
      · intro p hp
        have hs : p=37 ∨ p=17 := by simpa [fixedZero0] using hp
        rcases hs with rfl|rfl <;> assumption
      · simp [fixedOne0]
    · have one17 : x 17=1 := by have := b 17; omega
      by_cases h53 : x 53=0
      · apply weighted_bound donorRowIds columns fixedZero1 fixedOne1 coeff demand weight multipliers1 x 23564000 (fun q _ => b q) ?_ ?_ r dual1
        · intro p hp
          have hs : p=37 ∨ p=53 := by simpa [fixedZero1] using hp
          rcases hs with rfl|rfl <;> assumption
        · intro p hp
          have hs : p=17 := by simpa [fixedOne1] using hp
          subst p
          assumption
      · have one53 : x 53=1 := by have := b 53; omega
        apply weighted_bound donorRowIds columns fixedZero2 fixedOne2 coeff demand weight multipliers2 x 23564000 (fun q _ => b q) ?_ ?_ r dual2
        · intro p hp
          have hs : p=37 := by simpa [fixedZero2] using hp
          subst p
          assumption
        · intro p hp
          have hs : p=17 ∨ p=53 := by simpa [fixedOne2] using hp
          rcases hs with rfl|rfl <;> assumption
  · have one37 : x 37=1 := by have := b 37; omega
    apply weighted_bound donorRowIds columns fixedZero3 fixedOne3 coeff demand weight multipliers3 x 23564000 (fun q _ => b q) ?_ ?_ r dual3
    · simp [fixedZero3]
    · intro p hp
      have hs : p=37 := by simpa [fixedOne3] using hp
      subst p
      assumption

theorem tree_lower {n : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (_hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (_h24 : 24 ≤ n.factorization 2)
    (_low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (_hr : 197∈n.primeFactors.erase 2) (_er : n.factorization 197=2)
    (fixed : ∀p∈constants, n.factorization p=k p) :
    23564000 ≤ (columnsList.map (fun p=>if n.factorization p=k p then 0 else weight p)).sum := by
  let x := fun p => if n.factorization p=k p then 0 else 1
  have binary (p : ℕ) : x p≤1 := by dsimp [x]; split_ifs <;> omega
  have rows (q : ℕ) (hq : q∈donorRowIds) : demand q ≤ ∑p∈columns, coeff q p*x p := by
    obtain ⟨pr,odd,dom,d,hp⟩ := all_rows q hq
    exact matrix_row hn hb pr odd columns constants basics.1 k (incoming q) (demand q) dom fixed hp d
  have h := tree_bound x binary rows
  have equal : (∑p∈columns,weight p*x p) =
      (columnsList.map (fun p=>if n.factorization p=k p then 0 else weight p)).sum := by
    suffices h : (∑p∈columns,weight p*x p) =
        ∑p∈columns, (if n.factorization p=k p then 0 else weight p) by exact h
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [x]; split_ifs <;> simp
  rwa [equal] at h

end Erdos1052Data197
#print axioms Erdos1052Data197.tree_lower
