import LargeDonorCases
import LargeDonorExists
import LargeDonorConflicts
import LargeDonorParity
import Supplier7933

/-!
# The source of 63463 in the six-candidate branch

In five cases the earlier omission theorem forces 63463. In the 15391 case
this theorem applies whenever 63463 divides the number. Its supplier must
be an ordinary prime at least 2161422853. The lists give all possibilities
below one trillion, subject to the hypotheses of this branch.
-/
namespace Erdos1052LargeDonor

def candidates : ℕ → List ℕ
  | 15391 => [16112367217, 28983805951, 31254765943, 31255146721, 62509404961, 125017540663, 463740895231]
  | 15619 => [16112367217, 28983805951, 463740895231]
  | 16651 => [16112367217, 28983805951, 463740895231]
  | 17029 => [2161422853, 16112367217, 28983805951, 463740895231, 553324250623]
  | 17839 => [16112367217, 28983805951, 36226203511, 72454945543, 144909383383, 463740895231]
  | 18121 => [16112367217, 28983805951, 294401303071, 294403206961, 463740895231]
  | _ => []

theorem source_menu : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    ∀ z0 w : ℕ, (S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ)) → (w≠15391 ∨ 63463∣n) →
      ∃ p∈n.primeFactors, n.factorization p=1 ∧ 63463∣p+1 ∧ 2161422853≤p ∧ (p<10^12 → p∈candidates w) := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness applies
  have present : 63463∣n := by
    rcases applies with other|known
    · exact (Erdos1052FiveSuppliers.unique_supplier_7933 n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall
        hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
        e16381 e19423 z w witness other).1
    · exact known
  have exclusions := excluded_three_donors n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall
    hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness
  obtain ⟨hs, hz3, hzd, he, hz, hw⟩ := witness


  have modw : w%3=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hz10 := (Erdos1052SeedCutoff.nine_candidate_lower_bound hu
    (fun q hp h2 h5' hm hd => (hres q hp h2 h5' hm hd).1) ha hs modw hzd hz).2.2

  have evenW := exponent_even hu (hs ▸ hS) hz h19 hsmall hw
  obtain ⟨p,hp,e,pays⟩ := exists_ordinary_source hu (hs ▸ hS) he evenW present
  have table : p<10^12 → p∈candidates w := by
    intro cap
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Full15391.menu (Erdos1052Outside15391.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap
    · have options := Full15619.menu (Erdos1052Outside15619.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap
      have ne : p≠15859149847 := fun eq => exclusions.1 rfl (eq ▸ Nat.dvd_of_mem_primeFactors hp)
      clear * - options ne
      simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at options ⊢
      tauto
    · have options := Full16651.menu (Erdos1052Outside16651.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap
      have ne : p≠16907050903 := fun eq => exclusions.2.1 rfl (eq ▸ Nat.dvd_of_mem_primeFactors hp)
      clear * - options ne
      simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at options ⊢
      tauto
    · have options := Full17029.menu (Erdos1052Outside17029.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap
      have ne : p≠4322718781 := fun eq => exclusions.2.2 rfl (eq ▸ Nat.dvd_of_mem_primeFactors hp)
      clear * - options ne
      simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at options ⊢
      tauto
    · exact Full17839.menu (Erdos1052Outside17839.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap
    · exact Full18121.menu (Erdos1052Outside18121.branch_of_nine hu hz hS hs h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd)
        hz10 hsmall hp e pays cap

  refine ⟨p,hp,e,pays,?_,table⟩
  by_contra! small
  have below : p<10^12 := by clear * - small; omega
  have mem := table below
  clear * - mem small hw
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [candidates,List.mem_cons,List.not_mem_nil,or_false] at mem <;> omega

end Erdos1052LargeDonor
#print axioms Erdos1052LargeDonor.source_menu
