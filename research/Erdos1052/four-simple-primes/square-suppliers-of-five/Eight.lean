import Seven
import EightCases

/-! The eight-repeat bound for the low-gain branch with four prescribed simple primes. -/

namespace Erdos1052Eight
open Erdos1052Seven

/-- At least eight distinct odd prime factors of n occur to exponent at least two. -/
theorem eight_repeated_odd_primes {n : ℕ} (hn : 0<n)
    (hb : ∏ p∈n.primeFactors, (1+p^n.factorization p)=2*n)
    (hcore : ({3,5,7,13}:Finset ℕ)⊆(n.primeFactors.erase 2).filter (fun q=>n.factorization q=1))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p∈(((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \ {3,5,7,13}),
      (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000) :
    8 ≤ ((n.primeFactors.erase 2).filter (fun p=>2≤n.factorization p)).card := by
  let h : Context n := ⟨hn,hb,hcore,h24,low⟩
  by_contra! few
  have cap : (repeats n).card ≤7 := Nat.le_of_lt_succ few
  obtain ⟨r,hr,listed,er,five⟩ := Erdos1052SaturationRefined.low_gain_suppliers hn hb hcore h24 low
  have mandatory := Erdos1052SmallCore.mandatory_small hn hb hcore h24 low hr er (by simpa [er] using five)
  have rm : r∈repeats n := Finset.mem_filter.mpr ⟨hr,er.ge⟩
  have square {p : ℕ} (prime : p.Prime) (odd : p≠2) (ep : n.factorization p=2) : p∈repeats n :=
    mem_repeat_of_exp prime odd ep.ge
  have next {a d : ℕ} (ha : a∈repeats n) (ea : n.factorization a=2)
      (pd : d.Prime) (odd : d≠2) (div : d∣1+a^2) (out : d∉core) (sm : d<2000000) : d∈repeats n := by
    have dm := Erdos1052SevenSupport.square_successor hb (Finset.mem_filter.mp ha).1 ea pd odd div
    exact Finset.mem_filter.mpr ⟨dm,Erdos1052SevenSupport.extra_repeat dm out sm low⟩
  have cases := supplier_data listed
  have bound : 17≤r := by rcases cases with rfl|⟨h, _⟩ <;> omega
  have e11 : n.factorization 11=2 := mandatory 11 (Or.inl rfl) (by simpa [Erdos1052SmallCore.threshold] using bound)
  have m11 := square (by norm_num1 : Nat.Prime 11) (by decide) e11
  have m61 := next m11 e11 (by norm_num1 : Nat.Prime 61) (by decide) (by decide) (by decide) (by decide)
  rcases cases with rfl|⟨rlo,rn,d,pd,dlo,dhi,div,dn⟩
  · have m29 := next rm er (by norm_num1 : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide)
    have n23 := exclude_second_square h hr er (by norm_num1 : Nat.Prime 23) (by decide) five (by decide)
    have n37 := exclude_second_square h hr er (by norm_num1 : Nat.Prime 37) (by decide) five (by decide)
    by_cases e19 : n.factorization 19=2
    · have m19 := square (by norm_num1 : Nat.Prime 19) (by decide) e19
      have m181 := next m19 e19 (by norm_num1 : Nat.Prime 181) (by decide) (by decide) (by decide) (by decide)
      by_cases e31 : n.factorization 31=2
      · have m31 := square (by norm_num1 : Nat.Prime 31) (by decide) e31
        have m37 := next m31 e31 (by norm_num1 : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide)
        have sub : ({11,17,19,29,31,37,61,181}:Finset ℕ)⊆repeats n := by
          simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨m11,rm,m19,m29,m31,m37,m61,m181⟩
        have eight : ({11,17,19,29,31,37,61,181}:Finset ℕ).card=8 := by decide
        have full := Finset.card_le_card sub
        rw [eight] at full
        exact (by decide : ¬8≤7) (full.trans cap)
      · apply Erdos1052Eight.with_nineteen h cap n23 e31 n37 _ e11 er e19
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m11,rm,m19,m29,m61,m181⟩
    · by_cases e31 : n.factorization 31=2
      · have m31 := square (by norm_num1 : Nat.Prime 31) (by decide) e31
        have m37 := next m31 e31 (by norm_num1 : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide)
        apply no_nineteen_with_thirty_one h cap _ e19 n23 n37
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m11,rm,m29,m37,m61⟩
      · apply no_nineteen_no_thirty_one h cap _ e19 n23 e31 n37
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m11,rm,m29,m61⟩
  · have e19 : n.factorization 19=2 := mandatory 19 (Or.inr rfl) (by simpa [Erdos1052SmallCore.threshold] using rlo)
    have m19 := square (by norm_num1 : Nat.Prime 19) (by decide) e19
    have m181 := next m19 e19 (by norm_num1 : Nat.Prime 181) (by decide) (by decide) (by decide) (by decide)
    have md := next rm er pd (by omega) div (by simp only [core,Finset.mem_insert,Finset.mem_singleton]; omega) dhi
    have n17 := exclude_second_square h hr er (by norm_num1 : Nat.Prime 17) (by omega) five (by decide)
    apply Erdos1052Eight.large_case h cap n17 _ rm md rlo dlo rn dn
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨m11,m19,m61,m181⟩

end Erdos1052Eight

#print axioms Erdos1052Eight.eight_repeated_odd_primes
