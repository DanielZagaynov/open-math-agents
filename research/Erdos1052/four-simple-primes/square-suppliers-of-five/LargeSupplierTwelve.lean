import Seven
import EightSupport
import RepeatBonus

/-! A square supplying 5 with base at least 37 forces twelve repeated odd primes. -/

namespace Erdos1052LargeSupplier
open Erdos1052Seven

private abbrev fixedPrimes : Finset ℕ := {11,19,61,181}
private abbrev exceptions : Finset ℕ := {29,31,41}

private theorem ordinary_small : ∀ p ∈ Finset.range 59, p.Prime → p ≠ 2 →
    p ∉ core → p ∉ fixedPrimes → p ∉ exceptions → 5 ∣ 1 + p^2 ∧ 59^2 ≤ p^3 := by
  decide +kernel

private theorem at_square {n p : ℕ} (hp : p ∈ repeats n) : factor n p ≤ bump (p^2) :=
  degree_bound (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_filter.mp hp).1)).pos (le_refl _) (Finset.mem_filter.mp hp).2

private abbrev forcedBound (x y : ℕ) : ℚ :=
  bump (y^2) * (bump (x^2) * (bump (11^2) * (bump (19^2) * (bump (61^2) * bump (181^2)))))

private abbrev totalBound (x y : ℕ) : ℚ :=
  limit * (forcedBound x y * ((bump (59^2))^5 *
    ∏ p ∈ exceptions, bump (p^2) / bump (59^2)))

private theorem packet_bound {n r d x y : ℕ} (h : Context n) (small : (repeats n).card ≤ 11)
    (s : fixedPrimes ⊆ repeats n) (hr : r ∈ repeats n) (hd : d ∈ repeats n)
    (er : n.factorization r = 2) (five : 5 ∣ 1 + r^2)
    (rn : r ∉ fixedPrimes) (dn : d ∉ insert r fixedPrimes)
    (rx : x ≤ r) (dy : y ≤ d) (xp : 0 < x) (yp : 0 < y) : 2 ≤ totalBound x y := by
  let A := insert d (insert r fixedPrimes)
  have ac : A.card = 6 := by
    rw [show A = insert d (insert r fixedPrimes) by rfl,
      Finset.card_insert_of_notMem dn, Finset.card_insert_of_notMem rn]
    decide
  have sub : A ⊆ repeats n := Finset.insert_subset hd (Finset.insert_subset hr s)
  have slots : (repeats n \ A).card ≤ 5 := by rw [Finset.card_sdiff_of_subset sub,ac]; omega
  have four : (∏ p ∈ fixedPrimes, factor n p) =
      factor n 11 * (factor n 19 * (factor n 61 * factor n 181)) := by
    norm_num [fixedPrimes,Finset.prod_insert]
  have ur := degree_bound xp rx (Finset.mem_filter.mp hr).2
  have ud := degree_bound yp dy (Finset.mem_filter.mp hd).2
  have u11 := at_square (s (by decide : 11 ∈ fixedPrimes))
  have u19 := at_square (s (by decide : 19 ∈ fixedPrimes))
  have u61 := at_square (s (by decide : 61 ∈ fixedPrimes))
  have u181 := at_square (s (by decide : 181 ∈ fixedPrimes))
  have known : (∏ p ∈ A, factor n p) ≤ forcedBound x y := by
    rw [show A = insert d (insert r fixedPrimes) by rfl,Finset.prod_insert dn,
      Finset.prod_insert rn,four]
    unfold forcedBound
    gcongr
  apply Erdos1052RepeatBonus.upper_packet_denominators h sub (d := fun p => p^2)
    (by decide : 0 < 59^2) known slots
  · decide +kernel
  · intro p hp _
    have pm := (Finset.mem_sdiff.mp hp).1
    have ⟨po,pe⟩ := Finset.mem_filter.mp pm
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)).pos pe
  · intro p hp outside
    obtain ⟨pm,pa⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨po,pe⟩ := Finset.mem_filter.mp pm
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
    by_cases big : 59 ≤ p
    · exact (Nat.pow_le_pow_left big 2).trans (Nat.pow_le_pow_right prime.pos pe)
    have unc : p ∉ core := fun c => by have := (Finset.mem_filter.mp (h.simple_core c)).2; omega
    have unf : p ∉ fixedPrimes := fun mem => pa (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem))
    have ne : p ≠ r := fun eq => pa (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    obtain ⟨fp,cube⟩ := ordinary_small p (Finset.mem_range.mpr (by omega)) prime
      (Finset.mem_erase.mp po).1 unc unf outside
    have nosq := Erdos1052Eight.exclude_second_square h (Finset.mem_filter.mp hr).1 er prime ne five fp
    exact cube.trans (Nat.pow_le_pow_right prime.pos (by omega))

/-- In the low-gain branch with simple primes 3, 5, 7 and 13, a square supplying
5 whose base is at least 37 requires at least twelve distinct repeated odd primes. -/
theorem twelve_repeated_of_large_supplier {n r : ℕ} (h : Context n) (hr : r ∈ odds n)
    (er : n.factorization r = 2) (five : 5 ∣ 1 + r^2) (large : 37 ≤ r) :
    12 ≤ (repeats n).card := by
  by_contra! few
  have cap : (repeats n).card ≤ 11 := by omega
  obtain ⟨q,hq,listed,eq,fq⟩ := Erdos1052SaturationRefined.low_gain_suppliers h.pos h.balance
    h.simple_core h.binary h.low
  have same : r = q := by
    by_contra ne
    exact Erdos1052Eight.exclude_second_square h hq eq
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) ne fq five er
  subst q
  have mand := Erdos1052SmallCore.mandatory_small h.pos h.balance h.simple_core h.binary h.low
    hr er (by simpa [er] using five)
  have b17 : 17 ≤ r := by omega
  have b23 : 23 ≤ r := by omega
  have e11 := mand 11 (Or.inl rfl) (by simpa [Erdos1052SmallCore.threshold] using b17)
  have e19 := mand 19 (Or.inr rfl) (by simpa [Erdos1052SmallCore.threshold] using b23)
  have m11 := mem_repeat_of_exp (by norm_num1 : Nat.Prime 11) (by decide) e11.ge
  have m19 := mem_repeat_of_exp (by norm_num1 : Nat.Prime 19) (by decide) e19.ge
  have rm : r ∈ repeats n := Finset.mem_filter.mpr ⟨hr,er.ge⟩
  have next {a d : ℕ} (ha : a ∈ repeats n) (ea : n.factorization a = 2)
      (pd : d.Prime) (odd : d ≠ 2) (div : d ∣ 1+a^2) (out : d ∉ core) (sm : d < 2000000) :
      d ∈ repeats n := by
    have dm := Erdos1052SevenSupport.square_successor h.balance (Finset.mem_filter.mp ha).1 ea pd odd div
    exact Finset.mem_filter.mpr ⟨dm,Erdos1052SevenSupport.extra_repeat dm out sm h.low⟩
  have m61 := next m11 e11 (by norm_num1 : Nat.Prime 61) (by decide) (by decide) (by decide) (by decide)
  have m181 := next m19 e19 (by norm_num1 : Nat.Prime 181) (by decide) (by decide) (by decide) (by decide)
  have s : fixedPrimes ⊆ repeats n := by
    simp only [fixedPrimes,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨m11,m19,m61,m181⟩
  rcases supplier_data listed with small|⟨_,rn,d,pd,dlo,dhi,div,dn⟩
  · omega
  by_cases at37 : r = 37
  · subst r
    have m137 := next rm er (by norm_num1 : Nat.Prime 137) (by decide) (by decide) (by decide) (by decide)
    have upper := packet_bound h cap s rm m137 er five rn (by decide)
      (le_refl 37) (le_refl 137) (by decide) (by decide)
    norm_num [totalBound,forcedBound,exceptions,limit,bump,Finset.prod_insert] at upper
  · have rlo : 53 ≤ r := by
      simp only [Erdos1052SaturationRefined.candidates,List.mem_cons,List.mem_nil_iff,or_false] at listed
      omega
    have md := next rm er pd (by omega) div (by simp only [core,Finset.mem_insert,Finset.mem_singleton]; omega) dhi
    have upper := packet_bound h cap s rm md er five rn dn rlo dlo (by decide) (by decide)
    norm_num [totalBound,forcedBound,exceptions,limit,bump,Finset.prod_insert] at upper

end Erdos1052LargeSupplier

#print axioms Erdos1052LargeSupplier.twelve_repeated_of_large_supplier
