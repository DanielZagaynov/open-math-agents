import LargeSupplierTwelve

/-! In the low-gain branch a square component at 23 requires twelve repeated
odd primes. A five-way sequence of exponent tests gives six terminal cases. -/

namespace Erdos1052Supplier23
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle

private def floorExp (N : Finset ℕ) (p : ℕ) : ℕ :=
  if p = 17 then 4 else if (p ≠ 23 ∧ 5 ∣ 1+p^2) ∨ p ∈ N then 3 else 2

private theorem exponent_bound {n : ℕ} (h : Context n) (hr : 23 ∈ odds n)
    (er : n.factorization 23 = 2) {N : Finset ℕ} (miss : ∀ p ∈ N, n.factorization p ≠ 2)
    {p : ℕ} (hp : p ∈ repeats n) : floorExp N p ≤ n.factorization p := by
  obtain ⟨po,pe⟩ := Finset.mem_filter.mp hp
  have pm := Finset.mem_of_mem_erase po
  have nosq (ne : p ≠ 23) (five : 5 ∣ 1+p^2) :=
    Erdos1052Eight.exclude_second_square h hr er (Nat.prime_of_mem_primeFactors pm) ne (by decide) five
  unfold floorExp
  split_ifs with at17 bad
  · subst p
    have m5 := h.simple_core (by decide : 5 ∈ core)
    have e5 := (Finset.mem_filter.mp m5).2
    have e3 := (Finset.mem_filter.mp (h.simple_core (by decide : 3 ∈ core))).2
    have e17 := nosq (by decide) (by decide)
    have ne3 : n.factorization 17 ≠ 3 := by
      intro cube
      apply component_exhausts h.pos h.balance (Finset.mem_of_mem_erase (Finset.mem_filter.mp m5).1)
        pm (by decide) (by norm_num1 : Nat.Prime 3) (by decide) e3
      · rw [e5]; decide
      · rw [cube]; decide
    omega
  · rcases bad with ⟨ne,five⟩|hm
    · have := nosq ne five; omega
    · have := miss p hm; omega
  · exact pe

/-- For fixed sets A of compulsory repeats and N of excluded squares,
the primes in E are precisely the exceptions requiring an Euler-factor bonus. -/
private theorem deficit {n : ℕ} (h : Context n) (hr : 23 ∈ odds n) (er : n.factorization 23=2)
    (cap : (repeats n).card ≤ 11) (A N E : Finset ℕ) (X k : ℕ)
    (sub : A ⊆ repeats n) (miss : ∀ p ∈ N, n.factorization p ≠ 2)
    (pos : 0 < X) (slots : 11 ≤ A.card+k)
    (exception : ∀ p ∈ E, 0 < p^(floorExp N p) ∧ p^(floorExp N p) ≤ X^2)
    (ordinary : ∀ p ∈ Finset.range X, p.Prime → p ≠ 2 → p ∉ core →
      p ∉ A → p ∉ E → X^2 ≤ p^(floorExp N p))
    (numeric : limit * ((∏ p ∈ A, bump (p^(floorExp N p))) *
      ((bump (X^2))^k * ∏ p ∈ E, bump (p^(floorExp N p)) / bump (X^2))) < 2) : False := by
  have kcap : (repeats n \ A).card ≤ k := by rw [Finset.card_sdiff_of_subset sub]; omega
  have power {p : ℕ} (hp : p ∈ repeats n) : p^(floorExp N p) ≤ p^n.factorization p :=
    Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp hp).1)).pos (exponent_bound h hr er miss hp)
  have known : (∏ p ∈ A, factor n p) ≤ ∏ p ∈ A, bump (p^(floorExp N p)) := by
    apply Finset.prod_le_prod (fun p _ => by dsimp [factor]; positivity)
    intro p hp
    have rep := sub hp
    exact factor_bound (pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp rep).1)).pos _) (power rep)
  apply numeric.not_ge
  apply Erdos1052RepeatBonus.upper_packet_denominators h sub (d := fun p => p^(floorExp N p))
    (pow_pos pos 2) known kcap exception
  · exact fun p hp _ => power (Finset.mem_sdiff.mp hp).1
  · intro p hp outside
    obtain ⟨rep,pa⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨po,pe⟩ := Finset.mem_filter.mp rep
    have pp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
    by_cases big : X ≤ p
    · exact (Nat.pow_le_pow_left big 2).trans (Nat.pow_le_pow_right pp.pos pe)
    have unc : p ∉ core := fun c => by have := (Finset.mem_filter.mp (h.simple_core c)).2; omega
    exact (ordinary p (Finset.mem_range.mpr (by omega)) pp (Finset.mem_erase.mp po).1 unc pa outside).trans
      (power rep)

theorem twelve_repeated_of_supplier_23 {n : ℕ} (h : Context n) (hr : 23 ∈ odds n)
    (er : n.factorization 23=2) : 12 ≤ (repeats n).card := by
  by_contra! few
  have cap : (repeats n).card ≤ 11 := by omega
  have mand := Erdos1052SmallCore.mandatory_small h.pos h.balance h.simple_core h.binary h.low hr er
    (by rw [er]; decide)
  have e11 := mand 11 (Or.inl rfl) (by decide)
  have e19 := mand 19 (Or.inr rfl) (by decide)
  have sq {p : ℕ} (pp : p.Prime) (odd : p ≠ 2) (ep : n.factorization p=2) :=
    mem_repeat_of_exp pp odd ep.ge
  have next {a p : ℕ} (ha : a ∈ repeats n) (ea : n.factorization a=2)
      (pp : p.Prime) (odd : p ≠ 2) (div : p ∣ 1+a^2) (out : p ∉ core) (sm : p < 2000000) :
      p ∈ repeats n := by
    have dm := Erdos1052SevenSupport.square_successor h.balance (Finset.mem_filter.mp ha).1 ea pp odd div
    exact Finset.mem_filter.mpr ⟨dm,Erdos1052SevenSupport.extra_repeat dm out sm h.low⟩
  have m11 := sq (by norm_num1 : Nat.Prime 11) (by decide) e11
  have m19 := sq (by norm_num1 : Nat.Prime 19) (by decide) e19
  have m23 := sq (by norm_num1 : Nat.Prime 23) (by decide) er
  have m53 := next m23 er (by norm_num1 : Nat.Prime 53) (by decide) (by decide) (by decide) (by decide)
  have m61 := next m11 e11 (by norm_num1 : Nat.Prime 61) (by decide) (by decide) (by decide) (by decide)
  have m181 := next m19 e19 (by norm_num1 : Nat.Prime 181) (by decide) (by decide) (by decide) (by decide)
  by_cases e29 : n.factorization 29 = 2
  case neg =>
    apply deficit h hr er cap {11,19,23,53,61,181} {29} {31,41,59,71} 79 5
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m11,m19,m23,m53,m61,m181⟩
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p; exact e29
    all_goals decide +kernel
  have m29 := sq (by norm_num1 : Nat.Prime 29) (by decide) e29
  have m421 := next m29 e29 (by norm_num1 : Nat.Prime 421) (by decide) (by decide) (by decide) (by decide)
  by_cases e31 : n.factorization 31 = 2
  case neg =>
    apply deficit h hr er cap {11,19,23,53,61,181,29,421} {31} {41,59} 71 3
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m11,m19,m23,m53,m61,m181,m29,m421⟩
    · intro p hp
      simp only [Finset.mem_singleton] at hp
      subst p; exact e31
    all_goals decide +kernel
  have m31 := sq (by norm_num1 : Nat.Prime 31) (by decide) e31
  have m37 := next m31 e31 (by norm_num1 : Nat.Prime 37) (by decide) (by decide) (by decide) (by decide)
  by_cases e41 : n.factorization 41 = 2
  case pos =>
    have m41 := sq (by norm_num1 : Nat.Prime 41) (by decide) e41
    have subset : ({11,19,23,29,31,41} : Finset ℕ) ⊆ repeats n := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m11,m19,m23,m29,m31,m41⟩
    have excess := lower_packet h subset
    norm_num [Finset.prod_insert,factor,e11,e19,er,e29,e31,e41] at excess
  by_cases e59 : n.factorization 59 = 2
  case pos =>
    have m59 := sq (by norm_num1 : Nat.Prime 59) (by decide) e59
    have m1741 := next m59 e59 (by norm_num1 : Nat.Prime 1741) (by decide) (by decide) (by decide) (by decide)
    have subset : ({11,19,23,53,61,181,29,421,31,37,59,1741} : Finset ℕ) ⊆ repeats n := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m11,m19,m23,m53,m61,m181,m29,m421,m31,m37,m59,m1741⟩
    have ac : ({11,19,23,53,61,181,29,421,31,37,59,1741} : Finset ℕ).card = 12 := by decide
    have contains := Finset.card_le_card subset
    omega
  by_cases e61 : n.factorization 61 = 2
  case neg =>
    apply deficit h hr er cap {11,19,23,53,61,181,29,421,31,37} {41,59,61} ∅ 71 1
    · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨m11,m19,m23,m53,m61,m181,m29,m421,m31,m37⟩
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    all_goals decide +kernel
  have m1861 := next m61 e61 (by norm_num1 : Nat.Prime 1861) (by decide) (by decide) (by decide) (by decide)
  apply deficit h hr er cap {11,19,23,53,61,181,29,421,31,37,1861} {41,59} ∅ 1 0
  · simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨m11,m19,m23,m53,m61,m181,m29,m421,m31,m37,m1861⟩
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  all_goals decide +kernel

/-- Covers every square supplier of 5 except for 17 in the low-gain branch. -/
theorem twelve_repeated_unless_seventeen {n r : ℕ} (h : Context n) (hr : r ∈ odds n)
    (er : n.factorization r = 2) (five : 5 ∣ 1+r^2) (ne : r ≠ 17) :
    12 ≤ (repeats n).card := by
  obtain ⟨q,hq,listed,eq,fq⟩ := Erdos1052SaturationRefined.low_gain_suppliers h.pos h.balance
    h.simple_core h.binary h.low
  have same : r = q := by
    by_contra distinct
    exact Erdos1052Eight.exclude_second_square h hq eq
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)) distinct fq five er
  subst q
  by_cases at23 : r = 23
  · subst r; exact twelve_repeated_of_supplier_23 h hr er
  · apply Erdos1052LargeSupplier.twelve_repeated_of_large_supplier h hr er five
    simp only [Erdos1052SaturationRefined.candidates,List.mem_cons,List.mem_nil_iff,or_false] at listed
    omega

end Erdos1052Supplier23

#print axioms Erdos1052Supplier23.twelve_repeated_of_supplier_23
#print axioms Erdos1052Supplier23.twelve_repeated_unless_seventeen
