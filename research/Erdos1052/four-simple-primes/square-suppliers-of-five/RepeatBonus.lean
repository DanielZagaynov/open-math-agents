import SevenProduct

/-! Upper bounds for a product with a cardinality cap and a finite set of
exceptional factors. The bound includes the bonus at every possible exception. -/

namespace Erdos1052RepeatBonus

/-- Each element of the actual set spends one of the `k` baseline factors `T`.
The finite set `E` supplies all possible multiplicative corrections. -/
theorem product_le_bonus {S E : Finset ℕ} {k : ℕ} {T : ℚ}
    {f bonus : ℕ → ℚ} (cap : S.card ≤ k) (base : 1 ≤ T)
    (nonneg : ∀ p ∈ S, 0 ≤ f p) (bonus_one : ∀ p ∈ E, 1 ≤ bonus p)
    (exception : ∀ p ∈ S, p ∈ E → f p ≤ T * bonus p)
    (ordinary : ∀ p ∈ S, p ∉ E → f p ≤ T) :
    (∏ p ∈ S, f p) ≤ T^k * ∏ p ∈ E, bonus p := by
  classical
  have upper (p : ℕ) (hp : p ∈ S) :
      f p ≤ T * (if p ∈ E then bonus p else 1) := by
    by_cases he : p ∈ E
    · simpa [he] using exception p hp he
    · simpa [he] using ordinary p hp he
  have sub : S.filter (· ∈ E) ⊆ E := fun p hp => (Finset.mem_filter.mp hp).2
  have corr : (∏ p ∈ S, if p ∈ E then bonus p else 1) ≤ ∏ p ∈ E, bonus p := by
    rw [← Finset.prod_filter]
    exact Finset.prod_le_prod_of_subset_of_one_le sub
      (fun p hp => zero_le_one.trans (bonus_one p (sub hp)))
      (fun p hp _ => bonus_one p hp)
  have corr_pos : 0 ≤ ∏ p ∈ S, if p ∈ E then bonus p else 1 := by
    apply Finset.prod_nonneg
    intro p _
    split_ifs with he
    · exact zero_le_one.trans (bonus_one p he)
    · norm_num
  calc
    (∏ p ∈ S, f p) ≤ ∏ p ∈ S, T * (if p ∈ E then bonus p else 1) :=
      Finset.prod_le_prod nonneg upper
    _ = T^S.card * (∏ p ∈ S, if p ∈ E then bonus p else 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ T^k * ∏ p ∈ E, bonus p :=
      mul_le_mul (pow_le_pow_right₀ base cap) corr corr_pos
        (pow_nonneg (zero_le_one.trans base) _)

open Erdos1052Seven

/-- A deficit leaf of the bounded-repeat search. The primes known to repeat
are in `A`; all other repeated primes share the remaining `k` slots. -/
theorem upper_packet_bonus {n : ℕ} (h : Context n) {A E : Finset ℕ}
    (ha : A ⊆ repeats n) {k : ℕ} {C T : ℚ} {bonus : ℕ → ℚ}
    (known : (∏ p ∈ A, factor n p) ≤ C)
    (cap : (repeats n \ A).card ≤ k) (base : 1 ≤ T)
    (bonus_one : ∀ p ∈ E, 1 ≤ bonus p)
    (exception : ∀ p ∈ repeats n \ A, p ∈ E → factor n p ≤ T * bonus p)
    (ordinary : ∀ p ∈ repeats n \ A, p ∉ E → factor n p ≤ T) :
    2 ≤ limit * (C * (T^k * ∏ p ∈ E, bonus p)) := by
  have fpos (p : ℕ) : 0 ≤ factor n p := by dsimp [factor]; positivity
  have left := Finset.prod_nonneg (s := A) (fun p _ => fpos p)
  have rest := Finset.prod_nonneg (s := repeats n \ A) (fun p _ => fpos p)
  have optional := product_le_bonus cap base (fun p _ => fpos p) bonus_one exception ordinary
  have total : 2 ≤ limit * (∏ p ∈ repeats n, factor n p) := by
    simpa using (upper_packet h (A := repeats n) (Finset.Subset.refl _) le_rfl
      (T := 1) (k := 0) le_rfl (by simp) (by simp))
  apply total.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num [limit])
  rw [← Finset.prod_sdiff (f := factor n) ha, mul_comm (∏ p ∈ repeats n \ A, factor n p)]
  exact mul_le_mul known optional rest (left.trans known)

/-- With the last selected denominator `D` as the threshold, the exceptional
denominators contribute exactly their ratio to the baseline Euler factor. -/
theorem upper_packet_denominators {n : ℕ} (h : Context n) {A E : Finset ℕ}
    (ha : A ⊆ repeats n) {k D : ℕ} (Dpos : 0 < D) {d : ℕ → ℕ} {C : ℚ}
    (known : (∏ p ∈ A, factor n p) ≤ C) (cap : (repeats n \ A).card ≤ k)
    (bounds : ∀ p ∈ E, 0 < d p ∧ d p ≤ D)
    (exception : ∀ p ∈ repeats n \ A, p ∈ E → d p ≤ p ^ n.factorization p)
    (ordinary : ∀ p ∈ repeats n \ A, p ∉ E → D ≤ p ^ n.factorization p) :
    2 ≤ limit * (C * ((bump D)^k * ∏ p ∈ E, bump (d p) / bump D)) := by
  have baseline : 1 ≤ bump D := le_add_of_nonneg_right (by positivity)
  have pos : 0 < bump D := zero_lt_one.trans_le baseline
  apply upper_packet_bonus h ha known cap baseline
  · intro p hp
    obtain ⟨hpos,hD⟩ := bounds p hp
    apply (le_div_iff₀ pos).mpr
    rw [one_mul]
    exact add_le_add_right (inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hD)) 1
  · intro p hp he
    rw [show bump D * (bump (d p) / bump D) = bump (d p) by field_simp]
    exact factor_bound (bounds p he).1 (exception p hp he)
  · intro p hp he
    exact factor_bound Dpos (ordinary p hp he)

end Erdos1052RepeatBonus

#print axioms Erdos1052RepeatBonus.product_le_bonus
#print axioms Erdos1052RepeatBonus.upper_packet_bonus
#print axioms Erdos1052RepeatBonus.upper_packet_denominators
