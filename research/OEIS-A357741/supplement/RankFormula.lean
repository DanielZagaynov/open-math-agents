import OMAStatements.S_oeis_a357741

namespace OMA.S_oeis_a357741

/-- With the factors sorted, the first factor is the least prime divisor. -/
private theorem first_le_of_prime_dvd_product {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≤ q)
    (h : r ∣ p * q) : p ≤ r := by
  rcases hr.dvd_mul.mp h with h | h
  · rcases (Nat.dvd_prime hp).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega
  · rcases (Nat.dvd_prime hq).mp h with e | e
    · exact (hr.ne_one e).elim
    · omega

/-- Count each semiprime at most `x` once, using its ordered pair of prime factors. -/
theorem semiprimeIndex_eq_prime_pair_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((Finset.Icc p (x / p)).filter Nat.Prime).card := by
  classical
  let P := (Finset.Icc 2 x.sqrt).filter Nat.Prime
  let Q := fun p => (Finset.Icc p (x / p)).filter Nat.Prime
  let pairs : Finset (Σ _ : ℕ, ℕ) := P.sigma Q
  let value : (Σ _ : ℕ, ℕ) → ℕ := fun t => t.1 * t.2
  have mem_pairs (p q : ℕ) : (⟨p, q⟩ : Σ _ : ℕ, ℕ) ∈ pairs ↔
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ p * q ≤ x := by
    simp only [pairs, P, Q, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hp⟩, ⟨⟨hpq, hqmax⟩, hq⟩⟩
      exact ⟨hp, hq, hpq, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hqmax⟩
    · rintro ⟨hp, hq, hpq, hmax⟩
      exact ⟨⟨⟨hp.two_le, Nat.le_sqrt.mpr ((Nat.mul_le_mul_left p hpq).trans hmax)⟩, hp⟩,
        ⟨⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hmax)⟩, hq⟩⟩
  have image_eq : {n : ℕ | n ≤ x ∧ IsSemiprime n} = ↑(pairs.image value) := by
    ext n
    change (n ≤ x ∧ IsSemiprime n) ↔ n ∈ pairs.image value
    constructor
    · rintro ⟨hn, p, q, hp, hq, rfl⟩
      rcases le_total p q with h | h
      · exact Finset.mem_image.mpr ⟨⟨p,q⟩, (mem_pairs p q).mpr ⟨hp,hq,h,hn⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨q,p⟩,
          (mem_pairs q p).mpr ⟨hq,hp,h,by simpa [mul_comm] using hn⟩, Nat.mul_comm q p⟩
    · intro hn
      obtain ⟨⟨p,q⟩, hmem, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hp,hq,_,hmax⟩ := (mem_pairs p q).mp hmem
      exact ⟨hmax,p,q,hp,hq,rfl⟩
  have inj : Set.InjOn value ↑pairs := by
    rintro ⟨p,q⟩ hx ⟨r,s⟩ hy heq
    obtain ⟨hp,hq,hpq,_⟩ := (mem_pairs p q).mp hx
    obtain ⟨hr,hs,hrs,_⟩ := (mem_pairs r s).mp hy
    change p * q = r * s at heq
    have hpr : p = r := le_antisymm
      (first_le_of_prime_dvd_product hp hq hr hpq (heq ▸ dvd_mul_right r s))
      (first_le_of_prime_dvd_product hr hs hp hrs (heq ▸ dvd_mul_right p q))
    subst r
    obtain rfl := Nat.mul_left_cancel hp.pos heq
    rfl
  rw [semiprimeIndex, image_eq, Set.ncard_coe_finset, Finset.card_image_iff.mpr inj]
  exact Finset.card_sigma P Q

/-- The exact prime-counting form of the semiprime rank, valid also at small arguments. -/
theorem semiprimeIndex_eq_primeCounting_sum (x : ℕ) :
    semiprimeIndex x =
      ∑ p ∈ (Finset.Icc 2 x.sqrt).filter Nat.Prime,
        ((x / p).primeCounting - (p - 1).primeCounting) := by
  rw [semiprimeIndex_eq_prime_pair_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  have hbound : p ≤ x / p := (Nat.le_div_iff_mul_le hprime.pos).mpr
    (Nat.le_sqrt.mp (Finset.mem_Icc.mp hpI).2)
  let A := (Finset.range (x / p + 1)).filter Nat.Prime
  let B := (Finset.range p).filter Nat.Prime
  have hBA : B ⊆ A := by
    intro q hq
    simp only [A, B, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  have heq : (Finset.Icc p (x / p)).filter Nat.Prime = A \ B := by
    ext q
    by_cases hq : q.Prime <;> simp [A, B, hq]
    omega
  rw [heq, Finset.card_sdiff_of_subset hBA, Nat.primeCounting_sub_one]
  simp only [A, B, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

end OMA.S_oeis_a357741
