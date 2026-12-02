import EightSupport
import RepeatBonus
import RepeatCertificateSupport

/-! The negative child of the first split in the repeat-cap certificate for 17.
Both possibilities for the exponent of 29 are impossible at a cap of eleven. -/
namespace Erdos1052SeventeenNo19
open Erdos1052Seven

private def mand (sq : Bool) : Finset ℕ :=
  if sq then {11,17,29,61,421} else {11,17,29,61}

private def exc (sq : Bool) : Finset ℕ :=
  if sq then {19,31,59,71,79,89} else {19,31,41,59,71,79,89}

private def denominator (p : ℕ) := if p=19 then p^3 else p^2

private def mandatoryDegree (sq : Bool) (p : ℕ) : ℕ :=
  if sq=false ∧ p=29 then 3 else 2

private theorem no41 {n : ℕ} (h : Context n)
    (e17 : n.factorization 17=2) (e29 : n.factorization 29=2) :
    n.factorization 41≠2 := by
  apply Erdos1052RepeatCertificate.exclude_power h (q:=29) (a:=2) (b:=2) (D:={17})
    (k:=fun _ => 2) (v:=fun _ => 1) (by decide) (by decide) e29 (by decide)
  · simpa using e17
  · decide
  · decide
  · decide
  · decide

/-- The reflected table checks only primes below the square threshold. -/
private theorem ordinary_table :
    ∀ sq : Bool, ∀p∈Finset.range 101, p.Prime → p≠2 → p∉core → p∉mand sq → p∉exc sq →
      (5 ∣ 1+p^2 ∨ (p=41 ∧ sq=true)) ∧ 101^2≤p^3 := by decide +kernel

private theorem leaf_bound :
    ∀ sq : Bool, limit * ((∏ p∈mand sq, bump (p^mandatoryDegree sq p)) *
      ((bump (101^2))^(11-(mand sq).card) *
        ∏ p∈exc sq, bump (denominator p)/bump (101^2))) < 2 := by decide +kernel

private theorem leaf {n : ℕ} (ctx : Context n) (cap : (repeats n).card ≤ 11)
    (r17 : 17∈odds n) (e17 : n.factorization 17=2) (e19 : n.factorization 19≠2)
    (sq : Bool) (sub : mand sq ⊆ repeats n)
    (ne29 : sq=false → n.factorization 29≠2) (ne41 : sq=true → n.factorization 41≠2) : False := by
  have prime {p : ℕ} (hp : p∈repeats n) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have degree {p : ℕ} (hp : p∈repeats n) : 2≤n.factorization p := (Finset.mem_filter.mp hp).2
  have known : (∏ p∈mand sq, factor n p) ≤ ∏ p∈mand sq, bump (p^mandatoryDegree sq p) := by
    apply Finset.prod_le_prod (fun p _ => by dsimp [factor]; positivity)
    intro p hp
    apply degree_bound (prime (sub hp)).pos (le_refl p)
    unfold mandatoryDegree
    split_ifs with separate
    · obtain ⟨hs,rfl⟩ := separate
      have := degree (sub hp)
      have := ne29 hs
      omega
    · exact degree (sub hp)
  have slots : (repeats n \ mand sq).card ≤ 11-(mand sq).card := by
    rw [Finset.card_sdiff_of_subset sub]; omega
  apply (leaf_bound sq).not_ge
  apply Erdos1052RepeatBonus.upper_packet_denominators ctx sub (by decide : 0<101^2) known slots
  · cases sq <;> decide +kernel
  · intro p hp _
    have m := (Finset.mem_sdiff.mp hp).1
    have exp := degree m
    unfold denominator
    split_ifs with eq
    · subst p
      exact Nat.pow_le_pow_right (prime m).pos (by omega)
    · exact Nat.pow_le_pow_right (prime m).pos exp
  · intro p hp ex
    obtain ⟨m,missing⟩ := Finset.mem_sdiff.mp hp
    have pr := prime m
    have exponent := degree m
    by_cases large : 101≤p
    · exact (Nat.pow_le_pow_left large 2).trans (Nat.pow_le_pow_right pr.pos exponent)
    have ncore : p∉core := fun hc => by
      have := (Finset.mem_filter.mp (ctx.simple_core hc)).2
      omega
    obtain ⟨excluded,power⟩ := ordinary_table sq p (Finset.mem_range.mpr (by omega))
      pr (Finset.mem_erase.mp (Finset.mem_filter.mp m).1).1 ncore missing ex
    have not17 : p≠17 := by
      rintro rfl
      exact missing (by cases sq <;> decide)
    have ne : n.factorization p≠2 := by
      rcases excluded with h5 | ⟨rfl,yes⟩
      · exact Erdos1052Eight.exclude_second_square ctx r17 e17 pr not17 (by decide) h5
      · exact ne41 yes
    exact power.trans (Nat.pow_le_pow_right pr.pos (by omega))

/-- In the branch where 17² supplies 5, a cap of eleven repeated odd primes
forces 19 to have exponent two. -/
theorem nineteen_forced {n : ℕ} (ctx : Context n) (cap : (repeats n).card≤11)
    (r17 : 17∈odds n) (e17 : n.factorization 17=2) : n.factorization 19=2 := by
  by_contra e19
  have forced := Erdos1052SmallCore.mandatory_small ctx.pos ctx.balance ctx.simple_core ctx.binary
    ctx.low r17 e17 (by rw [e17]; decide)
  have e11 : n.factorization 11=2 := forced 11 (Or.inl rfl) (by decide)
  have square {p : ℕ} (pr : p.Prime) (odd : p ≠ 2) (e : n.factorization p=2) :
      p∈repeats n := mem_repeat_of_exp pr odd e.ge
  have successor {r q : ℕ} (m : r∈repeats n) (e : n.factorization r=2)
      (pr : q.Prime) (odd : q≠2) (div : q∣1+r^2) (out : q∉core) (small : q<2000000) :
      q∈repeats n := by
    have qm := Erdos1052SevenSupport.square_successor ctx.balance (Finset.mem_filter.mp m).1 e pr odd div
    exact Finset.mem_filter.mpr ⟨qm, Erdos1052SevenSupport.extra_repeat qm out small ctx.low⟩
  have m11 := square (by decide : Nat.Prime 11) (by decide) e11
  have m17 := square (by decide : Nat.Prime 17) (by decide) e17
  have m29 := successor m17 e17 (by decide : Nat.Prime 29) (by decide) (by decide) (by decide) (by decide)
  have m61 := successor m11 e11 (by decide : Nat.Prime 61) (by decide) (by decide) (by decide) (by decide)
  by_cases e29 : n.factorization 29=2
  · have m421 := successor m29 e29 (by norm_num1 : Nat.Prime 421) (by decide) (by decide) (by decide) (by decide)
    apply leaf ctx cap r17 e17 e19 true _ (by simp) (fun _ => no41 ctx e17 e29)
    simpa only [mand, if_true, Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro m11 ⟨m17,m29,m61,m421⟩
  · apply leaf ctx cap r17 e17 e19 false _ (fun _ => e29) (by simp)
    simpa only [mand, Bool.false_eq_true, if_false, Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro m11 ⟨m17,m29,m61⟩

end Erdos1052SeventeenNo19
#print axioms Erdos1052SeventeenNo19.nineteen_forced
