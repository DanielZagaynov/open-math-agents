import FortyOne
/-!
The successor of a square supplier of five cannot use the single factor of
13 once the supplier has base at least 32 and the other simple-prime gain
is small. If that successor supplied 13, then 31² could not occur. Restoring
its square term gives a factor of at least 1.001 in the optimistic Euler
product. In the strong sieve the square supplier itself consumes 13. The
weak sieve instead uses a missing term from 29² or 41².
-/
namespace Erdos1052Thirteen
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle
open Erdos1052FortyOne (resetExp product_correction)
private abbrev goodSet (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter
    (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)

private def allowed (p e : ℕ) : Prop :=
  p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e ∧ ¬ 3 ∣ 1 + p^e ∧ ¬ 5 ∣ 1 + p^e ∧ ¬ 7 ∣ 1 + p^e

private def extra (p e : ℕ) : Prop :=
  (p ≠ 31 → ¬ 13 ∣ 1 + p^e) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p^e)

private theorem corrected_bound {n r : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hr : r ∈ n.primeFactors.erase 2) (er : n.factorization r=2) (base : 32≤r)
    (hr5 : 5∣1+r^n.factorization r) (hr13 : 13∣1+r^2) :
    (∏ p ∈ goodSet n, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) * (1 + 1 / 1000) <
      (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  classical
  let g := goodSet n
  let e := resetExp n.factorization 31 2
  have hc {p : ℕ} (hp : p ∈ ({3,5,7,13} : Finset ℕ)) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 :=
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (hcore hp)).1,
      (Finset.mem_filter.mp (hcore hp)).2⟩
  have hg {p : ℕ} (hp : p ∈ g) : p ∈ n.primeFactors ∧ allowed p (n.factorization p) := by
    obtain ⟨hpt,h5⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hp2,hpm⟩ := Finset.mem_erase.mp hm
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hnc (q : ℕ) (hq : q ∈ ({3,5,7,13} : Finset ℕ)) : p ≠ q := by
      intro heq
      exact he (heq ▸ (hc hq).2)
    have h11 : 11 ≤ p := by
      by_contra! hh
      interval_cases p <;> norm_num at *
    have hepos := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
    refine ⟨hpm,hpr,h11,hnc 13 (by decide),by omega,?_,h5,?_⟩
    · exact Partial1052.only_five_contributes_three hn hb (hc (by decide : 3 ∈ _)).2
        (hc (by decide : 5 ∈ _)).2 hpm (by omega)
    · apply component_exhausts hn hb (hc (p:=13) (by decide)).1 hpm (hnc 13 (by decide))
        (by decide) (by decide) (hc (p:=7) (by decide)).2
      rw [(hc (p:=13) (by decide)).2]; decide

  have h13 := (hc (p:=13) (by decide)).2
  have avoid13 {q : ℕ} (hq : q∈n.primeFactors) (hqr : q≠r) : ¬13∣1+q^n.factorization q := by
    apply component_exhausts hn hb (Finset.mem_of_mem_erase hr) hq hqr
      (by decide : Nat.Prime 13) (by decide) h13
    rwa [er,pow_one]
  have miss : n.factorization 31 ≠ 2 := by
    intro h
    have hp : 31 ∈ n.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,h]; decide
    have ha := avoid13 hp (by omega : 31≠r)
    rw [h] at ha
    exact ha (by decide)
  have gain := product_correction g n.factorization (by decide : 1≤31)
    (by norm_num : (0:ℚ)≤1/1000)
    (by norm_num : (1+((31:ℚ)^(2+1))⁻¹)*(1+1/1000)≤1+((31:ℚ)^2)⁻¹)
    (fun hp => by have := (hg hp).2.2.2.2.1; omega)
  apply lt_of_le_of_lt gain
  change (∏ q∈insert 31 g, (1+((q:ℚ)^e q)⁻¹)) < _
  have ok31 : allowed 31 2 ∧ extra 31 2 := by norm_num [allowed,extra]
  have ha {q : ℕ} (hq : q∈insert 31 g) : allowed q (e q) := by
    by_cases h : q=31
    · subst q; simpa only [e,resetExp,if_true] using ok31.1
    · simpa [e,resetExp,h] using (hg ((Finset.mem_insert.mp hq).resolve_left h)).2
  by_cases hf : ∀ m∈({29,41}:Finset ℕ), n.factorization m=2
  · have mem41 : 41 ∈ n.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,hf 41 (by decide)]; decide
    apply remainder_bound _ e true 0 (Or.inr ⟨rfl,rfl⟩)
    intro q hq
    obtain ⟨hp,h11,hn13,hk,s3,s5,s7⟩ := ha hq
    refine ⟨hp,h11,hn13,hk,by omega,s3,s5,s7,fun _ => ?_⟩
    by_cases h31 : q=31
    · subst q; simpa only [e,resetExp,if_true,extra] using ok31.2
    obtain ⟨hqm,_,_,_,_,_,q5,_⟩ := hg ((Finset.mem_insert.mp hq).resolve_left h31)
    simp only [e,resetExp,if_neg h31]
    have hqr : q≠r := by rintro rfl; exact q5 hr5
    refine ⟨fun _ => avoid13 hqm hqr,?_⟩
    intro h41
    apply component_exhausts hn hb mem41 hqm h41 (by decide) (by decide) (hf 29 (by decide))
    rw [hf 41 (by decide)]; decide
  · push Not at hf
    obtain ⟨m,hm,hm2⟩ := hf
    have h31 : m≠31 := by simp only [Finset.mem_insert,Finset.mem_singleton] at hm; omega
    have hm' : m∈({29,31,41}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at *; tauto
    apply remainder_bound _ e false m (Or.inl ⟨rfl,hm'⟩)
    intro q hq
    obtain ⟨hp,h11,hn13,hk,s3,s5,s7⟩ := ha hq
    refine ⟨hp,h11,hn13,hk,?_,s3,s5,s7,by simp⟩
    rintro rfl
    simpa [e,resetExp,h31] using hm2
theorem no_thirteen_after_31 {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 32≤r) (hr5 : 5∣1+r^n.factorization r) :
    ¬13∣1+r^2 := by
  classical
  let s := n.primeFactors.erase 2
  let simple := s.filter (fun p => n.factorization p = 1)
  let core : Finset ℕ := {3,5,7,13}
  let f := fun p : ℕ => 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let good := t.filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)
  let bad := t.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)
  let P := ∏ p ∈ good, f p
  let V := ∏ p ∈ bad, f p
  let E := ∏ p ∈ simple \ core, (1 + (p : ℚ)⁻¹)
  intro hr13
  have h := corrected_bound hn hb hcore hr er base hr5 hr13
  change P*(1+1/1000) < _ at h
  have hP : P ≤ ((65/64:ℚ)/(1+((2:ℚ)^20)⁻¹))/(1+1/1000) :=
    (le_div_iff₀ (by norm_num)).mpr h.le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 1024≤r^n.factorization r := by
    rw [er]
    exact Nat.pow_le_pow_left base 2
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun p _ => by dsimp [f]; positivity)
  have hE0 : 0 ≤ E := Finset.prod_nonneg (fun p _ => by positivity)
  have h5simple : 5 ∈ simple := hcore (by decide)
  have hfive := (Finset.mem_filter.mp h5simple).2
  have hrb : r ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,by omega⟩,hr5⟩
  have hsbad : bad = {r} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hrb, ?_⟩
    intro q hq
    by_contra hqr
    obtain ⟨hqt,hq5⟩ := Finset.mem_filter.mp hq
    have hqm := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqt).1
    exact component_exhausts hn hb (Finset.mem_of_mem_erase hr) hqm hqr (by decide : Nat.Prime 5)
      (by decide) hfive (by simpa only [pow_one] using hr5) hq5
  have hV : V ≤ (1 + 1 / 1024 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (1024 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 1024) hl) 1
  have hpow : (2 : ℚ) ^ 24 ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) h24
  have h2 := inv_anti₀ (by norm_num : (0 : ℚ) < 2 ^ 24) hpow
  have hsplit := Finset.prod_filter_mul_prod_filter_not t
    (fun p => 5 ∣ 1 + p ^ n.factorization p) f
  change V * P = ∏ p ∈ t, f p at hsplit
  have hsimple : ∏ p ∈ simple, f p = (∏ p ∈ simple, (1 + (p : ℚ)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp only [f, (Finset.mem_filter.mp hp).2, pow_one]
  have hc : (∏ p ∈ core, (1 + (p : ℚ)⁻¹)) = 128 / 65 := by
    norm_num [core, Finset.prod_insert]
  have hsc : core ⊆ simple := hcore
  have hd := Finset.prod_sdiff (f := fun p : ℕ => 1 + (p : ℚ)⁻¹) hsc
  change E * _ = _ at hd
  rw [hc] at hd
  have hs := Finset.prod_filter_mul_prod_filter_not s (fun p => n.factorization p = 1) f
  change (∏ p ∈ simple, f p) * (∏ p ∈ t, f p) = ∏ p ∈ s, f p at hs
  rw [← hsplit] at hs
  rw [hsimple, ← hd] at hs
  have hbal := UnitaryPerfect1052.normalized_odd_balance hn (by omega) hb
  change (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (∏ p ∈ s, f p) = 2 at hbal
  rw [← hs] at hbal
  have hE' : E ≤ 1 + 1 / 2000000 := low
  have hlim : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (E * (128 / 65) * (V * P)) ≤
      (1 + ((2 : ℚ) ^ 24)⁻¹) * ((1 + 1 / 2000000) * (128 / 65) *
        ((1 + 1 / 1024) * (((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹))/(1+1/1000)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim




theorem exclude_small_13 {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 32≤r) (hr5 : 5∣1+r^n.factorization r) :
    r≠47 ∧ r≠73 ∧ r≠83 := by
  have h := no_thirteen_after_31 hn hb hcore h24 low hr er base hr5
  refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> exact h (by decide)

end Erdos1052Thirteen
#print axioms Erdos1052Thirteen.no_thirteen_after_31
#print axioms Erdos1052Thirteen.exclude_small_13
