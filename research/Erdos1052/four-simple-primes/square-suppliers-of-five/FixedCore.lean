import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

/-!
# Larger square sources of 5 in the low-gain case

This specializes Fiorenzo Parascandolo's estimate in FourCycle.remainder_bound_sharp
from upstream reduction #91026.
If a square with prime base at least 97 supplies five, the weak estimate
forces 29, 31 and 41 all to have exponent two. Then 13 cannot divide the
supplier's successor, since 31² already supplies 13 and its exponent is one.
-/
namespace Erdos1052FixedCore
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle

private theorem missing_bound {n m : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hm : m∈({29,31,41} : Finset ℕ)) (miss : n.factorization m≠2) :
    (∏ p ∈ (((n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p=1)).filter
      (fun p=>¬5∣1+p^n.factorization p)), (1+((p:ℚ)^n.factorization p)⁻¹)) <
      (65/64:ℚ)/(1+((2:ℚ)^13)⁻¹) := by
  classical
  let s := n.primeFactors.erase 2
  let t := s.filter (fun p => ¬ n.factorization p = 1)
  let good := t.filter (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)
  let core : Finset ℕ := {3,5,7,13}
  have hsimple {p : ℕ} (hp : p ∈ core) : p ∈ s ∧ n.factorization p = 1 := by
    change p ∈ ({3,5,7,13} : Finset ℕ) at hp
    exact Finset.mem_filter.mp (hcore hp)
  have hmem {p : ℕ} (he : n.factorization p ≠ 0) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff]
  have h5 := hsimple (p := 5) (by decide)
  have h7 := hsimple (p := 7) (by decide)
  have h13 := hsimple (p := 13) (by decide)
  have hexh {p : ℕ} (hp : p ∈ good) :
      p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ n.factorization p ∧
        (¬3 ∣ 1 + p ^ n.factorization p) ∧ (¬5 ∣ 1 + p ^ n.factorization p) ∧
        (¬7 ∣ 1 + p ^ n.factorization p) := by
    obtain ⟨hpt,hn5⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hne⟩ := Finset.mem_filter.mp hpt
    obtain ⟨hne2, hpm⟩ := Finset.mem_erase.mp hps
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hnc : p ∉ core := fun hc => hne (hsimple hc).2
    have h11 : 11 ≤ p := by
      by_contra! hlt
      interval_cases p <;> norm_num [core] at *
    have he := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hpm)
    refine ⟨hpr, h11, fun h => hnc (by simp [h,core]), by omega, ?_, ?_, ?_⟩
    · exact Partial1052.only_five_contributes_three hn hb (hsimple (p := 3) (by decide)).2
        h5.2 hpm (by omega)
    · exact hn5
    · exact component_exhausts hn hb (Finset.mem_of_mem_erase h13.1) hpm
        (fun h => hnc (by simp [h,core])) (by decide) (by decide) h7.2
        (by rw [h13.2]; decide)
  apply remainder_bound_sharp good n.factorization false m (Or.inl ⟨rfl,hm⟩)
  intro p hp
  obtain ⟨hpr,h11,h13',he,h3',h5',h7'⟩ := hexh hp
  exact ⟨hpr,h11,h13',he,fun h => h ▸ miss,h3',h5',h7',by simp⟩

theorem mandatory_three {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 97≤r) (hr5 : 5∣1+r^n.factorization r) :
    ∀ m∈({29,31,41}:Finset ℕ), n.factorization m=2 := by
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
  intro m hm
  by_contra miss
  have hP : P ≤ (65/64:ℚ)/(1+((2:ℚ)^13)⁻¹) := (missing_bound hn hb hcore hm miss).le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 9409≤r^n.factorization r := by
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
  have hV : V ≤ (1 + 1 / 9409 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (9409 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 9409) hl) 1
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
        ((1 + 1 / 9409) * ((65 / 64) / (1 + ((2 : ℚ) ^ 13)⁻¹)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim



theorem no_thirteen {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 97≤r) (hr5 : 5∣1+r^n.factorization r) :
    ¬13∣1+r^2 := by
  have e := mandatory_three hn hb hcore h24 low hr er base hr5 31 (by decide)
  have mem : 31∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e]; decide
  have e13 := (Finset.mem_filter.mp (hcore (by decide : 13∈({3,5,7,13}:Finset ℕ)))).2
  have ex := component_exhausts hn hb mem (Finset.mem_of_mem_erase hr) (by omega : r≠31)
    (by decide : Nat.Prime 13) (by decide) e13 (by rw [e]; decide)
  rwa [er] at ex
theorem no_twenty_nine {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 97≤r) (hr5 : 5∣1+r^n.factorization r) :
    ¬29∣1+r^2 := by
  have forced := mandatory_three hn hb hcore h24 low hr er base hr5
  have e := forced 41 (by decide)
  have mem : 41∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,e]; decide
  have ex := component_exhausts hn hb mem (Finset.mem_of_mem_erase hr) (by omega : r≠41)
    (by decide : Nat.Prime 29) (by decide) (forced 29 (by decide)) (by rw [e]; decide)
  rwa [er] at ex

theorem exclude_two {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 97≤r) (hr5 : 5∣1+r^n.factorization r) :
    r≠317 ∧ r≠463 := by
  have h := no_thirteen hn hb hcore h24 low hr er base hr5
  constructor <;> rintro rfl <;> exact h (by decide)

end Erdos1052FixedCore
#print axioms Erdos1052FixedCore.mandatory_three
#print axioms Erdos1052FixedCore.no_thirteen
#print axioms Erdos1052FixedCore.no_twenty_nine
#print axioms Erdos1052FixedCore.exclude_two
