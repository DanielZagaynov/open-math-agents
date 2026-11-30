import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

/-!
# The 17-adic obstruction for square suppliers of 5

We specialize the finite Euler product estimate proved by Fiorenzo Parascandolo
in upstream reduction #91026. The replacement of a missing prime power in the
product follows the argument in reduction submission #150900. The loss from
omitting any of the four powers below is at least a factor of 1 + 8/709929.
-/

namespace Erdos1052Seventeen
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle

def resetExp (e : ℕ → ℕ) (x k p : ℕ) := if p = x then k else e p

theorem product_correction (t : Finset ℕ) (e : ℕ → ℕ) {x k : ℕ} {c : ℚ}
    (hx1 : 1 ≤ x) (hc : 0 ≤ c)
    (hn : (1 + ((x:ℚ)^(k+1))⁻¹)*(1+c) ≤ 1+((x:ℚ)^k)⁻¹)
    (hmiss : x ∈ t → k+1 ≤ e x) :
    (∏ p ∈ t, (1 + ((p : ℚ) ^ e p)⁻¹)) * (1 + c) ≤
      ∏ p ∈ insert x t, (1 + ((p : ℚ) ^ resetExp e x k p)⁻¹) := by
  classical
  have hrest :
      (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ resetExp e x k p)⁻¹)) =
      (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ e p)⁻¹)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [resetExp,(Finset.mem_erase.mp hp).1]
  rw [show insert x t = insert x (t.erase x) by ext; simp; tauto,
    Finset.prod_insert (Finset.notMem_erase _ _),hrest]
  simp only [resetExp]
  by_cases hxt : x ∈ t
  · rw [← Finset.mul_prod_erase t (fun p : ℕ => 1 + ((p : ℚ) ^ e p)⁻¹) hxt]
    have hq : (1:ℚ) ≤ x := by exact_mod_cast hx1
    have hle : 1 + ((x : ℚ) ^ e x)⁻¹ ≤ 1 + ((x : ℚ) ^ (k+1))⁻¹ :=
      add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq (hmiss hxt))) 1
    calc
      _ = ((1 + ((x:ℚ) ^ e x)⁻¹) * (1 + c)) *
          (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ e p)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle (by linarith)).trans hn)
        (Finset.prod_nonneg (fun _ _ => by positivity))
  · rw [Finset.erase_eq_of_notMem hxt, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (by linarith : (0:ℚ) ≤ 1 + c)
        (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1 + ((x:ℚ)^(k+1))⁻¹)).trans hn)
      (Finset.prod_nonneg (fun _ _ => by positivity))

abbrev layer (x : ℕ) : Prop := x ∈ ({17,89,149,251} : Finset ℕ)

def layerExp (x : ℕ) : ℕ := if x = 17 then 4 else 2

theorem layer_floor {x e : ℕ} (hx : layer x) (he : 2 ≤ e)
    (h3 : ¬ 3 ∣ 1+x^e) (h5 : ¬ 5 ∣ 1+x^e) : layerExp x ≤ e := by
  simp only [layer,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> norm_num [layerExp] <;>
    (by_contra! hl; interval_cases e <;> norm_num at *)

theorem layer_data {x : ℕ} (hx : layer x) :
    let k := layerExp x
    11 ≤ x ∧ x.Prime ∧ x ≠ 13 ∧ x ∉ ({29,31,41} : Finset ℕ) ∧ 2 ≤ k ∧
      ¬ 3 ∣ 1+x^k ∧ ¬ 5 ∣ 1+x^k ∧ ¬ 7 ∣ 1+x^k ∧
      ¬ 13 ∣ 1+x^k ∧ ¬ 29 ∣ 1+x^k ∧
      (1 + ((x:ℚ)^(k+1))⁻¹)*(1+8/709929) ≤ 1+((x:ℚ)^k)⁻¹ := by
  simp only [layer,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    norm_num [layerExp,Finset.mem_insert,Finset.mem_singleton]

private abbrev goodSet (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter
    (fun p => ¬ 5 ∣ 1 + p ^ n.factorization p)

private def allowed (p e : ℕ) : Prop :=
  p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ 2 ≤ e ∧ ¬ 3 ∣ 1 + p^e ∧ ¬ 5 ∣ 1 + p^e ∧ ¬ 7 ∣ 1 + p^e

private def extra (p e : ℕ) : Prop :=
  (p ≠ 31 → ¬ 13 ∣ 1 + p^e) ∧ (p ≠ 41 → ¬ 29 ∣ 1 + p^e)

private theorem admitted {x : ℕ} (hx : layer x) :
    allowed x (layerExp x) ∧ extra x (layerExp x) ∧ x ∉ ({29,31,41} : Finset ℕ) := by
  obtain ⟨hx11,hpr,h13,hnm,hk,h3,h5,h7,h13',h29',_⟩ := layer_data hx
  exact ⟨⟨hpr,hx11,h13,hk,h3,h5,h7⟩,⟨fun _ => h13', fun _ => h29'⟩,hnm⟩

private theorem corrected_bound {n x : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hx : layer x) (hmiss : n.factorization x ≠ layerExp x) :
    (∏ p ∈ goodSet n, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) * (1 + 8 / 709929) <
      (65 / 64 : ℚ) / (1 + ((2 : ℚ) ^ 20)⁻¹) := by
  classical
  let g := goodSet n
  let e := resetExp n.factorization x (layerExp x)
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
  obtain ⟨hx11,_,_,_,_,_,_,_,_,_,hval⟩ := layer_data hx
  have gain := product_correction g n.factorization (by omega : 1 ≤ x)
    (by norm_num : (0 : ℚ) ≤ 8/709929) hval (fun hp => by
      obtain ⟨_,_,_,_,he,h3,h5,_⟩ := hg hp
      have := layer_floor hx he h3 h5
      omega)
  apply lt_of_le_of_lt gain
  change (∏ p ∈ insert x g, (1 + ((p:ℚ)^e p)⁻¹)) < _
  have ha {p : ℕ} (hp : p ∈ insert x g) : allowed p (e p) := by
    by_cases h : p = x
    · subst p; simpa only [e,resetExp,if_true] using (admitted hx).1
    · simpa only [e,resetExp,if_neg h] using (hg ((Finset.mem_insert.mp hp).resolve_left h)).2
  by_cases hf : ∀ m ∈ ({29,31,41} : Finset ℕ), n.factorization m = 2
  · have hm {q : ℕ} (hq : q ∈ ({29,31,41} : Finset ℕ)) : q ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,hf q hq]
      decide
    apply remainder_bound _ e true 0 (Or.inr ⟨rfl,rfl⟩)
    intro p hp
    obtain ⟨hpr,h11,h13,he,h3,h5,h7⟩ := ha hp
    refine ⟨hpr,h11,h13,he,by omega,h3,h5,h7,fun _ => ?_⟩
    by_cases h : p = x
    · subst p; simpa only [e,resetExp,if_true,extra] using (show extra x (layerExp x) from (admitted hx).2.1)
    obtain ⟨hpm,_⟩ := hg ((Finset.mem_insert.mp hp).resolve_left h)
    simp only [e,resetExp,if_neg h]
    constructor
    · intro hp31
      apply component_exhausts hn hb (hm (q:=31) (by decide)) hpm hp31
        (by decide) (by decide) (hc (p:=13) (by decide)).2
      rw [hf 31 (by decide)]; decide
    · intro hp41
      apply component_exhausts hn hb (hm (q:=41) (by decide)) hpm hp41
        (by decide) (by decide) (hf 29 (by decide))
      rw [hf 41 (by decide)]; decide
  · push Not at hf
    obtain ⟨m,hm,hf⟩ := hf
    have hmx : m ≠ x := fun h => (admitted hx).2.2 (h ▸ hm)
    apply remainder_bound _ e false m (Or.inl ⟨rfl,hm⟩)
    intro p hp
    obtain ⟨hpr,h11,h13,he,h3,h5,h7⟩ := ha hp
    refine ⟨hpr,h11,h13,he,?_,h3,h5,h7,by simp⟩
    rintro rfl
    simpa [e,resetExp,hmx] using hf

theorem mandatory_four {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 293≤r) (hr5 : 5∣1+r^n.factorization r) :
    ∀ x, layer x → n.factorization x = layerExp x := by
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
  intro x hx
  by_contra miss
  have fail := corrected_bound hn hb hcore hx miss
  change P * (1 + 8/709929) < _ at fail
  have hP : P ≤ ((65/64:ℚ)/(1+((2:ℚ)^20)⁻¹))/(1+8/709929) :=
    (le_div_iff₀ (by norm_num)).mpr fail.le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 85849≤r^n.factorization r := by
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
  have hV : V ≤ (1 + 1 / 85849 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (85849 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 85849) hl) 1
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
        ((1 + 1 / 85849) * (((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹))/(1+8/709929)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim

set_option maxHeartbeats 800000 in
theorem no_seventeen {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 293≤r) (hr5 : 5∣1+r^n.factorization r) :
    ¬17∣1+r^2 := by
  intro hd
  have forced := mandatory_four hn hb hcore h24 low hr er base hr5
  have h17 : n.factorization 17 = 4 := forced 17 (by decide)
  have h89 : n.factorization 89 = 2 := forced 89 (by decide)
  have h149 : n.factorization 149 = 2 := forced 149 (by decide)
  have h251 : n.factorization 251 = 2 := forced 251 (by decide)
  have hm {p : ℕ} (h : 0 < n.factorization p) : p ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  have subset : ({r,89,149,251} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_of_mem_erase hr, hm (by omega), hm (by omega), hm (by omega)⟩
  have distinct : r ∉ ({89,149,251} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) subset
  rw [hb, Finset.prod_insert distinct,
    Finset.prod_insert (by decide : 89 ∉ ({149,251} : Finset ℕ)),
    Finset.prod_pair (by decide : (149 : ℕ) ≠ 251), er, h89, h149, h251] at prod
  have supply : 17^4 ∣ (1+89^2)*((1+149^2)*(1+251^2)) := by decide
  have supplies := Nat.mul_dvd_mul hd supply
  have high : 17^5 ∣ 2*n := by
    rw [show (17:ℕ)^5 = 17*17^4 by decide]
    exact supplies.trans prod
  have hh := (Nat.Prime.pow_dvd_iff_le_factorization (p:=17) (by decide)
    (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn.ne')).mp high
  have hz : (2:ℕ).factorization 17=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply, hz, h17] at hh
  omega

theorem exclude_three {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 293≤r) (hr5 : 5∣1+r^n.factorization r) :
    r≠353 ∧ r≠463 ∧ r≠523 := by
  have no17 := no_seventeen hn hb hcore h24 low hr er base hr5
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> exact no17 (by decide)

end Erdos1052Seventeen

#print axioms Erdos1052Seventeen.mandatory_four
#print axioms Erdos1052Seventeen.no_seventeen
#print axioms Erdos1052Seventeen.exclude_three
