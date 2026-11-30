import FixedCore

/-!
When p ≥ 330 supplies 5 by its square and the other simple primes have low
gain, 401 and 419 must both have exponent two. Missing either loses at least
5.6 parts per million in the parent Euler product. A disjoint obstruction
with 17, 67, 89, 149 and 251 costs at least 3.25 more. The successors of
401² and 419² exhaust the two 41s supplied by the fixed-core theorem.
This excludes 337² as a low-gain supplier, since 41 divides 337²+1.

The base Euler estimate is Fiorenzo Parascandolo’s #91026. The disjoint
17-adic loss is Daniel Zagaynov's proof in #150900.
-/
namespace Erdos1052FortyOne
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



abbrev layer (x : ℕ) : Prop := x ∈ ({17,67,89,149,251} : Finset ℕ)

def layerExp (x : ℕ) : ℕ := if x = 17 then 4 else if x = 67 then 3 else 2

theorem layer_floor {x e : ℕ} (hx : layer x) (he : 2 ≤ e)
    (h3 : ¬ 3 ∣ 1+x^e) (h5 : ¬ 5 ∣ 1+x^e) : layerExp x ≤ e := by
  simp only [layer,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [layerExp] <;>
    (by_contra! hl; interval_cases e <;> norm_num at *)

theorem layer_data {x : ℕ} (hx : layer x) :
    let k := layerExp x
    11 ≤ x ∧ x.Prime ∧ x ≠ 13 ∧ x ∉ ({29,31,41} : Finset ℕ) ∧ 2 ≤ k ∧
      ¬ 3 ∣ 1+x^k ∧ ¬ 5 ∣ 1+x^k ∧ ¬ 7 ∣ 1+x^k ∧
      ¬ 13 ∣ 1+x^k ∧ ¬ 29 ∣ 1+x^k ∧
      (1 + ((x:ℚ)^(k+1))⁻¹)*(1+325/100000000) ≤ 1+((x:ℚ)^k)⁻¹ := by
  simp only [layer,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [layerExp,Finset.mem_insert,Finset.mem_singleton]

theorem missing_layer {n : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n) :
    ∃ x, layer x ∧ n.factorization x ≠ layerExp x := by
  have hm {t : ℕ} (h : 0 < n.factorization t) : t ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  by_contra! hx
  have h17 : n.factorization 17=4 := hx 17 (by decide)
  have h67 : n.factorization 67=3 := hx 67 (by decide)
  have h89 : n.factorization 89=2 := hx 89 (by decide)
  have h149 : n.factorization 149=2 := hx 149 (by decide)
  have h251 : n.factorization 251=2 := hx 251 (by decide)
  have hs : ({67,89,149,251} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hm (by omega),hm (by omega),hm (by omega),hm (by omega)⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hs
  rw [hb] at hd
  rw [Finset.prod_insert (by decide : 67 ∉ ({89,149,251} : Finset ℕ)),
    Finset.prod_insert (by decide : 89 ∉ ({149,251} : Finset ℕ)),
    Finset.prod_pair (by decide : (149:ℕ) ≠ 251),h67,h89,h149,h251] at hd
  have hv : 17^5 ∣ 2*n :=
    (show 17^5 ∣ (1+67^3)*((1+89^2)*((1+149^2)*(1+251^2))) by decide).trans hd
  have hh := (Nat.Prime.pow_dvd_iff_le_factorization (p:=17) (by decide) (by omega : 2*n ≠ 0)).mp hv
  have hz : (2:ℕ).factorization 17=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,hz,h17] at hh
  omega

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

private theorem corrected_bound {n x y : ℕ} (hn : 0 < n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (hf : ∀ m ∈ ({29,31,41}:Finset ℕ), n.factorization m=2)
    (hy : y=401 ∨ y=419) (hyMiss : n.factorization y ≠ 2)
    (hx : layer x) (hmiss : n.factorization x ≠ layerExp x) :
    (∏ p ∈ goodSet n, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) * (1+885/100000000) <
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
    (by norm_num : (0 : ℚ) ≤ 325/100000000) hval (fun hp => by
      obtain ⟨_,_,_,_,he,h3,h5,_⟩ := hg hp
      have := layer_floor hx he h3 h5
      omega)

  have dx : y ≠ x := by
    simp only [layer,Finset.mem_insert,Finset.mem_singleton] at hx
    omega
  have hyOK : allowed y 2 ∧ extra y 2 := by
    rcases hy with rfl | rfl <;> norm_num [allowed,extra]
  have gy : (1+((y:ℚ)^3)⁻¹)*(1+560/100000000) ≤ 1+((y:ℚ)^2)⁻¹ := by
    rcases hy with rfl | rfl <;> norm_num
  have aug := product_correction (insert x g) e (by omega : 1≤y)
    (by norm_num : (0:ℚ)≤560/100000000) gy (fun hi => by
      have q := Finset.mem_insert.mp hi
      obtain ⟨_,_,_,_,he,_,_,_⟩ := hg (q.resolve_left dx)
      simp [e,resetExp,dx]
      omega)
  have hm {q : ℕ} (hq : q ∈ ({29,31,41} : Finset ℕ)) : q ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,hf q hq]
    decide
  have ha0 {q : ℕ} (hq : q ∈ g) : allowed q (n.factorization q) ∧ extra q (n.factorization q) := by
    obtain ⟨hmq,hallow⟩ := hg hq
    refine ⟨hallow,?_,?_⟩
    · intro h31
      apply component_exhausts hn hb (hm (q:=31) (by decide)) hmq h31
        (by decide) (by decide) (hc (p:=13) (by decide)).2
      rw [hf 31 (by decide)]; decide
    · intro h41
      apply component_exhausts hn hb (hm (q:=41) (by decide)) hmq h41
        (by decide) (by decide) (hf 29 (by decide))
      rw [hf 41 (by decide)]; decide
  have insertOK (t : Finset ℕ) (v : ℕ → ℕ) (z k : ℕ)
      (hat : ∀ q ∈ t, allowed q (v q) ∧ extra q (v q))
      (hz : allowed z k ∧ extra z k) (q : ℕ) (hq : q ∈ insert z t) :
      allowed q (resetExp v z k q) ∧ extra q (resetExp v z k q) := by
    by_cases h : q=z
    · subst q; simpa [resetExp] using hz
    · simpa [resetExp,h] using hat q ((Finset.mem_insert.mp hq).resolve_left h)
  have ha1 := insertOK g n.factorization x (layerExp x) (fun _ h => ha0 h)
    ⟨(admitted hx).1,(admitted hx).2.1⟩
  have ha2 := insertOK (insert x g) e y 2 ha1 hyOK
  have bound := remainder_bound (insert y (insert x g)) (resetExp e y 2) true 0
    (Or.inr ⟨rfl,rfl⟩) (fun q hq => by
      obtain ⟨⟨hp,h11,h13,h2,h3,h5,h7⟩,hex⟩ := ha2 q hq
      exact ⟨hp,h11,h13,h2,by omega,h3,h5,h7,fun _ => hex⟩)
  let P : ℚ := ∏ q ∈ g, (1+((q:ℚ)^n.factorization q)⁻¹)
  have hp : 0≤P := Finset.prod_nonneg (fun q _ => by positivity)
  change P*(1+325/100000000) ≤ _ at gain
  change P*(1+885/100000000) < _
  have shift : P*(1+885/100000000) ≤ (P*(1+325/100000000))*(1+560/100000000) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    norm_num
  exact (shift.trans ((mul_le_mul_of_nonneg_right gain (by norm_num)).trans aug)).trans_lt bound
theorem mandatory_suppliers {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 330≤r) (hr5 : 5∣1+r^n.factorization r) :
    ∀ m, (m=401 ∨ m=419) → n.factorization m=2 := by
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
  obtain ⟨x,hx,hmiss⟩ := missing_layer hn hb
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by omega) hr5
  have h := corrected_bound hn hb hcore fixed hm miss hx hmiss
  change P*(1+885/100000000) < _ at h
  have hP : P ≤ ((65/64:ℚ)/(1+((2:ℚ)^20)⁻¹))/(1+885/100000000) :=
    (le_div_iff₀ (by norm_num)).mpr h.le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 108900≤r^n.factorization r := by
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
  have hV : V ≤ (1 + 1 / 108900 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (108900 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 108900) hl) 1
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
        ((1 + 1 / 108900) * (((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹))/(1+885/100000000)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim



set_option maxHeartbeats 600000 in
theorem no_forty_one {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 330≤r) (hr5 : 5∣1+r^n.factorization r) :
    ¬41∣1+r^2 := by
  have f := mandatory_suppliers hn hb hcore h24 low hr er base hr5
  have h401 : n.factorization 401=2 := f 401 (Or.inl rfl)
  have h419 : n.factorization 419=2 := f 419 (Or.inr rfl)
  have h41 := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by omega) hr5 41 (by decide)
  have mem {q : ℕ} (h : n.factorization q ≠ 0) : q ∈ n.primeFactors := by
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
  have r401 : r ≠ 401 := by
    rintro rfl
    rw [er] at hr5
    norm_num at hr5
  have r419 : r ≠ 419 := by
    rintro rfl
    rw [er] at hr5
    norm_num at hr5
  have sub : ({r,401,419} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_of_mem_erase hr,mem (by omega),mem (by omega)⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  have hr' : r ∉ ({401,419} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  rw [hb,Finset.prod_insert hr',Finset.prod_pair (by decide : (401:ℕ)≠419),er,h401,h419] at hd
  intro incomp
  have hh : 41 * 41^2 ∣ (1+r^2)*((1+401^2)*(1+419^2)) :=
    Nat.mul_dvd_mul incomp (by decide : 41^2 ∣ (1+401^2)*(1+419^2))
  have hv : 41^3 ∣ 2*n := by
    rw [show (41:ℕ)^3=41*41^2 by decide]
    exact hh.trans hd
  have high := (Nat.Prime.pow_dvd_iff_le_factorization (p:=41) (by decide) (Nat.mul_ne_zero (by decide : 2 ≠ 0) hn.ne')).mp hv
  have zero : (2:ℕ).factorization 41=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,zero,h41] at high
  omega

theorem exclude_337 {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (base : 330≤r) (hr5 : 5∣1+r^n.factorization r) :
    r≠337 := by
  have hx := no_forty_one hn hb hcore h24 low hr er base hr5
  rintro rfl
  exact hx (by decide)


end Erdos1052FortyOne
#print axioms Erdos1052FortyOne.mandatory_suppliers
#print axioms Erdos1052FortyOne.no_forty_one
#print axioms Erdos1052FortyOne.exclude_337
