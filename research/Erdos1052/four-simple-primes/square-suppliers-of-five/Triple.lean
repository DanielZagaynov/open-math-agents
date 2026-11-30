import FortyOne

/-!
Three disjoint missing prime powers constrain a low-gain square supplier of
5. The three valuation obstructions concern 17, 61 and 37, respectively.
The parent Euler envelope is Fiorenzo Parascandolo’s reduction #91026. The
finite 38-element supplier list is Daniel Zagaynov’s reduction #150900.
-/
namespace Erdos1052Triple

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle
open Erdos1052FortyOne (product_correction resetExp)

private def eligible (p e : ℕ) : Prop := p.Prime ∧ 11≤p ∧ p≠13 ∧ 2≤e ∧
  ¬3∣1+p^e ∧ ¬5∣1+p^e ∧ ¬7∣1+p^e ∧ (p≠31 → ¬13∣1+p^e) ∧ (p≠41 → ¬29∣1+p^e)

private structure Model where
  t : Finset ℕ
  e : ℕ → ℕ
  valid : ∀ p∈t, eligible p (e p)

private def mass (M : Model) : ℚ := ∏ q∈M.t, (1+((q:ℚ)^M.e q)⁻¹)

private structure Upgrade where
  q : ℕ
  k : ℕ
  c : ℚ
  ok : eligible q k
  floor : ∀ j, eligible q j → k≤j
  cost : 0≤c
  cap : (1+((q:ℚ)^(k+1))⁻¹)*(1+c) ≤ 1+((q:ℚ)^k)⁻¹

private def Model.up (M : Model) (u : Upgrade) : Model where
  t := insert u.q M.t
  e := resetExp M.e u.q u.k
  valid := by
    intro p hp
    by_cases h : p=u.q
    · subst p; simpa [resetExp] using u.ok
    · simpa [resetExp,h] using M.valid p ((Finset.mem_insert.mp hp).resolve_left h)

private theorem improve (M : Model) (u : Upgrade) (h : M.e u.q≠u.k) :
    mass M * (1+u.c) ≤ mass (M.up u) := by
  apply product_correction M.t M.e (by have := u.ok.2.1; omega) u.cost u.cap
  intro hq
  have := u.floor (M.e u.q) (M.valid u.q hq)
  omega

private theorem envelope (M : Model) :
    mass M < (65/64:ℚ)/(1+((2:ℚ)^20)⁻¹) := by
  apply remainder_bound M.t M.e true 0 (Or.inr ⟨rfl,rfl⟩)
  intro q hq
  obtain ⟨hp,h11,h13,hk,s3,s5,s7,s13,s29⟩ := M.valid q hq
  exact ⟨hp,h11,h13,hk,by omega,s3,s5,s7,fun _ => ⟨s13,s29⟩⟩

private def k17 (x : ℕ) := if x=17 then 4 else if x=67 then 3 else 2
private def k37 (x : ℕ) := if x=37 then 3 else 2

private def step17 (x : ℕ) (hx : x∈({17,67,89,149,251}:Finset ℕ)) : Upgrade where
  q:=x
  k:=k17 x
  c:=327/100000000
  ok:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [eligible,k17]
  floor:=by
    intro e he
    apply Erdos1052FortyOne.layer_floor hx he.2.2.2.1 he.2.2.2.2.1 he.2.2.2.2.2.1
  cost:=by norm_num
  cap:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> norm_num [k17]

private def step61 (x : ℕ) (hx : x∈({11,61,599,1109}:Finset ℕ)) : Upgrade where
  q:=x
  k:=2
  c:=81/100000000
  ok:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> norm_num [eligible]
  floor:=fun _ he => he.2.2.2.1
  cost:=by norm_num
  cap:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> norm_num

private def step37 (x : ℕ) (hx : x∈({37,179,401,709}:Finset ℕ)) : Upgrade where
  q:=x
  k:=k37 x
  c:=198/100000000
  ok:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> norm_num [eligible,k37]
  floor:=by
    intro e he
    have h2 := he.2.2.2.1
    have hs := he.2.2.2.2.2.1
    by_cases h : x=37
    · subst x
      simp only [k37,if_true]
      by_contra! hl
      have h : e=2 := by omega
      rw [h] at hs; norm_num at hs
    · simpa [k37,h] using h2
  cost:=by norm_num
  cap:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> norm_num [k37]

private theorem missing61 {n : ℕ} (hn : 0 < n)
    (hb : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n)
    :
    ∃ x, x ∈ ({11,61,599,1109}:Finset ℕ) ∧ n.factorization x ≠ 2 := by
  have hm {t : ℕ} (h : 0 < n.factorization t) : t ∈ n.primeFactors := by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff, ← Nat.pos_iff_ne_zero]
  by_contra! hx
  have h11 := hx 11 (by decide : 11 ∈ ({11,61,599,1109}:Finset ℕ))
  have h61 := hx 61 (by decide : 61 ∈ ({11,61,599,1109}:Finset ℕ))
  have h599 := hx 599 (by decide : 599 ∈ ({11,61,599,1109}:Finset ℕ))
  have hh9 := hx 1109 (by decide : 1109 ∈ ({11,61,599,1109}:Finset ℕ))
  have hs : ({11,1109,599} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hm (by omega),hm (by omega),hm (by omega)⟩
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hs
  rw [hb] at hd
  rw [Finset.prod_insert (by decide : 11 ∉ ({1109,599} : Finset ℕ)),
    Finset.prod_pair (by decide : (1109:ℕ) ≠ 599),h11,hh9,h599] at hd
  have hv : 61 ^ 3 ∣ 2*n :=
    (show 61 ^ 3 ∣ (1+11^2)*((1+1109^2)*(1+599^2)) by decide).trans hd
  have hh := (Nat.Prime.pow_dvd_iff_le_factorization (p:=61) (by norm_num) (by omega : 2*n ≠ 0)).mp hv
  have hz : (2:ℕ).factorization 61 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply, hz, h61] at hh
  omega

private theorem missing37 {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (h31 : n.factorization 31=2) :
    ∃ x∈({37,179,401,709}:Finset ℕ), n.factorization x≠k37 x := by
  by_contra! hx
  have h37 : n.factorization 37=3 := hx 37 (by decide)
  have h179 : n.factorization 179=2 := hx 179 (by decide)
  have h401 : n.factorization 401=2 := hx 401 (by decide)
  have h709 : n.factorization 709=2 := hx 709 (by decide)
  have mem {q : ℕ} (h : n.factorization q≠0) : q∈n.primeFactors := by
    rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
  have sub : ({31,179,401,709}:Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem (by omega),mem (by omega),mem (by omega),mem (by omega)⟩
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [hb, Finset.prod_insert (by decide : 31 ∉ ({179,401,709}:Finset ℕ)),
    Finset.prod_insert (by decide : 179 ∉ ({401,709}:Finset ℕ)),
    Finset.prod_pair (by decide : (401:ℕ)≠709),h31,h179,h401,h709] at d
  have div : 37^4 ∣ 2*n :=
    (by decide : 37^4 ∣ (1+31^2)*((1+179^2)*((1+401^2)*(1+709^2)))).trans d
  have h := (Nat.Prime.pow_dvd_iff_le_factorization (p:=37) (by decide)
    (Nat.mul_ne_zero (by decide : 2≠0) hn.ne')).mp div
  have z : (2:ℕ).factorization 37=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,z,h37] at h
  omega

private abbrev goodSet (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter
    (fun p => ¬5 ∣ 1+p^n.factorization p)

private theorem corrected {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (hcore : ({3,5,7,13}:Finset ℕ)⊆(n.primeFactors.erase 2).filter (fun q=>n.factorization q=1))
    (hf : ∀ m∈({29,31,41}:Finset ℕ), n.factorization m=2) :
    (∏ q∈goodSet n, (1+((q:ℚ)^n.factorization q)⁻¹))*(1+606/100000000) <
      (65/64:ℚ)/(1+((2:ℚ)^20)⁻¹) := by
  classical
  let g := goodSet n

  have hc {p : ℕ} (hp : p ∈ ({3,5,7,13} : Finset ℕ)) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 :=
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (hcore hp)).1,
      (Finset.mem_filter.mp (hcore hp)).2⟩
  have hg {p : ℕ} (hp : p ∈ g) : p ∈ n.primeFactors ∧ eligible p (n.factorization p) := by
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
    refine ⟨hpm,hpr,h11,hnc 13 (by decide),by omega,?_,h5,?_,?_,?_⟩
    · exact Partial1052.only_five_contributes_three hn hb (hc (by decide : 3 ∈ _)).2
        (hc (by decide : 5 ∈ _)).2 hpm (by omega)
    · apply component_exhausts hn hb (hc (p:=13) (by decide)).1 hpm (hnc 13 (by decide))
        (by decide) (by decide) (hc (p:=7) (by decide)).2
      rw [(hc (p:=13) (by decide)).2]; decide

    · intro hp31
      have h31 : 31 ∈ n.primeFactors := by
        rw [←Nat.support_factorization,Finsupp.mem_support_iff,hf 31 (by decide)]; decide
      apply component_exhausts hn hb h31 hpm hp31 (by decide) (by decide) (hc (p:=13) (by decide)).2
      rw [hf 31 (by decide)]; decide
    · intro hp41
      have h41 : 41 ∈ n.primeFactors := by
        rw [←Nat.support_factorization,Finsupp.mem_support_iff,hf 41 (by decide)]; decide
      apply component_exhausts hn hb h41 hpm hp41 (by decide) (by decide) (hf 29 (by decide))
      rw [hf 41 (by decide)]; decide
  let M : Model := ⟨g,n.factorization,fun q hq => (hg hq).2⟩
  obtain ⟨x,hx,hx'⟩ := Erdos1052FortyOne.missing_layer hn hb
  obtain ⟨y,hy,hy'⟩ := missing61 hn hb
  obtain ⟨z,hz,hz'⟩ := missing37 hn hb (hf 31 (by decide))
  change x∈({17,67,89,149,251}:Finset ℕ) at hx
  have hxy : y≠x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy; omega
  have hzx : z≠x := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hz; omega
  have hzy : z≠y := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy hz; omega
  let u := step17 x hx
  let v := step61 y hy
  let w := step37 z hz
  have a := improve M u hx'
  have b := improve (M.up u) v (by
    change (if y=x then _ else n.factorization y) ≠ 2
    rwa [if_neg hxy])
  have c := improve ((M.up u).up v) w (by
    change (if z=y then _ else if z=x then _ else n.factorization z) ≠ k37 z
    rwa [if_neg hzy,if_neg hzx])
  have hm : 0 ≤ mass M := Finset.prod_nonneg (fun q _ => by positivity)
  calc
    _ ≤ ((mass M*(1+u.c))*(1+v.c))*(1+w.c) := by
      change mass M*(1+606/100000000) ≤ ((mass M*(1+327/100000000))*(1+81/100000000))*(1+198/100000000)
      rw [mul_assoc (mass M),mul_assoc (mass M)]
      apply mul_le_mul_of_nonneg_left _ hm
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right a
      (by have := v.cost; linarith)).trans b) (by have := w.cost; linarith)
    _ ≤ _ := c
    _ < _ := envelope _

theorem base_le_393 {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (hr5 : 5∣1+r^n.factorization r) :
    r≤393 := by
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
  by_contra! large
  have base : 394≤r := by omega
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by omega) hr5
  have h := corrected hn hb hcore fixed
  change P*(1+606/100000000) < _ at h
  have hP : P ≤ ((65/64:ℚ)/(1+((2:ℚ)^20)⁻¹))/(1+606/100000000) :=
    (le_div_iff₀ (by norm_num)).mpr h.le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 155236≤r^n.factorization r := by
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
  have hV : V ≤ (1 + 1 / 155236 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (155236 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 155236) hl) 1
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
        ((1 + 1 / 155236) * (((65 / 64) / (1 + ((2 : ℚ) ^ 20)⁻¹))/(1+606/100000000)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim




end Erdos1052Triple
#print axioms Erdos1052Triple.base_le_393
