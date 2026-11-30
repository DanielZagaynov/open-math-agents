import Triple
import RefinedEnvelope

/-! The envelope and odd unitary balance are from Fiorenzo Parascandolo's
reduction #91026. The finite supplier classification and earlier valuation
constraints are from Daniel Zagaynov's #150900 and its supporting proofs.
The stronger analytic envelope combines Parascandolo's finite head with
Daniel Zagaynov and Codex's four allowable residue classes in the tail. -/
namespace Erdos1052SaturationRefined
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
    mass M < (65/64:ℚ)/(1+(269/100000000:ℚ)) := by
  apply Erdos1052Progression.refined_envelope M.t M.e true 0 (Or.inr ⟨rfl,rfl⟩)
  intro q hq
  obtain ⟨hp,h11,h13,hk,s3,s5,s7,s13,s29⟩ := M.valid q hq
  exact ⟨hp,h11,h13,hk,by omega,s3,s5,s7,fun _ => ⟨s13,s29⟩⟩

private def pool : List ℕ := [11,17,37,61,67,89,149,179,251,401,599,659,701,709,761,769,919,1109,1289,1301,1381,1511,2029,2251,2399,2411,3299,3361,4261,4409,5519,5581,6481,6691,7369,7591]
private def k (q : ℕ) : ℕ := if q=17 then 4 else if q=67 ∨ q=37 then 3 else 2
private def weight : ℕ → ℕ
  | 11 => 750750
  | 17 => 1126
  | 37 => 1920
  | 61 => 26433
  | 67 => 327
  | 89 => 12482
  | 149 => 4474
  | 179 => 3103
  | 251 => 1580
  | 401 => 620
  | 599 => 278
  | 659 => 229
  | 701 => 203
  | 709 => 198
  | 761 => 172
  | 769 => 168
  | 919 => 118
  | 1109 => 81
  | 1289 => 60
  | 1301 => 59
  | 1381 => 52
  | 1511 => 43
  | 2029 => 24
  | 2251 => 19
  | 2399 => 17
  | 2411 => 17
  | 3299 => 9
  | 3361 => 8
  | 4261 => 5
  | 4409 => 5
  | 5519 => 3
  | 5581 => 3
  | 6481 => 2
  | 6691 => 2
  | 7369 => 1
  | 7591 => 1
  | _ => 0

private theorem slot_data (q : ℕ) (hq : q∈pool) :
    eligible q (k q) ∧
      (1+((q:ℚ)^(k q+1))⁻¹)*(1+(weight q:ℚ)/100000000) ≤ 1+((q:ℚ)^(k q))⁻¹ := by
  simp only [pool,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [eligible,k,weight]

private theorem slot_floor (q e : ℕ) (h : eligible q e) : k q ≤ e := by
  have he := h.2.2.2.1
  have h3 := h.2.2.2.2.1
  have h5 := h.2.2.2.2.2.1
  by_cases a : q=17
  · subst q; change 4≤e
    by_contra! hl; interval_cases e <;> norm_num at *
  by_cases b : q=67 ∨ q=37
  · rw [k,if_neg a,if_pos b]
    by_contra! hl
    have eq : e=2 := by omega
    subst e
    rcases b with rfl|rfl <;> norm_num at h5
  · simpa [k,a,b] using he

private def upgrade (q : ℕ) (hq : q∈pool) : Upgrade where
  q := q
  k := k q
  c := (weight q:ℚ)/100000000
  ok := (slot_data q hq).1
  floor := slot_floor q
  cost := by positivity
  cap := (slot_data q hq).2

private theorem collect (qs : List ℕ) (M : Model) (hp : qs⊆pool) (hd : qs.Nodup)
    (hm : ∀ q∈qs, M.e q ≠ k q) :
    ∃ N : Model, mass M*(1+((qs.map weight).sum:ℚ)/100000000) ≤ mass N := by
  induction qs generalizing M with
  | nil => exact ⟨M, by simp⟩
  | cons q qs ih =>
    have hnod := List.nodup_cons.mp hd
    let u := upgrade q (hp (by simp))
    have h1 := improve M u (hm q (by simp))
    obtain ⟨N,h2⟩ := ih (M.up u) (fun z hz => hp (by simp [hz])) hnod.2 (by
      intro z hz
      have hne : z ≠ q := fun h => hnod.1 (h ▸ hz)
      change (if z=q then _ else M.e z) ≠ k z
      rw [if_neg hne]
      exact hm z (by simp [hz]))
    refine ⟨N,le_trans ?_ h2⟩
    have masspos : 0 ≤ mass M := Finset.prod_nonneg (fun _ _ => by positivity)
    have off : (0:ℚ)≤(weight q:ℚ)/100000000 := by positivity
    have tail : (0:ℚ)≤((qs.map weight).sum:ℚ)/100000000 := by positivity
    change mass M * (1 + (weight q:ℚ)/100000000) ≤ mass (M.up u) at h1
    apply le_trans _ (mul_le_mul_of_nonneg_right h1 (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ masspos
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    nlinarith [mul_nonneg off tail]

private def Picked (n : ℕ) (ps : List ℕ) (d : ℕ) : Prop :=
  ∃ qs : List ℕ, qs ⊆ ps ∧ qs.Nodup ∧ (∀ q∈qs, n.factorization q≠k q) ∧
    d ≤ (qs.map weight).sum

private theorem combine {n a b : ℕ} {s t : List ℕ} (hs : Picked n s a) (ht : Picked n t b)
    (hdis : s.Disjoint t) : Picked n (s++t) (a+b) := by
  obtain ⟨u,hu,hud,hum,hua⟩ := hs
  obtain ⟨v,hv,hvd,hvm,hva⟩ := ht
  refine ⟨u++v,?_,List.nodup_append.mpr ⟨hud,hvd,?_⟩,?_,?_⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append.mpr (Or.inl (hu h))
    · exact List.mem_append.mpr (Or.inr (hv h))
  · intro q hq z hz equal
    subst z
    exact hdis (hu hq) (hv hz)
  · intro q hq
    exact (List.mem_append.mp hq).elim (hum q) (hvm q)
  · simpa using Nat.add_le_add hua hva

private theorem saturated {n p x e : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (hp : p.Prime) (hp2 : p≠2) (he : n.factorization p=e)
    (D : Finset ℕ) (hD : D⊆n.primeFactors) (hx : x∉D) (hxm : x∈n.primeFactors)
    (hs : p^e ∣ ∏ q∈D, (1+q^n.factorization q)) : ¬p∣1+x^n.factorization x := by
  intro h
  have total := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q)
    (Finset.insert_subset hxm hD)
  rw [hb,Finset.prod_insert hx] at total
  have div : p^(e+1) ∣ 2*n := by
    rw [pow_succ']
    exact (Nat.mul_dvd_mul h hs).trans total
  have hv := (hp.pow_dvd_iff_le_factorization (by omega : 2*n≠0)).mp div
  have hz : (2:ℕ).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  rw [Nat.factorization_mul (by decide) hn.ne',Finsupp.add_apply,hz,he] at hv
  omega

private theorem component_mem {n q : ℕ} (h : 0<n.factorization q) : q∈n.primeFactors := by
  rwa [← Nat.support_factorization,Finsupp.mem_support_iff,← Nat.pos_iff_ne_zero]

private def pool17 : List ℕ := [17,89,149,251,67,659,701,761,769,1381]
private theorem pick17 {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
     : Picked n pool17 1126 := by
  by_cases h17 : n.factorization 17=4
  swap
  · exact ⟨[17],by decide,by decide,by simpa [k] using h17,by decide⟩
  by_cases h89 : n.factorization 89=2
  swap
  · exact ⟨[89],by decide,by decide,by simpa [k] using h89,by decide⟩
  by_cases h149 : n.factorization 149=2
  swap
  · exact ⟨[149],by decide,by decide,by simpa [k] using h149,by decide⟩
  by_cases h251 : n.factorization 251=2
  swap
  · exact ⟨[251],by decide,by decide,by simpa [k] using h251,by decide⟩
  refine ⟨[67,659,701,761,769,1381],by decide,by decide,?_,by decide⟩
  intro x hx eq
  have cond : 17∣1+x^(k x) ∧ x∉({89,149,251} : Finset ℕ) ∧ 0<k x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : ({89,149,251} : Finset ℕ)⊆n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨component_mem (by omega),component_mem (by omega),component_mem (by omega)⟩
  have div : 17^4 ∣ ∏ q∈({89,149,251} : Finset ℕ), (1+q^n.factorization q) := by
    simp only [Finset.prod_insert (by decide : 89∉({149,251} : Finset ℕ)),
      Finset.prod_pair (by decide : (149:ℕ)≠251),h89,h149,h251]
    decide
  exact saturated hn hb (by decide) (by decide) h17 _ sub cond.2.1
    (component_mem (eq.symm ▸ cond.2.2)) div (eq.symm ▸ cond.1)

private def pool37 : List ℕ := [37,179,401,709,919,1289,1301,1511,2029,2251,2399,2411,3299,3361,4261,4409,5519,5581,6481,6691,7369,7591]
private theorem pick37 {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (h31 : n.factorization 31=2) : Picked n pool37 594 := by
  by_cases h37 : n.factorization 37=3
  swap
  · exact ⟨[37],by decide,by decide,by simpa [k] using h37,by decide⟩
  by_cases h179 : n.factorization 179=2
  swap
  · exact ⟨[179],by decide,by decide,by simpa [k] using h179,by decide⟩
  by_cases h401 : n.factorization 401=2
  swap
  · exact ⟨[401],by decide,by decide,by simpa [k] using h401,by decide⟩
  refine ⟨[709,919,1289,1301,1511,2029,2251,2399,2411,3299,3361,4261,4409,5519,5581,6481,6691,7369,7591],by decide,by decide,?_,by decide⟩
  intro x hx eq
  have cond : 37∣1+x^(k x) ∧ x∉({31,179,401} : Finset ℕ) ∧ 0<k x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have sub : ({31,179,401} : Finset ℕ)⊆n.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨component_mem (by omega),component_mem (by omega),component_mem (by omega)⟩
  have div : 37^3 ∣ ∏ q∈({31,179,401} : Finset ℕ), (1+q^n.factorization q) := by
    simp only [Finset.prod_insert (by decide : 31∉({179,401} : Finset ℕ)),
      Finset.prod_pair (by decide : (179:ℕ)≠401),h31,h179,h401]
    decide
  exact saturated hn hb (by decide) (by decide) h37 _ sub cond.2.1
    (component_mem (eq.symm ▸ cond.2.2)) div (eq.symm ▸ cond.1)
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

private def pool61 : List ℕ := [11,61,599,1109]
private theorem pick61 {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n) : Picked n pool61 81 := by
  obtain ⟨x,hx,miss⟩ := missing61 hn hb
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨[11],by decide,by decide,by simpa [k] using miss,by decide⟩
  · exact ⟨[61],by decide,by decide,by simpa [k] using miss,by decide⟩
  · exact ⟨[599],by decide,by decide,by simpa [k] using miss,by decide⟩
  · exact ⟨[1109],by decide,by decide,by simpa [k] using miss,by decide⟩
private abbrev goodSet (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter
    (fun p => ¬5 ∣ 1+p^n.factorization p)

private theorem corrected {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (hcore : ({3,5,7,13}:Finset ℕ)⊆(n.primeFactors.erase 2).filter (fun q=>n.factorization q=1))
    (hf : ∀ m∈({29,31,41}:Finset ℕ), n.factorization m=2) :
    (∏ q∈goodSet n, (1+((q:ℚ)^n.factorization q)⁻¹))*(1+1801/100000000) <
      (65/64:ℚ)/(1+(269/100000000:ℚ)) := by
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
  have d1 : pool17.Disjoint pool37 := by
    intro x hx hy
    simp only [pool17,pool37,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    omega
  have d2 : (pool17++pool37).Disjoint pool61 := by
    intro x hx hy
    simp only [List.mem_append,pool17,pool37,pool61,List.mem_cons,List.not_mem_nil,or_false] at hx hy
    omega
  have d := combine (combine (pick17 hn hb) (pick37 hn hb (hf 31 (by decide))) d1)
    (pick61 hn hb) d2
  obtain ⟨qs,hs,hd,hm,hc'⟩ := d
  have sub : (pool17 ++ pool37 ++ pool61) ⊆ pool := by decide
  obtain ⟨N,hN⟩ := collect qs M (fun _ hq => sub (hs hq)) hd hm
  apply lt_of_le_of_lt (le_trans ?_ hN) (envelope N)
  have masspos : 0 ≤ mass M := Finset.prod_nonneg (fun _ _ => by positivity)
  apply mul_le_mul_of_nonneg_left _ masspos
  have hw : (1801:ℚ) ≤ ((qs.map weight).sum:ℚ) := by exact_mod_cast hc'
  linarith

theorem base_le_222 {n r : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : r∈n.primeFactors.erase 2) (er : n.factorization r=2)
    (hr5 : 5∣1+r^n.factorization r) :
    r≤222 := by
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
  have base : 223≤r := by omega
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by omega) hr5
  have h := corrected hn hb hcore fixed
  change P*(1+1801/100000000) < _ at h
  have hP : P ≤ ((65/64:ℚ)/(1+(269/100000000:ℚ)))/(1+1801/100000000) :=
    (le_div_iff₀ (by norm_num)).mpr h.le
  have hre : 2≤n.factorization r := er.ge
  have hsmall : 49729≤r^n.factorization r := by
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
  have hV : V ≤ (1 + 1 / 49729 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    have hl : (49729 : ℚ) ≤ (r : ℚ)^n.factorization r := by exact_mod_cast hsmall
    simpa only [one_div] using add_le_add_right (inv_anti₀ (by norm_num : (0:ℚ) < 49729) hl) 1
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
        ((1 + 1 / 49729) * (((65 / 64) / (1 + (269/100000000:ℚ)))/(1+1801/100000000)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim




end Erdos1052SaturationRefined
#print axioms Erdos1052SaturationRefined.base_le_222
