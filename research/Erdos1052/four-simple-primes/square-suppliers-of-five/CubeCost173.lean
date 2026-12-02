import Triple
import Envelope210

/-! Omitted weights in the square-supplier 173 case of Erdős 1052.
The odd balance and finite head use Fiorenzo Parascandolo's reduction #91026.
The modular envelope, fixed valuations and omitted-weight arguments are by
Daniel Zagaynov with Codex. -/
namespace Erdos1052Cost173
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2 FourCycle
open Erdos1052FortyOne (resetExp)

private theorem product_correction (t : Finset ℕ) (e : ℕ → ℕ) {x k j : ℕ} {c : ℚ}
    (hx1 : 1 ≤ x) (hc : 0 ≤ c)
    (hn : (1 + ((x:ℚ)^j)⁻¹)*(1+c) ≤ 1+((x:ℚ)^k)⁻¹)
    (hmiss : x ∈ t → j ≤ e x) :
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
    have hle : 1 + ((x : ℚ) ^ e x)⁻¹ ≤ 1 + ((x : ℚ) ^ j)⁻¹ :=
      add_le_add_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ hq (hmiss hxt))) 1
    calc
      _ = ((1 + ((x:ℚ) ^ e x)⁻¹) * (1 + c)) *
          (∏ p ∈ t.erase x, (1 + ((p : ℚ) ^ e p)⁻¹)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hle (by linarith)).trans hn)
        (Finset.prod_nonneg (fun _ _ => by positivity))
  · rw [Finset.erase_eq_of_notMem hxt, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_left (by linarith : (0:ℚ) ≤ 1 + c)
        (le_add_of_nonneg_right (by positivity) : (1:ℚ) ≤ 1 + ((x:ℚ)^j)⁻¹)).trans hn)
      (Finset.prod_nonneg (fun _ _ => by positivity))


def legal (p e : ℕ) : Prop := 2≤e ∧ ¬3∣1+p^e ∧ ¬5∣1+p^e ∧ ¬7∣1+p^e ∧
  (p≠31 → ¬13∣1+p^e) ∧ (p≠41 → ¬29∣1+p^e)

def Admissible (p k j w : ℕ) : Prop :=
  p.Prime ∧ 11≤p ∧ p≠13 ∧ legal p k ∧ (∀ u : Fin j, legal p u.val → u.val=k) ∧
    (1+((p:ℚ)^j)⁻¹)*(1+(w:ℚ)/10^12) ≤ 1+((p:ℚ)^k)⁻¹

private def eligible (p e : ℕ) : Prop := p.Prime ∧ 11≤p ∧ p≠13 ∧ legal p e

private structure Model where
  t : Finset ℕ
  e : ℕ → ℕ
  valid : ∀ p∈t, eligible p (e p)

private def mass (M : Model) : ℚ := ∏ q∈M.t, (1+((q:ℚ)^M.e q)⁻¹)


private def Model.up (M : Model) (q k : ℕ) (ok : eligible q k) : Model where
  t := insert q M.t
  e := resetExp M.e q k
  valid := by
    intro p hp
    by_cases h : p=q
    · subst p; simpa [resetExp] using ok
    · simpa [resetExp,h] using M.valid p ((Finset.mem_insert.mp hp).resolve_left h)

private theorem collect (qs : List ℕ) (e k j w : ℕ → ℕ) (M : Model)
    (match_exp : ∀ p∈qs, M.e p=e p) (hd : qs.Nodup)
    (valid : ∀ q∈qs, Admissible q (k q) (j q) (w q)) :
    ∃ N : Model, mass M * (1+((qs.map (fun q => if e q=k q then 0 else w q)).sum:ℚ)/10^12)
      ≤ mass N := by
  induction qs generalizing M with
  | nil => exact ⟨M, by simp⟩
  | cons q qs ih =>
    have hn := List.nodup_cons.mp hd
    have vt : ∀ z∈qs, Admissible z (k z) (j z) (w z) := fun z hz => valid z (by simp [hz])
    by_cases eq : e q=k q
    · obtain ⟨N,hN⟩ := ih M (fun z hz => match_exp z (by simp [hz])) hn.2 vt
      exact ⟨N,by simpa [eq] using hN⟩
    obtain ⟨pr,sz,ne,ok,minimal,cap⟩ := valid q (by simp)
    let U := M.up q (k q) ⟨pr,sz,ne,ok⟩
    have step : mass M * (1+(w q:ℚ)/10^12) ≤ mass U := by
      apply product_correction M.t M.e (by omega) (by positivity) cap
      intro hq
      by_contra! small
      have hk := minimal ⟨M.e q,small⟩ (M.valid q hq).2.2.2
      exact eq ((match_exp q (by simp)).symm.trans hk)
    obtain ⟨N,hN⟩ := ih U (by
      intro z hz
      have hne : z≠q := fun h => hn.1 (h ▸ hz)
      change (if z=q then _ else M.e z) = e z
      rw [if_neg hne]
      exact match_exp z (by simp [hz])) hn.2 vt
    refine ⟨N,le_trans ?_ hN⟩
    let tail := (qs.map (fun q => if e q = k q then 0 else w q)).sum
    have off : 0≤(w q:ℚ)/10^12 := by positivity
    have pos : 0≤(tail:ℚ)/10^12 := by positivity
    have masspos : 0 ≤ mass M := Finset.prod_nonneg (fun _ _ => by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right step (show 0≤1+(tail:ℚ)/10^12 by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ masspos
    simp only [List.map_cons,List.sum_cons,if_neg eq,Nat.cast_add]
    change 1+((w q:ℚ)+(tail:ℚ))/10^12 ≤ _
    nlinarith [mul_nonneg off pos]

private theorem envelope (M : Model) :
    mass M < (65/64:ℚ)/(1+(2763/1000000000:ℚ)) := by
  apply Erdos1052Sieve210.refined_envelope M.t M.e true 0 (Or.inr ⟨rfl,rfl⟩)
  intro q hq
  obtain ⟨hp,h11,h13,hk,s3,s5,s7,s13,s29⟩ := M.valid q hq
  exact ⟨hp,h11,h13,hk,by omega,s3,s5,s7,fun _ => ⟨s13,s29⟩⟩

private abbrev goodSet (n : ℕ) :=
  ((n.primeFactors.erase 2).filter (fun p => n.factorization p ≠ 1)).filter
    (fun p => ¬5 ∣ 1+p^n.factorization p)

private theorem corrected {n : ℕ} (hn : 0<n)
    (hb : ∏ q∈n.primeFactors, (1+q^n.factorization q)=2*n)
    (hcore : ({3,5,7,13}:Finset ℕ)⊆(n.primeFactors.erase 2).filter (fun q=>n.factorization q=1))
    (hf : ∀ m∈({29,31,41}:Finset ℕ), n.factorization m=2)
    (qs : List ℕ) (k j w : ℕ → ℕ) (hd : qs.Nodup)
    (valid : ∀ q∈qs, Admissible q (k q) (j q) (w q)) :
    (∏ q∈goodSet n, (1+((q:ℚ)^n.factorization q)⁻¹)) *
      (1+((qs.map (fun q=>if n.factorization q=k q then 0 else w q)).sum:ℚ)/10^12) <
      (65/64:ℚ)/(1+(2763/1000000000:ℚ)) := by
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
  obtain ⟨N,hN⟩ := collect qs n.factorization k j w M (fun _ _ => rfl) hd valid
  exact lt_of_le_of_lt hN (envelope N)

set_option maxRecDepth 4096 in
theorem loss_bound {n : ℕ} (hn : 0<n)
    (hb : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2*n)
    (hcore : ({3,5,7,13} : Finset ℕ) ⊆
      ((n.primeFactors.erase 2).filter (fun q => n.factorization q = 1)))
    (h24 : 24≤n.factorization 2)
    (low : (∏ p ∈ (((n.primeFactors.erase 2).filter (fun q=>n.factorization q=1)) \
      {3,5,7,13}), (1+(p:ℚ)⁻¹)) ≤ 1+1/2000000)
    (hr : 173∈n.primeFactors.erase 2) (er : n.factorization 173=2)
    (slots : List ℕ) (k j w : ℕ→ℕ) (hnod : slots.Nodup)
    (hvalid : ∀ q∈slots, Admissible q (k q) (j q) (w q)) :
    (slots.map (fun q=>if n.factorization q=k q then 0 else w q)).sum < 31209000 := by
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
  have hr5 : 5∣1+173^n.factorization 173 := by rw [er]; decide
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by decide) hr5
  have h := corrected hn hb hcore fixed slots k j w hnod hvalid
  let cost := (slots.map (fun q=>if n.factorization q=k q then 0 else w q)).sum
  change P*(1+(cost:ℚ)/10^12) < _ at h
  by_contra! large
  have num : (31209000:ℚ)≤(cost:ℚ) := by exact_mod_cast large
  have masspos : 0 ≤ P := Finset.prod_nonneg (fun _ _ => by exact add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))
  have hc : P*(1+31209000/10^12) ≤ P*(1+(cost:ℚ)/10^12) := by gcongr
  have hP : P ≤ ((65/64:ℚ)/(1+(2763/1000000000:ℚ)))/(1+31209000/10^12) :=
    (le_div_iff₀ (by norm_num)).mpr (hc.trans h.le)
  have hre : 2≤n.factorization 173 := er.ge
  have hP0 : 0 ≤ P := Finset.prod_nonneg (fun p _ => by exact add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))
  have hV0 : 0 ≤ V := Finset.prod_nonneg (fun p _ => by exact add_nonneg zero_le_one (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _)))
  have hE0 : 0 ≤ E := Finset.prod_nonneg (fun p _ => by positivity)
  have h5simple : 5 ∈ simple := hcore (by decide)
  have hfive := (Finset.mem_filter.mp h5simple).2
  have hrb : 173 ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr,by omega⟩,hr5⟩
  have hsbad : bad = {173} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hrb, ?_⟩
    intro q hq
    by_contra hqr
    obtain ⟨hqt,hq5⟩ := Finset.mem_filter.mp hq
    have hqm := Finset.mem_of_mem_erase (Finset.mem_filter.mp hqt).1
    exact component_exhausts hn hb (Finset.mem_of_mem_erase hr) hqm hqr (by decide : Nat.Prime 5)
      (by decide) hfive (by simpa only [pow_one] using hr5) hq5
  have hV : V ≤ (1 + 1 / 29929 : ℚ) := by
    change (∏ p ∈ bad, f p) ≤ _
    rw [hsbad,Finset.prod_singleton]
    dsimp only [f]
    rw [er]
    norm_num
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
        ((1 + 1 / 29929) * (((65 / 64) / (1 + (2763/1000000000:ℚ)))/(1+31209000/10^12)))) := by
    gcongr
  rw [hbal] at hlim
  norm_num at hlim




end Erdos1052Cost173
#print axioms Erdos1052Cost173.loss_bound
