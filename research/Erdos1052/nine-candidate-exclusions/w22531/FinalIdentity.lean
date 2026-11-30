import OMAReductions.R_Erdos1052_erdos_1052_R1
import FiniteAbundance
import Numerics22531
import PrimePrefix

/-! Combining the outside-prime reciprocal estimate with the unitary-perfect
identity in the nine-candidate branch where the repeated prime is 22531. -/

namespace UnitaryPerfectCandidateBounds

open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def K : Finset ℕ := {3,5,7,19,31,223,607}
private def special (z : ℕ) : Finset ℕ := {2,3967,22531,z}

/-- The outside primes whose reciprocal sum is controlled by the tail estimate. -/
def outside22531 (n z : ℕ) : Finset ℕ :=
  n.primeFactors \ (b22531.toFinset ∪ K ∪ special z)

private def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
private def A (n p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p

private theorem w_one (p : ℕ) : 1 ≤ W p := le_add_of_nonneg_right (by positivity)
private theorem a_one (n p : ℕ) : 1 ≤ A n p := le_add_of_nonneg_right (by positivity)

private theorem four_mono {a b c d a' b' c' d' : ℚ}
    (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (d0 : 0≤d)
    (ha : a≤a') (hb : b≤b') (hc : c≤c') (hd : d≤d') :
    a*b*c*d ≤ a'*b'*c'*d' := by
  have ab := mul_le_mul ha hb b0 (a0.trans ha)
  have abc := mul_le_mul ab hc c0 ((mul_nonneg a0 b0).trans ab)
  exact mul_le_mul abc hd d0 ((mul_nonneg (mul_nonneg a0 b0) c0).trans abc)

private theorem upper_power {n p b k : ℕ} (hb : 0<b) (hbp : b≤p)
    (hk : k≤n.factorization p) : A n p ≤ 1+1/(b:ℚ)^k := by
  unfold A
  apply add_le_add_right
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : (1:ℚ)≤p := by exact_mod_cast (show 1≤p by omega)
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hbp : (b:ℚ)≤p) k).trans
    (pow_le_pow_right₀ h1 hk)

private theorem ordinary_upper {n p : ℕ} (hp : p∈n.primeFactors) : A n p ≤ W p := by
  obtain ⟨pp,pd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hv := pp.factorization_pos_of_dvd hn pd
  simpa [W] using upper_power (n:=n) pp.pos (le_refl p) (k:=1) hv

private theorem union_bound (n : ℕ) (s t : Finset ℕ) :
    (∏ p ∈ s∪t, A n p) ≤ (∏ p ∈ s, A n p) * ∏ p ∈ t, A n p := by
  have h : 1≤∏ p ∈ s∩t, A n p := Finset.one_le_prod (fun p _ => a_one n p)
  calc
    _ ≤ (∏ p ∈ s∪t, A n p) * ∏ p ∈ s∩t, A n p :=
      le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => zero_le_one.trans (a_one n p)) h
    _ = _ := Finset.prod_union_inter

private theorem full_product {n : ℕ} (hn : n ≠ 0)
    (hbal : (∏ p ∈ n.primeFactors, (1+p^n.factorization p))=2*n) :
    (∏ p ∈ n.primeFactors, A n p)=2 := by
  have den : (∏ p ∈ n.primeFactors, p^n.factorization p)=n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  have id : (∏ p ∈ n.primeFactors, A n p)=
      ∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p)/(p:ℚ)^n.factorization p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hnz : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    unfold A
    field_simp
    ring
  rw [id,Finset.prod_div_distrib]
  have num : (∏ p ∈ n.primeFactors, (1+(p:ℚ)^n.factorization p))=2*(n:ℚ) := by
    exact_mod_cast hbal
  have hd : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p)=(n:ℚ) := by exact_mod_cast den
  rw [num,hd]
  field_simp

/-- The nine-candidate case with w = 22531 is impossible once the sum of
reciprocals of its actual outside primes has the advertised bound. Membership
of the seven small ordinary primes need not be assumed for this inequality. -/
theorem false_of_unitaryPerfect_tail {n z : ℕ} (hun : Erdos1052.IsUnitaryPerfect n)
    (hz : 10000000≤z) (hz3 : z%3=2)
    (support : ∀ d : ℕ, d ∈ ({3967,z,22531} : Finset ℕ) ↔ d.Prime ∧ d≠2 ∧ d^2∣n)
    (ha : 64≤n.factorization 2) (h3967 : 7≤n.factorization 3967)
    (outside : ∑ p ∈ outside22531 n z, 1/(p:ℚ) ≤ 185/10^9) : False := by
  obtain ⟨pos,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hun
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod pos.ne'] at bal
  let P := n.primeFactors ∩ b22531.toFinset
  let C := n.primeFactors ∩ K
  let D := special z
  let T := outside22531 n z
  let rep : ℚ := (1+1/(2:ℚ)^64)*(1+1/(3967:ℚ)^7)*(1+1/(22531:ℚ)^2)*(1+1/(10000000:ℚ)^2)
  let r : ℚ := 185/10^9
  have a0 (p : ℕ) : 0≤A n p := zero_le_one.trans (a_one n p)
  have prod0 (s : Finset ℕ) : 0≤∏ p ∈ s, A n p := Finset.prod_nonneg fun p _ => a0 p
  have tail : (∏ p ∈ T, W p) ≤ 1/(1-r) :=
    UnitaryPerfectPrimePrefix.prod_bound T (fun p => 1/(p:ℚ)) (fun p _ => by positivity)
      r outside (by norm_num [r])
  have hboth {p : ℕ} (h : p∈({3967,z,22531}:Finset ℕ)) : 2≤n.factorization p := by
    obtain ⟨hp,_,hd⟩ := (support p).mp h
    exact (hp.pow_dvd_iff_le_factorization pos.ne').mp hd
  have reps : (∏ p ∈ D, A n p) ≤ rep := by
    have ez : z≠2 := by omega
    have e3 : z≠3967 := by omega
    have e2 : z≠22531 := by omega
    simp [D,special,Ne.symm ez,Ne.symm e3,Ne.symm e2]
    unfold rep
    have h2 := upper_power (by decide : 0<2) (le_refl 2) ha
    have h3 := upper_power (by decide : 0<3967) (le_refl 3967) h3967
    have hw := upper_power (by decide : 0<22531) (le_refl 22531) (hboth (p:=22531) (by simp))
    have hzz := upper_power (by decide : 0<10000000) hz (hboth (p:=z) (by simp))
    calc
      _ = A n 2 * A n 3967 * A n 22531 * A n z := by ring
      _ ≤ _ := four_mono (a0 _) (a0 _) (a0 _) (a0 _) h2 h3 hw hzz
  have sub : n.primeFactors ⊆ P∪C∪D∪T := by
    intro p hp
    by_cases hb : p∈b22531.toFinset
    · simp [P,hp,hb]
    by_cases hc : p∈K
    · simp [C,hp,hc]
    by_cases hd : p∈D
    · simp [hd]
    · have ht : p∈T := by simpa [T,outside22531,hp,hb,hc,D] using hd
      simp [ht]
  have cover : (∏ p ∈ n.primeFactors, A n p) ≤
      ((∏ p ∈ P, A n p)*(∏ p ∈ C, A n p)*(∏ p ∈ D, A n p))*(∏ p ∈ T, A n p) := by
    calc
      _ ≤ ∏ p ∈ P∪C∪D∪T, A n p := Finset.prod_le_prod_of_subset_of_one_le sub
        (fun p _ => zero_le_one.trans (a_one n p)) (fun p _ _ => a_one n p)
      _ ≤ _ := by
        apply (union_bound n (P∪C∪D) T).trans
        apply mul_le_mul_of_nonneg_right _ (prod0 T)
        apply (union_bound n (P∪C) D).trans
        exact mul_le_mul_of_nonneg_right (union_bound n P C) (prod0 D)
  have ord_le (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      (∏ p ∈ s, A n p) ≤ ∏ p ∈ s, W p :=
    Finset.prod_le_prod (fun p _ => zero_le_one.trans (a_one n p)) (fun _ hp => ordinary_upper (hs hp))
  have Pc := ord_le P Finset.inter_subset_left
  have Cc := (ord_le C Finset.inter_subset_left).trans
    (Finset.prod_le_prod_of_subset_of_one_le (f:=W) (show C ⊆ K from Finset.inter_subset_right)
      (fun p _ => zero_le_one.trans (w_one p)) (fun p _ _ => w_one p))
  have Tc := (ord_le T Finset.sdiff_subset).trans tail
  have big : (2:ℚ) ≤ (∏ p ∈ P, W p)*(∏ p ∈ K, W p)*rep*(1/(1-r)) := by
    rw [←full_product pos.ne' bal]
    apply cover.trans
    exact four_mono (prod0 P) (prod0 C) (prod0 D) (prod0 T) Pc Cc reps Tc
  have finite : (∏ p ∈ P, W p) * (1+190/10^9) < 4196191/4194304 :=
    ordinaryAbundance22531 pos.ne' hz3 support bal
  have corr : rep/(1-r) ≤ (1+190/10^9) := exactBounds22531.2
  have v : (∏ p ∈ K, W p) = 8388608/4196191 := by decide +kernel
  rw [v] at big
  have nonneg : 0 ≤ (∏ p ∈ P, W p) := Finset.prod_nonneg fun p _ => zero_le_one.trans (w_one p)
  have lim := (mul_le_mul_of_nonneg_left corr nonneg).trans_lt finite
  rw [div_eq_mul_inv] at lim
  rw [one_div] at big
  linarith only [lim,big]

end UnitaryPerfectCandidateBounds

#print axioms UnitaryPerfectCandidateBounds.false_of_unitaryPerfect_tail
