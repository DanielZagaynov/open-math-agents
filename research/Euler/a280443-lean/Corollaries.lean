import A280443H1

-- Daniel Zagaynov, with OpenAI Codex.

namespace EulerOddSquares

open Polynomial

/-- The doubled odd-position factors do not give a numerator of degree
greater than the number of positions. -/
theorem numerator_degree {R : Type*} [CommRing R] (a : ℕ → R) (t : ℕ) :
    (∏ j ∈ (Finset.range t).filter (fun j => j%2=1),
      (1+C (a j)*X)^2).natDegree ≤ t - t%2 := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : t%2=1
    · rw [if_pos h, Finset.prod_insert (by simp)]
      have hd : (1+C (a t)*X).natDegree ≤ 1 := by
        apply Polynomial.natDegree_add_le_of_degree_le
        · simp
        · exact Polynomial.natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_X_le (R := R)))
      have hd2 : ((1+C (a t)*X)^2).natDegree ≤ 2 := by
        exact (Polynomial.natDegree_pow_le).trans (by omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    · rw [if_neg h]
      omega

/-- After the constant term, shifting the index by t multiplies the
coefficient of Q/(1-sX^t) by s whenever deg Q ≤ t. -/
theorem residue_sum_period {R : Type*} [CommRing R] (Q : Polynomial R)
    (t : ℕ) (ht : 0<t) (hq : Q.natDegree ≤ t) (s : R) (n : ℕ) (hn : 0<n) :
    (∑ i ∈ Finset.range ((n+t)/t+1), s^i*Q.coeff (n+t-i*t)) =
      s*(∑ i ∈ Finset.range (n/t+1), s^i*Q.coeff (n-i*t)) := by
  rw [Nat.add_div_right _ ht, Finset.sum_range_succ', Finset.mul_sum]
  simp only [zero_mul, Nat.sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
    (show Q.natDegree < n+t by omega), mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ', Nat.add_mul, one_mul, Nat.add_sub_add_right, mul_assoc]

/-- The finite sum in H1 of the first registered A280443 reduction. -/
noncomputable def registered_sum (p n : ℕ) : ZMod p :=
  let t := (p-1)/2
  let Q : Polynomial (ZMod p) := ∏ j ∈ (Finset.range t).filter (fun j => j%2=1),
    (1+C (((2*j+1 : ℕ) : ZMod p)^2)*X)^2
  ∑ i ∈ Finset.range (n/t+1), ((-1 : ZMod p)^t)^i*Q.coeff (n-i*t)

theorem registered_sum_shift (p : ℕ) [Fact p.Prime] (ho : Odd p) (n : ℕ) (hn : 0<n) :
    registered_sum p (n+(p-1)/2) = (-1 : ZMod p)^((p-1)/2)*registered_sum p n := by
  have ht : 0<(p-1)/2 := by obtain ⟨u,hu⟩ := ho; have := (Fact.out : p.Prime).two_le; omega
  apply residue_sum_period _ _ ht _ _ n hn
  exact (numerator_degree _ _).trans (Nat.sub_le _ _)

theorem registered_sum_one_add_mul (p : ℕ) [Fact p.Prime] (ho : Odd p) (k : ℕ) :
    registered_sum p (1+k*((p-1)/2)) =
      (((-1 : ZMod p)^((p-1)/2))^k)*registered_sum p 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, registered_sum_shift p ho _ (by omega), ih,
      pow_succ', mul_assoc]

/-- Tests for vanishing on positive indices can be made on one full block. -/
theorem periodically_zero_iff {R : Type*} [Field R] (F : ℕ → R) (s : R) (hs : s ≠ 0)
    (t : ℕ) (ht : 0<t) (P : ℕ → Prop)
    (hshift : ∀ n : ℕ, 0 < n → F (n+t) = s*F n)
    (hblock : ∀ i : ℕ, 0 < i → i ≤ t → (F i=0 ↔ P (i%t)))
    (n : ℕ) (hn : 0<n) : F n=0 ↔ P (n%t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hnt : n ≤ t
    · exact hblock n hn hnt
    · have hpos : 0<n-t := by omega
      have hadd := Nat.sub_add_cancel (show t≤n by omega)
      calc
        F n=0 ↔ F (n-t)=0 := by
          have e := hshift (n-t) hpos
          rw [hadd] at e
          simp [e, hs]
        _ ↔ P ((n-t)%t) := ih (n-t) (by omega) hpos
        _ ↔ P (n%t) := by conv_rhs => rw [← hadd, Nat.add_mod_right]

end EulerOddSquares

namespace EulerOddSquares

open Polynomial

section Certificate

variable {R : Type*} [CommRing R]

private noncomputable def ofCoeffs : List R → Polynomial R
  | [] => 0
  | b::l => C b + ofCoeffs l * X

private def lookup : List R → ℕ → R
  | [], _ => 0
  | b::_, 0 => b
  | _::l, n+1 => lookup l n

private theorem coeff_ofCoeffs (l : List R) (n : ℕ) :
    (ofCoeffs l).coeff n = lookup l n := by
  induction l generalizing n with
  | nil => simp [ofCoeffs, lookup]
  | cons b l ih =>
    cases n <;> simp [ofCoeffs, lookup, ih]

private def timesLinear (a : R) : R → List R → List R
  | b, [] => [a*b]
  | b, c::l => (c+a*b)::timesLinear a c l

private theorem ofCoeffs_timesLinear (a b : R) (l : List R) :
    ofCoeffs (timesLinear a b l) = C (a*b) + ofCoeffs l * (1 + C a*X) := by
  induction l generalizing b with
  | nil => simp [timesLinear, ofCoeffs]
  | cons c l ih =>
    simp only [timesLinear, ofCoeffs, ih, map_add, map_mul]
    ring

private def blockList (a : ℕ → R) : ℕ → List R
  | 0 => [1]
  | t+1 =>
    if t%2=1 then timesLinear (a t) 0 (timesLinear (a t) 0 (blockList a t))
    else blockList a t

private theorem blockList_eq (a : ℕ → R) (t : ℕ) :
    ofCoeffs (blockList a t) =
    ∏ j ∈ (Finset.range t).filter (fun j => j%2=1), (1+C (a j)*X)^2 := by
  classical
  induction t with
  | zero => simp [blockList, ofCoeffs]
  | succ t ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : t%2=1
    · rw [if_pos h, Finset.prod_insert (by simp)]
      simp only [blockList, h, if_pos, ofCoeffs_timesLinear, mul_zero, map_zero, zero_add, ih]
      ring
    · simp [h, blockList, ih]

private def finiteBlock (a : ℕ → R) (s : R) (t n : ℕ) : R :=
  ∑ i ∈ Finset.range (n/t+1), s^i*lookup (blockList a t) (n-i*t)

private theorem finiteBlock_eq (a : ℕ → R) (s : R) (t n : ℕ) :
    finiteBlock a s t n =
    ∑ i ∈ Finset.range (n/t+1), s^i*
      (∏ j ∈ (Finset.range t).filter (fun j => j%2=1), (1+C (a j)*X)^2).coeff (n-i*t) := by
  simp only [← blockList_eq, coeff_ofCoeffs, finiteBlock]

end Certificate

private def tabulated (p t r : ℕ) : Prop :=
  ∀ j : Fin t, finiteBlock (R := ZMod p) (fun k => ((2*k+1 : ℕ) : ZMod p)^2)
    ((-1 : ZMod p)^t) t (j.val+1) = 0 ↔ (j.val+1)%t=r

private instance (p t r : ℕ) : Decidable (tabulated p t r) := by
  unfold tabulated
  infer_instance

private theorem table_implies (p r : ℕ) [Fact p.Prime] (ho : Odd p)
    (h : tabulated p ((p-1)/2) r) (n : ℕ) (hn : 0<n) :
    registered_sum p n = 0 ↔ n%((p-1)/2)=r := by
  let t := (p-1)/2
  have ht : 0<t := by obtain ⟨u,hu⟩ := ho; have := (Fact.out : p.Prime).two_le; dsimp [t]; omega
  apply periodically_zero_iff (registered_sum p) ((-1 : ZMod p)^t) (by simp) t ht (· = r)
    (registered_sum_shift p ho) _ n hn
  intro i hi hle
  have hj : i-1 < t := by omega
  have e := h (⟨i-1,hj⟩ : Fin t)
  change finiteBlock _ _ _ (i-1+1)=0 ↔ (i-1+1)%t=r at e
  rw [show i-1+1=i by omega, finiteBlock_eq] at e
  exact e

theorem registered_sum_eleven (n : ℕ) (hn : 0<n) :
    registered_sum 11 n = 0 ↔ n%5=2 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact table_implies 11 2 (by decide) (by decide) n hn

theorem registered_sum_seventeen (n : ℕ) (hn : 0<n) :
    registered_sum 17 n = 0 ↔ n%8=5 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact table_implies 17 5 (by decide) (by decide) n hn

theorem registered_sum_23 (n : ℕ) (hn : 0<n) :
    registered_sum 23 n = 0 ↔ n%11=4 := by
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact table_implies 23 4 (by decide) (by decide) n hn

theorem registered_sum_43 (n : ℕ) (hn : 0<n) :
    registered_sum 43 n = 0 ↔ n%21=7 := by
  let _ : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact table_implies 43 7 (by decide) (by decide) n hn

theorem registered_sum_73 (n : ℕ) (hn : 0<n) :
    registered_sum 73 n = 0 ↔ n%36=5 := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  exact table_implies 73 5 (by decide) (by decide) n hn

set_option maxRecDepth 2048 in
theorem registered_sum_101 (n : ℕ) (hn : 0<n) :
    registered_sum 101 n = 0 ↔ n%50=8 := by
  let _ : Fact (Nat.Prime 101) := ⟨by decide⟩
  exact table_implies 101 8 (by decide) (by decide) n hn

theorem registered_sum_89 (n : ℕ) (hn : 0<n) :
    registered_sum 89 n = 0 ↔ n%44=16 := by
  let _ : Fact (Nat.Prime 89) := ⟨by decide⟩
  exact table_implies 89 16 (by decide) (by decide) n hn

theorem registered_sum_83 (n : ℕ) (hn : 0<n) :
    registered_sum 83 n = 0 ↔ n%41=24 := by
  let _ : Fact (Nat.Prime 83) := ⟨by decide⟩
  exact table_implies 83 24 (by decide) (by decide) n hn

end EulerOddSquares

namespace EulerOddSquares

/-- A prime divisor of the integer m divides the quotient of numerators
exactly when it divides the initial reduced numerator. -/
theorem dvd_numerator_quotient (x : ℚ) (p m : ℕ) (hm : 0 < m) (hpm : p ∣ m) :
    ((p : ℤ) ∣ x.num / (x / (m : ℚ)).num) ↔ (p : ℤ) ∣ x.num := by
  by_cases hx : x.num=0
  · simp [hx]
  let g := (x.den * (m : ℤ)).gcd x.num
  have pos : (0 : ℤ) < x.den * (m : ℤ) := by positivity
  have hnum : (x / (m : ℚ)).num = x.num / (g : ℤ) := by
    rw [Rat.div_def', Rat.num_divInt]
    simp [g, Int.sign_eq_one_of_pos pos]
  have hg : (g : ℤ) ∣ x.num := Int.gcd_dvd_right _ _
  have hcancel := Int.ediv_mul_cancel hg
  have hz : x.num / (g : ℤ) ≠ 0 := by
    intro e
    rw [e, zero_mul] at hcancel
    exact hx hcancel.symm
  have result : x.num / (x / (m : ℚ)).num = (g : ℤ) := by
    rw [hnum]
    nth_rw 1 [← hcancel]
    exact Int.mul_ediv_cancel_left _ hz
  rw [result]
  constructor
  · exact fun h => dvd_trans h hg
  · intro h
    exact Int.dvd_coe_gcd (dvd_mul_of_dvd_right (by exact_mod_cast hpm) _) h

/-- All eight observed progressions characterize divisibility of the
sequence value itself from its factorial cutoff onward, for every input
satisfying the residue identity proved in A280443.R1.H1. -/
theorem factorial_progressions (n : ℕ) (hn : 0<n) (x : ℚ)
    (hreg : ∀ p : ℕ, p.Prime → Odd p → ((p : ℤ) ∣ x.num ↔ registered_sum p n=0))
    (p t r : ℕ) (hmem : (p,t,r) ∈
      ([(11,5,2),(17,8,5),(23,11,4),(43,21,7),(73,36,5),(101,50,8),
        (89,44,16),(83,41,24)] : List (ℕ × ℕ × ℕ))) (hle : p ≤ 2*n) :
    ((p : ℤ) ∣ x.num / (x / ((2*n).factorial : ℚ)).num) ↔ n%t=r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with h|h|h|h|h|h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  all_goals
    rw [dvd_numerator_quotient _ _ _ (Nat.factorial_pos _) (Nat.dvd_factorial (by decide) hle),
      hreg _ (by decide) (by decide)]
    first
    | exact registered_sum_eleven n hn
    | exact registered_sum_seventeen n hn
    | exact registered_sum_23 n hn
    | exact registered_sum_43 n hn
    | exact registered_sum_73 n hn
    | exact registered_sum_101 n hn
    | exact registered_sum_89 n hn
    | exact registered_sum_83 n hn

end EulerOddSquares

namespace EulerPrimeAvoidance

open EulerOddSquares

/-- A finite set of odd primes misses the reduced numerator at arbitrarily large indices. -/
theorem avoids_finite_family (E c : ℕ → ℚ)
    (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0)
    (hc0 : c 0 = 1)
    (hc : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ (c n).num := by
  classical
  have he := hE 1 le_rfl
  norm_num [Finset.sum_range_succ, hE0] at he
  have hc1 := hc 1 le_rfl
  norm_num [hc0] at hc1
  have hfirst : c 1 = 1 / 2 := by linarith
  let M := (P.sup id).factorial
  have hpos : 0 < M := Nat.factorial_pos _
  refine ⟨1+N*M, by nlinarith, ?_⟩
  intro p hp
  obtain ⟨hprime,hodd⟩ := hP p hp
  let inst : Fact p.Prime := ⟨hprime⟩
  let t := (p-1)/2
  have ht : 0 < t := by
    have := hprime.two_le
    obtain ⟨v,e⟩ := hodd
    dsimp [t]
    omega
  have hbound : p ≤ P.sup id := Finset.le_sup (f := id) hp
  have htbound : t ≤ P.sup id := by dsimp [t]; omega
  obtain ⟨j,hj⟩ := Nat.dvd_factorial ht htbound
  have hM : M = t*j := hj
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hprime.two_le
    dsimp [t] at ht
    omega
  have hstart : ¬ (p : ℤ) ∣ (c 1).num := by
    rw [EulerCoefficientScaling.numerator_zero_iff (c 1) 1 2 htwo (by rw [hfirst]; norm_num)]
    simp
  have hstep := OMA.solution E c hE0 hE hc0 hc
  have hnonzero : registered_sum p 1 ≠ 0 := fun hz =>
    hstart ((hstep p 1 hprime hodd le_rfl).2 hz)
  intro hd
  have hz : registered_sum p (1+N*M) = 0 := (hstep p (1+N*M) hprime hodd (by omega)).1 hd
  rw [show 1+N*M = 1+(N*j)*((p-1)/2) by change 1+N*M = 1+(N*j)*t; rw [hM]; ring,
      registered_sum_one_add_mul p hodd] at hz
  exact (mul_ne_zero (by simp) hnonzero) hz

end EulerPrimeAvoidance

namespace EulerPrimeAvoidance

/-- The two recurrences from the A280443 statement. -/
structure Recurrences (E c : ℕ → ℚ) : Prop where
  e0 : E 0 = 1
  e : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose (2 * n) (2 * k) : ℕ) : ℚ) * E k = 0
  c0 : c 0 = 1
  cstep : ∀ n : ℕ, 1 ≤ n →
      (n : ℚ) * c n = ∑ k ∈ Finset.Icc 1 n,
        (k : ℚ) * ((-1) ^ k * E k / (2 * k : ℚ)) * c (n - k)

def term (x : ℚ) (n : ℕ) : ℤ := x.num / (x / ((2*n).factorial : ℚ)).num

/-- The eight progressions apply directly to the terms defined by the original recurrences. -/
theorem eight_progressions {E c : ℕ → ℚ} (H : Recurrences E c) (n : ℕ) (hn : 0 < n)
    (p t r : ℕ) (hmem : (p,t,r) ∈
      ([(11,5,2),(17,8,5),(23,11,4),(43,21,7),(73,36,5),(101,50,8),
        (89,44,16),(83,41,24)] : List (ℕ × ℕ × ℕ))) (hle : p ≤ 2*n) :
    (p : ℤ) ∣ term (c n) n ↔ n%t=r :=
  EulerOddSquares.factorial_progressions n hn (c n)
    (fun p hp ho => OMA.solution E c H.e0 H.e H.c0 H.cstep p n hp ho hn) p t r hmem hle

/-- Arbitrarily late terms evade every member of a prescribed finite set of odd primes. -/
theorem sequence_avoids_finite_family {E c : ℕ → ℚ} (H : Recurrences E c)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∀ p ∈ P, ¬ (p : ℤ) ∣ term (c n) n := by
  obtain ⟨n,hn,ha⟩ := avoids_finite_family E c H.e0 H.e H.c0 H.cstep P hP (max N (P.sup id))
  refine ⟨n,(le_max_left _ _).trans hn,?_⟩
  intro p hp hd
  have hbound : p ≤ P.sup id := Finset.le_sup (f := id) hp
  have hle : p ≤ 2*n := by omega
  exact ha p hp ((EulerOddSquares.dvd_numerator_quotient _ _ _ (Nat.factorial_pos _)
    (Nat.dvd_factorial (hP p hp).1.pos hle)).1 hd)

end EulerPrimeAvoidance

#print axioms EulerPrimeAvoidance.eight_progressions
#print axioms EulerPrimeAvoidance.sequence_avoids_finite_family
