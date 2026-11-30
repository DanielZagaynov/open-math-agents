import Corollaries
import GaussBound

namespace EulerPeriodEndpoint

open Finset Polynomial EulerOddSquares

private theorem cast_fact (p m : ℕ) :
    (m.factorial : ZMod p) = ∏ j ∈ range m, ((j : ZMod p)+1) := by
  rw [Nat.factorial_eq_prod_range_add_one]
  push_cast
  rfl

private theorem reflected (p m : ℕ) (A B : ℕ → ZMod p)
    (h : ∀ i < m, A i = -B (m-1-i)) :
    (∏ i ∈ range m, A i) = (-1 : ZMod p)^m * ∏ i ∈ range m, B i := by
  calc
    _ = ∏ i ∈ range m, (-1 : ZMod p)*B (m-1-i) :=
      prod_congr rfl (fun i hi => by rw [h i (mem_range.mp hi), neg_one_mul])
    _ = _ := by rw [prod_mul_distrib, prod_range_reflect]; simp

private theorem half_wilson (p s : ℕ) [Fact p.Prime] (hp : p=4*s+1) :
    (((2*s).factorial : ℕ) : ZMod p)^2 = -1 := by
  let m := 2*s
  have hpz : (4 : ZMod p)*(s:ZMod p)+1 = 0 := by
    calc _ = (p:ZMod p) := by simpa using congrArg (fun x : ℕ => (x : ZMod p)) hp.symm
         _ = 0 := ZMod.natCast_self p
  have href := reflected p m (fun i => ((m+i : ℕ) : ZMod p)+1)
    (fun i => (i:ZMod p)+1) (by
      intro i hi
      rw [show m-1-i = m-(i+1) by omega, Nat.cast_sub (show i+1 ≤ m by omega)]
      dsimp [m]
      push_cast
      linear_combination hpz)
  have hw := ZMod.wilsons_lemma p
  rw [show p-1=m+m by dsimp [m]; omega,cast_fact,prod_range_add] at hw
  rw [href,← cast_fact] at hw
  have hsign : (-1 : ZMod p)^m = 1 := Even.neg_one_pow (show Even m from ⟨s,by dsimp [m]; omega⟩)
  simpa [hsign,pow_two,m] using hw

private theorem odd_product (p s : ℕ) :
    (∏ i ∈ range s, (2*(i:ZMod p)+1)) * (2:ZMod p)^s * (s.factorial:ZMod p) =
      ((2*s).factorial : ℕ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [prod_range_succ, pow_succ, show 2*(s+1)=2*s+1+1 by omega,
      Nat.factorial_succ (2*s+1), Nat.factorial_succ (2*s), Nat.factorial_succ s]
    push_cast
    linear_combination (2*(s:ZMod p)+1)*(2*(s:ZMod p)+2)*ih

private theorem fourth_product (p s : ℕ) [Fact p.Prime] (hp : p=4*s+1) :
    (∏ k ∈ range s, (4*(k:ZMod p)+3))^4 =
      -((Nat.choose (2*s) s : ℕ) : ZMod p)^2 := by
  have hpz : (4 : ZMod p)*(s:ZMod p)+1 = 0 := by
    calc _ = (p:ZMod p) := by simpa using congrArg (fun x : ℕ => (x : ZMod p)) hp.symm
         _ = 0 := ZMod.natCast_self p
  have href := reflected p s (fun i => 4*(i:ZMod p)+3)
    (fun i => 2*(2*(i:ZMod p)+1)) (by
      intro i hi
      rw [show s-1-i = s-(i+1) by omega, Nat.cast_sub (show i+1 ≤ s by omega)]
      push_cast
      linear_combination hpz)
  rw [prod_mul_distrib] at href
  simp only [prod_const, card_range] at href
  let B := ∏ k ∈ range s, (4*(k:ZMod p)+3)
  let f : ZMod p := s.factorial
  let g : ZMod p := (2*s).factorial
  let Cb : ZMod p := (2*s).choose s
  have hg : B*f=(-1:ZMod p)^s*g := by
    dsimp [B,f,g]
    rw [href,← odd_product p s]
    ring
  have hc : Cb*f^2=g := by
    have hn := Nat.add_choose_mul_factorial_mul_factorial s s
    rw [← two_mul s] at hn
    dsimp [Cb,f,g]
    simpa [pow_two, mul_assoc] using congrArg (fun x : ℕ => (x : ZMod p)) hn
  have hf : f ≠ 0 := by
    dsimp [f]
    intro h
    have hd := (ZMod.natCast_eq_zero_iff s.factorial p).1 h
    have := (Fact.out : p.Prime).dvd_factorial.mp hd
    omega
  have hs : ((-1:ZMod p)^s)^4=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hw : g^2 = -1 := half_wilson p s hp
  change B^4= -Cb^2
  apply mul_right_cancel₀ (pow_ne_zero 4 hf)
  calc
    B^4*f^4 = (B*f)^4 := (mul_pow ..).symm
    _ = g^4 := by rw [hg,mul_pow,hs,one_mul]
    _ = -(g^2) := by linear_combination g^2 * hw
    _ = -Cb^2*f^4 := by rw [← hc]; ring

private noncomputable def Q (p t : ℕ) : Polynomial (ZMod p) :=
  ∏ j ∈ (range t).filter (fun j => j%2=1),
    (1+C (((2*j+1 : ℕ):ZMod p)^2)*X)^2

private theorem lin_coeff {R : Type*} [CommRing R] (u : R) :
    ((1+C u*X : Polynomial R)^2).coeff 2=u^2 := by
  have hd : (1+C u*X : Polynomial R).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le
    · simp
    · exact natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_X_le (R:=R)))
  rw [pow_two, show 2=1+1 by rfl,coeff_mul_add_eq_of_natDegree_le hd hd]
  simp [pow_two,coeff_one]

private theorem coeff_top (p s : ℕ) :
    (Q p (2*s)).coeff (2*s) = (∏ k ∈ range s, (4*(k:ZMod p)+3))^4 := by
  classical
  induction s with
  | zero => simp [Q]
  | succ s ih =>
    let u := (((2*(2*s+1)+1 : ℕ) : ZMod p)^2)
    let L : Polynomial (ZMod p) := 1+C u*X
    have hnext : Q p (2*(s+1)) = L^2* Q p (2*s) := by
      unfold Q
      rw [show 2*(s+1)=2*s+1+1 by omega,range_add_one,filter_insert,
        if_pos (by omega),prod_insert (by simp),range_add_one,filter_insert,if_neg (by omega)]
    have hL : L.natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · simp
      · exact natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_X_le (R:=ZMod p)))
    have hQ : (Q p (2*s)).natDegree ≤ 2*s := (numerator_degree _ _).trans (Nat.sub_le _ _)
    have hL2 : (L^2).natDegree ≤ 2 := natDegree_pow_le.trans (by omega)
    rw [hnext, show 2*(s+1)=2+(2*s) by omega,
      coeff_mul_add_eq_of_natDegree_le hL2 hQ,ih,prod_range_succ]
    have hlc : (L^2).coeff 2=u^2 := lin_coeff u
    rw [hlc]
    dsimp [u]
    push_cast
    ring

private theorem Q_zero (p t : ℕ) : (Q p t).coeff 0 = 1 := by
  change Polynomial.constantCoeff (Q p t) = 1
  rw [Q,map_prod]
  apply prod_eq_one
  intro j _
  rw [map_pow,map_add,map_one,map_mul]
  simp

private theorem first_block_end (p : ℕ) [Fact p.Prime] (ho : Odd p) :
    let t := (p-1)/2
    registered_sum p t = (Q p t).coeff t + (-1:ZMod p)^t := by
  let t := (p-1)/2
  have ht : 0<t := by dsimp [t]; obtain ⟨b,hb⟩ := ho; have := (Fact.out : p.Prime).two_le; omega
  change (∑ i ∈ range (t/t+1), ((-1:ZMod p)^t)^i * (Q p t).coeff (t-i*t)) = (Q p t).coeff t + (-1:ZMod p)^t
  rw [Nat.div_self ht]
  simp [sum_range_succ,Q_zero]

theorem endpoint_nonzero_of_binomial (p : ℕ) [Fact p.Prime] (ho : Odd p)
    (hbin : ∀ s : ℕ, p=4*s+1 → (((2*s).choose s : ℕ):ZMod p) ≠ 1 ∧
                                (((2*s).choose s : ℕ):ZMod p) ≠ -1) :
    registered_sum p ((p-1)/2) ≠ 0 := by
  let t := (p-1)/2
  rw [first_block_end p ho]
  change (Q p t).coeff t + (-1:ZMod p)^t ≠ 0
  by_cases he : Even t
  · obtain ⟨s,hs⟩ := he
    have ht : t=2*s := by omega
    have hp : p=4*s+1 := by
      obtain ⟨k,h⟩ := ho
      dsimp [t] at ht
      omega
    obtain ⟨h1,h2⟩ := hbin s hp
    rw [ht,coeff_top,fourth_product p s hp,Even.neg_one_pow (show Even (2*s) from ⟨s,by omega⟩)]
    intro hz
    have hsq : ((((2*s).choose s : ℕ):ZMod p))^2 = (1:ZMod p)^2 := by linear_combination -hz
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim h1 h2
  · have hodd : Odd t := by simpa using he
    have hdeg : (Q p t).natDegree < t := by
      have hbound := numerator_degree (R:=ZMod p) (fun j => (((2*j+1 : ℕ):ZMod p)^2)) t
      change (Q p t).natDegree ≤ _ at hbound
      obtain ⟨v,hv⟩ := hodd
      omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, zero_add]
    simp

theorem multiples_nonzero {p n : ℕ} [Fact p.Prime] (hp : Odd p) (hn : 0<n)
    (hd : (p-1)/2 ∣ n) (he : registered_sum p ((p-1)/2) ≠ 0) :
    registered_sum p n ≠ 0 := by
  let t := (p-1)/2
  have ht : 0<t := by dsimp [t]; obtain ⟨b,hb⟩ := hp; have := (Fact.out : p.Prime).two_le; omega
  obtain ⟨k,hk⟩ := hd
  change n=t*k at hk
  cases k with
  | zero => simp [hk] at hn
  | succ k =>
    rw [hk]
    suffices h : ∀ j : ℕ, registered_sum p (t*(j+1)) ≠ 0 from h k
    intro j
    induction j with
    | zero => simpa [t] using he
    | succ j ih =>
      rw [Nat.mul_succ,registered_sum_shift p hp _ (by positivity : 0<t*(j+1))]
      exact mul_ne_zero (by simp) ih

/-- Cancellation against the factorial yields a divisor of the reduced numerator. -/
theorem term_dvd_numerator (x : ℚ) (n : ℕ) :
    EulerPrimeAvoidance.term x n ∣ x.num := by
  let m := (2*n).factorial
  change x.num / (x/(m:ℚ)).num ∣ x.num
  have hden : (x/(m:ℚ)).num ∣ x.num := by
    let g := (x.den*(m:ℤ)).gcd x.num
    have hm : 0 < m := Nat.factorial_pos _
    have pos : (0:ℤ)<x.den*(m:ℤ) := by positivity
    have he : (x/(m:ℚ)).num=x.num/(g:ℤ) := by
      rw [Rat.div_def',Rat.num_divInt]
      simp [g,Int.sign_eq_one_of_pos pos]
    rw [he]
    exact ⟨(g:ℤ),(Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)).symm⟩
  exact ⟨(x/(m:ℚ)).num,(Int.ediv_mul_cancel hden).symm⟩

/-- At every positive multiple of the period (p−1)/2, p is absent from the
reduced numerator and the A280443 term. -/
theorem prime_avoids_period_multiples {E c : ℕ → ℚ} (H : EulerPrimeAvoidance.Recurrences E c)
    {p n : ℕ} (hpp : p.Prime) (ho : Odd p) (hn : 0<n) (hd : (p-1)/2 ∣ n) :
    (¬ (p:ℤ) ∣ (c n).num) ∧ (¬ (p:ℤ) ∣ EulerPrimeAvoidance.term (c n) n) := by
  let inst : Fact p.Prime := ⟨hpp⟩
  have hend := endpoint_nonzero_of_binomial p ho (fun _ hp => EulerGaussBound.choose_ne_sign hp)
  have hz := multiples_nonzero ho hn hd hend
  have hnum : ¬ (p:ℤ) ∣ (c n).num := fun h =>
    hz ((OMA.solution E c H.e0 H.e H.c0 H.cstep p n hpp ho hn).1 h)
  exact ⟨hnum, fun h => hnum (h.trans (term_dvd_numerator _ _))⟩

end EulerPeriodEndpoint

#print axioms EulerPeriodEndpoint.prime_avoids_period_multiples
