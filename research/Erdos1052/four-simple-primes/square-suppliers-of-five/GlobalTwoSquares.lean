import SevenProduct
import Mathlib.NumberTheory.SumTwoSquares

/-! A necessary sum-of-two-squares condition on all the components with odd exponent. -/
namespace Erdos1052GlobalTwoSquares
open Erdos1052Seven

abbrev Norm (x : ℕ) : Prop := ∃ u v : ℕ, x = u^2 + v^2

private theorem norm_mul {a b : ℕ} : Norm a → Norm b → Norm (a*b) := by
  rintro ⟨u,v,h⟩ ⟨r,s,k⟩
  exact Nat.sq_add_sq_mul h k

private theorem cancel_norm {a b : ℕ} (ap : 0<a) (bp : 0<b) (na : Norm a)
    (nab : Norm (a*b)) : Norm b := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq q4
  have pr := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨pr⟩
  have eva : Even (padicValNat q a) := by
    by_cases dv : q ∣ a
    · exact Nat.eq_sq_add_sq_iff.mp na q (Nat.mem_primeFactors.mpr ⟨pr,dv,ap.ne'⟩) q4
    · rw [padicValNat.eq_zero_of_not_dvd dv]; exact Even.zero
  have prodMem : q ∈ (a*b).primeFactors := Nat.mem_primeFactors.mpr
    ⟨pr,(Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left b a),(mul_pos ap bp).ne'⟩
  have ev := Nat.eq_sq_add_sq_iff.mp nab q prodMem q4
  rw [padicValNat.mul ap.ne' bp.ne'] at ev
  rw [Nat.even_iff] at eva ev ⊢
  omega

private def piece (p e : ℕ) := if Odd e then p*(1+p^e) else 1

private theorem one_component {p : ℕ} (pp : 0<p) (e : ℕ) :
    ∃ u : ℕ, 0<u ∧ Norm u ∧ u*piece p e = p^e*(1+p^e) := by
  rcases Nat.even_or_odd e with ev|od
  · have notodd : ¬ Odd e := by
      rw [Nat.even_iff] at ev
      rw [Nat.odd_iff]
      omega
    obtain ⟨k,hk⟩ := ev
    refine ⟨p^e*(1+p^e),by positivity,?_,by simp [piece,notodd]⟩
    refine ⟨p^k,(p^k)^2,?_⟩
    rw [hk,pow_add]
    ring
  · obtain ⟨k,hk⟩ := od
    have parity : Odd e := by exact ⟨k,hk⟩
    refine ⟨(p^k)^2,by positivity,⟨p^k,0,by simp⟩,?_⟩
    rw [piece,if_pos parity,hk,show 2*k=k+k by omega,pow_succ,pow_add]
    ring

private theorem peel (S : Finset ℕ) (e : ℕ→ℕ) (hp : ∀p∈S,0<p) :
    ∃ u : ℕ, 0<u ∧ Norm u ∧ u*(∏p∈S, piece p (e p)) = ∏p∈S, p^(e p)*(1+p^(e p)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,⟨1,0,by decide⟩,by simp⟩
  | @insert p S outside ih =>
    obtain ⟨a,ap,na,ha⟩ := one_component (hp p (Finset.mem_insert_self _ _)) (e p)
    obtain ⟨b,bp,nb,hb⟩ := ih (fun q hq => hp q (Finset.mem_insert_of_mem hq))
    refine ⟨a*b,mul_pos ap bp,norm_mul na nb,?_⟩
    rw [Finset.prod_insert outside,Finset.prod_insert outside,←ha,←hb]
    ring

def oddComponents (n : ℕ) := n.primeFactors.filter (fun p => Odd (n.factorization p))
def block (n p : ℕ) := p*(1+p^(n.factorization p))

/-- Full balance forces a sum of two squares after removing every even exponent
and the square part of each odd prime power. -/
theorem odd_component_norm {n : ℕ} (hn : 0<n)
    (balance : ∏p∈n.primeFactors, (1+p^n.factorization p) = 2*n) :
    Norm (∏p∈oddComponents n, block n p) := by
  obtain ⟨u,up,nu,identity⟩ := peel n.primeFactors n.factorization
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have powers : (∏p∈n.primeFactors, p^n.factorization p) = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  have filter : (∏p∈n.primeFactors, piece p (n.factorization p)) =
      ∏p∈oddComponents n, block n p := by
    simp only [oddComponents,Finset.prod_filter,piece,block]
  rw [filter,Finset.prod_mul_distrib,powers,balance] at identity
  refine cancel_norm up ?_ nu ?_
  · apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    unfold block
    positivity
  · rw [identity]
    exact ⟨n,n,by ring⟩

/-- The contributions from 3, 5, 7, and 13, each with exponent one, form
a sum of two squares and can be cancelled simultaneously. -/
theorem four_core_norm {n : ℕ} (hn : 0<n)
    (balance : ∏p∈n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hc : core ⊆ simples n) : Norm (∏p∈oddComponents n \ core, block n p) := by
  have sub : core ⊆ oddComponents n := by
    intro p hp
    obtain ⟨po,pe⟩ := Finset.mem_filter.mp (hc hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase po,by rw [pe]; decide⟩
  have simplify : (∏p∈core,block n p) = ∏p∈core,p*(1+p) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [block,(Finset.mem_filter.mp (hc hp)).2]
  have eq : (∏p∈core,block n p) = 1848^2+504^2 := by rw [simplify]; decide +kernel
  have entire := odd_component_norm hn balance
  rw [← Finset.prod_sdiff (f:=block n) sub, mul_comm] at entire
  apply cancel_norm (a:=∏p∈core,block n p) _ _ ⟨1848,504,eq⟩ entire
  · rw [eq]; decide
  · apply Finset.prod_pos
    intro p hp
    have po := (Finset.mem_sdiff.mp hp).1
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp po).1).pos
    unfold block
    positivity

def residual (n : ℕ) := (oddComponents n \ core) \ {37,67}
def cubeBlockMass : ℕ := 37*(1+37^3)*(67*(1+67^3))

/-- The two cubic blocks can be evaluated before testing the remaining product. -/
theorem cube_residual_norm {n : ℕ} (hn : 0<n)
    (balance : ∏p∈n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hc : core ⊆ simples n) (e37 : n.factorization 37=3) (e67 : n.factorization 67=3) :
    Norm (cubeBlockMass*(∏p∈residual n, block n p)) := by
  let B : Finset ℕ := {37,67}
  have included {p : ℕ} (eq : n.factorization p=3) (out : p∉core) : p∈oddComponents n \ core := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_,by rw [eq]; decide⟩,out⟩
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,eq]; decide
  have sub : B⊆oddComponents n \ core := by
    simp only [B,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨included e37 (by decide),included e67 (by decide)⟩
  have mass : (∏p∈B,block n p)=cubeBlockMass := by norm_num [B,block,e37,e67,cubeBlockMass,Finset.prod_insert]
  have entire := four_core_norm hn balance hc
  rw [←Finset.prod_sdiff (f:=block n) sub,mass,mul_comm] at entire
  exact entire

/-- Two cubic components leave five simultaneous odd valuation demands on
the remaining odd-exponent components. -/
theorem cube_residual_odd {n : ℕ} (hn : 0<n)
    (balance : ∏p∈n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hc : core ⊆ simples n) (e37 : n.factorization 37=3) (e67 : n.factorization 67=3) :
    ∀ q ∈ ({19,31,43,67,4423} : Finset ℕ),
      Odd ((∏p∈residual n, block n p).factorization q) := by
  let R := ∏p∈residual n,block n p
  have rp : 0<R := by
    apply Finset.prod_pos
    intro p hp
    have inOdd := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp inOdd).1).pos
    unfold block
    positivity
  have entire := cube_residual_norm hn balance hc e37 e67
  have tests : ∀q∈({19,31,43,67,4423}:Finset ℕ), q.Prime ∧ q%4=3 ∧ q∣cubeBlockMass ∧ ¬q^2∣cubeBlockMass := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num1, by decide +kernel⟩
  intro q hq
  obtain ⟨prime,q4,dv,notSq⟩ := tests q hq
  have pos : 0<cubeBlockMass := by decide
  have one : cubeBlockMass.factorization q=1 := by
    have low := (prime.pow_dvd_iff_le_factorization pos.ne').mp (show q^1 ∣ cubeBlockMass by simpa using dv)
    have high : ¬2≤cubeBlockMass.factorization q := fun le => notSq ((prime.pow_dvd_iff_le_factorization pos.ne').mpr le)
    omega
  have mem : q∈(cubeBlockMass*R).primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime,dv.trans (dvd_mul_right _ _),(mul_pos pos rp).ne'⟩
  have even := Nat.eq_sq_add_sq_iff.mp entire q mem q4
  rw [←Nat.factorization_def _ prime,Nat.factorization_mul pos.ne' rp.ne',Finsupp.add_apply,one,Nat.even_iff] at even
  change Odd (R.factorization q)
  rw [Nat.odd_iff]
  omega

/-- A third odd-exponent component beyond the four prescribed simple
primes is unavoidable whenever the two cubes occur. -/
theorem third_odd_component {n : ℕ} (hn : 0<n)
    (balance : ∏p∈n.primeFactors, (1+p^n.factorization p) = 2*n)
    (hc : core ⊆ simples n) (e37 : n.factorization 37=3) (e67 : n.factorization 67=3) :
    (residual n).Nonempty := by
  by_contra! empty
  have entry := cube_residual_odd hn balance hc e37 e67 19 (by decide)
  rw [empty] at entry
  simp at entry

end Erdos1052GlobalTwoSquares

#print axioms Erdos1052GlobalTwoSquares.odd_component_norm
#print axioms Erdos1052GlobalTwoSquares.four_core_norm
#print axioms Erdos1052GlobalTwoSquares.cube_residual_odd
#print axioms Erdos1052GlobalTwoSquares.third_odd_component
