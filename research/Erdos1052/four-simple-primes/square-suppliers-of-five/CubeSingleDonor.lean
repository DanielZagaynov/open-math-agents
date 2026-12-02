import GlobalTwoSquares
import SevenSupport

/-! An isolated extra simple component must supply a large explicit divisor. -/
namespace Erdos1052GlobalTwoSquares
open Erdos1052Seven

private theorem no_even_67 {p e : ℕ} (ev : Even e) : ¬67 ∣ 1+p^e := by
  obtain ⟨m,rfl⟩ := ev
  have table : ∀x∈Finset.range 67, (1+x*x)%67≠0 := by decide +kernel
  intro dv
  have eq := Nat.mod_eq_zero_of_dvd dv
  have bad := table ((p^m)%67) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  apply bad
  simpa only [pow_add,Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using eq

private theorem component67 {n t : ℕ} (h : Context n) (e37 : n.factorization 37=3)
    (e67 : n.factorization 67=3) (only : residual n = {t}) (et : n.factorization t=1) :
    67^3 ∣ 1+t := by
  have tm : t∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,et]; decide
  have zero {p : ℕ} (pm : p∈n.primeFactors) (ne : p≠t) : (1+p^n.factorization p).factorization 67=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rcases Nat.even_or_odd (n.factorization p) with ev|od
    · exact no_even_67 ev
    by_cases inCore : p∈core
    · have ep := (Finset.mem_filter.mp (h.simple_core inCore)).2
      rw [ep,pow_one]
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at inCore
      rcases inCore with rfl|rfl|rfl|rfl <;> decide
    by_cases p37 : p=37
    · subst p; rw [e37]; decide
    by_cases p67 : p=67
    · subst p; rw [e67]; decide
    have inRes : p∈residual n := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pm,od⟩,inCore⟩,by simpa using And.intro p37 p67⟩
    rw [only,Finset.mem_singleton] at inRes
    exact (ne inRes).elim
  have sum : (∑p∈n.primeFactors,(1+p^n.factorization p).factorization 67) =
      (1+t^n.factorization t).factorization 67 :=
    Finset.sum_eq_single_of_mem t tm fun p pm ne => zero pm ne
  have total := congrArg (fun m : ℕ => m.factorization 67) h.balance
  change (∏p∈n.primeFactors,(1+p^n.factorization p)).factorization 67 = (2*n).factorization 67 at total
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),sum,
    Nat.factorization_mul (by decide : 2≠0) h.pos.ne',Finsupp.add_apply,e67,et,pow_one] at total
  have two : (2:ℕ).factorization 67=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [two,zero_add] at total
  exact ((by norm_num1 : Nat.Prime 67).pow_dvd_iff_le_factorization (by omega)).mpr total.ge

/-- If the only odd-exponent component left after the two cubes and the four
core primes is a simple prime t, its successor is divisible by the full
67-cube along with four other odd primes and 2. -/
theorem sole_simple_shift {n t : ℕ} (h : Context n) (e37 : n.factorization 37=3)
    (e67 : n.factorization 67=3) (only : residual n={t}) (et : n.factorization t=1) :
    67383737135846 ∣ 1+t := by
  have mem : t∈residual n := by rw [only]; simp
  have ⟨tm,out⟩ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mem).1
  have prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp tm).1
  have ne2 : t≠2 := by rintro rfl; have := h.binary; omega
  have odds : t∈odds n := Finset.mem_erase.mpr ⟨ne2,(Finset.mem_filter.mp tm).1⟩
  have large : 2000000≤t := by
    by_contra! sm
    have := Erdos1052SevenSupport.extra_repeat odds out sm h.low
    omega
  have divides {q : ℕ} (hq : q∈({19,31,43,67,4423}:Finset ℕ)) (pr : q.Prime) (ql : q<2000000) : q∣1+t := by
    have val := cube_residual_odd h.pos h.balance h.simple_core e37 e67 q hq
    rw [only,Finset.prod_singleton,block,et,pow_one] at val
    have pos : 0<(t*(1+t)).factorization q := by
      rw [Nat.odd_iff] at val
      omega
    rcases pr.dvd_mul.mp (Nat.dvd_of_factorization_pos pos.ne') with d|d
    · have eq := (Nat.prime_dvd_prime_iff_eq pr prime).mp d; omega
    · exact d
  have two : 2∣1+t := by obtain ⟨k,hk⟩ := prime.odd_of_ne_two ne2; omega
  have h19 := divides (q:=19) (by decide) (by norm_num1) (by decide)
  have h31 := divides (q:=31) (by decide) (by norm_num1) (by decide)
  have h43 := divides (q:=43) (by decide) (by norm_num1) (by decide)
  have h4423 := divides (q:=4423) (by decide) (by norm_num1) (by decide)
  have h67 := component67 h e37 e67 only et
  have a := (by decide : Nat.Coprime 2 19).mul_dvd_of_dvd_of_dvd two h19
  have b := (by decide : Nat.Coprime (2*19) 31).mul_dvd_of_dvd_of_dvd a h31
  have c := (by decide : Nat.Coprime (2*19*31) 43).mul_dvd_of_dvd_of_dvd b h43
  have d := (by decide : Nat.Coprime (2*19*31*43) (67^3)).mul_dvd_of_dvd_of_dvd c h67
  exact (by decide : Nat.Coprime (2*19*31*43*67^3) 4423).mul_dvd_of_dvd_of_dvd d h4423

end Erdos1052GlobalTwoSquares

#print axioms Erdos1052GlobalTwoSquares.sole_simple_shift
