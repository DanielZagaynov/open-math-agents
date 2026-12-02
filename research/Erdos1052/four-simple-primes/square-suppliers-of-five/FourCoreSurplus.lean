import FourCoreParity
import FourCoreSplit

/-! Parity of the excess binary valuations of the exterior odd components. -/
namespace Erdos1052Exterior
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

abbrev dyadic (n p : ℕ) := (1+p^n.factorization p).factorization 2
abbrev bonus (n p : ℕ) := dyadic n p-1

theorem unit_dyadic {p e : ℕ} (op : Odd p) (shape : p%4=1 ∨ Even e) :
    (1+p^e).factorization 2=1 := by
  have pw : p^e%4=1 := by
    rcases shape with split|⟨k,eq⟩
    · have v := (show Nat.ModEq 4 p 1 from split).pow e
      rw [one_pow] at v
      exact v
    · have po : Odd (p^k) := op.pow
      rw [Nat.odd_iff] at po
      rw [eq,pow_add,Nat.mul_mod]
      rcases (show p^k%4=1 ∨ p^k%4=3 by omega) with g|g <;> rw [g]
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+p^e≠0)).mp
    (show 2^1∣1+p^e by omega)
  have upper : ¬2≤(1+p^e).factorization 2 := fun ge =>
    (show ¬2^2∣1+p^e by omega) ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+p^e≠0)).mpr ge)
  omega

theorem bonus_shape {n p : ℕ} (pm : p∈exterior n) (bad : Odd (bonus n p)) :
    p%4=3 ∧ Odd (n.factorization p) := by
  have po := (Finset.mem_sdiff.mp pm).1
  have pn := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)).odd_of_ne_two (Finset.mem_erase.mp po).1
  have no : ¬(p%4=1 ∨ Even (n.factorization p)) := by
    intro test
    have u := unit_dyadic pn test
    rw [bonus,dyadic,u] at bad
    exact (by decide : ¬Odd (1-1:ℕ)) bad
  have oo := Nat.odd_iff.mp pn
  exact ⟨by omega,Nat.not_even_iff_odd.mp (fun e => no (Or.inr e))⟩

theorem exterior_bonus_even {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) (h24 : 24≤n.factorization 2) :
    Even (∑p∈exterior n,bonus n p) := by
  have mem2 : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have sub : core⊆odds n := fun p hp => (Finset.mem_filter.mp (hc hp)).1
  have e (p : ℕ) (hp : p∈core) := (Finset.mem_filter.mp (hc hp)).2
  have evena := (Partial1052.parity_of_two_and_exclusion_of_eleven n hn bal (e 3 (by decide)) (e 5 (by decide))).1
  have cards := card_odd hn bal hc
  have cext : (exterior n).card+4+1=n.primeFactors.card := by
    have rem := Finset.card_sdiff_add_card_eq_card sub
    have od := Finset.card_erase_add_one mem2
    change (odds n).card+1=n.primeFactors.card at od
    change (exterior n).card+core.card=(odds n).card at rem
    rw [show core.card=4 by decide] at rem
    omega
  have coreSum : (∑p∈core,dyadic n p)=7 := by
    norm_num [core,dyadic,Finset.sum_insert,e 3 (by decide),e 5 (by decide),e 7 (by decide),e 13 (by decide)]
    decide +kernel
  have zero : dyadic n 2=0 := Nat.factorization_eq_zero_of_not_dvd (by
    intro dv
    have dp : 2∣2^n.factorization 2 := dvd_pow_self _ (by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_left dp).mpr dv))
  have sum := congrArg (fun x : ℕ => x.factorization 2) bal
  change (∏p∈n.primeFactors,(1+p^n.factorization p)).factorization 2=(2*n).factorization 2 at sum
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),Nat.factorization_mul (by decide : 2≠0) hn.ne',
    Finsupp.add_apply,Nat.prime_two.factorization_self] at sum
  change (∑p∈n.primeFactors,dyadic n p)=1+n.factorization 2 at sum
  rw [←Finset.add_sum_erase _ _ mem2,zero,zero_add,←Finset.sum_sdiff (f:=dyadic n) sub,coreSum] at sum
  have each (p : ℕ) (pm : p∈exterior n) : 1+bonus n p=dyadic n p := by
    have po := (Finset.mem_sdiff.mp pm).1
    have op := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)).odd_of_ne_two (Finset.mem_erase.mp po).1
    obtain ⟨k,hk⟩ := (op.pow : Odd (p^n.factorization p))
    have pos := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity : 1+p^n.factorization p≠0)).mp
      (show 2^1∣1+p^n.factorization p by omega)
    change 1+((1+p^n.factorization p).factorization 2-1)=(1+p^n.factorization p).factorization 2
    omega
  have rest : (exterior n).card+(∑p∈exterior n,bonus n p)=∑p∈exterior n,dyadic n p := by
    rw [←Finset.sum_congr rfl each,Finset.sum_add_distrib]; simp
  change (∑p∈exterior n,dyadic n p)+7=1+n.factorization 2 at sum
  rw [Nat.even_iff] at evena ⊢
  omega

theorem second_bonus {n p : ℕ} (hn : 0<n)
    (bal : ∏q∈n.primeFactors,(1+q^n.factorization q)=2*n)
    (hc : core⊆simples n) (h24 : 24≤n.factorization 2) (pm : p∈exterior n) (odd : Odd (bonus n p)) :
    ∃q∈exterior n,q≠p ∧ Odd (bonus n q) := by
  classical
  by_contra absent
  have other : Even (∑q∈(exterior n).erase p,bonus n q) := by
    apply Finset.even_sum
    intro q qm
    obtain ⟨ne,em⟩ := Finset.mem_erase.mp qm
    by_contra e
    exact absent ⟨q,em,ne,Nat.not_even_iff_odd.mp e⟩
  have entire := exterior_bonus_even hn bal hc h24
  rw [←Finset.add_sum_erase _ _ pm,Nat.even_iff] at entire
  rw [Nat.even_iff] at other
  rw [Nat.odd_iff] at odd
  omega

#print axioms exterior_bonus_even
#print axioms second_bonus
end Erdos1052Exterior
