import FourCoreSurplus
import FourCoreSplit

/-! When 79 occurs cubically and the only extra simple prime is three modulo
four with even excess binary valuation, two further odd-exponent repeated
primes occur in different residue classes. The extra simple prime 103 is a case. -/
namespace Erdos1052Exterior
open Erdos1052Seven

theorem cube79_inert_simple_three_repeated {n a : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) (h24 : 24≤n.factorization 2)
    (allSimple : simples n=insert a core) (a4 : a%4=3)
    (aSurplus : Even ((1+a).factorization 2-1)) (e79 : n.factorization 79=3) :
    79∈repeats n ∧
      ∃q∈exterior n, ∃s∈exterior n,
        q∈repeats n ∧ s∈repeats n ∧ q≠79 ∧ s≠79 ∧ q≠s ∧
        q%12=7 ∧ s%12=1 ∧ Odd (bonus n q) ∧
        Odd (n.factorization q) ∧ Odd (n.factorization s) := by
  have rep79 := mem_repeat_of_exp (by decide : Nat.Prime 79) (by decide) (by omega : 2≤n.factorization 79)
  have ext79 : 79∈exterior n := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp rep79).1,by decide⟩
  have b79 : bonus n 79=3 := by rw [bonus,dyadic,e79]; decide +kernel
  obtain ⟨q,eq,q79,bq⟩ := second_bonus hn bal hc h24 ext79 (by rw [b79]; decide)
  obtain ⟨q4,oq⟩ := bonus_shape eq bq
  have q3 := exterior_mod_three hn bal hc eq oq
  have q12 : q%12=7 := by omega
  obtain ⟨s,es,s12,os⟩ := four_core_split hn bal hc h24
  have ea : n.factorization a=1 :=
    (Finset.mem_filter.mp (show a∈simples n by rw [allSimple]; exact Finset.mem_insert_self ..)).2
  have qa : q≠a := by
    rintro rfl
    rw [bonus,dyadic,ea,pow_one] at bq
    exact (Nat.not_even_iff_odd.mpr bq) aSurplus
  have repeated {p : ℕ} (pm : p∈exterior n) (ne : p≠a) : p∈repeats n := by
    obtain ⟨oddPrime,out⟩ := Finset.mem_sdiff.mp pm
    have nonzero : n.factorization p≠0 := by
      rw [←Finsupp.mem_support_iff,Nat.support_factorization]
      exact Finset.mem_of_mem_erase oddPrime
    have nonsimple : n.factorization p≠1 := by
      intro one
      have simple : p∈simples n := Finset.mem_filter.mpr ⟨oddPrime,one⟩
      rw [allSimple,Finset.mem_insert] at simple
      exact simple.elim ne out
    exact Finset.mem_filter.mpr ⟨oddPrime,by omega⟩
  exact ⟨rep79,q,eq,s,es,repeated eq qa,repeated es (by omega),q79,by omega,by omega,
    q12,s12,bq,oq,os⟩

theorem high_gain_103_three_repeated {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) (h24 : 24≤n.factorization 2)
    (allSimple : simples n=insert 103 core) (e79 : n.factorization 79=3) :
    79∈repeats n ∧
      ∃q∈exterior n, ∃s∈exterior n,
        q∈repeats n ∧ s∈repeats n ∧ q≠79 ∧ s≠79 ∧ q≠s ∧
        q%12=7 ∧ s%12=1 ∧ Odd (bonus n q) ∧
        Odd (n.factorization q) ∧ Odd (n.factorization s) :=
  cube79_inert_simple_three_repeated hn bal hc h24 allSimple (by decide) (by decide +kernel) e79

#print axioms cube79_inert_simple_three_repeated
#print axioms high_gain_103_three_repeated
end Erdos1052Exterior
