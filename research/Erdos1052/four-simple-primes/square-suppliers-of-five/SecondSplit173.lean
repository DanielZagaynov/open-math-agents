import FourCoreSplit

/-! Even-exponent exterior primes congruent to three modulo four require
enough mass from exterior odd-exponent primes congruent to one modulo four.
In the 173-square branch this forces a second split source besides 37. -/
namespace Erdos1052Exterior
open Erdos1052Seven
open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R2

def inertExterior (n : ℕ) := (exterior n).filter (fun p => p%4=3)
def inertOdd (n : ℕ) := (inertExterior n).filter (fun p => Odd (n.factorization p))
def inertEven (n : ℕ) := inertExterior n \ inertOdd n
def splitOdd (n : ℕ) := (exterior n).filter (fun p => p%4=1 ∧ Odd (n.factorization p))

private theorem source_partition {n p q : ℕ} (hn : 0<n)
    (bal : ∏r∈n.primeFactors,(1+r^n.factorization r)=2*n) (hc : core⊆simples n)
    (pn : p∈n.primeFactors) (qm : q∈inertExterior n) (dv : q∣1+p^n.factorization p) :
    p∈inertOdd n ∪ splitOdd n := by
  obtain ⟨extq,qi⟩ := Finset.mem_filter.mp qm
  obtain ⟨qo,qc⟩ := Finset.mem_sdiff.mp extq
  have qp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase qo)
  have od : Odd (n.factorization p) := Nat.not_even_iff_odd.mp
    (fun even => Erdos1052CubeData.inert_no_even qp qi even dv)
  have p2 : p≠2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr od
      (Partial1052.parity_of_two_and_exclusion_of_eleven n hn bal
        (Finset.mem_filter.mp (hc (by decide : 3∈core))).2
        (Finset.mem_filter.mp (hc (by decide : 5∈core))).2).1
  have pc : p∉core := by
    intro h
    rw [(Finset.mem_filter.mp (hc h)).2,pow_one] at dv
    have div : 1+p∣168 := by
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide
    have q168 := Nat.mem_primeFactors.mpr ⟨qp,dv.trans div,(by decide : 168≠0)⟩
    rw [show (168:ℕ).primeFactors={2,3,7} by decide +kernel] at q168
    simp only [Finset.mem_insert,Finset.mem_singleton] at q168
    rcases q168 with rfl|rfl|rfl
    · exact (by decide : ¬2%4=3) qi
    · exact qc (by decide)
    · exact qc (by decide)
  have pe : p∈exterior n := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨p2,pn⟩,pc⟩
  have po := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors pn).odd_of_ne_two p2)
  by_cases pi : p%4=3
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pe,pi⟩,od⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pe,by omega,od⟩)

theorem inert_even_budget {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n) (hc : core⊆simples n) :
    (∏q∈inertEven n,q^n.factorization q) ≤
      ∏p∈splitOdd n, (1+p^n.factorization p)/2 := by
  classical
  let f := fun p : ℕ => p^n.factorization p
  let g := fun p : ℕ => (1+f p)/2
  let W := inertExterior n
  let A := inertOdd n
  let S := splitOdd n
  let T := A∪S
  let X := ∏q∈W,f q
  let G := ∏p∈T,g p
  let H := ∏p∈n.primeFactors\T,(1+f p)
  have Wsub : W⊆odds n := fun p hp => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have Asub : A⊆W := Finset.filter_subset _ _
  have Tsub : T⊆odds n := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha|hs
    · exact Wsub (Asub ha)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hs).1).1
  have At : Disjoint A S := Finset.disjoint_left.mpr (by
    intro p ap sp
    have three : p%4=3 := (Finset.mem_filter.mp (Asub ap)).2
    have one : p%4=1 := (Finset.mem_filter.mp sp).2.1
    omega)
  have Tn : T⊆n.primeFactors := fun p hp => Finset.mem_of_mem_erase (Tsub hp)
  have Wn : W⊆n.primeFactors := fun p hp => Finset.mem_of_mem_erase (Wsub hp)
  have fp (p : ℕ) (pm : p∈odds n) : 1<f p := by
    have pn := Finset.mem_of_mem_erase pm
    have nonzero : n.factorization p≠0 := by
      rw [←Finsupp.mem_support_iff,Nat.support_factorization]; exact pn
    exact one_lt_pow₀ (Nat.prime_of_mem_primeFactors pn).one_lt nonzero
  have mult (p : ℕ) (pm : p∈T) : 1+f p=2*g p := by
    have odd : Odd (f p) := ((Nat.prime_of_mem_primeFactors (Tn pm)).odd_of_ne_two (Finset.mem_erase.mp (Tsub pm)).1).pow
    obtain ⟨k,hk⟩ := odd
    dsimp only [g]
    omega
  have xd : X∣n := (Finset.prod_dvd_prod_of_subset W n.primeFactors f Wn).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn.ne').symm)
  have whole : 2*n=H*(2^T.card*G) := by
    rw [←bal,←Finset.prod_sdiff (f:=fun p => 1+f p) Tn]
    congr 1
    calc
      (∏p∈T,(1+f p)) = ∏p∈T,(2*g p) := Finset.prod_congr rfl mult
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [G]
  have divides : X∣H*(2^T.card*G) := whole ▸ xd.trans (dvd_mul_left n 2)
  have cH : Nat.Coprime X H := by
    apply Nat.Coprime.prod_left
    intro q qm
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p pm
    obtain ⟨pn,pt⟩ := Finset.mem_sdiff.mp pm
    exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors (Wn qm))).mpr
      (fun dv => pt (source_partition hn bal hc pn qm dv))
  have c2 : Nat.Coprime X 2 := by
    apply Nat.Coprime.prod_left
    intro q qm
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Wn qm)) Nat.prime_two).mpr
      (Finset.mem_erase.mp (Wsub qm)).1).pow_left _
  have xg := (c2.pow_right _).dvd_of_dvd_mul_left (cH.dvd_of_dvd_mul_left divides)
  have gp : 0<G := Finset.prod_pos fun p hp => by
    have := fp p (Tsub hp)
    dsimp only [g]; omega
  have le := Nat.le_of_dvd gp xg
  change (∏q∈W,f q) ≤ ∏p∈A∪S,g p at le
  rw [←Finset.prod_sdiff (f:=f) Asub,Finset.prod_union At] at le
  have bounds : (∏p∈A,g p) ≤ ∏p∈A,f p := by
    apply Finset.prod_le_prod'
    intro p hp
    have := fp p (Wsub (Asub hp))
    dsimp only [g]; omega
  have finish := le.trans (Nat.mul_le_mul_right (∏p∈S,g p) bounds)
  rw [Nat.mul_comm (∏p∈A,f p)] at finish
  have pos : 0<∏p∈A,f p := Finset.prod_pos (fun p ap => (fp p (Wsub (Asub ap))).le.trans_lt' (by decide))
  exact Nat.le_of_mul_le_mul_right finish pos

theorem second_split_173 {n : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) :
    ∃p∈exterior n,p≠37 ∧ p%12=1 ∧ Odd (n.factorization p) := by
  classical
  have e37 := (Erdos1052CubeData.forced_cubes h hr er).1
  have five : 5∣1+173^n.factorization 173 := by rw [er]; decide
  have small := Erdos1052SmallCore.mandatory_small h.pos h.balance h.simple_core h.binary h.low hr er five
  have e11 : n.factorization 11=2 :=
    small 11 (Or.inl rfl) (by decide +kernel)
  have more := Erdos1052FixedCore.mandatory_three h.pos h.balance h.simple_core h.binary h.low hr er (by decide) five
  have e31 := more 31 (by decide : 31∈({29,31,41}:Finset ℕ))
  have even_mem (p : ℕ) (prime : p.Prime) (out : p∉core) (pi : p%4=3)
      (exp : n.factorization p=2) : p∈inertEven n := by
    have ne2 : p≠2 := by rintro rfl; exact (by decide : ¬2%4=3) pi
    have ext : p∈exterior n := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (mem_repeat_of_exp prime ne2 exp.ge)).1,out⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨ext,pi⟩,?_⟩
    intro inc
    have odd := (Finset.mem_filter.mp inc).2
    rw [exp] at odd
    exact (by decide : ¬Odd (2:ℕ)) odd
  have sub : ({11,31}:Finset ℕ)⊆inertEven n := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨even_mem 11 (by decide) (by decide) (by decide) e11,even_mem 31 (by decide) (by decide) (by decide) e31⟩
  let f := fun p => p^n.factorization p
  have pos : 0<∏p∈inertEven n,f p := Finset.prod_pos (fun p pm => by
    have ext := (Finset.mem_filter.mp (Finset.mem_sdiff.mp pm).1).1
    have pp := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ext).1)).pos
    exact pow_pos pp _)
  have lower := Nat.le_of_dvd pos (Finset.prod_dvd_prod_of_subset _ _ f sub)
  have numeric : (∏p∈({11,31}:Finset ℕ),f p)=116281 := by norm_num [f,Finset.prod_insert,e11,e31]
  rw [numeric] at lower
  by_contra missing
  have one : splitOdd n ⊆ {37} := by
    intro p pm
    obtain ⟨ext,one,odd⟩ := Finset.mem_filter.mp pm
    have mod3 := exterior_mod_three h.pos h.balance h.simple_core ext odd
    by_contra outside
    exact missing ⟨p,ext,by simpa using outside,by omega,odd⟩
  have s37 : 37∈splitOdd n := by
    have eq : 2≤n.factorization 37 := by omega
    have oe : 37∈exterior n := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_filter.mp (mem_repeat_of_exp (by decide : Nat.Prime 37) (by decide) eq)).1,by decide⟩
    exact Finset.mem_filter.mpr ⟨oe,by decide,by rw [e37]; decide⟩
  have same := Finset.Subset.antisymm one (Finset.singleton_subset_iff.mpr s37)
  have upper := inert_even_budget h.pos h.balance h.simple_core
  rw [same,Finset.prod_singleton,e37] at upper
  exact (by decide : ¬116281≤(1+37^3)/2) (lower.trans upper)

#print axioms inert_even_budget
#print axioms second_split_173
end Erdos1052Exterior
