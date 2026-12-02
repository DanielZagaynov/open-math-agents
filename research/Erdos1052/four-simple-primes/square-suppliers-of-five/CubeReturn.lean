import CubeSingleDonor

/-! The large simple donor must in turn receive its prime from a power
with exponent two modulo four. -/
namespace Erdos1052GlobalTwoSquares
open Erdos1052Seven

theorem sole_simple_mod_eight {n t : ℕ} (h : Context n) (e37 : n.factorization 37=3)
    (e67 : n.factorization 67=3) (only : residual n={t}) (et : n.factorization t=1) : t%8=5 := by
  have huge := Nat.le_of_dvd (by omega : 0<1+t) (sole_simple_shift h e37 e67 only et)
  have mem : t∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,et]; decide
  have pt := Nat.prime_of_mem_primeFactors mem
  have entire := cube_residual_norm h.pos h.balance h.simple_core e37 e67
  rw [only,Finset.prod_singleton,block,et,pow_one] at entire
  have mpos : 0<cubeBlockMass := by decide
  have tpos := pt.pos
  have ipos : 0<1+t := by omega
  have inn := mul_pos tpos ipos
  have t4 : t%4=1 := by
    have odd := pt.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    by_contra ne
    have bad : t%4=3 := by omega
    have primeMem : t∈(cubeBlockMass*(t*(1+t))).primeFactors := Nat.mem_primeFactors.mpr
      ⟨pt,(dvd_mul_right t (1+t)).trans (dvd_mul_left _ _),(mul_pos mpos inn).ne'⟩
    have even := Nat.eq_sq_add_sq_iff.mp entire t primeMem bad
    have mlt : cubeBlockMass<t := by
      have : cubeBlockMass=37767316247224 := by decide
      omega
    have v0 := Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt mpos mlt)
    have v1 := Nat.factorization_eq_zero_of_not_dvd (show ¬t∣1+t by simpa using pt.not_dvd_one)
    rw [←Nat.factorization_def _ pt,Nat.factorization_mul mpos.ne' inn.ne',Finsupp.add_apply,
      v0,Nat.factorization_mul tpos.ne' ipos.ne',Finsupp.add_apply,pt.factorization_self,v1] at even
    norm_num at even
  have badSquares : ∀x∈Finset.range 64, ∀y∈Finset.range 64, (x*x+y*y)%64≠48 := by decide +kernel
  have residues : ∀r∈Finset.range 64, r%4=1 → r%8≠5 → (cubeBlockMass*(r*(1+r)))%64=48 := by decide +kernel
  by_contra not5
  have loc := residues (t%64) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 4∣64)]) (by rwa [Nat.mod_mod_of_dvd _ (by decide : 8∣64)])
  obtain ⟨x,y,eq⟩ := entire
  have neq := badSquares (x%64) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (y%64) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  apply neq
  have eqmod := congrArg (·%64) eq
  simp only [pow_two,Nat.add_mod,Nat.mul_mod,Nat.mod_mod] at eqmod loc ⊢
  exact eqmod.symm.trans loc

private theorem cannot_supply_fourth {t z : ℕ} (pr : t.Prime) (res : t%8=5) : ¬t∣1+z^4 := by
  intro dv
  have : Fact t.Prime := ⟨pr⟩
  have four := (ZMod.natCast_eq_zero_iff (1+z^4) t).mpr dv
  push_cast at four
  have neg : (z:ZMod t)^4 = -1 := by linear_combination four
  have nz : (z:ZMod t)≠0 := by rintro eq; rw [eq] at neg; norm_num at neg
  have eight : (z:ZMod t)^8=1 := by rw [show 8=4*2 by decide,pow_mul,neg]; norm_num
  have k : t-1 = 8*(t/8)+4 := by omega
  have flt := ZMod.pow_card_sub_one_eq_one nz
  rw [k,pow_add,pow_mul,eight,one_pow,one_mul,neg] at flt
  have two : (2:ZMod t)=0 := by linear_combination -flt
  have td : t∣2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by exact_mod_cast two)
  have := Nat.le_of_dvd (by decide : 0<2) td
  omega

theorem return_power {n t : ℕ} (h : Context n) (binary : 4∣n.factorization 2)
    (e37 : n.factorization 37=3) (e67 : n.factorization 67=3)
    (only : residual n={t}) (et : n.factorization t=1) :
    ∃ p∈odds n, n.factorization p%4=2 ∧ t∣1+p^n.factorization p ∧
      2*t≤1+p^n.factorization p := by
  have t8 := sole_simple_mod_eight h e37 e67 only et
  have huge := Nat.le_of_dvd (by omega : 0<1+t) (sole_simple_shift h e37 e67 only et)
  have tm : t∈n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,et]; decide
  have tp := Nat.prime_of_mem_primeFactors tm
  have dv : t∣∏p∈n.primeFactors, (1+p^n.factorization p) := by
    rw [h.balance]; exact (Nat.dvd_of_mem_primeFactors tm).trans (dvd_mul_left n 2)
  obtain ⟨p,pm,supply⟩ := (tp.prime.dvd_finsetProd_iff _).mp dv
  have no4 : ¬4∣n.factorization p := by
    rintro ⟨k,hk⟩
    apply cannot_supply_fourth tp t8 (z:=p^k)
    simpa only [hk,Nat.mul_comm 4 k,pow_mul] using supply
  have p2 : p≠2 := by rintro rfl; exact no4 binary
  have even : Even (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with ev|od
    · exact ev
    have le := Nat.le_of_dvd (by positivity : 0<1+p^n.factorization p) supply
    by_cases ic : p∈core
    · rw [(Finset.mem_filter.mp (h.simple_core ic)).2,pow_one] at le
      simp only [core,Finset.mem_insert,Finset.mem_singleton] at ic
      omega
    by_cases p37 : p=37
    · subst p; rw [e37] at le; omega
    by_cases p67 : p=67
    · subst p; rw [e67] at le; omega
    have rr : p∈residual n := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pm,od⟩,ic⟩,by simpa using And.intro p37 p67⟩
    rw [only,Finset.mem_singleton] at rr
    subst p; rw [et,pow_one] at supply
    exact (tp.not_dvd_one (by simpa using supply)).elim
  have op := (Nat.prime_of_mem_primeFactors pm).odd_of_ne_two p2
  have opow : Odd (p^n.factorization p) := op.pow
  have dv2 : 2 ∣ 1+p^n.factorization p := by obtain ⟨k,hk⟩ := opow; omega
  have cop := (Nat.coprime_primes Nat.prime_two tp).mpr (by omega)
  have product := cop.mul_dvd_of_dvd_of_dvd dv2 supply
  rw [Nat.even_iff] at even
  exact ⟨p,Finset.mem_erase.mpr ⟨p2,pm⟩,by omega,supply,Nat.le_of_dvd (by positivity) product⟩

end Erdos1052GlobalTwoSquares

#print axioms Erdos1052GlobalTwoSquares.sole_simple_mod_eight
#print axioms Erdos1052GlobalTwoSquares.return_power
