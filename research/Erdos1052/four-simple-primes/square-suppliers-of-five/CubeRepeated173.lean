import CubeRepeatedLedger

/-! Congruence and shift restrictions for a unique remaining repeated odd exponent. -/
namespace Erdos1052CubeData
open Erdos1052Seven Erdos1052GlobalTwoSquares
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem small_inert_factor {t : ℕ} (pt : t.Prime) (nt : t≠2) :
    shiftedFixed.factorization t≤1 := by
  by_cases d : t∣shiftedFixed
  · have tm := Nat.mem_primeFactors.mpr ⟨pt,d,(by decide : shiftedFixed≠0)⟩
    have manageable : ∀p∈({3,7,17,19,31,43,4423}:Finset ℕ), ¬p^2∣shiftedFixed := by decide +kernel
    have factorList : shiftedFixed.primeFactors = insert 2 ({3,7,17,19,31,43,4423}:Finset ℕ) := by decide +kernel
    rw [factorList,Finset.mem_insert] at tm
    have known := tm.resolve_left nt
    have less : ¬ 2 ≤ shiftedFixed.factorization t := fun H =>
      manageable _ known ((pt.pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr H)
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd d]; decide

theorem repeated_mod_eight {n t : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (one : residual n={t}) (rep : 2≤n.factorization t) : t%8=5 := by
  obtain ⟨e37,e67⟩ := forced_cubes h hr er
  have tm : t∈residual n := by rw [one]; simp
  have ⟨tn,odd⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp tm).1).1
  have pt := Nat.prime_of_mem_primeFactors tn
  have nt : t≠2 := by
    rintro rfl
    obtain ⟨k,r⟩ := binary_four h hr er
    rw [Nat.odd_iff] at odd
    omega
  have t4 : t%4=1 := by
    have tOdd := pt.odd_of_ne_two nt
    rw [Nat.odd_iff] at tOdd
    by_contra ne
    have eq := exact_inert_ledger h hr er one pt (by omega)
    have pw : t∣t^n.factorization t := dvd_pow_self _ (by omega)
    have zero := Nat.factorization_eq_zero_of_not_dvd (show ¬t∣1+t^n.factorization t by
      intro d; exact pt.not_dvd_one ((Nat.dvd_add_iff_left pw).mpr d))
    rw [zero,add_zero] at eq
    have := small_inert_factor pt nt
    omega
  have entire := cube_residual_norm h.pos h.balance h.simple_core e37 e67
  rw [one,Finset.prod_singleton,block] at entire
  by_contra failure
  have t1 : t%8=1 := by omega
  have c8 : Nat.ModEq 8 t 1 := t1
  have pw := c8.pow (n.factorization t)
  rw [one_pow] at pw
  have prodc := c8.mul ((Nat.ModEq.refl 1).add pw)
  change (t*(1+t^n.factorization t))%8=2 at prodc
  obtain ⟨x,y,eq⟩ := entire
  have badSquares : ∀x∈Finset.range 64, ∀y∈Finset.range 64, (x*x+y*y)%64≠48 := by decide +kernel
  apply badSquares (x%64) (Finset.mem_range.mpr (Nat.mod_lt _ (by decide))) (y%64)
    (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reduce : (x*x+y*y)%64=48 := by
    rw [←sq,←sq,←eq]
    change (37767316247224*(t*(1+t^n.factorization t)))%64=48
    omega
  simpa only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod] using reduce

#print axioms repeated_mod_eight
end Erdos1052CubeData
