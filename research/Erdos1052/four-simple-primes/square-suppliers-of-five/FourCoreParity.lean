import ExteriorPrimeCut

/-! The parity argument for the exact product identity is adapted from
@Denyven's `UnitaryTenParity.odd_card_of_simple_three_five` in
lefttosolve2/open-math-agents#73186. It specializes @adammcarter's
criterion (#15968) and uses @Salofe's Euler identity (#60352). -/
namespace Erdos1052Exterior
open Erdos1052Seven

theorem card_odd {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    (hc : core⊆simples n) : n.primeFactors.card % 2 = 1 := by
  have v3 := (Finset.mem_filter.mp (hc (by decide : 3∈core))).2
  have v5 := (Finset.mem_filter.mp (hc (by decide : 5∈core))).2
  have mem {p : ℕ} (v : n.factorization p=1) : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, v]; decide
  have hm3 := mem v3
  have hm5 : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide,mem v5⟩
  let R := (n.primeFactors.erase 3).erase 5
  let f := fun p : ℕ => p ^ n.factorization p
  have f3 : f 3=3 := by simp [f,v3]
  have f5 : f 5=5 := by simp [f,v5]
  have ordinary : f 3*(f 5*∏ p ∈ R,f p) = n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ f hm5, Finset.mul_prod_erase _ f hm3]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have shifted : (1+f 3)*((1+f 5)*∏ p ∈ R,(1+f p)) = 2*n := by
    dsimp only [R]
    rw [Finset.mul_prod_erase _ (fun p => 1+f p) hm5, Finset.mul_prod_erase _ (fun p => 1+f p) hm3]
    exact bal
  rw [f3,f5] at ordinary shifted
  have balance : 4*(∏ p ∈ R,(1+f p)) = 5*(∏ p ∈ R,f p) := by omega
  have noP : ¬ 3 ∣ ∏ p ∈ R,f p := by
    intro div
    obtain ⟨q,hq,hpow⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff f).mp div
    have hq3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp
      (Nat.prime_three.dvd_of_dvd_pow hpow)).symm
  have noQ : ¬ 3 ∣ ∏ p ∈ R,(1+f p) := by
    intro div
    have both : 3 ∣ 5*(∏ p ∈ R,f p) := balance ▸ dvd_mul_of_dvd_right div 4
    exact noP ((Nat.prime_three.dvd_mul.mp both).resolve_left (by decide))
  have residues : ∀ p ∈ R, f p ≡ 1 [MOD 3] := by
    intro p hp
    have nonzero : ¬3 ∣ f p := fun h => noP (h.trans (Finset.dvd_prod_of_mem f hp))
    have nonzero' : ¬3 ∣ 1+f p := fun h => noQ (h.trans (Finset.dvd_prod_of_mem (fun q => 1+f q) hp))
    change f p % 3 = 1 % 3
    omega
  have pmod : (∏ p ∈ R,f p) ≡ 1 [MOD 3] := Nat.ModEq.prod_one residues
  have qmod : (∏ p ∈ R,(1+f p)) ≡ 2^R.card [MOD 3] := by
    have each : ∀ p ∈ R, 1+f p ≡ 2 [MOD 3] := fun p hp => (residues p hp).add_left 1
    simpa only [Finset.prod_const] using Nat.ModEq.prod each
  have left := (show 4 ≡ 1 [MOD 3] by decide).mul qmod
  have right := (show 5 ≡ 2 [MOD 3] by decide).mul pmod
  have power : 2^R.card ≡ 2 [MOD 3] := by
    have joined : 1*(2^R.card) ≡ 2*1 [MOD 3] := left.symm.trans (by rw [balance]; exact right)
    simpa only [one_mul,mul_one] using joined
  have oddR : R.card%2=1 := by
    by_contra bad
    have ev : R.card=2*(R.card/2) := by omega
    have one : 2^R.card ≡ 1 [MOD 3] := by
      rw [ev,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow (R.card/2)
    exact (by decide : ¬(1:ℕ) ≡ 2 [MOD 3]) (one.symm.trans power)
  dsimp only [R] at oddR
  rw [Finset.card_erase_of_mem hm5, Finset.card_erase_of_mem hm3] at oddR
  omega

#print axioms card_odd

end Erdos1052Exterior
