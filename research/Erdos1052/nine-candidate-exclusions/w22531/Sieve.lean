import Mathlib

/-! A finite kernel certificate for the ten-million cutoff on the nine-candidate
branch of Erdős 1052. The Fermat order argument is from Mathlib and the smaller
cutoff with its unique-seed argument is due to KevinBigham and the HOMIES BOARD,
upstream PR #92981. -/

namespace Erdos1052SeedCutoff

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

private def squareResidue (s m : ℕ) : ℕ :=
  match s with
  | 0 => 2 % m
  | t+1 => let y := squareResidue t m; (y*y) % m

private theorem squareResidue_eq (s m : ℕ) : squareResidue s m = 2^(2^s)%m := by
  induction s with
  | zero => simp [squareResidue]
  | succ t ih => simp only [squareResidue, ih, ← Nat.mul_mod, pow_succ _ t, pow_mul, sq]

private def step (s : ℕ) := 2^(s+2)

private def candidate (s k : ℕ) : Bool :=
  let r := k * step s + 1
  decide (s = 9 ∨ r < 2097153 ∨ 10000000 ≤ r ∨ r % 3 ≠ 2 ∨ squareResidue s r ≠ r-1)

private def blocks (s : ℕ) := (10000000 / step s) / 128 + 1

private def row (s : ℕ) : Prop :=
  ∀ b : Fin (blocks s), ∀ i : Fin 128, candidate s (128*b.val+i.val) = true

private instance (s : ℕ) : Decidable (row s) := inferInstanceAs (Decidable (∀ b : Fin (blocks s),
  ∀ i : Fin 128, candidate s (128*b.val+i.val) = true))

private theorem checked (s : ℕ) (hs : 6 ≤ s) (ht : s < 22) : row s := by
  interval_cases s <;> decide +kernel

/-- Under ten million, every eligible Fermat prime divisor belongs to F₉.
The test includes composite candidates and uses exact modular squaring. -/
theorem low_factor_index {s z : ℕ} (hs : 6 ≤ s) (hp : z.Prime)
    (hz : 2097153 ≤ z) (ht : z < 10000000) (hm : z%3=2) (hd : z∣Nat.fermatNumber s) : s=9 := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt s z (by omega) hp hd
  change z=k*step s+1 at hk
  have hkpos : 0<k := by
    by_contra! h
    have hzero : k=0 := by omega
    simp [hzero] at hk
    omega
  have hstep : step s ≤ k*step s := Nat.le_mul_of_pos_left _ hkpos
  have hs22 : s<22 := by
    by_contra! h
    have hpow : 2^24 ≤ 2^(s+2) := Nat.pow_le_pow_right (by decide) (by omega)
    change 2^24 ≤ step s at hpow
    omega
  have hstep0 : 0<step s := by exact pow_pos (by decide) _
  have hi : k ≤ 10000000/step s := (Nat.le_div_iff_mul_le hstep0).2 (by omega)
  have hb : k/128 < blocks s := Nat.lt_succ_of_le (Nat.div_le_div_right hi)
  have H := checked s hs hs22 ⟨k/128,hb⟩ ⟨k%128,Nat.mod_lt _ (by decide)⟩
  change candidate s (128*(k/128)+k%128) = true at H
  rw [show 128*(k/128)+k%128=k by omega] at H
  have hres : squareResidue s z = z-1 := by
    rw [squareResidue_eq]
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hd
    change (2^(2^s)+1)%z=0 at hmod
    have hl := Nat.mod_lt (2^(2^s)) (by omega : 0<z)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1<z by omega)] at hmod
    by_cases hlt : 2^(2^s)%z+1<z
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · omega
  simpa [candidate,←hk,hm,hres, Nat.not_lt.mpr hz, Nat.not_le.mpr ht] using H

/-- Exact multiplicative order of 2 at the exceptional prime. -/
theorem seed_order {s z : ℕ} (hp : z.Prime) (hz : 2<z) (hd : z∣Nat.fermatNumber s) :
    orderOf (2 : ZMod z) = 2^(s+1) := by
  let : Fact z.Prime := ⟨hp⟩
  let : Fact (2<z) := ⟨hz⟩
  have hneg : (2:ZMod z)^(2^s) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2^s)+1) z).mpr hd
  apply orderOf_eq_prime_pow
  · rw [hneg]
    exact ZMod.neg_one_ne_one
  · rw [pow_succ,pow_mul,hneg,neg_one_sq]

end Erdos1052SeedCutoff

#print axioms Erdos1052SeedCutoff.low_factor_index
#print axioms Erdos1052SeedCutoff.seed_order
