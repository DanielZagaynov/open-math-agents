import Mathlib

/-! Smooth entries at the start of the later block in Erdős problem 931.

The cross-difference argument appears in Venkat, Section 6.1, and in the
project's first reduction. Here the position of the later entry gives a
different bound at each of the first three indices. At separation 100 this
forces a smooth pair at distance one or two, even when other entries have a
prime factor above 100. -/

namespace Erdos931Research
open Finset

def Smooth100 (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 100

theorem factor_bound {n d a b j p : ℕ} (ha : a ≤ d) (hj : j ∈ Icc 1 b)
    (blocks : (∏ i ∈ Icc 1 a, (n + i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors)
    (prime : p.Prime) (divides : p ∣ n + d + j) : p < d + j := by
  have right : p ∈ (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨prime, divides.trans (dvd_prod_of_mem (fun k => n + d + k) hj), ?_⟩
    exact prod_ne_zero_iff.mpr fun k hk => by have := (mem_Icc.mp hk).1; omega
  rw [← blocks] at right
  obtain ⟨i, hi, hiDiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp (Nat.mem_primeFactors.mp right).2.1
  obtain ⟨hi₁, hia⟩ := mem_Icc.mp hi
  have hj₁ := (mem_Icc.mp hj).1
  have bound := Nat.le_of_dvd (by omega : 0 < n + d + j - (n + i)) (Nat.dvd_sub divides hiDiv)
  omega

theorem smooth_neighbors {n d a b : ℕ} (ha : a ≤ d) (hb : 3 ≤ b)
    (blocks : (∏ i ∈ Icc 1 a, (n + i)).primeFactors =
      (∏ k ∈ Icc 1 b, (n + d + k)).primeFactors) :
    (d ≤ 98 → ∀ j ∈ Icc 1 3, Smooth100 (n + d + j)) ∧
    (d ≤ 99 → Smooth100 (n + d + 1) ∧ Smooth100 (n + d + 2)) ∧
    (d ≤ 100 → Smooth100 (n + d + 1) ∧
      (Smooth100 (n + d + 2) ∨ Smooth100 (n + d + 3))) := by
  have bound (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 3) (p : ℕ) (hp : p.Prime)
      (hd : p ∣ n + d + j) : p < d + j :=
    factor_bound ha (mem_Icc.mpr ⟨h₁, h₂.trans hb⟩) blocks hp hd
  have small (j : ℕ) (h₁ : 1 ≤ j) (h₂ : j ≤ 3) (h : d+j ≤ 101) : Smooth100 (n+d+j) := by
    intro p hp hd
    have := bound j h₁ h₂ p hp hd
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hd j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    exact small j h₁ h₂ (by omega)
  · intro hd
    exact ⟨small 1 (by decide) (by decide) (by omega), small 2 (by decide) (by decide) (by omega)⟩
  · intro hd
    refine ⟨small 1 (by decide) (by decide) (by omega), ?_⟩
    by_cases first : Smooth100 (n + d + 2)
    · exact Or.inl first
    · right
      unfold Smooth100 at first
      push Not at first
      obtain ⟨p, hp, hdiv, hbig⟩ := first
      have htop := bound 2 (by decide) (by decide) p hp hdiv
      have heq : p = 101 := by omega
      subst p
      intro q hq hdiv'
      have htop' := bound 3 (by decide) (by decide) q hq hdiv'
      by_contra! large
      have hn : q ≠ 102 := by rintro rfl; exact (by decide : ¬ Nat.Prime 102) hq
      have heq' : q = 101 := by omega
      subst q
      have h01 := Nat.dvd_sub hdiv' hdiv
      rw [show n + d + 3 - (n + d + 2) = 1 by omega] at h01
      exact (by decide : ¬ 101 ∣ 1) h01

end Erdos931Research
