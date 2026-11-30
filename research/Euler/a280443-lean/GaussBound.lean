import Mathlib

namespace EulerGaussBound

open Finset

private def value {p : ℕ} [Fact p.Prime] (s : ℕ) (x : (ZMod p)ˣ) : ZMod p :=
  (((x : ZMod p)^2-1) * (x : ZMod p))^(2*s)

private theorem field_sum {p s : ℕ} [Fact p.Prime] (hp : p=4*s+1) (hs : 0<s) :
    (∑ x : (ZMod p)ˣ, value s x) =
      -((-1 : ZMod p)^s * ((2*s).choose s : ℕ)) := by
  classical
  let c (i : ℕ) : ZMod p := (-1 : ZMod p)^(2*s-i) * ((2*s).choose i : ℕ)
  have expand (x : (ZMod p)ˣ) :
      value s x = ∑ i ∈ range (2*s+1), c i * (x : ZMod p)^(2*i+2*s) := by
    rw [value, mul_pow, sub_eq_add_neg, add_pow, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    dsimp [c]
    rw [pow_add, pow_mul]
    ring
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [← mul_sum, FiniteField.sum_pow_units, ZMod.card]
  rw [sum_eq_single s]
  · simp [c, hp, show 2*s-s=s by omega, show 2*s+2*s=4*s by omega]
  · intro b hb hbs
    have hb' := mem_range.mp hb
    have hd : ¬ p-1 ∣ 2*b+2*s := by
      rintro ⟨k,hk⟩
      have he : p-1 = 4*s := by omega
      rw [he] at hk
      by_cases hk2 : 2 ≤ k
      · have h := Nat.mul_le_mul_left (4*s) hk2
        omega
      · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · exact (show 2*b+2*s ≠ 0 by omega) (by simpa using hk)
        · rw [Nat.mul_one] at hk
          omega
    simp [hd]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem avoid_signs {p s : ℕ} [Fact p.Prime] (hp : p=4*s+1) (hs : 0<s) :
    (∑ x : (ZMod p)ˣ, value s x) ≠ 1 ∧ (∑ x : (ZMod p)ˣ, value s x) ≠ -1 := by
  classical
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hdiff : (-1 : (ZMod p)ˣ) ≠ 1 := by
    intro h
    have he := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h
    change -(1 : ZMod p) = 1 at he
    apply hp2
    linear_combination -he
  let R : Finset (ZMod p)ˣ := (univ.erase 1).erase (-1)
  have hcard : R.card = p-3 := by
    have hm : (-1 : (ZMod p)ˣ) ∈ univ.erase 1 := by simp [hdiff]
    rw [show R = (univ.erase 1).erase (-1) from rfl, card_erase_of_mem hm,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_units, ZMod.card]
    omega
  have hform (x : (ZMod p)ˣ) (hx : x ∈ R) :
      value s x = 1 ∨ value s x = -1 := by
    have hx' := mem_erase.mp hx
    have hx'' := mem_erase.mp hx'.2
    let y : ZMod p := ((x : ZMod p)^2-1) * (x : ZMod p)
    have hy : y ≠ 0 := by
      refine mul_ne_zero (sub_ne_zero.mpr ?_) x.ne_zero
      intro h
      obtain h|h := sq_eq_one_iff.mp h
      · exact hx''.1 (Units.ext h)
      · exact hx'.1 (Units.ext h)
    apply sq_eq_one_iff.mp
    change (y^(2*s))^2 = 1
    rw [← pow_mul, show 2*s*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hy
  have restrict_sum : ∑ x : (ZMod p)ˣ, value s x = ∑ x ∈ R, value s x := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    have hx' : x = -1 ∨ x = 1 := by
      by_contra! h
      exact hx (mem_erase.mpr ⟨h.1, mem_erase.mpr ⟨h.2,mem_univ _⟩⟩)
    rcases hx' with rfl | rfl <;> simp [value, show 2*s ≠ 0 by omega]
  let A := (R.filter (fun x => value s x = 1)).card
  have ha : A ≤ R.card := card_filter_le _ _
  let Z : ℤ := 2*(A:ℤ)-(R.card:ℤ)
  have sumrep : ∑ x : (ZMod p)ˣ, value s x = (Z : ZMod p) := by
    rw [restrict_sum]
    calc
      _ = ∑ x ∈ R, ((if value s x=1 then (2 : ZMod p) else 0)-1) := by
        apply sum_congr rfl
        intro x hx
        rcases hform x hx with h|h
        · rw [h,if_pos rfl]; ring
        · have hne : value s x ≠ 1 := by
            intro hf
            apply hp2
            linear_combination h-hf
          rw [if_neg hne,h]; ring
      _ = _ := by
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]
        simp [Z,A, nsmul_eq_mul, mul_comm]
  have eZ : Even Z := by
    dsimp [Z]
    rw [hcard]
    have hpc : ((p-3 : ℕ) : ℤ) = 4*(s:ℤ)-2 := by omega
    rw [hpc]
    exact ⟨(A:ℤ)-2*s+1,by ring⟩
  have low : -(p:ℤ)+3 ≤ Z := by
    dsimp [Z]; rw [hcard]; omega
  have high : Z ≤ (p:ℤ)-3 := by
    dsimp [Z]; rw [hcard] at *; omega
  have no_sign (e : ℤ) (he : e = 1 ∨ e = -1) : (Z : ZMod p) ≠ (e : ZMod p) := by
    intro hv
    have div : (p : ℤ) ∣ Z-e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa using sub_eq_zero.mpr hv)
    have eq := Int.eq_zero_of_abs_lt_dvd div (by rw [abs_lt]; rcases he with rfl|rfl <;> omega)
    rcases he with rfl|rfl <;> obtain ⟨k,hk⟩ := eZ <;> omega
  rw [sumrep]
  exact ⟨by simpa using no_sign 1 (Or.inl rfl), by simpa using no_sign (-1) (Or.inr rfl)⟩

/-- For primes p=4s+1 the central binomial coefficient of row 2s
is neither of the two unit signs modulo p. -/
theorem choose_ne_sign {p s : ℕ} [Fact p.Prime] (hp : p=4*s+1) :
    ((2*s).choose s : ZMod p) ≠ 1 ∧ ((2*s).choose s : ZMod p) ≠ -1 := by
  have hs : 0<s := by have := (Fact.out : p.Prime).two_le; omega
  have h := avoid_signs hp hs
  rw [field_sum hp hs] at h
  rcases neg_one_pow_eq_or (ZMod p) s with e|e <;> rw [e] at h
  · simp only [one_mul] at h
    exact ⟨fun h1 => h.2 (by rw [h1]), fun hm => h.1 (by rw [hm,neg_neg])⟩
  · simpa using h

end EulerGaussBound

#print axioms EulerGaussBound.choose_ne_sign
