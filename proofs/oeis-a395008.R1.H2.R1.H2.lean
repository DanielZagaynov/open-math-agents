import OMAReductions.R_oeis_a395008_R1_H2_R1
import Mathlib

-- Step oeis-a395008.R1.H2.R1.H2. Credit: @DanielZagaynov.
-- The prime-square step of the reduction by @masmt555, PR 128726.
-- Choose an integral quaternion with scalar coordinate between 0.92 and 0.93 times
-- the square root of the prime. In each of 28 possible boxes for its other three
-- coordinates, a rotation of a seed witness gives the required spread bound.
-- Small primes are verified by a separate finite classification.
-- The embedded three-square theorem is from @amurthy04 (PR 1166) and @ivillar (PR 7792).


-- Step OeisA280831.conjecture.R1.H1: hypothesis H1 of reduction OeisA280831.conjecture.R1
-- Credit: @ivillar. Legendre's three-square theorem (Ankeny's proof via Dirichlet and Minkowski),
-- reused unchanged from the merged proof proofs/OeisA241898.conjecture_2.lean by @amurthy04
-- (PR 1166), namespace renamed. Only the final wrapper is new.

open MeasureTheory

namespace OMA280831H1


/-- `k` is a sum of three squares. -/
def S3 (k : ℕ) : Prop := ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k


/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → S3 m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → S3 k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : S3 m := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : S3 m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


end OMA280831H1

theorem three_squares_four_residues (n : ℕ)
    (h : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n :=
  OMA280831H1.three_squares_of_squarefree OMA280831H1.three_squares_squarefree n (by omega)

/-! Complete an admissible scalar coordinate to a quaternion of prime norm. -/

namespace SphereCert

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = a % 2 := by
  rw [pow_two, Nat.mul_mod a a]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

private theorem sorted_three {x y z n : ℕ} (s : x^2+y^2+z^2=n) :
    ∃ b c d : ℕ, d ≤ c ∧ c ≤ b ∧ b^2+c^2+d^2=n := by
  rcases le_total x y with h | h
  · rcases le_total z x with h' | h'
    · exact ⟨y,x,z,h',h,by omega⟩
    · rcases le_total z y with h'' | h''
      · exact ⟨y,z,x,h',h'',by omega⟩
      · exact ⟨z,y,x,h,h'',by omega⟩
  · rcases le_total z y with h' | h'
    · exact ⟨x,y,z,h',h,by omega⟩
    · rcases le_total z x with h'' | h''
      · exact ⟨x,z,y,h',h'',by omega⟩
      · exact ⟨z,x,y,h,h'',by omega⟩

theorem realize_scalar {p a : ℕ} (hp : p.Prime) (odd : 2<p) (_apos : 0<a)
    (_low : 8464*p≤10000*a^2) (high : 10000*a^2≤8649*p)
    (par : a%2=(p%4)/2) :
    ∃ b c d : ℕ, d≤c ∧ c≤b ∧ a^2+b^2+c^2+d^2=p := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have ha4 := square_mod_four a
  have hle : a^2 ≤ p := by omega
  have sum := Nat.sub_add_cancel hle
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have small : (p-a^2) % 4 = 1 ∨ (p-a^2) % 4 = 2 := by
    rcases hp4 with h | h <;> rw [h] at par <;> omega
  have residues : (p-a^2)%8=1 ∨ (p-a^2)%8=2 ∨ (p-a^2)%8=5 ∨ (p-a^2)%8=6 := by
    have hmod : ((p-a^2)%8)%4 = (p-a^2)%4 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  obtain ⟨x,y,z,hs⟩ := three_squares_four_residues (p-a^2) residues
  obtain ⟨b,c,d,hd,hc,eq⟩ := sorted_three hs
  exact ⟨b,c,d,hd,hc,by omega⟩

end SphereCert

/-! A band of width at least two contains an integer of either parity. -/
namespace SphereCert

theorem large_scalar_band {p : ℕ} (_hp : p.Prime) (hbig : 40000 ≤ p) :
    ∃ a : ℕ, 0<a ∧ 8464*p ≤ 10000*a^2 ∧ 10000*a^2 ≤ 8649*p ∧ a%2=(p%4)/2 := by
  let s : ℝ := Real.sqrt (p:ℝ)
  have sq : s^2 = (p:ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have big : (40000:ℝ) ≤ p := by exact_mod_cast hbig
  have radius : 200 ≤ s := by nlinarith
  let b : ℕ := ⌈92*s/100⌉₊
  have bl : 92*s/100 ≤ (b:ℝ) := Nat.le_ceil _
  have bh : (b:ℝ) < 92*s/100 + 1 := Nat.ceil_lt_add_one (by positivity)
  let a := if b%2=(p%4)/2 then b else b+1
  have parity : a%2=(p%4)/2 := by dsimp [a]; split <;> omega
  have range : b≤a ∧ a≤b+1 := by dsimp [a]; split <;> omega
  have lower : 92*s ≤ 100*(a:ℝ) := by
    have cast : (b:ℝ)≤a := by exact_mod_cast range.1
    linarith
  have upper : 100*(a:ℝ) ≤ 93*s := by
    have cast : (a:ℝ)≤(b:ℝ)+1 := by exact_mod_cast range.2
    linarith
  have lowerSq := pow_le_pow_left₀ (by positivity : 0≤92*s) lower 2
  have upperSq := pow_le_pow_left₀ (by positivity : 0≤100*(a:ℝ)) upper 2
  have lo : (8464:ℝ)*p ≤ 10000*(a:ℝ)^2 := by nlinarith only [lowerSq,sq]
  have hi : (10000:ℝ)*(a:ℝ)^2 ≤ 8649*p := by nlinarith only [upperSq,sq]
  refine ⟨a,?_,by exact_mod_cast lo,by exact_mod_cast hi,parity⟩
  by_contra! z
  have : a=0 := by omega
  rw [this] at lower
  norm_num at lower
  linarith

end SphereCert

/-! Euler's integral quaternion rotation and conversion of its three coordinates
to a nonnegative, decreasing triple of the same squared norm. -/
namespace SphereCert

structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def rot (a b c d : ℤ) (v : Vec) : Vec :=
  ⟨(a^2+b^2-c^2-d^2)*v.x + 2*(b*c-a*d)*v.y + 2*(b*d+a*c)*v.z,
   2*(b*c+a*d)*v.x + (a^2-b^2+c^2-d^2)*v.y + 2*(c*d-a*b)*v.z,
   2*(b*d-a*c)*v.x + 2*(c*d+a*b)*v.y + (a^2-b^2-c^2+d^2)*v.z⟩

def Good (m p : ℕ) : Prop :=
  ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ m*p^2=x^2+y^2+z^2 ∧ 148*(x-z)^2≤81*(m*p^2)

def Fits (lo hi : ℚ) (v : Vec) : Prop :=
  (lo ≤ |(v.x : ℚ)| ∧ lo ≤ |(v.y : ℚ)| ∧ lo ≤ |(v.z : ℚ)|) ∧
  (|(v.x : ℚ)| ≤ hi ∧ |(v.y : ℚ)| ≤ hi ∧ |(v.z : ℚ)| ≤ hi)

theorem rot_norm (a b c d : ℤ) (v : Vec) :
    (rot a b c d v).x^2 + (rot a b c d v).y^2 + (rot a b c d v).z^2 =
    (a^2+b^2+c^2+d^2)^2 * (v.x^2+v.y^2+v.z^2) := by
  unfold rot
  dsimp
  ring

private theorem sorted_coordinates (u v w : ℕ) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ x^2+y^2+z^2=u^2+v^2+w^2 ∧
      (x=u ∨ x=v ∨ x=w) ∧ (z=u ∨ z=v ∨ z=w) := by
  by_cases huv : u ≤ v
  · by_cases hvw : v ≤ w
    · exact ⟨w,v,u,huv,hvw,by ring,by simp,by simp⟩
    · by_cases huw : u ≤ w
      · exact ⟨v,w,u,huw,by omega,by ring,by simp,by simp⟩
      · exact ⟨v,u,w,by omega,huv,by ring,by simp,by simp⟩
  · by_cases huw : u ≤ w
    · exact ⟨w,u,v,by omega,huw,by ring,by simp,by simp⟩
    · by_cases hvw : v ≤ w
      · exact ⟨u,w,v,hvw,by omega,by ring,by simp,by simp⟩
      · exact ⟨u,v,w,by omega,by omega,rfl,by simp,by simp⟩

theorem good_of_band {m p : ℕ} {a b c d : ℤ} {v : Vec} {lo hi : ℚ}
    (hn : a^2+b^2+c^2+d^2=(p:ℤ)) (hv : v.x^2+v.y^2+v.z^2=(m:ℤ))
    (blo : lo ≤ |((rot a b c d v).x : ℚ)| ∧ lo ≤ |((rot a b c d v).y : ℚ)| ∧
      lo ≤ |((rot a b c d v).z : ℚ)|)
    (bhi : |((rot a b c d v).x : ℚ)| ≤ hi ∧ |((rot a b c d v).y : ℚ)| ≤ hi ∧
      |((rot a b c d v).z : ℚ)| ≤ hi)
    (hw : 148*(hi-lo)^2 ≤ 81*(m:ℚ)*(p:ℚ)^2) : Good m p := by
  let t := rot a b c d v
  have hnorm : t.x^2+t.y^2+t.z^2=(p:ℤ)^2*(m:ℤ) := by
    dsimp only [t]
    rw [rot_norm,hn,hv]
  have hs : m*p^2=t.x.natAbs^2+t.y.natAbs^2+t.z.natAbs^2 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [sq_abs,sq_abs,sq_abs,hnorm]
    ring
  obtain ⟨x,y,z,hzy,hyx,he,hx,hz⟩ := sorted_coordinates t.x.natAbs t.y.natAbs t.z.natAbs
  refine ⟨x,y,z,hzy,hyx,hs.trans he.symm,?_⟩
  have lift (n : ℤ) : (n.natAbs:ℚ)=|(n:ℚ)| := calc
    (n.natAbs:ℚ) = ((n.natAbs:ℤ):ℚ) := by simp
    _ = ((|n|:ℤ):ℚ) := by rw [Int.natCast_natAbs]
    _ = |(n:ℚ)| := by norm_cast
  have upper : (x:ℚ) ≤ hi := by
    rcases hx with rfl|rfl|rfl
    · simpa only [lift] using bhi.1
    · simpa only [lift] using bhi.2.1
    · simpa only [lift] using bhi.2.2
  have lower : lo ≤ (z:ℚ) := by
    rcases hz with rfl|rfl|rfl
    · simpa only [lift] using blo.1
    · simpa only [lift] using blo.2.1
    · simpa only [lift] using blo.2.2
  have hxz := hzy.trans hyx
  have nonneg : 0 ≤ (x:ℚ)-z := by exact sub_nonneg.mpr (by exact_mod_cast hxz)
  have width : ((x:ℚ)-z)^2 ≤ (hi-lo)^2 :=
    pow_le_pow_left₀ nonneg (by linarith) 2
  have hrat : 148*((x:ℚ)-z)^2 ≤ 81*((m:ℚ)*(p:ℚ)^2) := by linarith
  exact_mod_cast (show 148*((x-z:ℕ):ℚ)^2 ≤ 81*((m:ℚ)*(p:ℚ)^2) by
    rwa [Nat.cast_sub hxz])

theorem good_of_fits {m p : ℕ} {a b c d : ℤ} {v : Vec} {lo hi : ℚ}
    (hn : a^2+b^2+c^2+d^2=(p:ℤ)) (hv : v.x^2+v.y^2+v.z^2=(m:ℤ))
    (h : Fits lo hi (rot a b c d v)) (hw : 148*(hi-lo)^2 ≤ 81*(m:ℚ)*(p:ℚ)^2) :
    Good m p := good_of_band hn hv h.1 h.2 hw

end SphereCert

/-! Integer interval certificates for rotations with three ordered, nonnegative tail coordinates. -/
namespace SphereCert

structure Box where
  loX : ℕ
  hiX : ℕ
  loY : ℕ
  hiY : ℕ
  loZ : ℕ
  hiZ : ℕ
  deriving DecidableEq, Repr

def InBox (q : Box) (a b c d : ℕ) : Prop :=
  q.loX*a ≤ 1024*b ∧ 1024*b ≤ q.hiX*a ∧ q.loY*a ≤ 1024*c ∧
  1024*c ≤ q.hiY*a ∧ q.loZ*a ≤ 1024*d ∧ 1024*d ≤ q.hiZ*a

instance (q : Box) (a b c d : ℕ) : Decidable (InBox q a b c d) := by
  unfold InBox
  infer_instance

def seeds : List ℕ := [1,5,10,13,25,37,58,85,91,130,157,235,307,357,397,445,802,1258]

structure Seg where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Seg.mem (u : Seg) (s x : ℚ) : Prop := (u.lo : ℚ)*s ≤ x ∧ x ≤ (u.hi : ℚ)*s
def Seg.add (u v : Seg) : Seg := ⟨u.lo+v.lo,u.hi+v.hi⟩
def Seg.neg (u : Seg) : Seg := ⟨-u.hi,-u.lo⟩
def Seg.mulNN (u v : Seg) : Seg := ⟨u.lo*v.lo,u.hi*v.hi⟩
def Seg.smul (k : ℤ) (u : Seg) : Seg :=
  if 0 ≤ k then ⟨k*u.lo,k*u.hi⟩ else ⟨k*u.hi,k*u.lo⟩

private theorem Seg.add_mem {u v : Seg} {s x y : ℚ} (hu : u.mem s x) (hv : v.mem s y) :
    (u.add v).mem s (x+y) := by
  rcases hu with ⟨hl,hh⟩
  rcases hv with ⟨jl,jh⟩
  simp only [Seg.mem,Seg.add,Int.cast_add,add_mul]
  exact ⟨add_le_add hl jl,add_le_add hh jh⟩

private theorem Seg.neg_mem {u : Seg} {s x : ℚ} (hu : u.mem s x) :
    u.neg.mem s (-x) := by
  rcases hu with ⟨hl,hh⟩
  simp only [Seg.mem,Seg.neg,Int.cast_neg,neg_mul,neg_le_neg_iff]
  exact ⟨hh,hl⟩

private theorem Seg.smul_mem {u : Seg} {s x : ℚ} (hu : u.mem s x) (k : ℤ) :
    (Seg.smul k u).mem s ((k:ℚ)*x) := by
  rcases hu with ⟨hl,hh⟩
  by_cases h : 0 ≤ k
  · have hk : (0:ℚ) ≤ k := by exact_mod_cast h
    simp only [Seg.mem,Seg.smul,if_pos h,Int.cast_mul,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hl hk,mul_le_mul_of_nonneg_left hh hk⟩
  · have hk : (k:ℚ) ≤ 0 := by exact_mod_cast (le_of_not_ge h)
    simp only [Seg.mem,Seg.smul,if_neg h,Int.cast_mul,mul_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hh hk,mul_le_mul_of_nonpos_left hl hk⟩

private theorem Seg.mulNN_mem {u v : Seg} {s x y : ℚ} (hs : 0 ≤ s)
    (un : 0 ≤ u.lo) (vn : 0 ≤ v.lo) (hu : u.mem s x) (hv : v.mem s y) :
    (u.mulNN v).mem (s^2) (x*y) := by
  rcases hu with ⟨hl,hh⟩
  rcases hv with ⟨jl,jh⟩
  have un' : (0:ℚ) ≤ u.lo := by exact_mod_cast un
  have vn' : (0:ℚ) ≤ v.lo := by exact_mod_cast vn
  have x0 := (mul_nonneg un' hs).trans hl
  have y0 := (mul_nonneg vn' hs).trans jl
  simp only [Seg.mem,Seg.mulNN,Int.cast_mul]
  constructor
  · calc
      _ = ((u.lo:ℚ)*s)*((v.lo:ℚ)*s) := by ring
      _ ≤ x*y := mul_le_mul hl jl (mul_nonneg vn' hs) x0
  · calc
      x*y ≤ ((u.hi:ℚ)*s)*((v.hi:ℚ)*s) := mul_le_mul hh jh y0 (x0.trans hh)
      _ = _ := by ring

inductive Side where | a | b | c | d deriving DecidableEq, Repr

def Box.seg (q : Box) : Side → Seg
  | .a => ⟨1024,1024⟩
  | .b => ⟨q.loX,q.hiX⟩
  | .c => ⟨q.loY,q.hiY⟩
  | .d => ⟨q.loZ,q.hiZ⟩

def coord (a b c d : ℕ) : Side → ℚ
  | .a => a
  | .b => b
  | .c => c
  | .d => d

private theorem side_mem {q : Box} {a b c d : ℕ} (h : InBox q a b c d) (i : Side) :
    (q.seg i).mem ((a:ℚ)/1024) (coord a b c d i) := by
  obtain ⟨b0,b1,c0,c1,d0,d1⟩ := h
  have trans {l h t : ℕ} (hl : l*a ≤ 1024*t) (hh : 1024*t ≤ h*a) :
      (l:ℚ)*((a:ℚ)/1024) ≤ t ∧ (t:ℚ) ≤ (h:ℚ)*((a:ℚ)/1024) := by
    have h0 : (l:ℚ)*a ≤ 1024*t := by exact_mod_cast hl
    have h1 : (1024:ℚ)*t ≤ h*a := by exact_mod_cast hh
    constructor <;> linarith
  cases i with
  | a => simp [Box.seg,Seg.mem,coord]; ring_nf; simp
  | b => exact_mod_cast trans b0 b1
  | c => exact_mod_cast trans c0 c1
  | d => exact_mod_cast trans d0 d1

inductive Quad where
  | mon (i j : Side)
  | add (x y : Quad)
  | neg (x : Quad)
  | smul (k : ℤ) (x : Quad)
  deriving Repr

def Quad.eval (c : Side → ℚ) : Quad → ℚ
  | .mon i j => c i*c j
  | .add x y => x.eval c + y.eval c
  | .neg x => -x.eval c
  | .smul k x => k*x.eval c

def Quad.enclose (q : Box) : Quad → Seg
  | .mon i j => (q.seg i).mulNN (q.seg j)
  | .add x y => (x.enclose q).add (y.enclose q)
  | .neg x => (x.enclose q).neg
  | .smul k x => Seg.smul k (x.enclose q)

theorem Quad.sound {q : Box} {a b c d : ℕ} (h : InBox q a b c d) (e : Quad) :
    (e.enclose q).mem (((a:ℚ)/1024)^2) (e.eval (coord a b c d)) := by
  induction e with
  | mon i j =>
    apply Seg.mulNN_mem (by positivity) _ _ (side_mem h i) (side_mem h j)
    · cases i <;> simp [Box.seg]
    · cases j <;> simp [Box.seg]
  | add x y ix iy => exact Seg.add_mem ix iy
  | neg x ih => exact Seg.neg_mem ih
  | smul k x ih => exact Seg.smul_mem ih k

end SphereCert

/-! Nonempty orientation boxes in the finite covering tree. -/
namespace SphereCert

def activeBox : ℕ → Box
  | 0 => ⟨128,192,192,256,128,256⟩
  | 1 => ⟨192,256,128,256,128,256⟩
  | 2 => ⟨0,128,128,256,256,512⟩
  | 3 => ⟨128,256,128,256,256,384⟩
  | 4 => ⟨128,256,256,384,0,256⟩
  | 5 => ⟨192,256,256,320,256,384⟩
  | 6 => ⟨320,384,0,64,64,128⟩
  | 7 => ⟨320,384,64,128,0,128⟩
  | 8 => ⟨256,384,0,128,128,256⟩
  | 9 => ⟨256,384,128,256,0,256⟩
  | 10 => ⟨400,416,0,32,0,32⟩
  | 11 => ⟨384,416,0,32,32,64⟩
  | 12 => ⟨384,416,32,64,0,64⟩
  | 13 => ⟨416,432,0,32,0,32⟩
  | 14 => ⟨432,440,0,16,0,16⟩
  | 15 => ⟨432,448,0,16,16,32⟩
  | 16 => ⟨432,448,16,32,0,32⟩
  | 17 => ⟨416,448,0,32,32,64⟩
  | 18 => ⟨416,448,32,64,0,64⟩
  | 19 => ⟨384,448,0,64,64,128⟩
  | 20 => ⟨384,448,64,128,0,128⟩
  | 21 => ⟨384,512,0,128,128,256⟩
  | 22 => ⟨384,512,128,256,0,256⟩
  | 23 => ⟨256,320,128,256,256,384⟩
  | 24 => ⟨320,384,128,256,256,384⟩
  | 25 => ⟨256,384,256,384,0,128⟩
  | 26 => ⟨256,320,256,384,128,256⟩
  | 27 => ⟨320,384,256,384,128,256⟩
  | _ => ⟨0,0,0,0,0,0⟩

end SphereCert

/-! Transfer an integral box certificate to the scaled rational quaternion. -/
namespace SphereCert

theorem scaled_good {m p : ℕ} {A B C D : ℤ} {v : Vec} {L U N : ℤ} {s : ℚ}
    (hn : A^2+B^2+C^2+D^2=(p:ℤ)) (hv : v.x^2+v.y^2+v.z^2=(m:ℤ))
    (hfits : Fits ((L:ℚ)*s) ((U:ℚ)*s) (rot A B C D v))
    (hs : 0 ≤ s) (hN : 0 ≤ N) (hP : (N:ℚ)*s ≤ p)
    (hw : 148*(U-L)^2≤81*(m:ℤ)*N^2) : Good m p := by
  apply good_of_fits hn hv hfits
  have base : 148*((U:ℚ)-(L:ℚ))^2 ≤ 81*(m:ℚ)*(N:ℚ)^2 := by exact_mod_cast hw
  have pos : (0:ℚ) ≤ N := by exact_mod_cast hN
  have sq := pow_le_pow_left₀ (mul_nonneg pos hs) hP 2
  calc
    148*((U:ℚ)*s - (L:ℚ)*s)^2 = (148*((U:ℚ)-(L:ℚ))^2)*s^2 := by ring
    _ ≤ (81*(m:ℚ)*(N:ℚ)^2)*s^2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
    _ = (81*(m:ℚ))*((N:ℚ)*s)^2 := by ring
    _ ≤ (81*(m:ℚ))*(p:ℚ)^2 := mul_le_mul_of_nonneg_left sq (by positivity)

end SphereCert

/-! Rotation formulas and soundness of the integer interval tests. -/
namespace SphereCert

structure Triple (α : Type) where
  x : α
  y : α
  z : α

private def qdot (v : Vec) (e f g : Quad) : Quad :=
  .add (.add (.smul v.x e) (.smul v.y f)) (.smul v.z g)

def forms (v : Vec) (tr : Bool) : Triple Quad :=
  let aa := Quad.mon .a .a
  let bb := Quad.mon .b .b
  let cc := Quad.mon .c .c
  let dd := Quad.mon .d .d
  let d1 := Quad.add (.add aa bb) (.neg (.add cc dd))
  let d2 := Quad.add (.add aa cc) (.neg (.add bb dd))
  let d3 := Quad.add (.add aa dd) (.neg (.add bb cc))
  let cross (x y : Quad) := Quad.smul 2 (.add x y)
  let bc := Quad.mon .b .c
  let bd := Quad.mon .b .d
  let cd := Quad.mon .c .d
  let ab := Quad.mon .a .b
  let ac := Quad.mon .a .c
  let ad := Quad.mon .a .d
  let r12 := cross bc (.neg ad)
  let r21 := cross bc ad
  let r13 := cross bd ac
  let r31 := cross bd (.neg ac)
  let r23 := cross cd (.neg ab)
  let r32 := cross cd ab
  if tr then ⟨qdot v d1 r21 r31,qdot v r12 d2 r32,qdot v r13 r23 d3⟩
  else ⟨qdot v d1 r12 r13,qdot v r21 d2 r23,qdot v r31 r32 d3⟩

def oriented (tr : Bool) (x : ℕ) : ℤ := if tr then -(x:ℤ) else x

private theorem eq_coordinates (tr : Bool) (v : Vec) (a b c d : ℕ) :
    let e := forms v tr
    let u := rot a (oriented tr b) (oriented tr c) (oriented tr d) v
    e.x.eval (coord a b c d)=(u.x:ℚ) ∧ e.y.eval (coord a b c d)=(u.y:ℚ) ∧
      e.z.eval (coord a b c d)=(u.z:ℚ) := by
  cases tr <;> simp only [forms,oriented,qdot,Quad.eval,coord,rot,Bool.false_eq_true,if_false,if_true,
    Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] <;>
    (repeat' apply And.intro) <;> ring

def Seg.absLow (i : Seg) : ℤ := max 0 (max i.lo (-i.hi))
def Seg.absHigh (i : Seg) : ℤ := max (-i.lo) i.hi
private theorem abs_bounds {i : Seg} {s x : ℚ} (hs : 0 ≤ s) (hx : i.mem s x) :
    (i.absLow:ℚ)*s ≤ |x| ∧ |x| ≤ (i.absHigh:ℚ)*s := by
  obtain ⟨lo,hi⟩ := hx
  simp only [Seg.absLow,Seg.absHigh,Int.cast_max,Int.cast_zero,Int.cast_neg,
    max_mul_of_nonneg _ _ hs,zero_mul,neg_mul]
  refine ⟨max_le (abs_nonneg _) (max_le (lo.trans (le_abs_self _)) ?_),?_⟩
  · exact (neg_le_neg hi).trans (neg_le_abs x)
  · exact abs_le.mpr ⟨by
      calc
        _ ≤ -(-((i.lo:ℚ)*s)) := neg_le_neg (le_max_left _ _)
        _ ≤ x := by simpa using lo,
      hi.trans (le_max_right _ _)⟩

def ranges (box : Box) (v : Vec) (tr : Bool) : Triple Seg :=
  let e := forms v tr
  ⟨e.x.enclose box,e.y.enclose box,e.z.enclose box⟩

def low (r : Triple Seg) : ℤ := min r.x.absLow (min r.y.absLow r.z.absLow)
def high (r : Triple Seg) : ℤ := max r.x.absHigh (max r.y.absHigh r.z.absHigh)
def den (box : Box) : ℕ := 1024^2+box.loX^2+box.loY^2+box.loZ^2

private theorem fits_range {a b c d : ℕ} {q : Box} (h : InBox q a b c d)
    (v : Vec) (tr : Bool) :
    let r := ranges q v tr
    let s := ((a:ℚ)/1024)^2
    Fits ((low r:ℚ)*s) ((high r:ℚ)*s) (rot a (oriented tr b) (oriented tr c) (oriented tr d) v) := by
  let r := ranges q v tr
  let s := ((a:ℚ)/1024)^2
  have hs : 0 ≤ s := sq_nonneg _
  obtain ⟨ex,ey,ez⟩ := eq_coordinates tr v a b c d
  have X := (forms v tr).x.sound h
  have Y := (forms v tr).y.sound h
  have Z := (forms v tr).z.sound h
  rw [ex] at X
  rw [ey] at Y
  rw [ez] at Z
  have ax := abs_bounds hs X
  have ay := abs_bounds hs Y
  have az := abs_bounds hs Z
  have bl : (low r:ℚ)*s ≤ (r.x.absLow:ℚ)*s ∧ (low r:ℚ)*s ≤ (r.y.absLow:ℚ)*s ∧
      (low r:ℚ)*s ≤ (r.z.absLow:ℚ)*s := by
    simp only [low,Int.cast_min,min_mul_of_nonneg _ _ hs]
    exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have bh : (r.x.absHigh:ℚ)*s ≤ (high r:ℚ)*s ∧ (r.y.absHigh:ℚ)*s ≤ (high r:ℚ)*s ∧
      (r.z.absHigh:ℚ)*s ≤ (high r:ℚ)*s := by
    simp only [high,Int.cast_max,max_mul_of_nonneg _ _ hs]
    exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  exact ⟨⟨bl.1.trans ax.1,bl.2.1.trans ay.1,bl.2.2.trans az.1⟩,
    ⟨ax.2.trans bh.1,ay.2.trans bh.2.1,az.2.trans bh.2.2⟩⟩

private theorem den_bound {a b c d p : ℕ} {q : Box} (h : InBox q a b c d)
    (hn : a^2+b^2+c^2+d^2=p) : (den q:ℚ)*((a:ℚ)/1024)^2 ≤ p := by
  let e : Quad := .add (.add (.mon .a .a) (.mon .b .b)) (.add (.mon .c .c) (.mon .d .d))
  have h0 := (e.sound h).1
  have hh : (a:ℚ)^2+b^2+c^2+d^2=p := by exact_mod_cast hn
  simp only [e,Quad.eval,Quad.enclose,Seg.mulNN,Seg.add,coord,Box.seg,
    Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at h0
  simp only [den,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow]
  nlinarith only [h0,hh]

def valid (q : Box) (m : ℕ) (v : Vec) (tr : Bool) : Prop :=
  v.x^2+v.y^2+v.z^2=(m:ℤ) ∧
  148*(high (ranges q v tr)-low (ranges q v tr))^2 ≤ 81*(m:ℤ)*(den q:ℤ)^2

instance (q : Box) (m : ℕ) (v : Vec) (tr : Bool) : Decidable (valid q m v tr) := by
  unfold valid
  infer_instance

theorem valid_good {a b c d p m : ℕ} {q : Box} {v : Vec} {tr : Bool}
    (h : InBox q a b c d) (hn : a^2+b^2+c^2+d^2=p) (ok : valid q m v tr) : Good m p := by
  have hni : (a:ℤ)^2+(oriented tr b)^2+(oriented tr c)^2+(oriented tr d)^2=(p:ℤ) := by
    have eq : (a:ℤ)^2+b^2+c^2+d^2=(p:ℤ) := by exact_mod_cast hn
    cases tr <;> simpa [oriented] using eq
  exact scaled_good hni ok.1 (fits_range h v tr) (sq_nonneg _) (by positivity)
    (by exact_mod_cast den_bound h hn) ok.2

end SphereCert

/-! Necessary bounds on a box containing a normalized quaternion in the scalar band. -/
namespace SphereCert

def BandPossible (q : Box) : Prop :=
  q.loY ≤ q.hiX ∧ q.loZ ≤ q.hiY ∧
  10000*1024^2 ≤ 8649*(1024^2+q.hiX^2+q.hiY^2+q.hiZ^2) ∧
  8464*(1024^2+q.loX^2+q.loY^2+q.loZ^2) ≤ 10000*1024^2

instance (q : Box) : Decidable (BandPossible q) := by unfold BandPossible; infer_instance

theorem band_root {a b c d p : ℕ} (dc : d≤c) (cb : c≤b)
    (hn : a^2+b^2+c^2+d^2=p) (hl : 8464*p≤10000*a^2) :
    1024*b≤512*a ∧ 1024*c≤512*a ∧ 1024*d≤512*a := by
  rw [←hn] at hl
  have sq : (2*b)^2 ≤ a^2 := by
    nlinarith only [hl, Nat.zero_le (a^2), Nat.zero_le (c^2), Nat.zero_le (d^2)]
  have half : 2*b ≤ a := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sq
  omega

theorem band_possible {q : Box} {a b c d p : ℕ} (ha : 0<a) (dc : d≤c) (cb : c≤b)
    (hn : a^2+b^2+c^2+d^2=p) (hl : 8464*p≤10000*a^2) (hu : 10000*a^2≤8649*p)
    (h : InBox q a b c d) : BandPossible q := by
  obtain ⟨lb,ub,lc,uc,ld,ud⟩ := h
  have cmp1 := (lc.trans (Nat.mul_le_mul_left 1024 cb)).trans ub
  have cmp2 := (ld.trans (Nat.mul_le_mul_left 1024 dc)).trans uc
  refine ⟨Nat.le_of_mul_le_mul_right cmp1 ha, Nat.le_of_mul_le_mul_right cmp2 ha,?_,?_⟩
  · have cap : p*1024^2 ≤ (1024^2+q.hiX^2+q.hiY^2+q.hiZ^2)*a^2 := by
      rw [←hn]
      nlinarith only [Nat.pow_le_pow_left ub 2,Nat.pow_le_pow_left uc 2,Nat.pow_le_pow_left ud 2]
    apply Nat.le_of_mul_le_mul_right (c:=a^2) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_right (1024^2) hu,Nat.mul_le_mul_left 8649 cap]
  · have floor : (1024^2+q.loX^2+q.loY^2+q.loZ^2)*a^2 ≤ p*1024^2 := by
      rw [←hn]
      nlinarith only [Nat.pow_le_pow_left lb 2,Nat.pow_le_pow_left lc 2,Nat.pow_le_pow_left ld 2]
    apply Nat.le_of_mul_le_mul_right (c:=a^2) _ (by positivity)
    nlinarith only [Nat.mul_le_mul_right (1024^2) hl,Nat.mul_le_mul_left 8464 floor]

end SphereCert

/-! Exhaust the ordered quaternion slice by its 28 orientation boxes. -/
namespace SphereCert

set_option maxHeartbeats 2000000 in
theorem band_box {a b c d p : ℕ} (ha : 0 < a) (h1 : d ≤ c) (h2 : c ≤ b)
    (hn : a^2+b^2+c^2+d^2=p) (hl : 8464*p≤10000*a^2) (hu : 10000*a^2≤8649*p) :
    ∃ i : ℕ, i < 28 ∧ InBox (activeBox i) a b c d := by
  obtain ⟨ub,uc,ud⟩ := band_root h1 h2 hn hl
  have zero (x : ℕ) : 0*a ≤ 1024*x := by simp
  by_cases h3 : 1024*b ≤ 256*a
  · by_cases h4 : 1024*c ≤ 256*a
    · by_cases h5 : 1024*d ≤ 256*a
      · by_cases h6 : 1024*b ≤ 128*a
        · exact False.elim ((by decide : ¬ BandPossible ⟨0,128,0,256,0,256⟩)
              (band_possible ha h1 h2 hn hl hu ⟨zero b,h6,zero c,h4,zero d,h5⟩))
        · by_cases h8 : 1024*c ≤ 128*a
          · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,0,128,0,256⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h6),h3,zero c,h8,zero d,h5⟩))
          · by_cases h10 : 1024*d ≤ 128*a
            · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,128,256,0,128⟩)
                  (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h6),h3,le_of_lt (lt_of_not_ge h8),h4,zero d,h10⟩))
            · by_cases h12 : 1024*b ≤ 192*a
              · by_cases h13 : 1024*c ≤ 192*a
                · exact False.elim ((by decide : ¬ BandPossible ⟨128,192,128,192,128,256⟩)
                      (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h6),h12,le_of_lt (lt_of_not_ge h8),h13,le_of_lt (lt_of_not_ge h10),h5⟩))
                · exact ⟨0, by decide, le_of_lt (lt_of_not_ge h6),h12,le_of_lt (lt_of_not_ge h13),h4,le_of_lt (lt_of_not_ge h10),h5⟩
              · exact ⟨1, by decide, le_of_lt (lt_of_not_ge h12),h3,le_of_lt (lt_of_not_ge h8),h4,le_of_lt (lt_of_not_ge h10),h5⟩
      · by_cases h17 : 1024*b ≤ 128*a
        · by_cases h18 : 1024*c ≤ 128*a
          · exact False.elim ((by decide : ¬ BandPossible ⟨0,128,0,128,256,512⟩)
                (band_possible ha h1 h2 hn hl hu ⟨zero b,h17,zero c,h18,le_of_lt (lt_of_not_ge h5),ud⟩))
          · exact ⟨2, by decide, zero b,h17,le_of_lt (lt_of_not_ge h18),h4,le_of_lt (lt_of_not_ge h5),ud⟩
        · by_cases h21 : 1024*c ≤ 128*a
          · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,0,128,256,512⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h17),h3,zero c,h21,le_of_lt (lt_of_not_ge h5),ud⟩))
          · by_cases h23 : 1024*d ≤ 384*a
            · exact ⟨3, by decide, le_of_lt (lt_of_not_ge h17),h3,le_of_lt (lt_of_not_ge h21),h4,le_of_lt (lt_of_not_ge h5),h23⟩
            · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,128,256,384,512⟩)
                  (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h17),h3,le_of_lt (lt_of_not_ge h21),h4,le_of_lt (lt_of_not_ge h23),ud⟩))
    · by_cases h26 : 1024*d ≤ 256*a
      · by_cases h27 : 1024*b ≤ 128*a
        · exact False.elim ((by decide : ¬ BandPossible ⟨0,128,256,512,0,256⟩)
              (band_possible ha h1 h2 hn hl hu ⟨zero b,h27,le_of_lt (lt_of_not_ge h4),uc,zero d,h26⟩))
        · by_cases h29 : 1024*c ≤ 384*a
          · exact ⟨4, by decide, le_of_lt (lt_of_not_ge h27),h3,le_of_lt (lt_of_not_ge h4),h29,zero d,h26⟩
          · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,384,512,0,256⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h27),h3,le_of_lt (lt_of_not_ge h29),uc,zero d,h26⟩))
      · by_cases h32 : 1024*b ≤ 128*a
        · exact False.elim ((by decide : ¬ BandPossible ⟨0,128,256,512,256,512⟩)
              (band_possible ha h1 h2 hn hl hu ⟨zero b,h32,le_of_lt (lt_of_not_ge h4),uc,le_of_lt (lt_of_not_ge h26),ud⟩))
        · by_cases h34 : 1024*c ≤ 384*a
          · by_cases h35 : 1024*d ≤ 384*a
            · by_cases h36 : 1024*b ≤ 192*a
              · exact False.elim ((by decide : ¬ BandPossible ⟨128,192,256,384,256,384⟩)
                    (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h32),h36,le_of_lt (lt_of_not_ge h4),h34,le_of_lt (lt_of_not_ge h26),h35⟩))
              · by_cases h38 : 1024*c ≤ 320*a
                · exact ⟨5, by decide, le_of_lt (lt_of_not_ge h36),h3,le_of_lt (lt_of_not_ge h4),h38,le_of_lt (lt_of_not_ge h26),h35⟩
                · exact False.elim ((by decide : ¬ BandPossible ⟨192,256,320,384,256,384⟩)
                      (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h36),h3,le_of_lt (lt_of_not_ge h38),h34,le_of_lt (lt_of_not_ge h26),h35⟩))
            · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,256,384,384,512⟩)
                  (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h32),h3,le_of_lt (lt_of_not_ge h4),h34,le_of_lt (lt_of_not_ge h35),ud⟩))
          · exact False.elim ((by decide : ¬ BandPossible ⟨128,256,384,512,256,512⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h32),h3,le_of_lt (lt_of_not_ge h34),uc,le_of_lt (lt_of_not_ge h26),ud⟩))
  · by_cases h43 : 1024*c ≤ 256*a
    · by_cases h44 : 1024*d ≤ 256*a
      · by_cases h45 : 1024*b ≤ 384*a
        · by_cases h46 : 1024*c ≤ 128*a
          · by_cases h47 : 1024*d ≤ 128*a
            · by_cases h48 : 1024*b ≤ 320*a
              · exact False.elim ((by decide : ¬ BandPossible ⟨256,320,0,128,0,128⟩)
                    (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h3),h48,zero c,h46,zero d,h47⟩))
              · by_cases h50 : 1024*c ≤ 64*a
                · by_cases h51 : 1024*d ≤ 64*a
                  · exact False.elim ((by decide : ¬ BandPossible ⟨320,384,0,64,0,64⟩)
                        (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h48),h45,zero c,h50,zero d,h51⟩))
                  · exact ⟨6, by decide, le_of_lt (lt_of_not_ge h48),h45,zero c,h50,le_of_lt (lt_of_not_ge h51),h47⟩
                · exact ⟨7, by decide, le_of_lt (lt_of_not_ge h48),h45,le_of_lt (lt_of_not_ge h50),h46,zero d,h47⟩
            · exact ⟨8, by decide, le_of_lt (lt_of_not_ge h3),h45,zero c,h46,le_of_lt (lt_of_not_ge h47),h44⟩
          · exact ⟨9, by decide, le_of_lt (lt_of_not_ge h3),h45,le_of_lt (lt_of_not_ge h46),h43,zero d,h44⟩
        · by_cases h57 : 1024*c ≤ 128*a
          · by_cases h58 : 1024*d ≤ 128*a
            · by_cases h59 : 1024*b ≤ 448*a
              · by_cases h60 : 1024*c ≤ 64*a
                · by_cases h61 : 1024*d ≤ 64*a
                  · by_cases h62 : 1024*b ≤ 416*a
                    · by_cases h63 : 1024*c ≤ 32*a
                      · by_cases h64 : 1024*d ≤ 32*a
                        · by_cases h65 : 1024*b ≤ 400*a
                          · exact False.elim ((by decide : ¬ BandPossible ⟨384,400,0,32,0,32⟩)
                                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h45),h65,zero c,h63,zero d,h64⟩))
                          · exact ⟨10, by decide, le_of_lt (lt_of_not_ge h65),h62,zero c,h63,zero d,h64⟩
                        · exact ⟨11, by decide, le_of_lt (lt_of_not_ge h45),h62,zero c,h63,le_of_lt (lt_of_not_ge h64),h61⟩
                      · exact ⟨12, by decide, le_of_lt (lt_of_not_ge h45),h62,le_of_lt (lt_of_not_ge h63),h60,zero d,h61⟩
                    · by_cases h70 : 1024*c ≤ 32*a
                      · by_cases h71 : 1024*d ≤ 32*a
                        · by_cases h72 : 1024*b ≤ 432*a
                          · exact ⟨13, by decide, le_of_lt (lt_of_not_ge h62),h72,zero c,h70,zero d,h71⟩
                          · by_cases h74 : 1024*c ≤ 16*a
                            · by_cases h75 : 1024*d ≤ 16*a
                              · by_cases h76 : 1024*b ≤ 440*a
                                · exact ⟨14, by decide, le_of_lt (lt_of_not_ge h72),h76,zero c,h74,zero d,h75⟩
                                · exact False.elim ((by decide : ¬ BandPossible ⟨440,448,0,16,0,16⟩)
                                      (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h76),h59,zero c,h74,zero d,h75⟩))
                              · exact ⟨15, by decide, le_of_lt (lt_of_not_ge h72),h59,zero c,h74,le_of_lt (lt_of_not_ge h75),h71⟩
                            · exact ⟨16, by decide, le_of_lt (lt_of_not_ge h72),h59,le_of_lt (lt_of_not_ge h74),h70,zero d,h71⟩
                        · exact ⟨17, by decide, le_of_lt (lt_of_not_ge h62),h59,zero c,h70,le_of_lt (lt_of_not_ge h71),h61⟩
                      · exact ⟨18, by decide, le_of_lt (lt_of_not_ge h62),h59,le_of_lt (lt_of_not_ge h70),h60,zero d,h61⟩
                  · exact ⟨19, by decide, le_of_lt (lt_of_not_ge h45),h59,zero c,h60,le_of_lt (lt_of_not_ge h61),h58⟩
                · exact ⟨20, by decide, le_of_lt (lt_of_not_ge h45),h59,le_of_lt (lt_of_not_ge h60),h57,zero d,h58⟩
              · exact False.elim ((by decide : ¬ BandPossible ⟨448,512,0,128,0,128⟩)
                    (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h59),ub,zero c,h57,zero d,h58⟩))
            · exact ⟨21, by decide, le_of_lt (lt_of_not_ge h45),ub,zero c,h57,le_of_lt (lt_of_not_ge h58),h44⟩
          · exact ⟨22, by decide, le_of_lt (lt_of_not_ge h45),ub,le_of_lt (lt_of_not_ge h57),h43,zero d,h44⟩
      · by_cases h88 : 1024*b ≤ 384*a
        · by_cases h89 : 1024*c ≤ 128*a
          · exact False.elim ((by decide : ¬ BandPossible ⟨256,384,0,128,256,512⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h3),h88,zero c,h89,le_of_lt (lt_of_not_ge h44),ud⟩))
          · by_cases h91 : 1024*d ≤ 384*a
            · by_cases h92 : 1024*b ≤ 320*a
              · exact ⟨23, by decide, le_of_lt (lt_of_not_ge h3),h92,le_of_lt (lt_of_not_ge h89),h43,le_of_lt (lt_of_not_ge h44),h91⟩
              · exact ⟨24, by decide, le_of_lt (lt_of_not_ge h92),h88,le_of_lt (lt_of_not_ge h89),h43,le_of_lt (lt_of_not_ge h44),h91⟩
            · exact False.elim ((by decide : ¬ BandPossible ⟨256,384,128,256,384,512⟩)
                  (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h3),h88,le_of_lt (lt_of_not_ge h89),h43,le_of_lt (lt_of_not_ge h91),ud⟩))
        · exact False.elim ((by decide : ¬ BandPossible ⟨384,512,0,256,256,512⟩)
              (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h88),ub,zero c,h43,le_of_lt (lt_of_not_ge h44),ud⟩))
    · by_cases h97 : 1024*d ≤ 256*a
      · by_cases h98 : 1024*b ≤ 384*a
        · by_cases h99 : 1024*c ≤ 384*a
          · by_cases h100 : 1024*d ≤ 128*a
            · exact ⟨25, by decide, le_of_lt (lt_of_not_ge h3),h98,le_of_lt (lt_of_not_ge h43),h99,zero d,h100⟩
            · by_cases h102 : 1024*b ≤ 320*a
              · exact ⟨26, by decide, le_of_lt (lt_of_not_ge h3),h102,le_of_lt (lt_of_not_ge h43),h99,le_of_lt (lt_of_not_ge h100),h97⟩
              · exact ⟨27, by decide, le_of_lt (lt_of_not_ge h102),h98,le_of_lt (lt_of_not_ge h43),h99,le_of_lt (lt_of_not_ge h100),h97⟩
          · exact False.elim ((by decide : ¬ BandPossible ⟨256,384,384,512,0,256⟩)
                (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h3),h98,le_of_lt (lt_of_not_ge h99),uc,zero d,h97⟩))
        · exact False.elim ((by decide : ¬ BandPossible ⟨384,512,256,512,0,256⟩)
              (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h98),ub,le_of_lt (lt_of_not_ge h43),uc,zero d,h97⟩))
      · exact False.elim ((by decide : ¬ BandPossible ⟨256,512,256,512,256,512⟩)
            (band_possible ha h1 h2 hn hl hu ⟨le_of_lt (lt_of_not_ge h3),ub,le_of_lt (lt_of_not_ge h43),uc,le_of_lt (lt_of_not_ge h97),ud⟩))

end SphereCert

/-! Explicit orientations for the eighteen seeds on every active box. -/
namespace SphereCert

private def wits : ℕ → List (ℕ × Bool × Vec)
  | 0 => [(1,false,⟨1,0,0⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨0,1,-3⟩),
      (13,false,⟨0,2,-3⟩),
      (25,false,⟨0,3,-4⟩),
      (37,false,⟨6,0,-1⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨0,6,-7⟩),
      (91,false,⟨9,1,-3⟩),
      (130,false,⟨0,7,-9⟩),
      (157,false,⟨0,6,-11⟩),
      (235,false,⟨15,1,-3⟩),
      (307,false,⟨1,-9,15⟩),
      (357,false,⟨1,-10,16⟩),
      (397,false,⟨18,3,-8⟩),
      (445,false,⟨20,3,-6⟩),
      (802,false,⟨1,-15,24⟩),
      (1258,false,⟨15,-32,-3⟩)]
  | 1 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨4,0,-3⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨3,-7,0⟩),
      (85,false,⟨0,2,-9⟩),
      (91,false,⟨1,-3,9⟩),
      (130,false,⟨3,-11,0⟩),
      (157,false,⟨6,-11,0⟩),
      (235,false,⟨1,-3,15⟩),
      (307,false,⟨15,1,-9⟩),
      (357,false,⟨8,-17,-2⟩),
      (397,false,⟨3,-8,18⟩),
      (445,false,⟨3,-6,20⟩),
      (802,false,⟨3,-8,27⟩),
      (1258,false,⟨15,-32,-3⟩)]
  | 2 => [(1,true,⟨1,0,0⟩),
      (5,false,⟨2,0,-1⟩),
      (10,false,⟨3,0,-1⟩),
      (13,true,⟨2,0,-3⟩),
      (25,true,⟨3,0,-4⟩),
      (37,false,⟨6,0,-1⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨9,0,-2⟩),
      (91,false,⟨1,-9,-3⟩),
      (130,false,⟨11,0,-3⟩),
      (157,false,⟨11,0,-6⟩),
      (235,false,⟨15,-1,-3⟩),
      (307,false,⟨17,-3,-3⟩),
      (357,false,⟨17,-2,-8⟩),
      (397,false,⟨19,0,-6⟩),
      (445,false,⟨3,-20,-6⟩),
      (802,false,⟨3,-27,-8⟩),
      (1258,false,⟨33,0,-13⟩)]
  | 3 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨3,0,-1⟩),
      (13,false,⟨0,2,-3⟩),
      (25,false,⟨0,3,-4⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨2,-9,0⟩),
      (91,false,⟨9,-1,-3⟩),
      (130,false,⟨3,-11,0⟩),
      (157,false,⟨3,-12,-2⟩),
      (235,false,⟨3,-15,-1⟩),
      (307,false,⟨1,9,-15⟩),
      (357,false,⟨1,10,-16⟩),
      (397,false,⟨18,-3,-8⟩),
      (445,false,⟨6,-20,-3⟩),
      (802,false,⟨1,15,-24⟩),
      (1258,false,⟨32,-3,-15⟩)]
  | 4 => [(1,true,⟨0,0,1⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨0,1,-3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,-4,0⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨0,2,-9⟩),
      (91,false,⟨1,3,-9⟩),
      (130,false,⟨0,3,-11⟩),
      (157,false,⟨0,6,-11⟩),
      (235,false,⟨1,3,-15⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨0,6,-19⟩),
      (445,false,⟨3,6,-20⟩),
      (802,false,⟨3,8,-27⟩),
      (1258,false,⟨0,13,-33⟩)]
  | 5 => [(1,false,⟨1,0,0⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨0,2,-3⟩),
      (25,false,⟨5,0,0⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨2,-9,0⟩),
      (91,false,⟨9,-1,-3⟩),
      (130,false,⟨3,-11,0⟩),
      (157,false,⟨12,-2,-3⟩),
      (235,false,⟨15,-1,-3⟩),
      (307,false,⟨17,-3,-3⟩),
      (357,false,⟨2,8,-17⟩),
      (397,false,⟨3,8,-18⟩),
      (445,false,⟨20,-3,-6⟩),
      (802,false,⟨27,-3,-8⟩),
      (1258,false,⟨5,12,-33⟩)]
  | 6 => [(1,true,⟨0,1,0⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,0,-4⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨3,-7,0⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,-11,0⟩),
      (235,false,⟨3,-15,-1⟩),
      (307,false,⟨9,-15,-1⟩),
      (357,false,⟨10,-16,-1⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,-18,0⟩),
      (802,false,⟨19,0,-21⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 7 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,-4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨7,0,-6⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,-9,0⟩),
      (157,false,⟨6,-11,0⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,-18,0⟩),
      (802,false,⟨15,-24,1⟩),
      (1258,false,⟨15,-3,32⟩)]
  | 8 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨4,0,-3⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨3,-7,0⟩),
      (85,false,⟨2,-9,0⟩),
      (91,false,⟨3,-9,-1⟩),
      (130,false,⟨3,-11,0⟩),
      (157,false,⟨3,-2,12⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨15,-1,-9⟩),
      (357,false,⟨8,-17,-2⟩),
      (397,false,⟨6,-19,0⟩),
      (445,false,⟨6,-3,20⟩),
      (802,false,⟨21,0,-19⟩),
      (1258,false,⟨13,-33,0⟩)]
  | 9 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨2,0,-1⟩),
      (10,true,⟨1,0,-3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨4,0,-3⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨2,0,9⟩),
      (91,false,⟨1,-3,9⟩),
      (130,false,⟨9,0,-7⟩),
      (157,false,⟨2,-3,12⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨3,-3,17⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨8,-18,3⟩),
      (445,false,⟨2,0,21⟩),
      (802,false,⟨3,-3,28⟩),
      (1258,false,⟨15,-32,3⟩)]
  | 10 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,0,-4⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-1,15⟩),
      (357,false,⟨10,-1,16⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,-1,24⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 11 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,0,-4⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨3,-7,0⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,-11,0⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-1,15⟩),
      (357,false,⟨10,-1,16⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,-18,0⟩),
      (802,false,⟨15,-24,-1⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 12 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,-4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-1,15⟩),
      (357,false,⟨10,-1,16⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨19,0,-21⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 13 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,0,3⟩),
      (25,false,⟨3,0,-4⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-1,15⟩),
      (357,false,⟨10,-1,16⟩),
      (397,false,⟨8,-3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,-1,24⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 14 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,0,3⟩),
      (25,false,⟨3,4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,1,15⟩),
      (307,false,⟨9,1,15⟩),
      (357,false,⟨10,1,16⟩),
      (397,false,⟨8,3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,1,24⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 15 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,0,3⟩),
      (25,false,⟨3,4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,7,0⟩),
      (91,false,⟨3,-9,1⟩),
      (130,false,⟨7,9,0⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨8,-18,3⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,-24,1⟩),
      (1258,false,⟨23,27,0⟩)]
  | 16 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,0,3⟩),
      (25,false,⟨3,4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,1,9⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,1,15⟩),
      (307,false,⟨9,1,15⟩),
      (357,false,⟨10,1,16⟩),
      (397,false,⟨8,3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,1,24⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 17 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,0,3⟩),
      (25,false,⟨3,4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,7,0⟩),
      (91,false,⟨3,-9,1⟩),
      (130,false,⟨7,9,0⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨8,-18,3⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨15,-1,24⟩),
      (1258,false,⟨23,27,0⟩)]
  | 18 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,4,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,1,9⟩),
      (130,false,⟨7,9,0⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,1,15⟩),
      (307,false,⟨9,-1,15⟩),
      (357,false,⟨10,-16,1⟩),
      (397,false,⟨8,3,18⟩),
      (445,false,⟨11,0,18⟩),
      (802,false,⟨19,0,-21⟩),
      (1258,false,⟨23,0,-27⟩)]
  | 19 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨1,-3,0⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨3,0,-4⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨3,-7,0⟩),
      (85,false,⟨6,0,-7⟩),
      (91,false,⟨3,-9,1⟩),
      (130,false,⟨7,0,-9⟩),
      (157,false,⟨6,-11,0⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨8,-17,2⟩),
      (397,false,⟨8,-18,3⟩),
      (445,false,⟨11,-18,0⟩),
      (802,false,⟨15,-24,1⟩),
      (1258,false,⟨15,-32,3⟩)]
  | 20 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨4,0,-3⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨7,0,-6⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨9,0,-7⟩),
      (157,false,⟨6,0,11⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨9,-15,1⟩),
      (357,false,⟨8,-2,17⟩),
      (397,false,⟨6,0,19⟩),
      (445,false,⟨11,-18,0⟩),
      (802,false,⟨21,0,-19⟩),
      (1258,false,⟨13,0,33⟩)]
  | 21 => [(1,true,⟨0,1,0⟩),
      (5,false,⟨1,0,2⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨3,2,0⟩),
      (25,false,⟨4,3,0⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨3,0,7⟩),
      (85,false,⟨2,0,9⟩),
      (91,false,⟨3,-9,1⟩),
      (130,false,⟨3,0,11⟩),
      (157,false,⟨3,-12,2⟩),
      (235,false,⟨3,-1,15⟩),
      (307,false,⟨3,-17,3⟩),
      (357,false,⟨8,-17,2⟩),
      (397,false,⟨6,0,19⟩),
      (445,false,⟨6,-20,3⟩),
      (802,false,⟨8,-27,3⟩),
      (1258,false,⟨12,-33,5⟩)]
  | 22 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨2,0,-1⟩),
      (10,false,⟨1,0,3⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨0,0,5⟩),
      (37,false,⟨1,0,6⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨2,0,9⟩),
      (91,false,⟨3,-1,9⟩),
      (130,false,⟨3,0,11⟩),
      (157,false,⟨3,-2,12⟩),
      (235,false,⟨3,1,15⟩),
      (307,false,⟨3,-3,17⟩),
      (357,false,⟨16,-1,-10⟩),
      (397,false,⟨6,0,19⟩),
      (445,false,⟨2,0,21⟩),
      (802,false,⟨3,3,28⟩),
      (1258,false,⟨32,-3,-15⟩)]
  | 23 => [(1,false,⟨0,1,0⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨0,1,-3⟩),
      (13,false,⟨0,2,-3⟩),
      (25,false,⟨0,5,0⟩),
      (37,false,⟨1,-6,0⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨2,-9,0⟩),
      (91,false,⟨1,3,-9⟩),
      (130,false,⟨3,-11,0⟩),
      (157,false,⟨0,6,-11⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨3,-17,3⟩),
      (357,false,⟨17,-2,-8⟩),
      (397,false,⟨0,6,-19⟩),
      (445,false,⟨2,-21,0⟩),
      (802,false,⟨3,-28,3⟩),
      (1258,false,⟨0,13,-33⟩)]
  | 24 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨0,1,-2⟩),
      (10,false,⟨0,1,-3⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨0,0,5⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨0,3,-7⟩),
      (85,false,⟨0,2,-9⟩),
      (91,false,⟨1,-3,9⟩),
      (130,false,⟨0,3,-11⟩),
      (157,false,⟨3,-12,2⟩),
      (235,false,⟨3,-15,1⟩),
      (307,false,⟨3,-17,3⟩),
      (357,false,⟨17,-2,-8⟩),
      (397,false,⟨0,6,-19⟩),
      (445,false,⟨0,2,-21⟩),
      (802,false,⟨3,-28,3⟩),
      (1258,false,⟨0,13,-33⟩)]
  | 25 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨2,0,-1⟩),
      (10,false,⟨0,1,-3⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨0,0,5⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨0,2,-9⟩),
      (91,false,⟨9,1,-3⟩),
      (130,false,⟨0,3,-11⟩),
      (157,false,⟨12,2,-3⟩),
      (235,false,⟨1,-3,15⟩),
      (307,false,⟨3,-3,17⟩),
      (357,false,⟨17,2,-8⟩),
      (397,false,⟨18,3,-8⟩),
      (445,false,⟨0,2,-21⟩),
      (802,false,⟨3,-3,28⟩),
      (1258,false,⟨33,5,-12⟩)]
  | 26 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨1,-2,0⟩),
      (10,false,⟨3,0,-1⟩),
      (13,false,⟨2,-3,0⟩),
      (25,false,⟨0,0,5⟩),
      (37,false,⟨6,0,-1⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨9,0,-2⟩),
      (91,false,⟨9,1,-3⟩),
      (130,false,⟨0,3,-11⟩),
      (157,false,⟨2,3,-12⟩),
      (235,false,⟨1,3,-15⟩),
      (307,false,⟨3,3,-17⟩),
      (357,false,⟨8,-17,2⟩),
      (397,false,⟨8,-18,3⟩),
      (445,false,⟨0,2,-21⟩),
      (802,false,⟨3,8,-27⟩),
      (1258,false,⟨33,0,-13⟩)]
  | 27 => [(1,false,⟨0,0,1⟩),
      (5,false,⟨2,0,-1⟩),
      (10,false,⟨3,0,-1⟩),
      (13,false,⟨3,0,-2⟩),
      (25,false,⟨0,0,5⟩),
      (37,false,⟨0,1,-6⟩),
      (58,false,⟨7,0,-3⟩),
      (85,false,⟨9,0,-2⟩),
      (91,false,⟨9,-1,-3⟩),
      (130,false,⟨11,0,-3⟩),
      (157,false,⟨2,3,-12⟩),
      (235,false,⟨1,3,-15⟩),
      (307,false,⟨3,3,-17⟩),
      (357,false,⟨8,-17,2⟩),
      (397,false,⟨19,0,-6⟩),
      (445,false,⟨0,2,-21⟩),
      (802,false,⟨3,3,-28⟩),
      (1258,false,⟨33,0,-13⟩)]
  | _ => []

private def okBox (i : ℕ) : Bool :=
  seeds.all (fun m => (wits i).any (fun w => decide (m=w.1) && decide (valid (activeBox i) m w.2.2 w.2.1)))

private theorem ok0 : okBox 0=true := by decide +kernel
private theorem ok1 : okBox 1=true := by decide +kernel
private theorem ok2 : okBox 2=true := by decide +kernel
private theorem ok3 : okBox 3=true := by decide +kernel
private theorem ok4 : okBox 4=true := by decide +kernel
private theorem ok5 : okBox 5=true := by decide +kernel
private theorem ok6 : okBox 6=true := by decide +kernel
private theorem ok7 : okBox 7=true := by decide +kernel
private theorem ok8 : okBox 8=true := by decide +kernel
private theorem ok9 : okBox 9=true := by decide +kernel
private theorem ok10 : okBox 10=true := by decide +kernel
private theorem ok11 : okBox 11=true := by decide +kernel
private theorem ok12 : okBox 12=true := by decide +kernel
private theorem ok13 : okBox 13=true := by decide +kernel
private theorem ok14 : okBox 14=true := by decide +kernel
private theorem ok15 : okBox 15=true := by decide +kernel
private theorem ok16 : okBox 16=true := by decide +kernel
private theorem ok17 : okBox 17=true := by decide +kernel
private theorem ok18 : okBox 18=true := by decide +kernel
private theorem ok19 : okBox 19=true := by decide +kernel
private theorem ok20 : okBox 20=true := by decide +kernel
private theorem ok21 : okBox 21=true := by decide +kernel
private theorem ok22 : okBox 22=true := by decide +kernel
private theorem ok23 : okBox 23=true := by decide +kernel
private theorem ok24 : okBox 24=true := by decide +kernel
private theorem ok25 : okBox 25=true := by decide +kernel
private theorem ok26 : okBox 26=true := by decide +kernel
private theorem ok27 : okBox 27=true := by decide +kernel

private theorem boxes_ok {i : ℕ} (hi : i<28) : okBox i=true := by
  interval_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12
  · exact ok13
  · exact ok14
  · exact ok15
  · exact ok16
  · exact ok17
  · exact ok18
  · exact ok19
  · exact ok20
  · exact ok21
  · exact ok22
  · exact ok23
  · exact ok24
  · exact ok25
  · exact ok26
  · exact ok27

theorem good_box {i m p a b c d : ℕ} (hi : i<28) (hm : m∈seeds) (_ha : 0<a)
    (hn : a^2+b^2+c^2+d^2=p) (hb : InBox (activeBox i) a b c d) : Good m p := by
  have h := List.all_eq_true.mp (boxes_ok hi) m hm
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact valid_good hb hn hw.2

end SphereCert

/-! An integer certificate for the primes below 40,000. Each byte supplies a
proper divisor or a candidate scalar coordinate. The exceptions are the
ascending primes requiring a separate representation certificate. -/
namespace SphereCert

def exceptionPrimes : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,211,223,227,233,239,241,251,257,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,571,577,587,593,599,601,607,613,617,631,641,643,647,653,659,661,683,691,701,709,719,733,739,743,751,757,761,769,773,787,809,811,821,823,827,829,839,853,857,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,997,1009,1013,1019,1021,1031,1033,1039,1051,1063,1069,1087,1091,1093,1097,1103,1109,1117,1129,1151,1153,1163,1171,1181,1187,1213,1217,1223,1229,1231,1237,1249,1259,1277,1289,1291,1297,1301,1303,1307,1319,1321,1327,1367,1373,1381,1399,1409,1429,1433,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1597,1601,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1699,1709,1721,1723,1733,1741,1747,1753,1777,1789,1801,1811,1823,1831,1847,1867,1871,1879,1901,1907,1913,1931,1933,1949,1973,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2063,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2153,2161,2203,2207,2213,2221,2237,2239,2243,2251,2267,2287,2293,2297,2309,2311,2333,2339,2341,2357,2377,2381,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2503,2521,2531,2539,2543,2549,2551,2557,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2683,2687,2699,2707,2711,2719,2729,2731,2741,2749,2753,2767,2777,2789,2797,2801,2833,2837,2843,2851,2857,2861,2879,2887,2903,2927,2939,2957,2963,2969,2971,2999,3001,3037,3041,3049,3061,3079,3083,3089,3109,3119,3121,3163,3167,3187,3191,3203,3209,3217,3221,3229,3253,3257,3301,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3391,3407,3449,3457,3461,3463,3467,3469,3491,3517,3529,3533,3541,3557,3581,3583,3593,3607,3613,3617,3623,3631,3643,3659,3671,3691,3709,3719,3727,3733,3739,3761,3769,3793,3797,3821,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3919,3923,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4049,4057,4073,4093,4127,4129,4133,4139,4153,4157,4159,4211,4219,4231,4243,4259,4261,4271,4273,4283,4289,4297,4337,4349,4357,4373,4397,4409,4421,4423,4441,4447,4451,4463,4483,4507,4519,4523,4547,4549,4561,4567,4583,4597,4621,4637,4649,4657,4673,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4799,4831,4861,4871,4877,4889,4909,4933,4937,4957,4969,4973,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5087,5099,5107,5119,5147,5153,5167,5171,5179,5189,5197,5209,5233,5237,5261,5273,5281,5297,5309,5323,5333,5347,5351,5387,5399,5407,5419,5431,5443,5471,5477,5479,5483,5501,5503,5521,5557,5569,5573,5581,5639,5641,5647,5651,5653,5657,5659,5683,5711,5743,5779,5783,5791,5801,5807,5813,5821,5827,5849,5857,5861,5869,5881,5897,5953,5981,5987,6007,6011,6043,6047,6067,6079,6091,6131,6133,6143,6151,6173,6197,6217,6221,6229,6257,6269,6277,6299,6301,6311,6317,6323,6329,6343,6359,6367,6379,6427,6451,6473,6481,6491,6521,6529,6553,6569,6577,6581,6637,6653,6659,6661,6673,6679,6691,6703,6719,6763,6779,6791,6803,6823,6827,6829,6833,6841,6857,6869,6917,6949,6961,6977,6997,7001,7013,7019,7027,7039,7043,7079,7103,7127,7151,7159,7187,7193,7207,7211,7213,7229,7237,7253,7297,7309,7321,7333,7349,7369,7393,7411,7451,7459,7487,7499,7507,7523,7547,7559,7573,7577,7583,7589,7621,7649,7669,7673,7681,7717,7741,7753,7757,7759,7823,7867,7879,7883,7907,7919,7927,7949,7951,7963,7993,8009,8017,8053,8069,8081,8089,8093,8101,8117,8147,8167,8171,8179,8191,8219,8231,8243,8263,8287,8291,8311,8353,8369,8377,8389,8429,8461,8501,8513,8521,8537,8539,8543,8563,8599,8623,8627,8647,8663,8699,8707,8719,8731,8741,8747,8753,8761,8821,8837,8849,8861,8893,8929,8933,8941,8951,8963,8971,8999,9007,9011,9043,9059,9067,9091,9103,9127,9151,9157,9161,9173,9181,9209,9221,9241,9257,9277,9281,9293,9337,9341,9349,9371,9391,9403,9419,9431,9439,9463,9467,9479,9491,9511,9539,9547,9551,9601,9613,9629,9649,9661,9677,9689,9697,9721,9733,9749,9769,9781,9787,9791,9803,9811,9839,9851,9859,9871,9883,9887,9907,9923,9931,9967,10009,10037,10061,10069,10093,10133,10141,10169,10177,10181,10193,10223,10243,10247,10259,10267,10271,10303,10331,10343,10391,10399,10427,10453,10457,10477,10501,10513,10529,10589,10597,10601,10613,10663,10667,10687,10691,10711,10723,10739,10771,10799,10831,10847,10859,10867,10889,10909,10937,10949,10957,10973,10993,11057,11069,11093,11119,11131,11159,11171,11239,11243,11251,11279,11287,11299,11311,11353,11369,11393,11437,11489,11497,11549,11587,11699,11719,11731,11743,11779,11783,11821,11833,11897,11909,11933,11941,11953,11969,11981,12071,12107,12119,12143,12163,12203,12211,12227,12239,12251,12263,12301,12329,12373,12377,12401,12409,12413,12421,12433,12437,12457,12473,12497,12539,12547,12583,12611,12619,12647,12659,12671,12703,12739,12743,12781,12809,12821,12829,12841,12853,12889,12893,12917,12941,12953,12973,13043,13063,13099,13103,13127,13147,13151,13159,13163,13171,13183,13187,13219,13297,13309,13313,13337,13381,13397,13417,13421,13441,13457,13469,13477,13567,13591,13619,13627,13679,13687,13691,13711,13723,13781,13789,13829,13841,13873,13877,13901,13913,13921,13933,14051,14071,14083,14087,14107,14143,14159,14207,14243,14321,14341,14369,14389,14401,14437,14449,14461,14489,14563,14591,14627,14639,14683,14699,14723,14731,14747,14759,14821,14869,14897,14929,14957,14969,15013,15017,15091,15107,15131,15139,15187,15199,15227,15259,15263,15271,15287,15361,15373,15377,15401,15413,15461,15473,15493,15497,15541,15643,15647,15667,15671,15679,15683,15727,15731,15739,15767,15787,15791,15803,15823,15901,15913,15937,15973,16001,16033,16057,16061,16069,16073,16097,16183,16187,16223,16231,16267,16319,16339,16363,16453,16477,16481,16493,16529,16553,16561,16573,16633,16649,16747,16759,16763,16787,16811,16823,16831,16843,16871,16879,16883,16903,16927,17021,17029,17033,17041,17053,17077,17093,17117,17137,17189,17299,17327,17351,17359,17383,17387,17419,17431,17443,17467,17471,17483,17491,17597,17609,17657,17669,17681,17713,17729,17737,17749,17761,17891,17903,17911,17923,17939,17959,17971,17987,18043,18047,18059,18169,18181,18217,18229,18233,18253,18257,18269,18289,18301,18313,18329,18341,18353,18503,18523,18539,18583,18587,18773,18793,18797,18869,18913,18917,19079,19087,19139,19163,19183,19207,19211,19219,19231,19373,19381,19417,19421,19429,19433,19441,19457,19469,19477,19489,19501,19687,19699,19727,19739,19751,19759,19763,19819,19973,19993,19997,20021,20029,20089,20101,20113,20117,20129,20287,20323,20327,20347,20359,20399,20407,20411,20431,20443,20593,20641,20681,20693,20717,20749,20753,20903,20939,20947,20959,20963,20983,21011,21019,21023,21031,21059,21067,21221,21269,21277,21313,21317,21341,21377,21559,21563,21587,21599,21611,21647,21683,21881,21893,21929,21937,21961,21977,21997,22013,22247,22259,22271,22279,22283,22291,22303,22307,22501,22541,22549,22573,22613,22621,22637,22859,22871,22907,22943,22963,23173,23189,23197,23201,23209,23269,23293,23297,23531,23539,23563,23567,23599,23603,23623,23627,23833,23857,23869,23873,23893,23909,23917,23929,23957,24179,24203,24223,24239,24247,24251,24509,24517,24533,24593,24847,24851,24859,24907,24919,24923,24943,24967,24971,24979,25189,25229,25237,25253,25261,25301,25309,25321,25579,25583,25603,25639,25643,25667,25889,25913,25933,25969,25981,25997,26251,26263,26267,26339,26347,26597,26633,26641,26669,26681,26693,26701,26947,26951,26959,26987,27011,27031,27043,27059,27329,27337,27361,27397,27409,27691,27739,27743,27751,27763,27767,28057,28069,28081,28097,28109,28387,28403,28411,28439,28447,28463,28499,28753,28789,28793,28813,28817,28837,29123,29131,29147,29167,29179,29191,29207,29501,29537,29569,29573,29581,29879,29927,29947,29959,30253,30269,30293,30313,30341,30631,30643,30671,30703,30707,31013,31033,31069,31081,31391,31793,31817,31849,32183,32191,32203,32561,32569,32573,32609,32621,32971,32983,32987,32999,33349,33353,33377,33409,33413,33751,33767,33791,34157,34583,34591,34603,34961,34981,35363,35407,35797,35801,35809,36187,36191,36629,37019,37039,37441,37871,38281,38707,38711]

private def scalarBytes (i : ℕ) : ℕ :=
  (if i < 78 then (if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x30b00030d05030000030500030e0003000d03070503000b030507030d00030000030b05030000030500030d0003000703000503000003050b030000030700030005030b070305000300000300000300050307000305000300070300000300050300000305000307000300000300050300000305000300000300000300000000 else 0x700030500030007031100030005030d0003050b030700030000030005030b0003050003001303000003070503001303050703000b030d0003000503110003050003000d03000703000503130003050003000003070b030005030007030511030b0003000003000503070d03050003110703000003000503000003050f030700) else (if i < 3 then 0xd03070003000503000703050003000b03001103190503070003051703000703130003110503000d03050003071803180b031705030000030500030b0003000003070503001103050703170003000d030005030000030500031300030b07030005030016030500030d0003071303000503000703050d031711030000030b0503 else 0x30000030500030013031107030005031d1703051d030b00030700030005031f07030500030d0003170003000503070003050d030007030b0003000503111d030513030700030000030005030d0b030500031b00030017030705031d0003050703000003000003130503000003050b03111a030d07030005030b130305000300)) else (if i < 6 then (if i < 5 then 0x210003131f030705030d0003050703001d030b1103000503000003050003170003000703110503200b030520031d00030700030b0503000703050003130d030000031f0503071103050b030007031f13030005030b0003050003070003000003000503170d03051d03000b03001e03070503001e030507030011030000030d05 else 0x503000b030500030725031100030b0503130003050003000003000003070503000d03050703001f030000032305030b23030500030023032307030d0503110003051703000b03070d031305030007030500032500031d22031705030713030511030d07031f0b03000503000003050d03070003000003000503000003052103) else (if i < 7 then 0x3002703270d03000503071d03052903270703001103000503002503050003070b030000031105031d0003050d03002603261303070503291703050703000003000b030005030d1103051f030b00031707030005030000030500030025030700030005032507030525030013030b00030005030700030500030007030017031d else (if i < 8 then 0x1705030d0003051303000003072b03000503000703050003000003000b030005030729030500030b07030d2503130503290003051d03070d030000032905031113030500031700030b00030705031f2803050703002803280003000503280b030511032b00031307030b0503001f030500031117030700030d0503000703050b else 0x7030b0003001d030005032c2b03052c032c00031f0703250503000d030500030000030717031105030007030500032f0003001f030d0503070b030525032b0703290d030b05030011030500030713032b0003000503000003050b030d1d030000030705030b0003050703000003002a031f0503132a030500031d0b032a0703)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3000503000003050003002b03110003070503000b030507030d17030029030b05032f1303050d03252e032e0703000503170003050b031f00030700030005030b07030500032900031300031d05030700030500030007032d00030005032d17030511030700030d2d032d0503000003050003110d03170b0307050300000305 else 0x51d03350703310003000503310003050b030700032f11030005030b1f030500030029030d0003070503000003050703000b03300003000503250003053003300003000703300503001103050003000003070b030005031307030500030b25032b0003000503070003051303170703002f030d05031d2f03051f030711030b0d) else (if i < 12 then 0x2503330503000703052b03000b03110003000503070d030533033307031733031f0503000003052903071d03130b030d05030000030500030b0003320d030705031100030507031d00032517033205032932030500030d32030b07030005032b0003050d03132f030700030005030007030500031100030013030b0503073103 else (if i < 13 then 0x3050003001f030007033505030035030525030b13030711031d0503350703050d033500030035031105030729030535030007030b00030005030d00030500030717031f0003000503340b03051303340003001d03070503172f030507032b34030d1f03350503000003050b03000d031d07031305030b000305000300110307 else 0x3070503372b030507033700030b35033705030037030500030037030d0703000503370b03051f03370d030700030b05033b0703051703000003000003000503070003050b03130703362f031705030b0d030536030700032913032b05030036030511031f0b03360003070503000003050703110003000d032f05030000))) else (if i < 16 then (if i < 15 then 0xb03050003072b033900030b0503250d030539031d00030011030705031339030507030039033500030d05030b17030513030025030007030005033d0003052f03000b03073803380503000703051d030d3803380003130503070003050d03290703000b033805030013030500030700030017030005030d3b03050003251103 else 0x3003b033d0503073b030500030d0703111f030005033b0003050d03070b03251d033b05030000030500031300030000030705030d00030507031729031d0b03000503112503053b030b00030007031f0503003a03050003003a030700030005032f0703051103000d030b000300050307350305000311070300000300050317) else (if i < 17 then 0x130003052b033d0003073d033d05031d07030513031f3b030d0b030005030700030500030b0703000003110503000003053c03071f03003c03130503003c03052903003c030b00030705033c0d030507033b35032f25033c05032b0b030517030000030007030b0503290003050003000003070d031705033b0703050b033b11 else (if i < 18 then 0x11033f2b030005033f0d03050003131703110703000503002f03051d030000030713030d0503170703050003003e033e0d03000503070b03053e03430703003e030b0503112903050003073e033d0003000503001703050b032b13030000030705030b0003050703350003173d032905030d1d03050003110b033d0703000503 else 0x3002b030517030d25031d2f03070503000b030507033d40034011030b05034000030540034000030007031105030d1303050b030043030700032f05030b0703050003001d030000033505030711030500032507030d00032b05031f3f03050003070d033f3b030005033f0003053f033f0003290b03070503001f030507030b))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then 0x703421303000503420003050b030700030d42034205030b2503053d03000d031f00030705034700030507032f0b030000031d0503000003050003001303000703410503110d03050003004103070b030005034107030541030b00030041030d0503074103051103000703410d033b05034300030513030700030b00031f05 else 0x503290703051f03170b033500030005030713030500034907030011030d05032f0003054303070003430b031105030043030500030b17031300030705033b1d030507030d0003004303430503171103050d030029030b07030005031d0003054703001f030700030005030d07030500031300032535030b0503071703052f03) else (if i < 22 then 0x30d11034507032905031f4703050d030b1d03074503250503000703050003001303454303000503071f030517031d07030b4503450503004503052503074503000003170503110b030500030000030d00030705032b3503050703440d03004403440503003d03050b030044034407030005030b000305440311000307440313 else (if i < 23 then 0x705030047030507030047030b0003000503470003054703470d03130703000503000b030500032500030700030b0503000703050003003503171d03490503070d03050b034607030046034605030b1103053b030746031d00030d0503462903054603460b03000d03070503354603050703000003000003000503000003052b else 0x30711030000030b0503481d03054803291f03114803070503004803050703003b03480d030005030b49030548031700030007034805032548030513030d0b03070003000503110703050d033500031f00032b0503072f030543033b0703000b031305030d4703051103074703471f033d0503171303054703110003472b03))) else (if i < 26 then (if i < 25 then 0x34a0503074a03050d030007034a17030005034a0003054a03070b030011034a05030d00030500034700033b00030705030000030507031349033d0b030005034900030549030b00030d07034905034f1103051703000d030700030005034907030549034900030b29031705030725030500031f0703493d032f0503000b0305 else 0x500033d1103071d030005031307030525034b0d03110b034b0503074b030513030b07031d00030005034b0003054b03074f03004b034b05031f0d03052f03003d030b00030705031117030507034349032b00030d0503000b030500034a1d031707030b0503004a030511032f2903073b030005034a0703050b030d2b031325) else (if i < 27 then 0x4d034d0503434d03053d035347034d07030d05034d0003054d03130003070d03290503000703050003000003001303110503070b030500030d07034c00030b05034c0003050d03074303004c031d05032b1103050b03174c034c35030705030b00030507034c1303004c03250503004c03052903000b030007033b0503000003 else (if i < 28 then 0x3050d03001103170003070503250b030507034e0003114e030b05030d4e030500031f2f03290703130503490003050b034e25030717034e05030b0703050003001f030d4f030005030700030500032b07032f00030005034d1d03054d03070003134d034d0503004d03051103004d03350b030705031d0d030507030b00031f else 0xd2903500503001f03050b03070d030013035305030b2f030549030035032511030705034f0003050703290b03004f03110503000d03054703004f03430703000503172503054f031d1303070b030d05033507030500030b4f034f0d03000503070003051f034f07030000030005031317030500030700030b2b034e05034743)))) else (if i < 34 then (if i < 31 then (if i < 30 then 0x703050003000b034f2f030d0503070003055103510703110d031d0503001303051703075103510b034705035100030500030b00030043030705035000030507035000031350035005031150030500034950030b07030005030d0003053b035000030750035005031f07030511030050031d00030b0503072b03055003110703 else 0x35207030005035900030529030b00030752033505030d0703050003005203521103000503071d030552032f07030b52031105032952030500030752030d49032505031d0b03055203520d032b1f030705031311030507030000030017033d0503004703050b033b51035107030005030b0d03055103512b0307510351050300) else (if i < 32 then 0x1303050703000d030b0003000503542903051f031d00031107034f05032f0b030553031700030753030b05030007030500030053033b0003290503070003050b035307030053030d05030b5303051d03071703470d03000503530003053503130b03003d03070503174f030507030d1f03001303490503000003050d031152 else (if i < 33 then 0x55035517030b05035500030555035513032f0d030705031f25030507030055035311030005030b00030555030d3d03000703110503131f03050d03540b030735035405030007030513032b5403540003000503071103055403540703000b03170503254903050003075403540003130503540003052b03541d030d3b03070503 else 0x30700030556035607031356035605030d5603050003070b031129030005035635030559035600030025030705034f56030507030056030d0b031f05035617030556030b0d030007032b0503115303050003000003071303550503000703050003432f030b00031d0503070d030511033d0703252b03550503000b03054f0307))) else (if i < 36 then (if i < 35 then 0x110d03070003170503000703050003004f03570b03250503073b03051d030b0703001103570503530d030513030757035700031105033500030525035700030b5703070503005703050703175703570d031305033b0b030557035743031f07030b05030013030500030d0003070003560503000703050b03001703561f030005 else 0x5033d00030559035911031d07035905030043030500033559030700030005030007030529030d5803581703000503070b03050d035807030013030b0503003d03051f03071d032b2f030005030d0003050b035853030058030705030b58030507031d4703580003000503580003051103590b030d07032f0503005803050003) else (if i < 37 then 0x3110003005a030705030d0b03050703005a035a00030b05035a0003055a036117030007035a0503002903050b03535a030700031105030b0703052f03000d03590003000503071303055903590703435903290503471103050003072503590003000503490d03053b032f0003130b030705030059030507030b59031700030d else (if i < 38 then 0x470503005b03050b030711031f59030005030b00030517035b0003111303070503000d03050703000b035b1f031705035b0003055b035b3b030007030d0503001d030535032b5b03070b033d05031107030549030b1303290003000503070003055a030d0703595a031f0503002503050d03075a030b0003350503130003055a else 0x4303110b035c0d030005030717030525035c07033d5c03130503005c03050003072f03170b030005035c1303050d030b0003002903070503004703050703005c033b00032b05030d0003055c035c1f030b07035c0503001103050003296103070003000503000703051d03005b030d2b030b0503070003055b035b0703002503)))))) else (if i < 58 then (if i < 48 then (if i < 43 then (if i < 41 then (if i < 40 then 0x31d05030d35030500030b1103075d033b0503650703050003173d03110003000503070003055d035d07030b5d03490503005d03050003070d03351d034305035d0b03055d035d1703005d03070503115d03050703005d031d0003590503130d03050b035d00034f07032505030b2b03051103005d030749030d050361070305 else 0x50703115f030b2f03000503251303055f035f00030007031f0503350b03055e035e00030711030b05031d07030565030025031300030d0503076103050b035e07032b0d035e05030b4f03050003075e035e00031705035e1103055e030d0b03005e03070503295e03050703132b035e00030005031f0003055e032500030007) else (if i < 42 then 0xd030b05031700030560036011030047030705030060030507030d13031100030005030b3b03050d032f00030007036005035f1703051d035f0b03075f035f05030d0703050003675f03170003000503070003051303470703610b035f05033b5f03053d030735030d53032905035f0003051103430d03001703070503005f03 else 0x3056103110703001d036105034f6103050003070b031361030005032f0003051f036100030d1103070503433d03050703000d03610b031105036100030561030b4903530703000503600003056003130003072503600503000703054f031f1d030b1303650503070003052b036007032960030d0503000b03052f03071f0360)) else (if i < 45 then (if i < 44 then 0x762036205030007030500030011032f0b03670503070d030562030b07031117036205031343030535030762036200030d05036200030513036247030b0d03070503001f030507030062036229031d0503110b030500030d61036107030b0503610003050d03610003072b036105033d0703050b032961034967031705030765 else 0x6303051d031125036307030005036300030563030d1703076303630503490703050d036b6303631103000503070b030563031307036563030b05030d6303050003073b036313031f0503530003050b032529030063030705030b1103050703622f030d6203620503002b03055903000b031707030005031d00030562033b1303) else (if i < 46 then 0x33d4f03070503130b030507031f1103003b030b05030025030513030064030d0703170503640003050b03640d030764036405030b0703056b035964032b3d031305030767030564031d07033b6403640503110d03052903076403644303000503256303054703172b031f0b030705036300030507030b5303130d0363050329 else (if i < 47 then 0x351703050b03073d032965036505030b0d03054303136503170003070503650003050703650b030011030d05030065030500034f65036507031105032b0003056503490003070b036505036d0703051f030b6503651d03470503071103050d036507030065036505030035030564030765030b64032f05030d64030500030064 else 0xb034766036605030766030500030d0703660003250503660003050d03070003110b03130503001d030500030b66035949030705030d13030507032b17030066036605031d66030500033d35030b07034305031100030566036600030766036605036b0703052b032f0d036600030b0503071f03051103660703656603660503)))) else (if i < 53 then (if i < 50 then (if i < 49 then 0x36800030553030b67030713036805036707030567031d00030d67036705030767030500032507030b1103000503673b03051703070003001f03110503000b030500030013034f0003070503670d030507036700030059035305032f1103050b033567036707030d05030b0003056703616d03070d031f050300070305130366 else 0x6943030b6903130503000d03053503711103690703680503290b03050003002f03071d030b0503680703056803476103000d03680503076803050b031f07031300033505030b00030568030700032f6803680503114903050d03000b03680003070503682b030507036829030017036805030d6803051103131d036807030005) else (if i < 51 then 0x5031f6a030500030d6a036a53030705031d2f030507036a6903696a032905030b1f030569036913030007036905030d6903050003170b030700031105034307030569036900032569036905030769030500030007030d0b034f05033d1103051303070d030047031d0503002503052903006503690003070503170003050703 else (if i < 52 then 0x3000703352f030005036b6103052503070b030d17036b0503596b03051d036a0d03116a03070503656a03050703006a03490b032f05032b4303054f030b00030007036a0503000d03050003003b030700030005031107030517031300030b6a030d0503076a030500030007036a0d03170503670b030511030749030025030b else 0x503470703056c031113031d0b036c0503075303056b030b07036c3b030d0503176b03056703076b03610d03000503130003056b032b00030b6b030705030059030507030d1d031f00030005036b0b03050d036b00033b07030b0503001103052b031d6b03071f031305030d0703050b036b0003436b036b05030713030500))) else (if i < 55 then (if i < 54 then 0x17030d29031307036d0503256d03050d030011030700031705032f0703056d036d6c03116d033b0503070b03051f036c0703006c030b0503006c03054703076c036c00030005036c0003050b036c4f030d13030705030b6c03050703170d036c2b03000503350003056c031f0b033d07036c0503006b03051103256c03072903 else 0x3070503000b03050703116e030d00030b0503136503056e036e0d032507036b05036d6e03050b036d6e030711034705030b07030559033d6d036d1703110503070d03054903350703006d03130503001f03050003076d036d00030d05031d1103056d036d0003000b03070503536d030507030b3d036d00036505036d000305) else (if i < 56 then 0x50b03076f036f00036705030b2903056f034f11036e1f030705036e6d03050703130b03110d033505036f6e030500031d17032b07032905036e3b03053d030d0003070b036e0503170703050d030b6e036e25031f0503070003056e036e0703004f034305030d4703051d030713030b67030005033b1703051103490003006e else (if i < 57 then 0x31d0503073d03050d031107030070037005036f7003056f03077003700b034905030d6f030517030b59036f11030705032b00030507036f1f03291d03110503001303056103006f030b07030005036f2f03056f036f0d03076f036f0503000703052503006f031349030b05030700030535035307031f71036f0503000d03 else 0x30571030b25030771037105030007030570033b0d037113037005030717030571037107030b71037105031d0003057003070003177003700503000b03050003297003702f030705033d00030507032513030035030d0503117003050b036b70037007036105030b00030570037000030770032f05031307030511030d0b0370))))) else (if i < 68 then (if i < 63 then (if i < 60 then (if i < 59 then 0xb72031f0503004f030571031172037207030d0503720b03057203652903070d030b05037107030553031700030011032b0503073503050b030d07037147031105030b0003050d03070003137103710503437103056d03000b03712b030705030d11030507032f0003357103710503177103056b03007103590703530503711f else 0x7303050d03726703431703070503737203050703731103723d037305030b7303052903720003110703720503007203050003000b030765034f05037207030572036100030d1f03720503074303051703000703720b03000503112b03057203071d033b72031705036d7203051303007203250003070503720d030507031d0003) else (if i < 61 then 0x30d4303730503741303051f03070b03737403250503177403054f03732f03677303070503002903050703357303130b033b0503730d030525030b00030007031105037117030500031f73030700030d0503730703057303732b030b0d03730503071103050003130703490003590503730b030573030700030013030b050300 else (if i < 62 then 0x3b0703051d03756503530b030d0503072f030547030b0703000d037405036174030500030774031100030005032b1f030574030d00030b74030705031374030507030074037400030005034f0b030513031771032907030b05030d1d03050003003d03070003000503740703050b037400030074031305030774030511037307 else 0x75031707034705037559030575031100030775037505030d0703050003007503750003000503070b03053d032b07030011030b05032553030543030775030d0003110503753b03050b03130d030075030705030b75030507032925036b1303000503591103057503750b03000703750503000d03051703747503077403740503))) else (if i < 65 then (if i < 64 then 0x3760b03050703760d030076030b0503537603053b030011037607031d0503130003050b032f17030776032b05030b0703051303492903763503000503074703057603760703256d030d05030076030500030776031f0d03130503116103057603760003000b030705036713030507030b6b031d1f03430503767503050d037f else 0x77f030077030d05030b7703052503117703770d030705032f35030507033b0b03004903770503001d030500030d77034707031705033d0003050d03775303070b031105031d07030500030b7703350003000503072b030565036d07030077037705032911030576030777030b7603760503773d03052f031713030d25030705) else (if i < 66 then 0x5030778030500030007032f00036505030d1703051303071103000b037105030078030500030b4303110003070503356b030507036700030d61031305031f2903050003000d030b0703000503781303051d03782b03071703490503110703057703773b037877030b0503070d030578034f0703137803780503770003050b03 else (if i < 67 then 0x30b0d03073d030005032507030579031100036d47037905030779030500031707030b13030005032b0d03057103072503001103790503000b030500030079031d0003070503794903050703591703780d03790503787903050b034713037907031f05030b11030579030d7803077903000503780703050d03250b030078033d else 0xd05037a7f03057a037a00030007037a05031d0b030561030011030700030b05037a0703057a030d0003117a037a0503071303050b030007037a79033b05030b2503051703071f033d29037a05030d2f03052b03790b031379030705031143030507037a79037967031d05037900030579032959030d07037905038379030511)))) else (if i < 73 then (if i < 70 then (if i < 69 then 0x11037b00037f13030705030d1f03050703117b037b43034f05030b0003051d037b00034907032b05037a7b03057a037a0b030711036105037b07030535037b0d03592f03110503077b030553037a0703170b037a0503007a03050003077a03650003000503130d03051f037a4903006b03070503001d03050703007a030b1703 else 0x3130503007c03050003070b031d00031f05037c1303053d036b11037b35030705037b0d030507037b7c03110b037b0503476703052f030b7b031307030d05037b7c03057b03171d03070d036d0503000703052903007b030b71030005030700030525030d07030059037b05031f0b03050d030717037b00030b050329000305) else (if i < 71 then 0x51103002503290b03430503077c03057d030b07037c7d037d05037c7d03053b030713032b17037c05034f7c03050d03657c030b11030705037c00030507037c0003007c031105030d0b03054303252b037c07030b05032f29030513037c0003077c037c0503000703050b03007c030d1d03830503070003054f037c0703007c else (if i < 72 then 0x7037d05030d7103057e03294f03077e037e0503350703051f037d1103137d037d0503070b030500033b07030d00030b0503170003054903070d03007d037d0503001d03050b03007d032f65030705030b0003050703130003007d03470503110d03050003000b037d07030005037d8303056d037d1f03077d030d0503000703 else 0x30507037f1303477f030b05037e2f03051703111d036707037e05031f0d03050b032b7e030725031705030b0703057e031d00030011030d0503071f030513034307037e0d031105037e0003052b03076103007e037e05036b53030500030d35037e0b030705037e11030507030b3b03257e037e05037d1303057d037d67037e))) else (if i < 75 then (if i < 74 then 0x130d031d05030b1703057f037f0003007f03070503297f030507030d0b03174f032b0503710003050d037f6d031107032f0503537f03052503134303070b031f05030d0703057f030b00030013037f05030759030500038907031d49037e0503117e03057f030729030b7f033d0503617f03057e03350d033b7e030705037f0b else 0x49030511031f07030080037f0503131d030500030780036b0b032905038000030513030b1f030d80030705031d6103050703470d033d11030005038000030580038017030b07031105037f2b030589034f8003077f033505031707030580038053031f80030b05030711030529037f0703803d030d0503437f03050b03077f03) else (if i < 76 then 0x3073503810503000703050003008103810003000503070d030581031307030b8103810503008103050003076b031113030d0503250b03051703533d03800d030705038b8103050703802b03618003170503658003050b030d25038007038105030b8103050d03801303074703800503000703052f03000b0380000300050307 else (if i < 77 then 0x1782030511030082032f0703000503820b030567030d47030782030b05032b0703050d032949031d4303130503071703050b038207038111038205030b13030581030782031781031105031f8103058203710b03818203070503813b03050703831d030d6d03810503001103056503000d038107030005038100030581030b00 else 0x29038382030705034782030507037f82031f13038305030b83030582032b11030d0703650503838203053b03670b03071f03830503820703058203175903838203530503074f03052b03000703820b031d0503820d03058203072f034983038205031135030500030017038200030705031300030507036d00030b0d03820503))))))) else (if i < 117 then (if i < 97 then (if i < 87 then (if i < 82 then (if i < 80 then (if i < 79 then 0x3498303051103070b035984031305033d0d03058303118403841703070503841303050703848303830b030d05032900030583030b0003000703830503006503054703003503072b031105038307030583030d1f030b8303830503071d03050d03000703830003250503830b030553030700030083030b05030d830305000313 else 0x8584033b0b036105030729030571030b07030084036b0503001f03050d030711038900030005031700030584038413030b59030705030d8403050703008403842f03000503840b030584031d00030007030b0503131703054f03358403076703000503110703050b03840d031784032f0503078403051f032507038483037105) else (if i < 81 then 0x503851303051103850003078b038505037f07030500031189030d0003170503070b03058503490703136b030b0503008503052f03078503291103350503852503050b03852b03003b030705030b0d03050703438303851d033d0503858403058503130b038407030d0503841103054903848503070d036705031f0703058503 else 0x38b1f030086030b0503430d030500030013031707030005032b0003050b038611030786030d05030b0703050003858603110d038505030785030586032907031f17038605031d86030513030743035325033b05032f6d03050d03868503470b030705031186030507030b4f038685031305030d850305000300850385070359)) else (if i < 84 then (if i < 83 then 0x8705030b43030511030d8703130003070503877f03050703110b038687038705033b8703051f03863d038707038605030d8603058703871703070b03250503860703052b030b87032f8603110503078603051d036b07030d1303000503860003052503070d030b35036d0503001103050003008603860003070503860b030507 else 0x8703870703888703870503882f03056d030787030d0b032b05031359030529030b0d03881d030705031f87030507034f87031188038805038749030587038700030b0703170503290d030583032587030700031305035307030587038700030065030b0503071303056b033d0703870d03000503590003050b03071d03354f03) else (if i < 85 then 0x3880503890703051103898803671f038905030725030588031107030b88030d05036d1703050003073503880d032f0503880b03053b03880003171103070503612b030507030d8803880003110503880003050b038800037107038805030b88030500030088030717031d05030d0703053d03880b0387880388050307890305 else (if i < 86 then 0x500030d3b03890703000503890b03050d031f0003077f030b0503000703051d032f1103892503000503070003050b031707031189031305030b3d03050003072b034f0003830503891303058903890b030d8903070503888903050703530d038b8803880503117103058903894703130703890503171d030588030b8903072f else 0x30705037100030507031300030d17032505030b8a03054703110d03610703350503954f03058a038a0b03072903430503890703052503898a038a1103890503070d03058a038a0703890b03110503898a030517030713038a89030d0503478903058a031d8903890d03070503891103050703898a030b8903890503136103)))) else (if i < 92 then (if i < 89 then (if i < 88 then 0x3056503070b032f8b034705030095030553032b71038b8a03070503178a030507032511038a0b038b05038a1303058a030b29031107031d0503498a03052b030d8a03078b033d05038a0703050d038a8b030b3b034f0503078a03058b035907031789035305030d0b03053503070003001d030b0503001f03050003008a038a else 0x8b0b038c0503078c03050d030b07033d8b031705038c8b03057f03078b031f8c038c05030d8c030549038b8c030b8b03070503258b030507038c13038311038b05038b0b03058b038b00030d07030b0503008b03050003170d030761033b0503130703050b03436b03008b038b05030711030513030007038b00031f05038b0d) else (if i < 90 then 0x8d03051f038c8d03078c038c05038d0703058d036d0d038c53037f0503070b03058c03670703008c030b05033b3503050003078c031117036505038c0d03050b031f0003258c030705030b2f03050703898c035900030d05038c0003058c03490b03350703290503112503051d03138c03078b038b05039707030517030d8b03 else (if i < 91 then 0x3008d030b05031f8d030511030035032b07030d05038d4303050b03111303070d038d05030b0703058b030017038d00030005030700030561030d07030011038d0503138d03050d03074f038d49031105038d65030513033d8c031d0b030705030d8d030507030b8d03298c032f05038d1103058d038d8c038c07031305038c else 0xb8e03050d03008e036500030705032b1d030507038e0b031347038e05030d53030517033511038e07031f05031d8d03052f03838d03070b031705038d0703053b030b8e030d2903590503078d030595031307034367036105038d8e03053d03078e030b1303250503118d03058e03298d03538e030705038d0b030507031700))) else (if i < 94 then (if i < 93 then 0x7030d8e03350503258e03051103070d038e0b038f05038e1703058e030b8f038f8e03070503133d030507038f2503178303970503890d030513038e8f030b07038e05038f8e03058f033b29030743030d05032f0703058e038e0003000d030b0503078e030500030007038e1f036705038e1103050b03070003008e038e0503 else 0x3900703054303908b038f1d030d0503079003058f038f07030b0d038f05039067030590030711031d90039005038f0b03051f030d0003112b030705035925030507030047032f13030005038f0003050b038f17030007038f05030b8f03050003001d03076b030005031107030571031f0b03008f038f0503078f03058e031d) else (if i < 95 then 0x5390032907036d0503130b030511036b95030790030b05030d0703051303117f034f0003000503070003050b039007030035033d05030b2b030500030790030d1103130503900003051703900b034925030705038f1303050703659003903b03170503905903059003908f038f07039005038f0d03058f030b9003078f032905 else (if i < 96 then 0x503914f03050703290d032b91039105030b35030500031391038907030005037f0003056b03910b030713032f0503900703059003902b03113d03250503071703059103910703350b030d0503909103059003079103170d031f0503911d030525039113039091030705031191030507030d61030b65039005031d9003050d03 else 0x3070b036792030d05032b9203051103918903920d03070503924703050703119103910b03130503359203056d030b1d039207034f05033b1303050d03921f030711039205039107030591031792030b91031105030791030559039d0703132903470503910b030591030767039791030b05034911030500034317030d2f0307))))) else (if i < 107 then (if i < 102 then (if i < 99 then (if i < 98 then 0x930503071f030592030b07034713039205030d2503054f030792039293031d0503837f030592035911030b17030705034392030507030092030d00030005036d0b030592033d0d030007030b05036b6103050003009203071d03000503250703050b03922903958b03920503070d030517030007031d0003000503923b030513 else 0x9303930d03074903130503000703051103009303930003290503070b030583031107037f25030b0503000d03050003079303932b03000503170003050b039397031311030705030b7103050703005903930d031105039392030593038b0b039207039305031f17030529030d9303079203920503930703050d03139203170b03) else (if i < 100 then 0x30b05039d94030500030094036b0703250503943d03050b031d3b030794039405030b07030593030d11031f6103170503072b03050d03470703115303490503939403059303079403941f039305030d9303051d033b2f03930b030705039394030507030b6d034393033505031129030594031793030d070394050365940305 else (if i < 101 then 0x567039495032b94030705030d1703050703950b03533503830503949503059403116b03130703950503954903059503952b03070b039505039407030594030b0d031d1103940503072f030595031f07039417031105033d95030594030700030b4303940503710d03050003001f03941303070503940b03050703941d030094 else 0x95039505032b9503056103071303950b035905031d83030543030b4703966d03070503960d03050703961103359603960503131f030595039500030b07030d0503005303051303001703070d036505039507030595039525030095030b05030795030500030d0703953b03130503110003050b030771039429039505030b1303))) else (if i < 104 then (if i < 103 then 0x30529032b9603130d030005030700030511037107030b9603960503539603051d03079603963d03610503290b03050d036d00030096030705030096030507031396032511039505030d9d03050b039649039507031105030b96030595032f96030795038905039607030596034f0b030d96033b050307110305970395070396 else 0x4f07032b05030d0b030525034300030797030b0503130703059603a31f03659603960503078b03050b039707030d2b032905030b1703059603070d031196039605033b9603054703970b031767030705032f97030507039635031f8903960503970d030597031d96033d07039705031197030596030b97030717030d05039707) else (if i < 105 then 0x97030507036143039798036b05030b9803051103972f039807038b0503980d03059803110b030798037f05034907030597033d98032913030d0503079703051f031707032f0b039805039798030597030798039897031105030097030500030d97039700030705039500030507033513030b1d039705030011030500031f9703 else (if i < 106 then 0x32b0d03990503252f030513039899039929030705039967030507030d9803980b03990503980003050d030b1103000703130503009703053d032998030700037105030d07030598038900030b9803350503079503053b030007039800030005031d0b030517030797030d98030b0503114703059703250d0398970307050398 else 0x73d03058b030b07031f6503990503006d03051103071703251303000503970003055903113b030b1f030705031799030507031d0d03999803980503990b030589039961039807030b050398990305710349130307a303110503990703050b033b98034799031f0503079903051d03650703179d030d0503131103059903070b)))) else (if i < 112 then (if i < 109 then (if i < 108 then 0x99030783031d0503990703051703479a03359903130503070b030529032f0703999a030b05034f1303052b030711033b99030d05039a9903050b039a9903110d030705030b9a030507036b1f031325039905039a99030553030d0b031d07039a0503619a03050d03179a03079903990503110703054f03009903430b03000503 else 0x39a1703059a03a74f039b07033d05032f1d03050b030d5903079b039b05030b0703050d03119b039b2b039a0503079a03059b039b07039a9b032505030d9b03059a03070003001103290503009a03050003009a039a0b030705031335030507030b67030d9a039a0503009a03051303590d039a07034905038b1103059a032b) else (if i < 110 then 0x1d25032f9b030705036b1303050703170b039b3d031f05039b0003059d039b00030d07039b0503002b03054303000d03070b030005039b0703051d030b1703119b039b0503079b03056d03250703299a039a0503170d03059b030765030b53039b05039a4903059a03139b039b9a03070503110b030507039b9a03670d030b05 else (if i < 111 then 0x503009c030500030749039c0b03000503650d030511030b1303714f030705039b9c03050703112b031d29030d05037f9b030517039c9b030b07039c0503139c03059b039b9c030711031705033b07030513030d2f033d1f030b0503079c03050d039b0703599b034305039ca303050b030747039b9c031305030b1103059b03 else 0x39c6d039d9c039c0503079c03059d030d07030b9d039d05039c9d03050d03079d039d25039c05039d0b030565039d11039c9d030705030d9d030507039c9d03119c039c0503672f03050b03139c039c07031d05030b0003059c031f3d030713039c0503470703050003950b03251703000503070003059c039c07032b61039d))) else (if i < 114 then (if i < 113 then 0x9d05039e0b03051d039e8903079e030b0503a707030511039d43030d9d039d0503079d03050b031107039d97030005030b7f03051303070003002f039d0503531f03050003000b036b11030705039d0d030507039d9503009d03110503291d03053b039c17039d07030d05039d1303059d030b9c03070d039d05031707030535 else 0x70300a3039e1f030005030b0d03059e036700039707039e0503009e03050003250b03072b030d05039e0703052f031311037f0d039e0503072903059d039d0703110b031f0503714703059e03079d039d9e039e0503439e03050d032f6b034f3503070503499d030507033b53030b9e031705030d9e030567032b13039e0703) else (if i < 115 then 0x39e0503139e03059f030d1703439f030705039e9f030507039e9f039f0b031d0503172b03059f030b1f039507039f05030d9f03059e038b9f03076d031305039f0703059f03539e030b11039f05030713030549039e07030d1d031105039f0b03059f03070d03179f030b05039e3d030583039e0003139e0307050300110305 else (if i < 116 then 0x517030b07039f43033b05039fa003059f03072f030d9503170503a06b0305a003a00d030b13030705039f1d030507039f1103657f039f0503000b03050003009f031107030b05031d0d03051f036d0003079f039f0503350703050b03171303a300030d0503072503059f032907039e0d034f0503115903059e03070b039f3b else 0x3d030005034f0703052503ad000317a003a00503070b030511031d0703a747030b0503a0000305a003079f039f0d034905039f1303050b0335a003a017030705030b9f030507030d29039f11035305031fa003050d03610b03130703110503a09f0305a00347970307a0038305030d0703059f0371a0032b0b033d0503071103)))))) else (if i < 137 then (if i < 127 then (if i < 122 then (if i < 119 then (if i < 118 then 0x305a1030da0036d0703a10503a06703050b03a0610307a0033505030b0703052b03a1a003a01d032f050307a10305a003a00703a11f03a00503a1a00305430307130311a1036b050317a10305290397a1030d0b030705033ba0030507030b0d03a0a103250503138303055903a09d03a107031f0503111703051303001d0307 else 0x29530307050325a2030507033d0b030da103a105031d13030511032f0d03a10703710503a1a203051703112503070b03a10503610703057f030ba103130003170503070d0305a103a10703001103a105039d2903050003071f030b6b030d0503a10003053503a14f03000d03070503a00b0305070313a703a12f030b0503a111) else (if i < 120 then 0xd0305a203070003000b03a205032fa203053d030ba203250003070503a21703050703a21303000d03a20503006d030571034311030b07037f050347250305a2030d4903073503a20503130703050d03a1a203a289030b050307a103051303a20703831703a205030da203050b0307a203a2a1032b05030b1d03051f03a2a103 else (if i < 121 then 0x32fa303ad0503075303050d03a207030ba203a20503a39d03051103072b0313a3031f05030d0b0305a20311430359a203070503a3a203050703a33b03a2a3036d0503a2a303050b03a21d030d0703a205030ba20305a303130d03072903110503a2070305a2031d0b03a31303a205030761030547033b0703494f03a305031f else 0xa30b0305a303a313030717030b050329070305a403a40d03a3a403a40503074703050b03a30703a4a303a305030ba30305a303071103a3a4031d0503350d03051303890b0311a30307050300a303050703002f03a359030d0503a33d03052503a3290300070313050343a3030500030b6503071d038b050311070305a3030da2))) else (if i < 124 then (if i < 123 then 0x170313a403a405030ba403054903a353034707030d0503179503051103350b03070d03590503650703051f0311a403a40003a3050307a3030589030d07034f0b03a405036b1703050d0307a403a41103a30503a4a30305ad0383a3031771030705030d43030507031fa4030ba303a305032ba30305a403a4a3039d0703a40503 else 0x3a41103050d03a4a503a5a403070503132503050703a51d03290b03a505030d4f030513030ba503a50703a405031fa40305a5031d1103072f03a5050367070305650349a5030ba403130503071f0305a503170703a48303a50503250b03058b0307a503a5a4030b0503a52903051d032ba403a4a503070503110d03050703a4) else (if i < 125 then 0xb07030da5031d0503a6710305a603070d03a51f03a60503592b03051103136d030b2503070503893b0305070311a5033d1303a70503a50b0305a503477f03a607030b050397a50305350300a5030711030d05038b0703050b032f00031d0d0311050307a503050003530703253d032b0503a5a403051703070b0371a5033505 else (if i < 126 then 0x503a7070305130367a603a6a7030d0503070b0305a6031f0703000d030b050300a603050003071703a635031305031da503050b030d1103a5a6030705030b1303050703a5a60311a3036105032fa503054303a60b03a50703a605030da60305a503a5a60307a503490503b30703056703a6a5031f0b0365050307a60305a503 else 0x313a703a70703a60503a73503050b03a72f03071303a705030b0703051103254703a7a603a3050307a60305a703110703a6a703170503a6b303051d03078b030da603a60503a7a60305a703a70d03a60b03070503a649030507030ba703a7a6031105034fa60305a703a7a6032b0703530503130d03053b0317290307a603a6)))) else (if i < 132 then (if i < 129 then (if i < 128 then 0x70503b51103050703a80b03891d03130503471703052b03a7a803a80703a7050335130305a80361a703070b032905032507030559030b1103a86703a70503077f0305a8034307031100030d0503a7000305a7030725030b0d03a705031fa703050003001d03a700030705032b0b030507030da603a6a7030b0503111f03050d else 0xa903078903a80b030d05033d000305a8030b0003000d0307050300a80305070317a8031f53032f0503a8a70305a8030d13030b0703a80503a7a803050d03a74303071f03a70503830703054703a817033b11030b0503076b0305a703a70703a8a703110503172503050b03073503a7a803a805030ba80305a703a749030da703) else (if i < 130 then 0x36b0503071103051d034f07030b2903a905030d2b0305a703079503a98b033b0503a90b0305a903a9590313a903070503a8a9030507032911030da803470503a9a803050b031f0d031107039d05030ba90305a80371a903074f03170503a9070305a903130b03a8a9032b0503070d0305a803a80703ad1303a8050311a80305 else (if i < 131 then 0x5aa03aa0d0307aa030b050317070305a9038b1303aa6b03a9050307a903050b03aa07036daa03aa05030b0d03053503071d03436503a90503131703050003000b03a97f03070503a9ad030507031d0003170d033d050349a90305000300a903a90703110503a9a803052f030ba80307a903130503a80703050d03a8a9035317 else 0x30d05030b110305aa03aa0003130703aa050300aa03052903a90b030759031d0503aa070305aa030d2503a943031f0503073b03050d03a90703970b0383050329610305490307a90311aa03aa05030daa0305a903a9aa03aa1303070503aaa903050703aaa9030baa03aa05033baa0305a9032517030d0703a90503110b03))) else (if i < 134 then (if i < 133 then 0x3053b03ab6503aaab030705030dab03050703471f03250b03aa05031329030511030b3d03350703ab0503aa1d0305130311530307aa03aa0503ab070305ab036b0d030bab03290503076d0305aa03aa07031f1103130503ab0b0305ab0307aa0361ab030b05032b0d03051703aaab03951f03070503abaa0305070349aa032f else 0xabac03ac050335110305ab03079703ac2b03ab0503acab0305ac031d17030b6103070503ab0d0305070313ac03acab034f0503170b03051f03b31103ab07030b0503ab2f03057f03ab0003070d03ab0503aa0703050b03aaab03ab95036d05030717030543030d0703674903590503ad3503050d03070b0317aa03aa0503114f) else (if i < 135 then 0x703056d03acb303ab0d03ac0503070b03051303ab0703acab030b0503acab0305110307ab03ab1d03170503abac03050b0311ac03832f030705030bab03050703acad031dac037f05030d130305ab03290b03a30703890503ac1f03052503acab0307ac03110503ab0703053d0317ac030d0b03ab050307ab0305ac030b0703 else (if i < 136 then 0x31f0703ad05030d1103050b03132b0307ac035305030b070305ad03adac03171303ad050307ad03052f03ac07030dac03950503673d0305ad03070d03ac7103ad05034fad0305ac0325ad03110b03070503adac030507030b13033bad031f0503590d0305ac0335ad030007031d050300ac0305000397470307b5030d050311 else 0x11ae03050703ad0b03aead0365050343250305350317ad03ad07031305039d0d030511031f4f03070b033b05030007030529030b4903ad00030d050307ac03055303ad0703b50d033505032fad0305ac030743030b1103ac0503178b0305ad030dac032bad03070503470b03050703acad03adac030b05033d1d03056103ad25))))) else (if i < 147 then (if i < 142 then (if i < 139 then (if i < 138 then 0xad03ad0b03ae0503ad1103052b030b2f031dad03070503aead030507030dad03b32503ae0503ad6503050d0383a7030b0703ad0503ae290305170389110307ae033d05030d07030597037f1d0311ad030b050307ad0305ae03ae070371ae0329050313ae03050b0307ae030dad03ad05030bad03051303ae0d03adae03070503 else 0x3072f0305ae03ae07030b2b031f050349130305af0307ae03aeaf03af0503ae0b03051103aeaf030d8303070503af1703050703110d03134f031d0503ae3b03050b03aeaf03170703ae05030b470305af03af6b03071103000503ae070305ae032b0b0329ae03110503077103050003130703ae17030d05033bad0305590307) else (if i < 140 then 0xafb00307af030b0503710703053b03003d03af0003000503070d03050b0325070353af032f05030baf0305ae0307af031f67030d0503afae03058b03170b03470d03070503131d03050703597f03111f03ae0503af35030513030db5036507032b05031d9d03050d030b170307b303ae050395070305af0361ae03aeaf031305 else (if i < 141 then 0x5030b970305af036d2b03b00703af0503b06b03051f030d0b03071703b00503890703050d03b5b003b0af03af050307af0305b003110703af0b03b005030db00305af030729039daf036705037f530305b003132503af1103070503af9503050703afb0030b130311050335af03051d03b00d03af0703170503af0b03054903 else 0x3a31303b1b0030705032f1103050703b11703b00b03b105031fb10305b0030b83030d0703b0050313b00305b103650d0307b103430503b00703051303b011030b1d03b0050307b003052903350703110003000503610b03053d03073b031db0030b0503af2503052f0347b00317af03070503291303050703b0af034f0d03b0))) else (if i < 144 then (if i < 143 then 0xb1050311b10305170307b103b19d034f0503b10d0305b103b18b030bb103070503b03d03050703b0b103b13b030d05031d0b0305ad0311b003b007030b0503bfb10305b003b0b103071303b00503b10703050b030d5303b01103490503074f03050d031707033b590311050397b00305b103070b03b025032905030d670305b0 else 0xbf031db203892b03b10503070b0305b2030d070317b2030b050383b203050d03071f03b2b103b10503b2b103050b0353b10361b2030705030bb203050703b111036d1703130503b2490305b203b20b03110703b20503b1130305b1032bb20307b1032505033d070305b203430d03b10b03b205030700030535030b0703131f03) else (if i < 145 then 0x3b20503112b03050b0317b203071d03b305030b07030583031365030db203b2050307b2030511030007031d13033d0503b2000305b203071703b1a303b20503472f03051f03b16703b20b03070503170d030507030bb103b111032b0503b1b20305b103b11303b207030d0503b2b103054f0325b103070d03b20503b1070305 else (if i < 146 then 0x50703b20b03b3b203b20503290d03056b03b3b203250703a30503b2430305b203b2b303070b030d05035907030517030bb203b20d0353050307130305b203c10703b3a7031705031f3b0305b30307b2030b7f031d0503b2b303050d03b2290313b203070503b30b03050703b349033561030b05030db3030547036b8903b307 else 0xb03bf050311b303051d030bb3031f1303070503b3b403050703b33503b4b303b30503b41703051103b4b3030b0703b405030db403059d0311b40307b303b30503b4070305b403b41303b325030b050307590305b3032f07030d1103b30503001d03050b03070d03b317031105030bb20305710395b2033d8b030705031db303)))) else (if i < 152 then (if i < 149 then (if i < 148 then 0x3052b03b507030b0003130503b4110305b40307b3030d4f039d0503b30b03056d033b0d03b4b30307050367b303050703171d03b3b4032505036bb303050b033d1103130703b305030b0d030561031d1f03074303b405032b0703052503b30b03b4b3030d05030729030565038b0703b30d03b4050317b40305b303073d03b4 else 0x72b030b0503110703054303b52f03b41703350503071f03050b03290703b571030d05030bb403051103071303b40d03b505036db503054903110b032fc103070503b5bf030507030db403b4b503b5050313a303050d032bb503b50703b40503b589030513030b3b030753031105030d0703051f03a7b5031d9703b4050307b4) else (if i < 150 then 0x130305b6030d1703830703b60503b51103050d03590b0307b5031f050317070305b603b6b50313b603b60503071d0305b503b50703950b03b5050300650305b40307110353b4034305031d170305a703b5b4030db50307050325b503050703130d030bb403b40503b5b40305b50349b4033b0703b505031f0b0305b403b42503 else (if i < 151 then 0x3b6b50307050311b503050703b613030d0b03170503b5b60305b5030b0d03b607032f050329ad03051103b6b50307b603b6050313070305b5031159030b35033b0503070d030513036107038bb6038905033d0b03051d03076d034f11030b0503b6b50305b603b6b503250d03070503b553030507036729036b4703c105030b else 0xa70d0305b70307610313b7032505033b110305b6032fb7030bb603070503b73503050703b74703b60d03290503b60b03052503c59703b707030b0503b74f0305b7030d1103078903b70503530703050b03b6b703111303b6050307b60305b7031f0703b600030005030db50305b603070b03652f03b60503b5b603051703431d))) else (if i < 154 then (if i < 153 then 0x3503b7b803b80503070b03050d03b70703b66d030b050313b70305b60307b703b73d03b605030db603050b03b717032959030705030b8b0305070311b703b7b603670503171f0305b703b70b030d07031305032b3b0305b6037f0d03071103b60503b70703052f03b7a303b60b0311050307170305b6030b0703b7b603b60503 else 0x34fb703050b03b89d03071f03b805030b070305b703350d03b8b703b7050307b703051703130703b7b8038b050325430305b70307b803b81303170503b80d0305b803651103a30b03070503ad6b030507030b250311b7030d0503b8b70305b803b8b7033d0703b8050371b80305c503b7130307b703950503b80703052b030d) else (if i < 155 then 0xb90b0361b903b9050311b9030513031f29031d07030d0503b9170305b903b9ad03070b03b90503c707030511030b1f0317b80313050307b80305b7030d070325b703470503b81303050d03071d030bb8032b0503b7b80305b703b77f034911030705030d0b030507031d3d0313b8030b0503b7670305b703b771032f07035905 else (if i < 156 then 0x50349b803050d030bb303a76b03070503b8110305070371b903b91303b805030db80305b90317b8030b0703b90503b8b903053d03b8b90307b8031d0503290703053503b911030db9030b050307b903051f03b8070311b8035305037fb803050b03074f03b84303b905030bb903059703b83b03b91d03070503130d03050703 else 0x317050307b80305b903b9070347b903110503591f0305b803072b033b0b03b8))))))))

private def scalarExceptions (i : ℕ) : List ℕ :=
  (if i < 78 then (if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,211,223,227,233,239,241,251] else [257,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509]) else (if i < 3 then [521,523,541,547,557,563,571,577,587,593,599,601,607,613,617,631,641,643,647,653,659,661,683,691,701,709,719,733,739,743,751,757,761] else [769,773,787,809,811,821,823,827,829,839,853,857,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,997,1009,1013,1019,1021])) else (if i < 6 then (if i < 5 then [1031,1033,1039,1051,1063,1069,1087,1091,1093,1097,1103,1109,1117,1129,1151,1153,1163,1171,1181,1187,1213,1217,1223,1229,1231,1237,1249,1259,1277] else [1289,1291,1297,1301,1303,1307,1319,1321,1327,1367,1373,1381,1399,1409,1429,1433,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531]) else (if i < 7 then [1543,1549,1553,1559,1567,1571,1579,1597,1601,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1699,1709,1721,1723,1733,1741,1747,1753,1777,1789] else (if i < 8 then [1801,1811,1823,1831,1847,1867,1871,1879,1901,1907,1913,1931,1933,1949,1973,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039] else [2063,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2153,2161,2203,2207,2213,2221,2237,2239,2243,2251,2267,2287,2293,2297])))) else (if i < 14 then (if i < 11 then (if i < 10 then [2309,2311,2333,2339,2341,2357,2377,2381,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2503,2521,2531,2539,2543,2549,2551,2557] else [2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2683,2687,2699,2707,2711,2719,2729,2731,2741,2749,2753,2767,2777,2789,2797,2801]) else (if i < 12 then [2833,2837,2843,2851,2857,2861,2879,2887,2903,2927,2939,2957,2963,2969,2971,2999,3001,3037,3041,3049,3061] else (if i < 13 then [3079,3083,3089,3109,3119,3121,3163,3167,3187,3191,3203,3209,3217,3221,3229,3253,3257,3301,3313,3319,3323] else [3329,3331,3343,3347,3359,3361,3371,3391,3407,3449,3457,3461,3463,3467,3469,3491,3517,3529,3533,3541,3557,3581,3583]))) else (if i < 16 then (if i < 15 then [3593,3607,3613,3617,3623,3631,3643,3659,3671,3691,3709,3719,3727,3733,3739,3761,3769,3793,3797,3821,3833] else [3847,3851,3853,3863,3877,3881,3889,3907,3911,3919,3923,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4049,4057,4073,4093]) else (if i < 17 then [4127,4129,4133,4139,4153,4157,4159,4211,4219,4231,4243,4259,4261,4271,4273,4283,4289,4297,4337,4349] else (if i < 18 then [4357,4373,4397,4409,4421,4423,4441,4447,4451,4463,4483,4507,4519,4523,4547,4549,4561,4567,4583,4597] else [4621,4637,4649,4657,4673,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4799,4831,4861]))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then [4871,4877,4889,4909,4933,4937,4957,4969,4973,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5087,5099,5107,5119] else [5147,5153,5167,5171,5179,5189,5197,5209,5233,5237,5261,5273,5281,5297,5309,5323,5333,5347,5351]) else (if i < 22 then [5387,5399,5407,5419,5431,5443,5471,5477,5479,5483,5501,5503,5521,5557,5569,5573,5581] else (if i < 23 then [5639,5641,5647,5651,5653,5657,5659,5683,5711,5743,5779,5783,5791,5801,5807,5813,5821,5827,5849,5857,5861,5869,5881] else [5897,5953,5981,5987,6007,6011,6043,6047,6067,6079,6091,6131,6133,6143]))) else (if i < 26 then (if i < 25 then [6151,6173,6197,6217,6221,6229,6257,6269,6277,6299,6301,6311,6317,6323,6329,6343,6359,6367,6379] else [6427,6451,6473,6481,6491,6521,6529,6553,6569,6577,6581,6637,6653]) else (if i < 27 then [6659,6661,6673,6679,6691,6703,6719,6763,6779,6791,6803,6823,6827,6829,6833,6841,6857,6869] else (if i < 28 then [6917,6949,6961,6977,6997,7001,7013,7019,7027,7039,7043,7079,7103,7127,7151,7159] else [7187,7193,7207,7211,7213,7229,7237,7253,7297,7309,7321,7333,7349,7369,7393,7411])))) else (if i < 34 then (if i < 31 then (if i < 30 then [7451,7459,7487,7499,7507,7523,7547,7559,7573,7577,7583,7589,7621,7649,7669,7673] else [7681,7717,7741,7753,7757,7759,7823,7867,7879,7883,7907,7919,7927]) else (if i < 32 then [7949,7951,7963,7993,8009,8017,8053,8069,8081,8089,8093,8101,8117,8147,8167,8171,8179,8191] else (if i < 33 then [8219,8231,8243,8263,8287,8291,8311,8353,8369,8377,8389,8429] else [8461,8501,8513,8521,8537,8539,8543,8563,8599,8623,8627,8647,8663,8699]))) else (if i < 36 then (if i < 35 then [8707,8719,8731,8741,8747,8753,8761,8821,8837,8849,8861,8893,8929,8933,8941,8951] else [8963,8971,8999,9007,9011,9043,9059,9067,9091,9103,9127,9151,9157,9161,9173,9181,9209]) else (if i < 37 then [9221,9241,9257,9277,9281,9293,9337,9341,9349,9371,9391,9403,9419,9431,9439,9463,9467] else (if i < 38 then [9479,9491,9511,9539,9547,9551,9601,9613,9629,9649,9661,9677,9689,9697,9721] else [9733,9749,9769,9781,9787,9791,9803,9811,9839,9851,9859,9871,9883,9887,9907,9923,9931,9967])))))) else (if i < 58 then (if i < 48 then (if i < 43 then (if i < 41 then (if i < 40 then [10009,10037,10061,10069,10093,10133,10141,10169,10177,10181,10193,10223] else [10243,10247,10259,10267,10271,10303,10331,10343,10391,10399,10427,10453,10457,10477]) else (if i < 42 then [10501,10513,10529,10589,10597,10601,10613,10663,10667,10687,10691,10711,10723,10739] else [10771,10799,10831,10847,10859,10867,10889,10909,10937,10949,10957,10973,10993])) else (if i < 45 then (if i < 44 then [11057,11069,11093,11119,11131,11159,11171,11239,11243,11251] else [11279,11287,11299,11311,11353,11369,11393,11437,11489,11497]) else (if i < 46 then [11549,11587,11699,11719,11731,11743] else (if i < 47 then [11779,11783,11821,11833,11897,11909,11933,11941,11953,11969,11981] else [12071,12107,12119,12143,12163,12203,12211,12227,12239,12251,12263])))) else (if i < 53 then (if i < 50 then (if i < 49 then [12301,12329,12373,12377,12401,12409,12413,12421,12433,12437,12457,12473,12497,12539] else [12547,12583,12611,12619,12647,12659,12671,12703,12739,12743,12781]) else (if i < 51 then [12809,12821,12829,12841,12853,12889,12893,12917,12941,12953,12973,13043] else (if i < 52 then [13063,13099,13103,13127,13147,13151,13159,13163,13171,13183,13187,13219,13297,13309] else [13313,13337,13381,13397,13417,13421,13441,13457,13469,13477,13567]))) else (if i < 55 then (if i < 54 then [13591,13619,13627,13679,13687,13691,13711,13723,13781,13789] else [13829,13841,13873,13877,13901,13913,13921,13933,14051,14071]) else (if i < 56 then [14083,14087,14107,14143,14159,14207,14243,14321] else (if i < 57 then [14341,14369,14389,14401,14437,14449,14461,14489,14563,14591] else [14627,14639,14683,14699,14723,14731,14747,14759,14821]))))) else (if i < 68 then (if i < 63 then (if i < 60 then (if i < 59 then [14869,14897,14929,14957,14969,15013,15017,15091] else [15107,15131,15139,15187,15199,15227,15259,15263,15271,15287]) else (if i < 61 then [15361,15373,15377,15401,15413,15461,15473,15493,15497,15541] else (if i < 62 then [15643,15647,15667,15671,15679,15683,15727,15731,15739,15767,15787,15791,15803,15823] else [15901,15913,15937,15973,16001,16033,16057,16061,16069,16073,16097]))) else (if i < 65 then (if i < 64 then [16183,16187,16223,16231,16267,16319,16339,16363] else [16453,16477,16481,16493,16529,16553,16561,16573,16633]) else (if i < 66 then [16649,16747,16759,16763,16787,16811,16823,16831,16843,16871,16879,16883] else (if i < 67 then [16903,16927,17021,17029,17033,17041,17053,17077,17093,17117,17137] else [17189,17299,17327,17351,17359,17383,17387])))) else (if i < 73 then (if i < 70 then (if i < 69 then [17419,17431,17443,17467,17471,17483,17491,17597,17609,17657] else [17669,17681,17713,17729,17737,17749,17761,17891,17903,17911]) else (if i < 71 then [17923,17939,17959,17971,17987,18043,18047,18059,18169] else (if i < 72 then [18181,18217,18229,18233,18253,18257,18269,18289,18301,18313,18329,18341,18353] else [18503,18523,18539,18583,18587]))) else (if i < 75 then (if i < 74 then [18773,18793,18797,18869,18913,18917] else [19079,19087,19139,19163,19183]) else (if i < 76 then [19207,19211,19219,19231,19373,19381,19417,19421,19429,19433,19441] else (if i < 77 then [19457,19469,19477,19489,19501,19687,19699] else [19727,19739,19751,19759,19763,19819]))))))) else (if i < 117 then (if i < 97 then (if i < 87 then (if i < 82 then (if i < 80 then (if i < 79 then [19973,19993,19997,20021,20029,20089,20101,20113,20117,20129] else [20287,20323,20327,20347,20359,20399,20407,20411,20431,20443]) else (if i < 81 then [20593,20641,20681,20693,20717] else [20749,20753,20903,20939,20947,20959,20963,20983])) else (if i < 84 then (if i < 83 then [21011,21019,21023,21031,21059,21067,21221] else [21269,21277,21313,21317,21341,21377]) else (if i < 85 then [21559,21563,21587,21599,21611,21647,21683] else (if i < 86 then [21881,21893,21929,21937,21961,21977,21997,22013] else [22247,22259,22271])))) else (if i < 92 then (if i < 89 then (if i < 88 then [22279,22283,22291,22303,22307,22501] else [22541,22549,22573,22613,22621,22637]) else (if i < 90 then [22859,22871,22907,22943,22963] else (if i < 91 then [23173,23189,23197,23201,23209,23269,23293] else [23297,23531,23539]))) else (if i < 94 then (if i < 93 then [23563,23567,23599,23603,23623,23627] else [23833,23857,23869,23873,23893,23909,23917,23929,23957]) else (if i < 95 then [24179,24203,24223,24239,24247,24251] else (if i < 96 then [24509,24517,24533] else [24593]))))) else (if i < 107 then (if i < 102 then (if i < 99 then (if i < 98 then [24847,24851,24859,24907,24919,24923,24943,24967,24971,24979] else [25189,25229,25237,25253,25261,25301,25309,25321]) else (if i < 100 then [25579,25583] else (if i < 101 then [25603,25639,25643,25667] else [25889,25913,25933,25969,25981,25997]))) else (if i < 104 then (if i < 103 then [26251,26263,26267,26339,26347] else [26597]) else (if i < 105 then [26633,26641,26669,26681,26693,26701] else (if i < 106 then [26947,26951,26959,26987,27011,27031,27043,27059] else [27329,27337,27361])))) else (if i < 112 then (if i < 109 then (if i < 108 then [27397,27409] else [27691,27739,27743,27751,27763,27767]) else (if i < 110 then [28057,28069,28081,28097,28109] else (if i < 111 then [28387,28403,28411] else [28439,28447,28463,28499]))) else (if i < 114 then (if i < 113 then [28753,28789,28793,28813,28817,28837] else [29123,29131,29147,29167,29179]) else (if i < 115 then [29191,29207] else (if i < 116 then [29501,29537,29569,29573,29581] else [29879,29927,29947])))))) else (if i < 137 then (if i < 127 then (if i < 122 then (if i < 119 then (if i < 118 then [29959] else [30253,30269,30293,30313,30341]) else (if i < 120 then [30631,30643,30671,30703,30707] else (if i < 121 then [] else [31013,31033,31069,31081]))) else (if i < 124 then (if i < 123 then [31391] else []) else (if i < 125 then [31793,31817,31849] else (if i < 126 then [32183,32191,32203] else [])))) else (if i < 132 then (if i < 129 then (if i < 128 then [32561,32569,32573,32609,32621] else [32971,32983,32987,32999]) else (if i < 130 then [] else (if i < 131 then [33349,33353,33377,33409,33413] else [33751,33767,33791]))) else (if i < 134 then (if i < 133 then [] else [34157]) else (if i < 135 then [] else (if i < 136 then [34583,34591,34603] else [34961,34981]))))) else (if i < 147 then (if i < 142 then (if i < 139 then (if i < 138 then [] else [35363,35407]) else (if i < 140 then [35797,35801,35809] else (if i < 141 then [] else [36187,36191]))) else (if i < 144 then (if i < 143 then [] else [36629]) else (if i < 145 then [37019,37039] else (if i < 146 then [] else [37441])))) else (if i < 152 then (if i < 149 then (if i < 148 then [37871] else []) else (if i < 150 then [38281] else (if i < 151 then [] else [38707,38711]))) else (if i < 154 then (if i < 153 then [] else []) else (if i < 155 then [] else (if i < 156 then [] else []))))))))

private def scalarCell (i j : ℕ) : Bool :=
  let p := 2*(128*i+j)+1
  let a := (scalarBytes i >>> (8*j)) % 256
  decide (p<3 ∨ 40000≤p ∨ (1<a ∧ a<p ∧ a∣p) ∨
    (0<a ∧ 8464*p ≤ 10000*a^2 ∧ 10000*a^2 ≤ 8649*p ∧ a%2=(p%4)/2) ∨
    p ∈ scalarExceptions i)

private def scalarRow (i : ℕ) : Bool := (List.range 128).all (scalarCell i)

private def scalarGroup0 : List ℕ := [0,1,2,3]
private theorem scalarGroup0_ok : scalarGroup0.all scalarRow = true := by decide +kernel

private def scalarGroup1 : List ℕ := [4,5,6,7]
private theorem scalarGroup1_ok : scalarGroup1.all scalarRow = true := by decide +kernel

private def scalarGroup2 : List ℕ := [8,9,10,11]
private theorem scalarGroup2_ok : scalarGroup2.all scalarRow = true := by decide +kernel

private def scalarGroup3 : List ℕ := [12,13,14,15]
private theorem scalarGroup3_ok : scalarGroup3.all scalarRow = true := by decide +kernel

private def scalarGroup4 : List ℕ := [16,17,18,19]
private theorem scalarGroup4_ok : scalarGroup4.all scalarRow = true := by decide +kernel

private def scalarGroup5 : List ℕ := [20,21,22,23]
private theorem scalarGroup5_ok : scalarGroup5.all scalarRow = true := by decide +kernel

private def scalarGroup6 : List ℕ := [24,25,26,27]
private theorem scalarGroup6_ok : scalarGroup6.all scalarRow = true := by decide +kernel

private def scalarGroup7 : List ℕ := [28,29,30,31]
private theorem scalarGroup7_ok : scalarGroup7.all scalarRow = true := by decide +kernel

private def scalarGroup8 : List ℕ := [32,33,34,35]
private theorem scalarGroup8_ok : scalarGroup8.all scalarRow = true := by decide +kernel

private def scalarGroup9 : List ℕ := [36,37,38,39]
private theorem scalarGroup9_ok : scalarGroup9.all scalarRow = true := by decide +kernel

private def scalarGroup10 : List ℕ := [40,41,42,43]
private theorem scalarGroup10_ok : scalarGroup10.all scalarRow = true := by decide +kernel

private def scalarGroup11 : List ℕ := [44,45,46,47]
private theorem scalarGroup11_ok : scalarGroup11.all scalarRow = true := by decide +kernel

private def scalarGroup12 : List ℕ := [48,49,50,51]
private theorem scalarGroup12_ok : scalarGroup12.all scalarRow = true := by decide +kernel

private def scalarGroup13 : List ℕ := [52,53,54,55]
private theorem scalarGroup13_ok : scalarGroup13.all scalarRow = true := by decide +kernel

private def scalarGroup14 : List ℕ := [56,57,58,59]
private theorem scalarGroup14_ok : scalarGroup14.all scalarRow = true := by decide +kernel

private def scalarGroup15 : List ℕ := [60,61,62,63]
private theorem scalarGroup15_ok : scalarGroup15.all scalarRow = true := by decide +kernel

private def scalarGroup16 : List ℕ := [64,65,66,67]
private theorem scalarGroup16_ok : scalarGroup16.all scalarRow = true := by decide +kernel

private def scalarGroup17 : List ℕ := [68,69,70,71]
private theorem scalarGroup17_ok : scalarGroup17.all scalarRow = true := by decide +kernel

private def scalarGroup18 : List ℕ := [72,73,74,75]
private theorem scalarGroup18_ok : scalarGroup18.all scalarRow = true := by decide +kernel

private def scalarGroup19 : List ℕ := [76,77,78,79]
private theorem scalarGroup19_ok : scalarGroup19.all scalarRow = true := by decide +kernel

private def scalarGroup20 : List ℕ := [80,81,82,83]
private theorem scalarGroup20_ok : scalarGroup20.all scalarRow = true := by decide +kernel

private def scalarGroup21 : List ℕ := [84,85,86,87]
private theorem scalarGroup21_ok : scalarGroup21.all scalarRow = true := by decide +kernel

private def scalarGroup22 : List ℕ := [88,89,90,91]
private theorem scalarGroup22_ok : scalarGroup22.all scalarRow = true := by decide +kernel

private def scalarGroup23 : List ℕ := [92,93,94,95]
private theorem scalarGroup23_ok : scalarGroup23.all scalarRow = true := by decide +kernel

private def scalarGroup24 : List ℕ := [96,97,98,99]
private theorem scalarGroup24_ok : scalarGroup24.all scalarRow = true := by decide +kernel

private def scalarGroup25 : List ℕ := [100,101,102,103]
private theorem scalarGroup25_ok : scalarGroup25.all scalarRow = true := by decide +kernel

private def scalarGroup26 : List ℕ := [104,105,106,107]
private theorem scalarGroup26_ok : scalarGroup26.all scalarRow = true := by decide +kernel

private def scalarGroup27 : List ℕ := [108,109,110,111]
private theorem scalarGroup27_ok : scalarGroup27.all scalarRow = true := by decide +kernel

private def scalarGroup28 : List ℕ := [112,113,114,115]
private theorem scalarGroup28_ok : scalarGroup28.all scalarRow = true := by decide +kernel

private def scalarGroup29 : List ℕ := [116,117,118,119]
private theorem scalarGroup29_ok : scalarGroup29.all scalarRow = true := by decide +kernel

private def scalarGroup30 : List ℕ := [120,121,122,123]
private theorem scalarGroup30_ok : scalarGroup30.all scalarRow = true := by decide +kernel

private def scalarGroup31 : List ℕ := [124,125,126,127]
private theorem scalarGroup31_ok : scalarGroup31.all scalarRow = true := by decide +kernel

private def scalarGroup32 : List ℕ := [128,129,130,131]
private theorem scalarGroup32_ok : scalarGroup32.all scalarRow = true := by decide +kernel

private def scalarGroup33 : List ℕ := [132,133,134,135]
private theorem scalarGroup33_ok : scalarGroup33.all scalarRow = true := by decide +kernel

private def scalarGroup34 : List ℕ := [136,137,138,139]
private theorem scalarGroup34_ok : scalarGroup34.all scalarRow = true := by decide +kernel

private def scalarGroup35 : List ℕ := [140,141,142,143]
private theorem scalarGroup35_ok : scalarGroup35.all scalarRow = true := by decide +kernel

private def scalarGroup36 : List ℕ := [144,145,146,147]
private theorem scalarGroup36_ok : scalarGroup36.all scalarRow = true := by decide +kernel

private def scalarGroup37 : List ℕ := [148,149,150,151]
private theorem scalarGroup37_ok : scalarGroup37.all scalarRow = true := by decide +kernel

private def scalarGroup38 : List ℕ := [152,153,154,155]
private theorem scalarGroup38_ok : scalarGroup38.all scalarRow = true := by decide +kernel

private def scalarGroup39 : List ℕ := [156]
private theorem scalarGroup39_ok : scalarGroup39.all scalarRow = true := by decide +kernel

private theorem scalarRows_ok : (List.range 157).all scalarRow = true := by
  change (scalarGroup0 ++ scalarGroup1 ++ scalarGroup2 ++ scalarGroup3 ++ scalarGroup4 ++ scalarGroup5 ++ scalarGroup6 ++ scalarGroup7 ++ scalarGroup8 ++ scalarGroup9 ++ scalarGroup10 ++ scalarGroup11 ++ scalarGroup12 ++ scalarGroup13 ++ scalarGroup14 ++ scalarGroup15 ++ scalarGroup16 ++ scalarGroup17 ++ scalarGroup18 ++ scalarGroup19 ++ scalarGroup20 ++ scalarGroup21 ++ scalarGroup22 ++ scalarGroup23 ++ scalarGroup24 ++ scalarGroup25 ++ scalarGroup26 ++ scalarGroup27 ++ scalarGroup28 ++ scalarGroup29 ++ scalarGroup30 ++ scalarGroup31 ++ scalarGroup32 ++ scalarGroup33 ++ scalarGroup34 ++ scalarGroup35 ++ scalarGroup36 ++ scalarGroup37 ++ scalarGroup38 ++ scalarGroup39).all scalarRow = true
  simp only [List.all_append,scalarGroup0_ok,scalarGroup1_ok,scalarGroup2_ok,scalarGroup3_ok,scalarGroup4_ok,scalarGroup5_ok,scalarGroup6_ok,scalarGroup7_ok,scalarGroup8_ok,scalarGroup9_ok,scalarGroup10_ok,scalarGroup11_ok,scalarGroup12_ok,scalarGroup13_ok,scalarGroup14_ok,scalarGroup15_ok,scalarGroup16_ok,scalarGroup17_ok,scalarGroup18_ok,scalarGroup19_ok,scalarGroup20_ok,scalarGroup21_ok,scalarGroup22_ok,scalarGroup23_ok,scalarGroup24_ok,scalarGroup25_ok,scalarGroup26_ok,scalarGroup27_ok,scalarGroup28_ok,scalarGroup29_ok,scalarGroup30_ok,scalarGroup31_ok,scalarGroup32_ok,scalarGroup33_ok,scalarGroup34_ok,scalarGroup35_ok,scalarGroup36_ok,scalarGroup37_ok,scalarGroup38_ok,scalarGroup39_ok, Bool.and_true]

private theorem scalarExceptions_eq :
    (List.range 157).flatMap scalarExceptions = exceptionPrimes := by decide +kernel

theorem small_prime_split {p : ℕ} (hp : p.Prime) (hn : p≠2) (hsize : p<40000) :
    (∃ a : ℕ, 0<a ∧ 8464*p≤10000*a^2 ∧ 10000*a^2≤8649*p ∧ a%2=(p%4)/2) ∨
      p ∈ exceptionPrimes := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hn
  let i := t/128
  let j := t%128
  have ih : i ∈ List.range 157 := List.mem_range.mpr (by dsimp [i]; omega)
  have jh : j ∈ List.range 128 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hrow := List.all_eq_true.mp scalarRows_ok i ih
  have hcell := List.all_eq_true.mp (show (List.range 128).all (scalarCell i)=true from hrow) j jh
  unfold scalarCell at hcell
  have eq : 2*(128*i+j)+1=p := by dsimp [i,j]; omega
  rw [eq] at hcell
  rcases of_decide_eq_true hcell with bad | bad | ⟨lo,hi,dv⟩ | scalar | listed
  · have := hp.two_le; omega
  · omega
  · rcases (Nat.dvd_prime hp).mp dv with a | a <;> omega
  · exact Or.inl ⟨_,scalar⟩
  · exact Or.inr (scalarExceptions_eq ▸ List.mem_flatMap.mpr ⟨i,ih,listed⟩)

end SphereCert

/-! Exact small-prime witnesses. Each record contains a prime, then either
four coordinates and a box index, or a pointer to explicit three-square witnesses. -/
namespace SphereCert
namespace SmallWitness

def key (r : ℕ) := r % 65536
private def qa (r : ℕ) := (r / 65536) % 256
private def qb (r : ℕ) := (r / 16777216) % 256
private def qc (r : ℕ) := (r / 4294967296) % 256
private def qd (r : ℕ) := (r / 1099511627776) % 256
private def boxId (r : ℕ) := r / 281474976710656
private def rx (s : ℕ) := s % 65536
private def ry (s : ℕ) := (s/65536) % 65536
private def rz (s : ℕ) := (s/4294967296) % 65536
private def seedOf (s : ℕ) := s/281474976710656

private def explicitTriples : ℕ → List ℕ
  | 3 => [44191614294753308,66146649593675811,86412865096843305,100486613932572716,111745677425311788,125256472012914732,225742948505681981,354095692504563791]
  | 5 => [16325613075103772,23925415971848228,25614244357275687,36591811399057452,44191614295801904,66146641005183033,86412882277236813,100486738487214154,111745630181785686,125256364640895054,225742995752747111,354095628082479251]
  | 7 => [10414625678884902,16325570126413863,23925437446488122,25614338847342639,36591811398926408,44191764620247098,66146812803874899,86413062667567191,100486832978133087,111745651659571302,125256570798014594,225743150371766436,354095636677394609]
  | 13 => [2814805602664484,3659239123451940,7036960319668272,10414690104377412,16325548653740103,23925484692504684,25614278720553053,36591914479714436,44191683019014273,66146787034857657,86412985361825981,100486678365601973,111745733269389498,125256532151238866,225743098840809756,354095520723042635]
  | 17 => [1407417834274849,2814788423647277,3659260597960758,7036895896535100,10414599912292433,16325673207201903,23925437450944638,25614381800947835,36591854353645727,44191833342083258,66147010378662083,86412899467722971,100486635419205871,111745793399193882,125256557925105932,225743360832242087,354096049002119681]
  | 23 => [1407495144603679,2814882914041904,3659355089010741,7036938846863450,10414745942687846,16325922318385260,23925677971734678,25614364620816579,36592172184830132,44192267139088556,66146735505473811,86413243067597109,100487039149343048,111746377521561906,125256824217403758,225744065216315873,354097174297248260]
  | 37 => [281526517694492,1407435016044612,2814900094697568,3659355091566684,7037132122685580,10414973576675508,16325819241791720,23925944260886804,25615069002399957,36592378345357656,44191841943421308,66147122054627823,86413861553111493,100487640455578093,111746557914776156,125257627381858916,225743322206634800,354096933790090296]
  | 43 => [281513632596006,1407477965258837,2814973109928041,3659419514175620,7037067697193150,10414986462101723,16325819240808741,23926051636052292,25614699633639777,36592571620852103,44192228487332312,66147147823120989,86413810017698343,100487644755657288,111746983121060508,125257537186824972,225744718068253641,354096590189495643]
  | 53 => [281526517563440,1407512327422038,2814938752548987,3659398042222745,7037132122030320,10414917746295051,16326012523577621,23925905613848966,25614287326478723,36592417010418129,44192344464032241,66147276685902489,86413681173922521,100487515910570780,111746751207637778,125257378268382234,225744666528646431,354097668267640095]
  | 61 => [281560878415917,1407606817357916,2815174975750272,3659445289877654,7037303926292705,10415282823233772,16326437725471032,23926532683399532,25614725412094431,36593271711138248,44192769671561732,66147637472199351,86413483613946675,100487193798443892,111748310280831780,125258555121730409,225744052382860539,354099888765339048]
  | 67 => [281569468153910,1407538097225852,2814925865484483,3659406631764183,7037346874982670,10415166852956517,16326132783055253,23926150423249448,25615008887800245,36592558738244277,44192456132788935,66147560166458121,86414325421638591,100488194517894166,111746764079760584,125258400488555696,225744688001320673,354098303929485107]
  | 71 => [281603828023350,1407443609911414,2814968819286188,3659187593937078,7037518674329870,10415244167938382,16325905154113944,23926262102229498,25615498512892353,36592704780567152,44191833375900302,66148152877449951,86414067709183107,100488005524260060,111747030393029694,125259057627923586,225744181244200397,354097466425411448]
  | 79 => [281565173514306,1407512327094431,2815265172160683,3659539776143612,7037325401784650,10415433147089265,16326768444113277,23926820447584796,25614776958124653,36593619607814789,44192486196642680,66148848651404207,86414196596212677,100488082874172450,111748821394588740,125257623113172384,225745869142820715,354101241706907427]
  | 89 => [281642483580992,1407709896835232,2814749780017353,3659677220077808,7037544450163008,10414956405719520,16326695423377968,23926137547588304,25614605171491419,36592893756769136,44192335894152011,66147001833161787,86413964665619675,100487331258565911,111745565834151174,125257511475086678,225744078165510219,354095520841795863]
  | 97 => [281642483843144,1407791503900816,2815166391714008,3660007933673688,7037991128138019,10414990775681456,16326798514520568,23926206282400392,25615472749773513,36592996854727448,44192404604191779,66147036196832423,86414067743917451,100489899643307338,111748065506035032,125256364726814181,225744181262551203,354097603865742273]
  | 107 => [281552289726554,1407572460110024,2815024658972927,3659492535042393,7037260982845890,10415080971960803,16326218694197903,23926154748691128,25614519276864261,36592726278603627,44192679487603833,66146658254783667,86414815064163921,100488684160943842,111747292420638257,125257902298433492,225744980107528832,354098630404410281]
  | 109 => [281556584235104,1407623995588837,2815406908899579,3659483943731562,7037282455388640,10415476102660635,16327356859548209,23926932126565142,25614605171098455,36593881612813233,44192911397422334,66147929544918423,86414299671627387,100488301915735790,111749590212412994,125258903032694678,225748570724894895,354103573900167807]
  | 127 => [281603830644834,1407589639848188,2815179271897457,3659561254519205,7037518687437290,10415390204887703,16326489262785423,23926618591790088,25615524301833131,36593293194626327,44192731025900957,66148178686313837,86415150074103737,100489070710098022,111748271636809992,125259156454836384,225746423217720488,354100331140681841]
  | 131 => [281608126595162,1407589644239067,2815041839235417,3659526905004377,7037364070580726,10415295708332774,16326270242718479,23926189098992684,25615653146657789,36592777811657991,44192782596244644,66148513661650673,86413165848364637,100486931870910190,111747395498346644,125258417755457432,225745697413204965,354098853771021969]
  | 137 => [281560880185464,1407598233321718,2815059024085301,3659535489565101,7037303935140440,10415141106614927,16326304605733665,23926249246622646,25614596602528677,36592846553023589,44192825534973317,66147482902267473,86413990456657917,100489036374345868,111747507203213181,125258271704156502,225745186305412356,354099025599467063]
  | 149 => [281728385286252,1407374898561266,2815389727261092,3659831846764964,7037750620389936,10415527654326989,16325548700140347,23926652950742252,25614862888404051,36593666859533828,44192851311461879,66148539436697601,86413457907845097,100487206749210792,111747485738076224,125258284608522686,225744851335974188,354097440795856532]
  | 167 => [281805694304382,1408057794494756,2815149213483479,3659999348130299,7038528005735030,10415965737452369,16328074129507257,23927164065940776,25615318167127173,36593606746703489,44195127638230667,66147354078807909,86415562428058023,100489586145495682,111748293149985672,125262124292901648,225747247853998397,354107357825143023]
  | 181 => [281578062938256,1407632593322342,2815110565528017,3660476093432288,7037389848904400,10415244202672914,16326424867177629,23926403883205859,25614837126464889,36593035544954441,44192799799576244,66146924591777799,86415596770495293,100489500227144760,111747833633311569,125258426348932266,225746947234927200,354099592549569819]
  | 197 => [281681141104808,1407907475030366,2815488528023993,3660033710752353,7037905239737160,10415690854564947,16327352593089653,23926987959764654,25614570857366871,36594375591003663,44194560722995161,66146993317677303,86416180918160237,100490256175729776,111750204489075377,125260453548330638,225749545679524847,354103887577289795]
  | 211 => [281964610977921,1407890293653907,2815819235459597,3660175442313888,7039322589102725,10417305781404539,16327648937772339,23929174131869064,25615472781625019,36596063493949211,44194109745924344,66148230267734519,86417366300560637,100491664894332424,111752536622501064,125266526688316224,225747316644779237,354106099441080269]
  | 227 => [281809991434422,1408225302479252,2815398319751843,3660411668660921,7038549491385230,10416403826083013,16328434925372715,23928027351811944,25614502144181889,36594646123284821,44196338837752073,66149432818863173,86418568916962613,100492833152044634,111749933816483976,125263039144333296,225748819881760413,354108921283680141]
  | 311 => [281809993400586,1408070693487148,2815780601922233,3660231292224459,7038549501216050,10416558450673359,16327971103901457,23928336595094144,25616288894617637,36595509519255989,44195411178294395,66148530979933841,86416739344257461,100490797426152274,111752085787906275,125263348411209464,225750456287698919,354106911405318167]
  | 349 => [282209428701420,1408487306297962,2815767711056793,3660385917862953,7040546677720220,10417795438216797,16327133577087219,23929612264278518,25617328279587249,36596269708217507,44197232255176145,66149312717590191,86420458775843895,100494963532502520,111752407869822594,125269417304003846,225753870820713213,354104347261413693]
  | 353 => [282024742945056,1408891036500512,2816265934799664,3662073846432560,7040739957736512,10416090350224992,16330097122805616,23928405400029584,25615739120323353,36596295504956336,44194603713957731,66148135873613919,86417366417740979,100498695888376786,111750114327402578,125256364981097621,225747480051720291,354103101730597313]
  | 379 => [281913076416818,1408483011003072,2815832117937263,3660952845419705,7039064916297210,10416970788243461,16329311138285831,23928852021185652,25615000417798913,36595870224289713,44197782001553337,66147233975701527,86419926197409489,100494345053673674,111752497958820812,125265100833495756,225752822839256841,354112993105881393]
  | 479 => [282222318125418,1408637634282392,2816403367265603,3660952850662955,7040611124840210,10419290088933761,16328267453959413,23932043214327492,25620455065193661,36598949768598173,44198400499913867,66154243410302073,86424925603830615,100499653700885958,111756608352952572,125272522610253756,225757530206777415,354110291516865515]
  | 571 => [282016162972110,1408740722148412,2816656801858931,3661365178271553,7039580349073670,10417537757744157,16330187361160683,23929676700521168,25615670504263865,36598550468956871,44199225178986545,66146873331357807,86421111696466677,100495685174437370,111757549158801897,125267162551494776,225757753509690317,354117064976842637]
  | 811 => [282445668221570,1409548190287364,2817429870283101,3662550606023247,7041727875320970,10420166316003555,16333039274103749,23933645301291584,25618385016788859,36601728664936731,44203640479294047,66149390352458373,86426128317231527,100501079754814962,111762617064700592,125276285215258712,225766369515360404,354130568622332483]
  | _ => []

private def tripleTest (m p s : ℕ) : Bool :=
  decide (seedOf s=m ∧ rz s≤ry s ∧ ry s≤rx s ∧ m*p^2=(rx s)^2+(ry s)^2+(rz s)^2 ∧
    148*(rx s-rz s)^2≤81*(m*p^2))

private def check (r : ℕ) : Bool :=
  if qa r=0 then
    seeds.all (fun m => decide (m*(key r)^2≤1258) || (explicitTriples (key r)).any (tripleTest m (key r)))
  else decide (boxId r<28 ∧ 0<qa r ∧
    (qa r)^2+(qb r)^2+(qc r)^2+(qd r)^2=key r ∧
    InBox (activeBox (boxId r)) (qa r) (qb r) (qc r) (qd r))

private theorem check_sound {r m : ℕ} (ok : check r=true) (hm : m∈seeds)
    (ht : 1258 < m * (key r)^2)
    (liftBox : ∀ {i m p a b c d : ℕ}, i<28 → m∈seeds → 0<a →
      a^2+b^2+c^2+d^2=p → InBox (activeBox i) a b c d → Good m p) : Good m (key r) := by
  by_cases direct : qa r=0
  · simp only [check,if_pos direct] at ok
    have result := List.all_eq_true.mp ok m hm
    simp only [Bool.or_eq_true,decide_eq_true_eq] at result
    rcases result with tooSmall|found
    · omega
    obtain ⟨s,_,cert⟩ := List.any_eq_true.mp found
    have claims : seedOf s=m ∧ rz s≤ry s ∧ ry s≤rx s ∧
        m*(key r)^2=(rx s)^2+(ry s)^2+(rz s)^2 ∧ 148*(rx s-rz s)^2≤81*(m*(key r)^2) :=
      of_decide_eq_true cert
    exact ⟨rx s,ry s,rz s,claims.2⟩
  · simp only [check,if_neg direct,decide_eq_true_eq] at ok
    exact liftBox ok.1 hm ok.2.1 ok.2.2.1 ok.2.2.2

private def block0 : List ℕ := [3,5,7,7036878729707531,13,17,282578800345107,23,2814749800988701,6193553328111647,37,2533279119310889,43,6193553344954415,53,6192453833392187,61,67,71,282583112351817,79,7037986865152083,89,97,6192458145267813,7602036330266727,107,109,2533283431317617,127,131,137,1971428711399563,149,6193557673803927,7602040642142365,1127012354490531,167,6192458162241709,6193561968836787,181,283686936051903,6194661497241793,197,211,6195761008935135,227,5629503930761449,2536586294984943,6192462474117361,1970329216811259,7036891665727745,6194657202471181,6193561985810703,2534382960115989,2533287743455513,6192462490960155,1970329233654053,5067653505876275,311,5631707265892665,7036895994315069,2534391566893387,6193566314398033,6192462491091291,349,353,7603144482685287,2536586295247215,6194665826091381]
set_option maxRecDepth 30000 in
private theorem checked0 : block0.all check=true := by decide +kernel

private def block1 : List ℕ := [379,6193562002784639,6192466786124165,6192462507934093,6194661531189649,285890271445401,6192466819678629,7603144482816431,5631707282866609,7039095034544567,6195761042883003,7604248289411521,6196864849478089,2533296367206861,7039103624479183,6195765354627539,479,2534387288965607,6193562036470251,6195761059725811,2535486817370615,6192462541619709,6192466803098121,5066554028130827,6196869178065437,6192471114842659,6192466836652589,6196869161353779,571,2535495424148033,2533287794246219,6192462541750865,6195769649791575,6193566348345945,7605352112980575,6194670154941029,7322773312963177,5067653556666999,2533292089279105,7038004129890947,6195761076699783,1972536880923277,6192462558593683,6196864883294869,2534395929428651,2536594952684211,6192471131816637,2537698759279301,1972536897766095,5631707316814557,7038004130022115,5632811123409639,6193570643509999,6196864883426037,6192475426849529,7604256913294081,2533292122964741,6196869195170579,2537698759410473,811,6195773961798453,6193570660352823,2534391634658107,6196864900268861,7038012736799559,2535491112797013,7036908913492825,5631711628690271,6196864933823341,2537698776253297]
set_option maxRecDepth 30000 in
private theorem checked1 : block1.all check=true := by decide +kernel

private def block2 : List ℕ := [7040207465153395,6193574955385719,6195769700451211,6197973001896847,7040211776897943,5066554078921633,5629512622277545,5631711645533101,7038012736930739,6192471165633465,5630607822226375,7605360736863179,6192479755568081,6193566415848421,7039107970434033,2539897799640053,6195769700582395,6192475460666365,7040211777029127,6194678812378121,6194670205731855,6196869228987419,7038012737061927,6192471165764653,5632811174069311,1970337908458563,6192479755699269,6194678778954825,6195769717425231,6194674500764757,7606460265399389,7039107970565225,7040211777160319,1691057660101761,6195778290648203,6196869229118611,6199076859020445,7038012737193123,5631715957540029,2533305058591937,6193575022757063,5629512656094413,6195774046012623,5630616462689493,6194670222705889,2814754282341611,7040216105747709,5066558407771401,2536603593540875,2533309353624849,5629516951127317,5632811191043351,6192479772673307,6195769734399271,6192475494483241,7606460282373423,7040211794134359,2536607888573789,6194670222837093,6197977330877815,7040216105878913,3379907570894229,6196873557837209,4503604176291243,5633914997769645,5629512673068467,6193579301209535,6192475544880585,2538806928672203,6193575023019471]
set_option maxRecDepth 30000 in
private theorem checked2 : block2.all check=true := by decide +kernel

private def block3 : List ℕ := [6194683107804625,6199072564381141,6192479806359003,6197973069530599,3660278757852659,5630612184761851,6194670273234439,7040216106010125,5633915014612497,6195774079829527,6194678863169055,6193579318052387,6195778341307947,6195774063117885,6192479823201857,6199085449348681,7036917571192397,6192471216555603,6192475545011797,4504703704827483,6199072564512357,5633915031455353,6200176371107455,6195782636340867,6192479856756357,6196869296621219,5629512690042541,6196873558099641,6193583646639803,6192484101523141,6196869279909581,6197981693150931,6194678846588633,7041319946290929,2539897867405053,7324989617800969,4503604210108179,5631711730140959,6194687419811623,6193575056836407,6195786948216651,6193570778646351,6195769801901911,6195774063380333,5632811241834355,2539910752372601,2538811257522059,7041319946422157,6192471267084189,6192475528562613,5630616513611715,2537716024149961,6192475578828749,5631720320206799,2537711745959891,5633919343462363,6196882165008353,6195786948347883,6194670323894253,2543209287321591,6195778391967759,6200180716668963,5632819831900199,4503604227082281,6202384018114611,6195778375256127,5629521313794113,5633919360305233,6193579402266707,6192479857150041]
set_option maxRecDepth 30000 in
private theorem checked3 : block3.all check=true := by decide +kernel

private def block4 : List ℕ := [6194678880405597,6193583663745129,6192475578959985,6193583647033499,5632819848743071,6194674585503909,2537716057835693,6192484152182973,6193592236968127,7036930506819779,6200180716800203,2538811257784539,6200189306734831,6194683158726901,6193575073941753,6192479857281285,6193592270522631,6192475579091229,7040229041768739,6192488447215909,6196886493727029,7327197231384905,5633915065534797,6194674585635157,7606481825040729,5631711764089183,5629521330768235,6194683175569777,6193575090784631,6193592287365509,7041324275272073,6197973137295759,6195782703974811,6192488464058787,5630620842461639,5067658020915673,6193583714273763,6195782737529323,2543217894361583,6199072648989173,6197977432328695,5633919394122237,2542105514674721,3940650012576305,5068757532609081,6192484202711613,6192492742380105,2541014609758807,6192492792646241,6193579402660451,6195795572230759,6193592270785135,6197977449171579,6193575124470399,5632819865848459,7040229042031251,6197973170981527,6200189340551839,5629521347742377,2543217894492843,5630625154337461,5066558526196413,5068757549451969,6197977482726095,5633915116063449,6194687504288485,5633923705998061,6196886527544049,5633915099351825,5629525642775317]
set_option maxRecDepth 30000 in
private theorem checked4 : block4.all check=true := by decide +kernel

private def block5 : List ℕ := [4503604277873435,5066562821229347,7039133842213673,2539915115039533,5630625171180351,5632824194435911,5635023217691479,6194687521131375,6196886544386939,5629517069683597,6192497087810451,2534426146900889,6200193652427675,6195778442890167,6193592287759289,6194678948039645,6192492792908769,6193583731379177,2539915115170805,5630625171311623,5633919411227659,5066558543170577,6196882283039781,5632819916377135,5629525676461105,6192497087941723,6193588026412127,2534421868842099,6197986072923255,6195778443021443,6192484203105417,5631720404814993,6199085551062165,5633919428070557,6193583731510453,6195799901080761,5068757566557413,5631716109913329,5630620893252855,6195782738054395,5629525676592385,6192488498138371,5067658071706895,5066562855046419,6195791327989023,6194683243203873,6192497088073003,6194678965013823,6199094157839695,5066558560144761,6192492793171329,5629517103500677,5069861389995399,6193588060097931,2536625203973517,6197986106609059,5636122763201981,7036947737742793,7036943459552717,6192479958601173,2542122728623589,5636122746490365,5631720421789183,2544321751879177,6194678965145111,6194691833269789,5629517120343585,6199094157970983,6193596616609327,6197981794995771]
set_option maxRecDepth 30000 in
private theorem checked5 : block5.all check=true := by decide +kernel

private def block6 : List ℕ := [6195778493550155,6199085601590871,5630620910227051,6197981778284157,7040250584436359,6194704734949007,6194683260178069,5635027546672795,5629530005311153,6194691850112697,6192488548667089,6194687571922645,6195791378517741,5068757600374521,2539919460863751,5630620927069963,6201301788004109,6194687555211031,5633923756920613,6194700423335721,6192484253765425,6193588060360515,6195804229930823,7039138221592399,5637226586771283,6197986106871643,5630629500292967,6195782805426027,5635027546804095,5629530005442453,5635023268614049,6195804263485347,5069861423812519,6195782788714413,6193600962039731,5633915183828917,6195791378649041,6194683293863897,6199098486689769,5629525710540797,6199085601853471,5636122780307489,7039151056293925,6193588060491819,7041341523169337,6192492843831357,5631729045540927,7036947788402803,6195787067035771,6194696178831495,5069861423943827,5632819967299747,5629525727383717,7609784773316783,6196886595440817,5632828557234363,5068761929093313,5636122797150409,5635023302299889,6195782822400253,6192488582484229,7039151056425237,3940650114158893,2546520809083193,6193600979013957,5630620960887111,6192501433897305,5630629550821727,7036947788534115,6199085635539311]
set_option maxRecDepth 30000 in
private theorem checked6 : block6.all check=true := by decide +kernel

private def block7 : List ℕ := [6196895202218371,7042453919830427,5630629534110119,6195782839243179,6196886645838275,5631720472580549,5633919495836113,5637226603876823,5067662434374119,6201280363893237,6193592389210637,6192484304425501,5066558611067433,2546520809214513,6201280347181633,6196886612415059,5067658139472479,6194700507550321,5629521466167923,7043549136622201,6196899530805885,5631729079358095,5635023319274135,6194687622714031,6197981862630067,6193592406053567,7040250652070623,5629525761200893,6194704802583303,5633923807712013,5066562939654937,5631720506266413,5631729096201029,2536642451608393,6196903809127261,5631733357679465,5636122814255981,299136154932097,5632824296149895,5629530056233867,2542122829943697,2534443411641235,6192510074360733,6193596684374943,6194687622845359,6196886646100923,5630629584638915,7040250652201951,6195787151250411,5637226654405619,5632820001248255,6192488633144347,5068761963041825,6193588111283247,6202384221017139,6193605307864123,5629530073076805,2536642451739725,2543230931571801,6194700507812977,6196886662943861,2533335326987405,3659175171396761,3661382784586913,2539932396754097,5629525778175165,5630629584770251,7043549170439381,5067666763224291,7040250652333287]
set_option maxRecDepth 30000 in
private theorem checked7 : block7.all check=true := by decide +kernel

private def block8 : List ℕ := [6192505779590411,6202388499338519,6204591800784159,2534430560490795,6193592439870775,6195787134670147,6193588161680735,2543230931703141,6195787184936295,5069861491578219,5629525795018109,6194704836400511,5637230949569937,6200189492925877,6194691951564225,7036952151070149,5629525778306509,5630625306711559,6199085719885321,5632824329967119,5629530090051091,6200206672795157,2542140010075673,6192505779721755,6192488633407027,5630629618456143,3660278994966127,6195812921317011,7038064480622231,5630629601744543,3940654476826281,6195804314670767,5068761996859061,5633932431595197,6192514403210947,5629530106894041,6196890974951137,5635023370065637,5638330478106349,6192488650249977,6196886696761097,5638330461394753,5631724835247965,6202384221411171,4504708253685623,5066562990446459,5633919580313499,5632824363653023,5630633930332083,6193609620002751,2536629617563595,5635036238321651,5629530107025397,6202392844900351,6200189543454727,5635031960131613,5633923875346485,5636122898602057,6196895286827085,6193601046911061,6192501501794417,5631724835379325,6201289004882053,5066562990577819,5636122881890461,5630638208653479,6195791513786541,6195800053455027,6192492945414329,5631729147123911]
set_option maxRecDepth 30000 in
private theorem checked8 : block8.all check=true := by decide +kernel

private def block9 : List ℕ := [6195795775264983,6193609620134111,5635031976974571,6196895303670043,6198016256579891,5629525828966729,6201289021725009,2546542402148699,6193601047042425,5631720574032257,5631729163966873,6200198116809129,6194717721762225,5629538730645941,7043557794453997,4503608759097853,5067662519114243,6199090015312389,6194700558735889,2534452069341719,6192514403605027,5636135783701039,6198003388586559,7040259309902443,5639434285095547,6195808677075591,2536646797695635,6195791530760871,5632837248883371,5631720574163629,6199094310345393,5633919597419193,6202388550261449,4503608775940821,5633923909163781,6200189560560421,3661382852352817,6194700558867265,2548728523987797,2546520944352089,6194700609133413,3940654527617899,5066563024395123,6200189543848831,5629521567751043,5635023420857255,5631737770875839,5630638225759191,5635036272270319,2536638241446903,6192505880910867,5068766342683673,5632820102700071,6200198167338027,5631724886039597,6192497274264637,5629534452718661,5068762064493653,6205699970178177,2548728524119181,6199098605509785,5631733459262629,6201297628765365,6194692002618569,5638330529029345,5629538747751667,6192497291107611,6198003422403875,5632837299412287,5067662536219979]
set_option maxRecDepth 30000 in
private theorem checked9 : block9.all check=true := by decide +kernel

private def block10 : List ℕ := [5069861559475539,5069870149410147,5632828692766075,5639434369179015,5067666847964565,6195800104246681,6202427205164447,5629543042784677,5630633981255109,6196899632651745,5637231051021813,5636135834361337,6194696331206145,3659175272980005,5633941122850365,5629525879758409,5631724903013965,5632841577733711,5630625408163471,5629538781437627,6198003405823687,5633936827948747,6192497324793571,5635036306087663,6204591885655799,3940650266533645,3941754073128719,6205700020707099,5637231051153209,6192510176206665,5631733509791569,5631742099726197,6192518766141317,5629525879889809,2537759211462553,6199098639327133,6198007751122853,5636122949656501,6192505881305043,5631729214889959,6200198167732203,5630633998229491,6197994866286591,5069870199939099,5636135851335719,5632828743295027,5637239657930823,6194704938115167,5067662570037347,6193609721454711,3940654578409633,5067666881781937,5066571665121465,5630625425137861,6194700643213549,5633932516466957,5637239674773813,2542148701724993,3940650283508041,5066567370219865,5069861610135899,5639434369573215,5637231068127603,4504708355269015,5068770705220015,5635036356616627,5631729248575943,6195804416385495,6195804466651643,5637231101682179]
set_option maxRecDepth 30000 in
private theorem checked10 : block10.all check=true := by decide +kernel

private def block11 : List ℕ := [5637226773225999,6196895405122075,5629530208608805,6195800188461611,5635023471780401,2535560238735929,6194709233279605,5636123000185477,6199094411666065,6192505931834013,2544347725111997,5629534503641825,5631733526897381,6201314892980973,5068762115416823,5066571682095875,5635036356748043,5635023488623399,6198024914543407,5632833055302451,6195804466783059,6192497358742371,6202392946615147,5630646883459971,5632837367047055,6195825924842407,6206821007565759,5636135868441541,5629547388609481,2537750705742805,5631733543740381,6192505931965433,5639438698292229,5631729265550361,6192501653775401,6194709216699453,5629534503773249,6199098723542093,6194717806634105,2539966858601597,6196916829889669,5629538815517851,5067671210632367,5637231101945019,5639442993325259,2548732937184471,5635027800499423,5637226823754999,6198012080104699,6195825924973831,6200211103360275,2536664045593895,7036973761504579,6193618345338187,5630638327211343,6195808761947521,6192501653906829,4505807900779933,6199098723673521,5631724987491773,6201297746929101,5631733577426393,2535543109527009,6192501637195257,3661382953936389,5638330647193109,2542157325608489,6196899733972533,5633945452095035,2548732937315903]
set_option maxRecDepth 30000 in
private theorem checked11 : block11.all check=true := by decide +kernel

private def block12 : List ℕ := [3940654629201483,5066563125978707,5630625475929711,5629530259269243,6201319188276867,5635044980500111,5629538849203867,5631737872459423,6193618345469619,5632837350598339,5637226807174859,5641642050266863,5630642639087385,5633924010878773,6195800205698893,4504708406060885,5068770756011885,5631724970911637,6192510227261341,6199111625484217,6199107297028033,5636135935813573,5629543127525329,5631729282656239,5632833089251331,6194713562261511,5067662654515219,5069861677770779,5630642655930399,2539971204163647,5630638377740379,6194705005881447,5069870250993815,6198003507275935,6195804534286523,5067666949548245,5629543144368345,5070969779398893,5630634082838789,6201302058936593,6192527423973665,5636123067820381,5638330630744421,7036986596469097,6192501671012725,5636135919233447,5629547439401387,6200202547374527,6193601199417795,4504708423035351,5067666966391267,6200198269184499,5630634099681811,6202423028689455,5631746496211535,2549858235787871,5630646951094891,5632845974350451,5632833106225801,6192527424105117,5068775068019385,5070974091274949,2535564618246861,5636144526011101,4505812246473457,5633949814500145,5635032163035965,2542148803177301,5068770773117807,5070969796373371]
set_option maxRecDepth 30000 in
private theorem checked12 : block12.all check=true := by decide +kernel

private def block13 : List ℕ := [6194713596078999,5629538883152803,5637239759514599,5632850302938091,5641642084215795,6202410143984655,3660279198133271,6193622691163171,5067671261555759,5631733611506777,3940654679993449,5066571766705281,6201302092754093,5640546834132193,2533361300221161,5631750774664477,6195817402805571,5629530326904243,6199128822590919,5630629805043155,6195804568235487,5637226874809859,6200202614746631,6198007852969517,6201302092885561,2538876038295161,5630651296657029,6192506033417885,6194717924798117,2548754429587121,3659183998447297,5066567471935181,5635036458331943,6192514606640971,6199128822722391,6195804568366959,5067671312084867,5632850336755627,5635027901951923,5632837468630979,6198020721225679,6205708746174427,3660287821885415,2538876038426637,5640546884661289,6195808863400021,5067675607117913,5072073653629041,6196912669995129,5632833173729405,5629538933813381,7041393266995345,5629534605357205,2535560357294249,5629543195291833,5642745891205329,5629538917101819,3941754225504515,5631746530292007,5632850336887107,5635027902083403,4505812297265511,5066571817365875,5067675623960959,6200206926754207,5635027885371843,5632841780507079,5068770823909869,5629551802069513,6196912670126613]
set_option maxRecDepth 30000 in
private theorem checked13 : block13.all check=true := by decide +kernel

private def block14 : List ℕ := [5638339305157149,5635032197116457,5630642740539957,5633945570390617,5070974158910045,5638330698510965,5629543245689485,5638339288445593,6198007920341677,5630638445638387,4505812297396999,5629530360853291,5631729384108847,6200219795010375,5633936997299035,5630642757383007,5635027885503335,5637231237215083,5629547540722547,5637226908758911,5633945587233667,5629556130657187,5066576112530417,5633945570522109,5070974159041537,6202414523364377,5068770857595973,5069874664191061,5070965552395369,5066576095818861,2548728760841345,5073173165585553,6192518918780061,2544365040514213,5640551213511935,5067671346033943,5630651347449139,5632850370704699,6195808914060655,5630647069259127,3660279265899899,5635045115770255,5069870352577947,3940654747760085,4503613291115997,5629530377827845,5072073687578129,6199124595324465,4503609012926005,5629547557697101,5068775169472089,5631742252496481,5633941275752045,5630651347580643,5635027936032503,6201319323678467,5632837502711559,5067667067975451,5631729417926463,5639434572478287,5630638462744447,5632850404390819,6192510379374577,5070965602924549,5632850387679265,5633932736215093,5633954194274369,3659175476279397,2550970666924145,6200206977546365]
set_option maxRecDepth 30000 in
private theorem checked14 : block14.all check=true := by decide +kernel

private def block15 : List ℕ := [5070974176147609,6202410262280419,5072073704552703,5633937031248163,5632841814587695,5632828946463067,5632846076066155,2543286987274627,5639434555898251,5632854666000795,6194713731217831,5631733713091045,5633941326281237,5066580458224177,5629539001580113,5073173199534701,2539958471572089,5638330766146213,2533369991740073,4506911859882739,5069870403238659,5069878993173275,6204630743726883,5067667101793107,5068770908388191,6205717404007291,5635032281594779,5069878976461727,6198012232743847,5630638496562103,5072073721527297,5632833241627661,6195817521232913,4503609046875177,5066567590231093,5629534723521637,5631755204836465,5637248468008069,2555368713698441,5631759466314933,5067667101924635,6202410296098079,5070969931775283,5069874715114807,5068779498454335,6205717404138819,5630642825149807,5639443196362099,5637231304981883,6195826128010647,5630647086628267,6195838996135343,2549858354609595,5074277073370575,6198042280869405,5632850421628457,5633932770164289,5067667118767717,5069874731957889,5068775186841249,5629534706941625,5631733730197181,7043600981769925,5633932753452745,5631742320131809,2534490978467639,5633937065197371,5069870437056351,6195826128142183,6200211306528651]
set_option maxRecDepth 30000 in
private theorem checked15 : block15.all check=true := by decide +kernel

private def block16 : List ℕ := [6195830389620671,5066580508884947,5632833292156907,5068770925494341,5068779515428957,6192540461449313,6195817555050605,4503609080692881,6193627121729705,5066576213983409,5637239911891133,6203514102956281,2553152611500297,5633954245198187,5074277073633655,3940654832370043,5066571919081875,5066580509016491,5072073772188087,5630655727092159,5629539052372427,5632841882223079,5636136122139119,5630638530511347,5641642253435399,6194730945167903,5068766647435901,6193627121861253,5070965670691465,5068775237370513,5070974260626077,6200224191627957,5637248501957317,4505812415824605,5636140417172209,5640547003351845,6193618548769683,5631738075759535,5632841882354631,5636136122270671,5641642253566951,5630651449033707,5072078084064267,5635045167088663,5074277107319843,5630647170843707,2545460375602239,5633962868819019,5635045217354835,4503613392700605,5629564805596361,6202448951264505,5629539069347077,5629560527406353,5068766681122097,5629543330825537,7041427695158601,6194730962142549,6194726633686369,5069879060940259,5631755255760367,5639438952252919,5632837604296195,5635036627551763,5631763845695015,5633962868950579,5066580542834243,6206816949913211,5632841916040831,5630638564329099]
set_option maxRecDepth 30000 in
private theorem checked16 : block16.all check=true := by decide +kernel

private def block17 : List ℕ := [5635032332650233,5630642876073733,5070965704509225,5637239945840437,5632850489263929,5631733814544205,5073173317699409,6199116140660573,5631742404478833,2542183298975613,7045808629041033,3659175577864089,5066580559677349,6203522726840241,5639456132253767,5635032349493339,5642750372169835,5637239962683543,5632850506107035,5637248535906645,3940654883162473,4504708643178861,6192523382770101,5633932821219809,5642746060556773,5069870504823431,5637239962815119,5639460444129987,4503613443361499,5068771009972975,5068779599907591,3662487014624011,5067671464856339,6194722422868767,5069883389791149,5629539103296437,3942858218294233,5629547693231069,4505816761650149,6209020318731241,4508015784905713,5636144762997761,5629556283165709,5068783894940693,5629551954709537,6199124714146861,5632846228180199,6196938592570611,5072073839955215,5069883406634267,5631738143395111,5639443297946927,5633937166650675,5632850539924843,5636144763129349,5068783895072281,5073173351648797,5632859113147957,5631742438428221,5068779616882297,5067684400221829,5066576265170577,5068775288426133,5070974311681697,5630642926866239,5067671515385699,5635062431436647,5067680105320315,5631755323395975,6207933708980143]
set_option maxRecDepth 30000 in
private theorem checked17 : block17.all check=true := by decide +kernel

private def block18 : List ℕ := [5635058153246647,5632854801534907,5637257176502223,2543287156363227,5629552005238897,5629539137114273,5629547727048905,4505816795467989,6192527678197997,5629551988527373,5631751011782929,6195821951668647,3940654933955019,4503613477310931,5637257176633823,5066572020666851,5069874850517495,5069883440452115,5629539153957403,5631738177212959,5067680088740391,5629547743892035,5641642355020363,4503617772344037,5066584905634581,5073173385466653,5635058170221377,5629564907049797,5631759601849181,3659192825500545,5631738177344567,5072082463839291,5074281487094867,4504713005847647,5633945790534763,5069879162393743,5639434725250227,5636140518888825,5631751062312325,6192566333101481,5633971543627185,5630642977527241,5636136240698841,4505816829285869,6194726735271421,5631763947280103,4503613511128819,6199137683461887,5068771077740295,5632867753875211,5070970100995859,3660288059135775,5629573513959203,5638348132210661,4503617806161933,5629569219057685,6211219409754157,5632859180783701,6194726785669213,5636149092243565,5629573514090827,6195856311802199,5639464823773563,6200224343873951,5637270061996467,6192527762545285,5629564940999317,5633941529451165,3940654984747681,4503613528103593]
set_option maxRecDepth 30000 in
private theorem checked18 : block18.all check=true := by decide +kernel

private def block19 : List ℕ := [5633971577445093,2553187073350397,5070974379449089,5067680173087723,5069879196343283,5630638716443659,5632859197758479,6213431318109231,5630647306378291,2538880621239367,5066572088302667,5633971577576729,5633958709452081,6206829986995517,5632842034732353,3942858319879509,5630651601411429,4508015886490989,6193635881016697,5629552056294805,4503613545078387,6201336740667019,5068779701624479,6203535763922607,5641655290912439,5629539221724859,5070974429978557,5639439104630725,5630660191477717,4505812585177105,5630643028451599,5630664486510867,5074281554862363,6193635897991499,5067680206905687,5632872099701083,5072078253416815,5630655879864711,5629564991660427,5638352494748051,5068771128664677,5642750524547725,5631759720014485,5639464874566309,5630643045294765,4503617873797845,5629543500178141,6192553516032745,3940655035540459,3941758842135535,5066572122252291,5072073975358503,5067684518781995,5646066189100099,4503617873929505,5068775440540985,5633954465211725,5635058271806833,5638352511722877,5629560680179085,5066589302253195,5637253000160919,5070987348764315,5629556435543779,5067680240723691,3940655052515301,5067675945822217,5069874969077777,5069883559012397,5068788342351929]
set_option maxRecDepth 30000 in
private theorem checked19 : block19.all check=true := by decide +kernel

private def block20 : List ℕ := [5070987365607493,5636157800343629,5067680240855363,5639439155423559,5635071156906319,5069887854045547,5633963072121219,5636162095376791,4504717419309475,5632863527004595,3940650774457025,3942858387647177,4508015954258657,5068784064293637,5070983087549201,5642750575340587,5632863577402459,5632842119343199,5073186405837927,6198064026578035,5640568731954295,5633941631036825,5075381134192037,4503613629689265,5066572173045185,5067675979640269,5633945926069987,5632850709409523,5630673144213243,5069879297928983,5630660276088607,5067688864608047,5635053994143571,5072074026283089,5070987399557237,5630643113062521,5629547896402061,5631746919657617,5630651702997157,6201336842252739,5630668866154955,4503613646664155,5068771213275631,5070970236531195,5068779803210247,5639443501117975,5639439206216509,6199137835840353,5633941664854913,6201349727220613,5075381168010125,5632842153292983,5636144983143655,6192540782916859,6209037718746375,4505821276829229,5069875036845629,5639464976152149,5072082650035817,5073186456630917,5635058356549543,5074277378389939,5636162163144655,5631772706568175,4503622270416883,3942858455415077,5642767806134585,5066585108805981,5639482156153193,5072074077076127]
set_option maxRecDepth 30000 in
private theorem checked20 : block20.all check=true := by decide +kernel

private def block21 : List ℕ := [5073190768639025,5633950288739401,5068779854003305,5069879365696951,5632859367112127,6215630510718411,5640547358637873,5074281707241273,5073186490580797,5632850794020705,6192540833709933,4508020350877899,5068779870978263,5639465026945243,5635075570368743,5629565144171077,5631764167426633,5644953995215457,3940655187919489,3941758994514565,5074290314150871,5639460748887015,2540023252091903,5069883694548333,4505812771505943,5632889449056031,5632855122872107,5637248874481809,5068784199829669,5635062736194083,3941754733431375,5069875138431957,5066580898515929,5635075621161953,5638352698051931,5069888023399775,5629578079932181,5067684722086043,5068788528681135,5635067065045569,5632859468698607,5629569523815817,4504717622613811,5630677625444151]
set_option maxRecDepth 30000 in
private theorem checked21 : block21.all check=true := by decide +kernel

private def group : ℕ → List ℕ
  | 0 => block0
  | 1 => block1
  | 2 => block2
  | 3 => block3
  | 4 => block4
  | 5 => block5
  | 6 => block6
  | 7 => block7
  | 8 => block8
  | 9 => block9
  | 10 => block10
  | 11 => block11
  | 12 => block12
  | 13 => block13
  | 14 => block14
  | 15 => block15
  | 16 => block16
  | 17 => block17
  | 18 => block18
  | 19 => block19
  | 20 => block20
  | 21 => block21
  | _ => []
private theorem group_checked {i : ℕ} (hi : i < 22) : (group i).all check=true := by
  interval_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21

def primes := (List.range 22).flatMap (fun i => (group i).map key)

theorem from_mem {m p : ℕ} (hp : p∈primes) (hm : m∈seeds) (ht : 1258 < m * p^2)
    (liftBox : ∀ {i m p a b c d : ℕ}, i<28 → m∈seeds → 0<a →
      a^2+b^2+c^2+d^2=p → InBox (activeBox i) a b c d → Good m p) : Good m p := by
  obtain ⟨i,hi,inside⟩ := List.mem_flatMap.mp hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inside
  exact check_sound (List.all_eq_true.mp (group_checked (List.mem_range.mp hi)) r hr) hm ht liftBox

end SmallWitness
end SphereCert

/-! Join the prime classifier to the verified boxed and direct exceptional witnesses. -/
namespace SphereCert

set_option maxRecDepth 30000 in
private theorem exception_list_agrees : exceptionPrimes = SmallWitness.primes := by decide +kernel

theorem exception_good {m p : ℕ} (hp : p∈exceptionPrimes) (hm : m∈seeds)
    (hc : 1258 < m * p^2) : Good m p := by
  rw [exception_list_agrees] at hp
  exact SmallWitness.from_mem hp hm hc @good_box

end SphereCert

theorem OMA.solution : OMA.R_oeis_a395008_R1_H2_R1.H2 := by
  intro m hm p hp ht hc
  have hm' : m ∈ SphereCert.seeds := hm
  have odd : 2 < p := by have h := hp.two_le; omega
  have useScalar {a : ℕ} (ha : 0 < a) (lo : 8464*p ≤ 10000*a^2)
      (hi : 10000*a^2 ≤ 8649*p) (par : a%2=(p%4)/2) : SphereCert.Good m p := by
    obtain ⟨b,c,d,dc,cb,norm⟩ := SphereCert.realize_scalar hp odd ha lo hi par
    obtain ⟨i,ii,box⟩ := SphereCert.band_box ha dc cb norm lo hi
    exact SphereCert.good_box ii hm' ha norm box
  by_cases big : 40000 ≤ p
  · obtain ⟨a,ha,lo,hi,par⟩ := SphereCert.large_scalar_band hp big
    exact useScalar ha lo hi par
  · rcases SphereCert.small_prime_split hp ht (by omega) with ⟨a,ha,lo,hi,par⟩ | he
    · exact useScalar ha lo hi par
    · exact SphereCert.exception_good he hm' hc
