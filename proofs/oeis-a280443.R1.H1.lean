import OMAReductions.R_oeis_a280443_R1

-- Credit: @DanielZagaynov

/-!
Finite alternating power sums represent the even Euler numbers modulo every
odd positive integer. The normalization of the Euler numbers is the one in
OEIS A280443. All identities in the proof are in the integers or rationals.
-/

namespace EulerFiniteMoments

/-- The alternating even moment at length `m`. -/
def moment (m k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range m, (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) ^ (2 * k)

private theorem paired_sum (f : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n+1), f i * (1 + (-1 : ℤ)^i)) =
      2 * ∑ i ∈ Finset.range (n+1), f (2*i) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [show 2 * (n+1) + 1 = (2*n+1+1)+1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp [pow_add, pow_mul, Nat.mul_add, mul_two]
    ring

private theorem even_binomial (x : ℤ) (n : ℕ) :
    2 * (∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℤ) * x^(2*k)) =
      (x-1)^(2*n) + (x+1)^(2*n) := by
  rw [sub_pow, add_pow, ← Finset.sum_add_distrib,
    ← paired_sum (fun i => ((2*n).choose i : ℤ) * x^i)]
  apply Finset.sum_congr rfl
  intro i hi
  simp [pow_add, pow_mul]
  ring

private theorem telescope (f : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (-1 : ℤ)^j * (f j + f (j+1))) =
      f 0 - (-1 : ℤ)^m * f m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- Exact binomial transform, including both boundary terms at degree zero. -/
theorem binomial_moment (m n : ℕ) :
    2 * (∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℤ) * moment m k) =
      (0 : ℤ)^(2*n) - (-1 : ℤ)^m * (2 * (m : ℤ))^(2*n) := by
  unfold moment
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have ht := telescope (fun j => (2 * (j : ℤ))^(2*n)) m
  simp only [Nat.cast_zero, mul_zero] at ht
  rw [← ht]
  apply Finset.sum_congr rfl
  intro j hj
  have hb := even_binomial (2 * (j : ℤ) + 1) n
  rw [show 2 * (j : ℤ) + 1 - 1 = 2*j by ring,
    show 2 * (j : ℤ) + 1 + 1 = 2*(j+1) by ring] at hb
  push_cast
  rw [← hb, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem dvd_binomial_moment (m n : ℕ) (hn : 0 < n) :
    (m : ℤ) ∣ ∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℤ) * moment m k := by
  refine ⟨-((-1 : ℤ)^m) * (2 * (m : ℤ))^(2*n-1), ?_⟩
  have h := binomial_moment m n
  rw [zero_pow (by omega), zero_sub] at h
  conv at h =>
    rhs
    arg 1
    arg 2
    rw [show 2*n = (2*n-1)+1 by omega, pow_succ]
  linarith only [h]

/-- For every odd length, the alternating moment and the rational Euler term
are represented by congruent integers. In particular take `m = p^L` for an
odd prime `p` and any exponent `L`. -/
theorem moment_congruence (E : ℕ → ℚ) (hE0 : E 0 = 1)
    (hE : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range (n+1), ((2*n).choose (2*k) : ℚ) * E k = 0)
    (m : ℕ) (hm : Odd m) (n : ℕ) :
    ∃ e : ℤ, E n = (e : ℚ) ∧ (m : ℤ) ∣ moment m n - e := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨1, by simpa using hE0, ?_⟩
      have h := binomial_moment m 0
      simp [hm.neg_one_pow] at h
      have : moment m 0 = 1 := by omega
      simp [this]
    have hlt : ∀ k < n, E k = ((E k).num : ℚ) ∧ (m : ℤ) ∣ moment m k - (E k).num := by
      intro k hk
      obtain ⟨z, hz, hd⟩ := ih k hk
      simpa [hz] using And.intro (rfl : (z : ℚ) = z) hd
    let e : ℤ := -(∑ k ∈ Finset.range n, ((2*n).choose (2*k) : ℤ) * (E k).num)
    refine ⟨e, ?_, ?_⟩
    · have h := hE n (by omega)
      rw [Finset.sum_range_succ] at h
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
      change E n = ((-(∑ k ∈ Finset.range n, ((2*n).choose (2*k) : ℤ) * (E k).num) : ℤ) : ℚ)
      push_cast
      have heq : E n = -(∑ k ∈ Finset.range n, ((2*n).choose (2*k) : ℚ) * E k) := by linarith
      rw [heq]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [← (hlt k (Finset.mem_range.mp hk)).1]
    · have h := dvd_binomial_moment m n (by omega)
      rw [Finset.sum_range_succ] at h
      simp only [Nat.choose_self, Nat.cast_one, one_mul] at h
      have lower : (m : ℤ) ∣
          ∑ k ∈ Finset.range n, ((2*n).choose (2*k) : ℤ) * (moment m k - (E k).num) :=
        Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right (hlt k (Finset.mem_range.mp hk)).2 _
      simp_rw [mul_sub] at lower
      rw [Finset.sum_sub_distrib] at lower
      convert dvd_sub h lower using 1
      · rfl
      · dsimp only [e]; ring

end EulerFiniteMoments

namespace EulerCoefficientScaling

open Finset

/-- The common denominator used for coefficients through index n. -/
def scale : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(n+1))*scale n

theorem scale_eq (n : ℕ) : scale n = 2^n * n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scale, ih, pow_succ, Nat.factorial_succ]; ring

/-- The j-th coefficient with the common denominator for the entire n-th row. -/
def table {R : Type*} [CommRing R] (u : ℕ → R) : ℕ → ℕ → R
  | 0, j => if j = 0 then 1 else 0
  | n+1, j =>
    if j = n+1 then
      ∑ i ∈ Icc 1 (n+1), (-1 : R)^i * u i * table u n (n+1-i)
    else (2*((n+1 : ℕ) : R)) * table u n j

theorem map_table {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (u : ℕ → R) (n j : ℕ) : f (table u n j) = table (fun i => f (u i)) n j := by
  induction n generalizing j with
  | zero => by_cases h : j = 0 <;> simp [table,h]
  | succ n ih =>
    by_cases h : j = n+1 <;> simp [table,h,map_sum,ih,map_ofNat]

def Recurs (u c : ℕ → ℚ) : Prop := c 0 = 1 ∧ ∀ n : ℕ, 0 < n →
    (2*(n : ℚ))*c n = ∑ i ∈ Icc 1 n, (-1 : ℚ)^i * u i * c (n-i)

theorem recurs_of_registered {E c : ℕ → ℚ} (h0 : c 0 = 1)
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℚ) * c n =
      ∑ i ∈ Icc 1 n, (i : ℚ) * ((-1)^i * E i / (2*i : ℚ)) * c (n-i)) :
    Recurs E c := by
  refine ⟨h0, ?_⟩
  intro n hn
  rw [mul_assoc, h n hn, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hpos := (mem_Icc.mp hi).1
  have hne : (i : ℚ) ≠ 0 := by positivity
  field_simp

theorem table_recurs {u c : ℕ → ℚ} (hc : Recurs u c) (n j : ℕ) (hj : j ≤ n) :
    table u n j = (scale n : ℚ) * c j := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    simp [this, table, scale, hc.1]
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      simp only [table, if_true, scale, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
        Nat.cast_one]
      calc
        _ = (scale n : ℚ) * ∑ i ∈ Icc 1 (n+1), (-1 : ℚ)^i*u i*c (n+1-i) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i hi
          have hi' := (mem_Icc.mp hi).1
          rw [ih (n+1-i) (by omega)]
          ring
        _ = _ := by
          rw [← hc.2 (n+1) (by omega)]
          push_cast
          ring
    · have hle : j ≤ n := by omega
      simp [table, h, ih j hle, scale, mul_assoc]

/-- Integer congruences of all moments give a congruence of the scaled coefficients. -/
theorem scaled_transfer {m : ℕ} (u v : ℕ → ℤ) (c d : ℕ → ℚ)
    (hc : Recurs (fun i => (u i : ℚ)) c) (hd : Recurs (fun i => (v i : ℚ)) d)
    (hm : ∀ i, (m : ℤ) ∣ u i-v i) (n : ℕ) :
    ∃ w : ℤ, (scale n : ℚ)*(c n-d n) = (m : ℚ)*w := by
  have hz : (fun i => (u i : ZMod m)) = (fun i => (v i : ZMod m)) := by
    funext i
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd (u i-v i) m).2 (hm i)
    push_cast at he
    exact sub_eq_zero.mp he
  have huv : ((table u n n : ℤ) : ZMod m) = ((table v n n : ℤ) : ZMod m) := by
    change (Int.castRingHom (ZMod m)) _ = (Int.castRingHom (ZMod m)) _
    rw [map_table, map_table]
    exact congrArg (fun z => table z n n) hz
  have hdiv : (m : ℤ) ∣ table u n n - table v n n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    push_cast
    exact sub_eq_zero.mpr huv
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨w, ?_⟩
  have hq := congrArg (Int.castRingHom ℚ) hw
  rw [map_sub, map_mul, map_table, map_table] at hq
  change table (fun i => (u i : ℚ)) n n - table (fun i => (v i : ℚ)) n n =
    ((m : ℤ) : ℚ) * (w : ℚ) at hq
  rw [table_recurs hc n n le_rfl, table_recurs hd n n le_rfl] at hq
  simpa [mul_sub] using hq


theorem numerator_zero_iff {p : ℕ} [Fact p.Prime] (x : ℚ) (z : ℤ) (k : ℕ)
    (hk : (k : ZMod p) ≠ 0) (hz : (k : ℚ)*x = (z : ℚ)) :
    (p : ℤ) ∣ x.num ↔ (z : ZMod p) = 0 := by
  have hkNat : k ≠ 0 := by intro e; simp [e] at hk
  have hkRat : (k : ℚ) ≠ 0 := by exact_mod_cast hkNat
  have hx : x = Rat.divInt z (k : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    apply (eq_div_iff hkRat).2
    simpa [mul_comm] using hz
  have hdK : (x.den : ℤ) ∣ (k : ℤ) := by
    rw [hx]
    exact Rat.den_dvd _ _
  have hd : (x.den : ZMod p) ≠ 0 := by
    intro e
    apply hk
    apply (ZMod.natCast_eq_zero_iff k p).2
    have hpn := (ZMod.natCast_eq_zero_iff x.den p).1 e
    exact hpn.trans (by exact_mod_cast hdK)
  have cross : x.num * (k : ℤ) = z * x.den := by
    exact_mod_cast (show (x.num : ℚ)*(k : ℚ) = (z : ℚ)*(x.den : ℚ) by
      rw [← Rat.mul_den_eq_num, ← hz]
      ring)
  have crossp := congrArg (Int.castRingHom (ZMod p)) cross
  simp only [map_mul] at crossp
  change (x.num : ZMod p) * ((k : ℤ) : ZMod p) = (z : ZMod p) * ((x.den : ℤ) : ZMod p) at crossp
  push_cast at crossp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro h
    rw [h, zero_mul] at crossp
    exact (mul_eq_zero.mp crossp.symm).resolve_right hd
  · intro h
    rw [h, zero_mul] at crossp
    exact (mul_eq_zero.mp crossp).resolve_right hk

/-- With an odd-length moment approximation, clearing a dyadic denominator
preserves the zero class modulo an odd prime. -/
theorem clear_transfer {p : ℕ} [Fact p.Prime] {a h n : ℕ}
    (hh : h ≠ 0) (hp : (2 : ZMod p) ≠ 0) (c d : ℚ) (z w : ℤ)
    (difference : ((2 : ℚ)^a*h)*(c-d) = (p*h : ℚ)*w)
    (dyadic : (4 : ℚ)^n*d = (z : ℚ)) :
    (p : ℤ) ∣ c.num ↔ (z : ZMod p) = 0 := by
  have h4 : (4 : ZMod p) ≠ 0 := by
    simpa only [show (4 : ZMod p) = 2*2 by norm_num] using mul_ne_zero hp hp
  have diff : (2 : ℚ)^a*(c-d) = (p : ℚ)*w := by
    apply mul_left_cancel₀ (show (h : ℚ) ≠ 0 by exact_mod_cast hh)
    linear_combination difference
  let b : ℤ := 2^a*z + 4^n*(p:ℤ)*w
  have clear : ((2^a*4^n : ℕ) : ℚ)*c = (b : ℚ) := by
    dsimp [b]
    push_cast
    linear_combination (4:ℚ)^n * diff + (2:ℚ)^a * dyadic
  have unit : (((2^a*4^n : ℕ) : ZMod p)) ≠ 0 := by
    push_cast
    exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ h4)
  rw [numerator_zero_iff c b (2^a*4^n) unit clear]
  simp [b, hp]

end EulerCoefficientScaling

namespace EulerFiniteProduct

open PowerSeries
open scoped PowerSeries

noncomputable section

private def cat : ℤ⟦X⟧ :=
  rescale (-1 : ℤ) (PowerSeries.map (Nat.castRingHom ℤ) catalanSeries)

private theorem cat_equation : cat ^ 2 * (-X) + 1 = cat := by
  have h := congrArg (fun f => rescale (-1 : ℤ) (PowerSeries.map (Nat.castRingHom ℤ) f))
    catalanSeries_sq_mul_X_add_one
  simpa [cat] using h

/-- Integral series with constant coefficient one and square `1 + 4X`. -/
def sqrtFour : ℤ⟦X⟧ := 1 + 2 * X * cat

theorem sqrtFour_sq : sqrtFour ^ 2 = 1 + 4 * X := by
  have h := congrArg (fun f => 4*X*f) cat_equation
  dsimp [sqrtFour] at *
  linear_combination -h

theorem sqrtFour_const : constantCoeff sqrtFour = 1 := by simp [sqrtFour]

def integralRoot : (ℤ⟦X⟧)ˣ :=
  Units.mkOfMulEqOne sqrtFour (invOfUnit sqrtFour 1)
    (mul_invOfUnit sqrtFour 1 sqrtFour_const)

variable {R : Type*} [CommRing R]

/-- The integral series is first mapped to `R` and then rescaled by `a`. -/
def rootHom (a : R) : ℤ⟦X⟧ →+* R⟦X⟧ :=
  (rescale a).comp (PowerSeries.map (Int.castRingHom R))

def root (a : R) : (R⟦X⟧)ˣ := (Units.map (rootHom a)) integralRoot

theorem root_sq (a : R) : (↑(root a) : R⟦X⟧)^2 = 1 + 4 * C a * X := by
  change (rootHom a sqrtFour)^2 = _
  rw [← map_pow, sqrtFour_sq]
  simp [rootHom, mul_assoc]
  rw [map_ofNat, map_ofNat]

theorem root_const (a : R) : constantCoeff (root a : R⟦X⟧) = 1 := by
  change constantCoeff (rootHom a sqrtFour) = 1
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [rootHom, coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply, sqrtFour_const]

theorem root_zero : root (0 : R) = 1 := by
  apply Units.ext
  change rootHom (0 : R) sqrtFour = 1
  simp only [rootHom, RingHom.coe_comp, Function.comp_apply, rescale_zero_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
    sqrtFour_const, map_one, map_one]

def alternatingFactor (u : ℕ → (R⟦X⟧)ˣ) (j : ℕ) : (R⟦X⟧)ˣ :=
  if j % 2 = 0 then (u j)⁻¹ else u j

/-- This single integer series supplies all the finite approximations. -/
def integralProduct (m : ℕ) : (ℤ⟦X⟧)ˣ :=
  ∏ j ∈ Finset.range m, alternatingFactor (fun i => root ((2*(i:ℤ)+1)^2)) j

def scaledProduct (t : R) (m : ℕ) : (R⟦X⟧)ˣ :=
  (Units.map (rootHom t)) (integralProduct m)

theorem coeff_scaledProduct (t : R) (m n : ℕ) :
    coeff n (scaledProduct t m : R⟦X⟧) =
      t ^ n * ((coeff n (integralProduct m : ℤ⟦X⟧) : ℤ) : R) := by
  change coeff n (rootHom t _) = _
  simp [rootHom, coeff_rescale, coeff_map]

theorem scaled_root (a : ℤ) (t : R) :
    Units.map (rootHom t) (root a) = root ((a : R) * t) := by
  apply Units.ext
  change rootHom t (rootHom a sqrtFour) = rootHom ((a:R)*t) sqrtFour
  ext n
  simp [rootHom, coeff_rescale, coeff_map, mul_pow, mul_assoc, mul_comm]

theorem scaledProduct_eq (t : R) (m : ℕ) :
    scaledProduct t m =
      ∏ j ∈ Finset.range m, alternatingFactor (fun i => root (((2*(i:R)+1)^2)*t)) j := by
  unfold scaledProduct integralProduct
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  unfold alternatingFactor
  split <;> simp [scaled_root]

theorem scaledProduct_const (t : R) (m : ℕ) :
    constantCoeff (scaledProduct t m : R⟦X⟧) = 1 := by
  rw [scaledProduct_eq]
  change constantCoeff (Units.coeHom _ (∏ j ∈ Finset.range m, _)) = _
  rw [map_prod, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  unfold alternatingFactor
  split
  · have h := congrArg constantCoeff (Units.inv_mul (root (((2*(j:R)+1)^2)*t)))
    simpa only [map_mul, root_const, mul_one, map_one, Units.coeHom_apply] using h
  · exact root_const _

end
end EulerFiniteProduct

/- Requires the colocated Moments, FiniteProduct, and Scaling modules. -/
namespace EulerFiniteProduct

open Finset PowerSeries
open scoped PowerSeries
noncomputable section

private def ld (u : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧ :=
  derivative ℚ (u : ℚ⟦X⟧) * ↑u⁻¹

private theorem ld_mul (u v : (ℚ⟦X⟧)ˣ) : ld (u*v) = ld u + ld v := by
  simp only [ld, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  calc
    _ = (derivative ℚ ↑u * ↑u⁻¹) * (↑v * ↑v⁻¹) +
        (derivative ℚ ↑v * ↑v⁻¹) * (↑u * ↑u⁻¹) := by ring
    _ = _ := by simp

private theorem ld_inv (u : (ℚ⟦X⟧)ˣ) : ld (u⁻¹) = -ld u := by
  have h := ld_mul u u⁻¹
  rw [mul_inv_cancel] at h
  simpa [ld] using (eq_neg_of_add_eq_zero_left (by simpa [ld] using h.symm : ld u + ld u⁻¹ = 0)).symm

private theorem ld_cancel (u : (ℚ⟦X⟧)ˣ) : ld u * ↑u = derivative ℚ ↑u := by
  simp [ld, mul_assoc]

private theorem normalized_root_sq (a : ℚ) :
    (↑(root (a * (1/4 : ℚ))) : ℚ⟦X⟧)^2 = 1 + C a * X := by
  have hc : 4 * C (a * (1/4 : ℚ)) = C a := by
    calc
      _ = C ((4 : ℚ) * (a * (1/4 : ℚ))) := by simp only [map_mul, map_ofNat]
      _ = _ := by congr 1; ring
  rw [root_sq, hc]

private theorem root_log_identity (a : ℚ) :
    (C (2 : ℚ) * ld (root (a*(1/4 : ℚ)))) * (1 + C a * X) = C a := by
  let u := root (a*(1/4 : ℚ))
  have hu : (↑u : ℚ⟦X⟧)^2 = 1 + C a * X := normalized_root_sq a
  have hd := congrArg (derivative ℚ) hu
  simp only [derivative_pow, Nat.cast_ofNat, Nat.reduceSub, pow_one, map_add,
    derivative_one, Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add] at hd
  change (C (2:ℚ) * ld u) * _ = _
  rw [← hu, map_ofNat]
  calc
    _ = 2 * ↑u * (ld u * ↑u) := by ring
    _ = _ := by rw [ld_cancel]; exact hd

private theorem linear_inverse_coeff (g : ℚ⟦X⟧) (a : ℚ)
    (hg : g * (1 + C a * X) = C a) (n : ℕ) : coeff n g = (-a)^n * a := by
  rw [mul_add, mul_one, ← mul_assoc, mul_comm g (C a)] at hg
  induction n with
  | zero =>
    have h := congrArg (coeff 0) hg
    simpa using h
  | succ n ih =>
    have h := congrArg (coeff (n+1)) hg
    simp only [map_add, coeff_succ_mul_X, coeff_C_mul, coeff_succ_C, ih] at h
    rw [pow_succ]
    linarith

private theorem single_root_ld (a : ℚ) (n : ℕ) :
    2 * coeff n (ld (root (a*(1/4:ℚ)))) = (-1 : ℚ)^n * a^(n+1) := by
  have h := linear_inverse_coeff _ a (root_log_identity a) n
  rw [coeff_C_mul] at h
  rw [h, neg_pow, pow_succ]; ring

private theorem signed_ld (j n : ℕ) :
    2 * coeff n (ld (alternatingFactor (fun i => root (((2*(i:ℚ)+1)^2)*(1/4))) j)) =
      (-1:ℚ)^(n+1) * ((-1:ℚ)^j * (2*(j:ℚ)+1)^(2*(n+1))) := by
  unfold alternatingFactor
  split <;> rename_i h
  · have he : Even j := Nat.even_iff.mpr h
    rw [ld_inv, map_neg, mul_neg, single_root_ld, he.neg_one_pow, ← pow_mul, pow_succ]
    ring
  · have ho : Odd j := Nat.odd_iff.mpr (by omega)
    rw [single_root_ld, ho.neg_one_pow, ← pow_mul, pow_succ]
    ring

private theorem product_ld (m n : ℕ) :
    2 * coeff n (ld (scaledProduct (1/4:ℚ) m)) =
      (-1:ℚ)^(n+1) * (EulerFiniteMoments.moment m (n+1) : ℚ) := by
  rw [scaledProduct_eq]
  unfold EulerFiniteMoments.moment
  push_cast
  induction m with
  | zero => simp [ld]
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ, ld_mul, map_add, mul_add, ih, signed_ld]
    ring

/-- The coefficients of the finite dyadic product solve precisely the recurrence
driven by its alternating moments. -/
theorem finite_recurs (m : ℕ) :
    EulerCoefficientScaling.Recurs (fun n => (EulerFiniteMoments.moment m n : ℚ))
      (fun n => coeff n (scaledProduct (1/4:ℚ) m : ℚ⟦X⟧)) := by
  refine ⟨?_, ?_⟩
  · exact (coeff_zero_eq_constantCoeff_apply _).trans (scaledProduct_const _ _)
  intro n hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let u := scaledProduct (1/4:ℚ) m
  have h := congrArg (coeff n) (ld_cancel u)
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    coeff a (ld u) * coeff b (u : ℚ⟦X⟧)), coeff_derivative] at h
  calc
    _ = 2 * (∑ k ∈ range (n+1), coeff k (ld u) * coeff (n-k) (u : ℚ⟦X⟧)) := by
      rw [h]; push_cast; ring
    _ = ∑ k ∈ range (n+1), (-1:ℚ)^(k+1) * (EulerFiniteMoments.moment m (k+1) : ℚ) *
          coeff (n-k) (u : ℚ⟦X⟧) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [← mul_assoc, product_ld]
    _ = _ := by
      refine Finset.sum_bij' (fun k _ => k+1) (fun k _ => k-1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        exact mem_Icc.mpr ⟨by omega, by have := mem_range.mp hk; omega⟩
      · intro k hk
        have := mem_Icc.mp hk
        exact mem_range.mpr (by omega)
      · intro k _; omega
      · intro k hk
        have := mem_Icc.mp hk
        omega
      · intro k _
        change _ = _ * coeff (n+1-(k+1)) (u : ℚ⟦X⟧)
        rw [Nat.add_sub_add_right]

end
end EulerFiniteProduct

open Polynomial

namespace EulerOddSquares

private theorem odd_residue_sq_injective (p t : ℕ) [Fact p.Prime]
    (hpt : p = 2*t + 1) :
    Function.Injective (fun j : Fin t => (((2 * j.val + 1 : ℕ) : ZMod p) ^ 2)) := by
  intro j k heq
  have hj := j.isLt
  have hk := k.isLt
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · have hv := congrArg ZMod.val h
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * j.val + 1 < p by omega),
      Nat.mod_eq_of_lt (show 2 * k.val + 1 < p by omega)] at hv
    exact Fin.ext (by omega)
  · have hzero : ((2 * (j.val+k.val+1) : ℕ) : ZMod p) = 0 := by
      have hsum := eq_neg_iff_add_eq_zero.mp h
      push_cast at hsum ⊢
      linear_combination hsum
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with hd | hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      have hp := (Fact.out : p.Prime).two_le
      omega
    · have := Nat.le_of_dvd (show 0 < j.val+k.val+1 by omega) hd
      omega

/-- The odd representatives of the nonzero squares give all the linear factors
of the binomial with constant term one. -/
theorem product_odd_squares (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    (∏ j ∈ Finset.range ((p-1)/2),
      (1 + C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * X)) =
      1 - (-X : Polynomial (ZMod p)) ^ ((p-1)/2) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let t := (p-1)/2
  have hpt : p = 2*t+1 := by obtain ⟨u,hu⟩ := ho; dsimp [t]; omega
  have ht : 0 < t := by have := hp.two_le; omega
  let a (j : ℕ) := ((2 * j + 1 : ℕ) : ZMod p)
  have hne (j : Fin t) : a j ≠ 0 := by
    intro h
    have := Nat.le_of_dvd (show 0 < 2*j.val+1 by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    have := j.isLt
    omega
  let point : Option (Fin t) → ZMod p
    | none => 0
    | some j => -((a j)^2)⁻¹
  have hinj : Function.Injective point := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => simp [point, hne j] at h
    | some j =>
      cases y with
      | none => simp [point, hne j] at h
      | some k =>
        apply congrArg some
        apply odd_residue_sq_injective p t hpt
        simpa [point, a] using h
  change (∏ j ∈ Finset.range t, (1 + C ((a j)^2) * X)) = 1 - (-X) ^ t
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hinj
  · intro i
    cases i with
    | none => simp [point, ht.ne', Polynomial.eval_prod]
    | some j =>
      have hpow : ((a j)^2)^t = 1 := by
        rw [← pow_mul, show 2*t=p-1 by omega]
        exact ZMod.pow_card_sub_one_eq_one (hne j)
      simp only [point, Polynomial.eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X,
        eval_sub, eval_pow, eval_neg, neg_neg, inv_pow, hpow, inv_one, sub_self]
      apply Finset.prod_eq_zero (i := j.val) (Finset.mem_range.mpr j.isLt)
      simp [hne j]
  · simp only [Fintype.card_option, Fintype.card_fin, Nat.lt_succ_iff]
    apply max_le
    · apply (Polynomial.natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _j ∈ Finset.range t, 1 := Finset.sum_le_sum fun j _ => by
          apply Polynomial.natDegree_add_le_of_degree_le
          · simp
          · exact (Polynomial.natDegree_mul_le.trans (by simp))
        _ = t := by simp
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

end EulerOddSquares

namespace EulerOddSquares

/-- Coefficient extraction from a formal power series after clearing a
two-term denominator. -/
theorem binomial_quotient_coeff {R : Type*} [CommRing R]
    (Q : Polynomial R) (F : PowerSeries R) (s : R) (t : ℕ) (ht : 0 < t)
    (h : (1 - PowerSeries.C s * PowerSeries.X ^ t) * F = (Q : PowerSeries R))
    (n : ℕ) :
    PowerSeries.coeff n F =
      ∑ i ∈ Finset.range (n/t+1), s^i * Q.coeff (n-i*t) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (PowerSeries.coeff n) h
    simp only [sub_mul, one_mul, mul_assoc, map_sub, Polynomial.coeff_coe,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul'] at hc
    by_cases htn : t ≤ n
    · have hdecomp : (n-t)/t+1 = n/t := by
        conv_rhs => rw [← Nat.sub_add_cancel htn, Nat.add_div_right _ ht]
      rw [if_pos htn, ih (n-t) (by omega)] at hc
      rw [← hdecomp, Finset.sum_range_succ']
      simp only [pow_zero, one_mul, zero_mul, Nat.sub_zero]
      rw [sub_eq_iff_eq_add.mp hc, add_comm (Q.coeff n)]
      apply congrArg (· + Q.coeff n)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', mul_assoc, Nat.add_mul, one_mul]
      rw [Nat.sub_sub, Nat.add_comm t]
    · simp only [if_neg htn, mul_zero, sub_zero] at hc
      simpa [Nat.div_eq_of_lt (Nat.lt_of_not_ge htn)] using hc

end EulerOddSquares

namespace EulerOddSquares

open Polynomial

/-- The coefficient of the signed product over odd representatives, with the
positive and negative factors given in cleared-denominator form. -/
theorem signed_product_coeff (p : ℕ) (hp : p.Prime) (ho : Odd p)
    (F : PowerSeries (ZMod p)) (n : ℕ) :
    let t := (p-1)/2
    let f (j : ℕ) : Polynomial (ZMod p) := 1 + C (((2*j+1 : ℕ) : ZMod p)^2) * X
    (↑(∏ j ∈ (Finset.range t).filter (fun j => j % 2 ≠ 1), f j) * F =
      ↑(∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), f j)) →
    PowerSeries.coeff n F =
    ∑ i ∈ Finset.range (n/t+1), ((-1 : ZMod p)^t)^i *
      (∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), (f j)^2).coeff (n-i*t) := by
  classical
  dsimp only
  let t := (p-1)/2
  let f (j : ℕ) : Polynomial (ZMod p) := 1 + C (((2*j+1 : ℕ) : ZMod p)^2) * X
  let pos := ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), f j
  let neg := ∏ j ∈ (Finset.range t).filter (fun j => j % 2 ≠ 1), f j
  have hfull : pos * neg = 1 - (-X)^t :=
    (Finset.prod_filter_mul_prod_filter_not _ _ _).trans (product_odd_squares p hp ho)
  have ht : 0 < t := by obtain ⟨u,hu⟩ := ho; have := hp.two_le; dsimp [t]; omega
  intro h
  change (neg : PowerSeries (ZMod p)) * F = (pos : PowerSeries (ZMod p)) at h
  apply binomial_quotient_coeff _ _ _ _ ht
  rw [Finset.prod_pow]
  change (1 - PowerSeries.C ((-1 : ZMod p)^t) * PowerSeries.X^t) * F =
    ((pos^2 : Polynomial (ZMod p)) : PowerSeries (ZMod p))
  have hbin : (1 - PowerSeries.C ((-1 : ZMod p)^t) * PowerSeries.X^t :
      PowerSeries (ZMod p)) = ↑(pos * neg) := by
    rw [hfull]
    simp [← mul_pow]
  rw [hbin, Polynomial.coe_mul, mul_assoc, h, pow_two, Polynomial.coe_mul]

end EulerOddSquares

namespace EulerOddSquares

private theorem odd_blocks {G : Type*} [CommGroup G] (p : ℕ) (g : ℕ → G)
    (h : ∀ j, g (p+j) = (g j)⁻¹) (q : ℕ) :
    (∏ j ∈ Finset.range ((2*q+1)*p), g j) = ∏ j ∈ Finset.range p, g j := by
  have hperiod (i : ℕ) : g (2*p+i) = g i := by
    rw [show 2*p+i = p+(p+i) by omega, h, h, inv_inv]
  have hcancel : (∏ j ∈ Finset.range (2*p), g j) = 1 := by
    rw [two_mul, Finset.prod_range_add]
    simp only [h, Finset.prod_inv_distrib, mul_inv_cancel]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (2*(q+1)+1)*p = 2*p+(2*q+1)*p by ring, Finset.prod_range_add, hcancel, one_mul]
    simpa only [hperiod] using ih

/-- Reducing an odd number of signed blocks and pairing representatives makes
the half-powers into full powers. The equality is in any commutative group. -/
theorem alternating_residue_product {G : Type*} [CommGroup G] (p : ℕ) (ho : Odd p)
    (u : ZMod p → G) (hu : u 0 = 1) (b : ℕ) (hb : Odd b) :
    let a (j : ℕ) := ((2*j+1 : ℕ) : ZMod p)^2
    let t := (p-1)/2
    (∏ j ∈ Finset.range (p*b), if j % 2 = 1 then u (a j) else (u (a j))⁻¹) *
      (∏ j ∈ (Finset.range t).filter (fun j => j % 2 ≠ 1), (u (a j))^2) =
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), (u (a j))^2 := by
  classical
  let a (j : ℕ) := ((2*j+1 : ℕ) : ZMod p)^2
  let g (j : ℕ) := if j%2=1 then u (a j) else (u (a j))⁻¹
  let t := (p-1)/2
  have hpt : p=2*t+1 := by obtain ⟨k,hk⟩ := ho; dsimp [t]; omega
  have hzero : ((2*t+1 : ℕ) : ZMod p) = 0 := by rw [← hpt]; exact ZMod.natCast_self p
  have hflip (j : ℕ) : g (p+j) = (g j)⁻¹ := by
    have ha : a (p+j)=a j := by simp [a, Nat.cast_add, Nat.cast_mul]
    by_cases hj : j%2=1
    · have hfalse : (p+j)%2≠1 := by omega
      simp [g, ha, hj, hfalse]
    · have htrue : (p+j)%2=1 := by omega
      simp [g, ha, hj, htrue]
  obtain ⟨q,hq⟩ := hb
  have hblock : (∏ j ∈ Finset.range (p*b), g j) = ∏ j ∈ Finset.range p, g j := by
    rw [mul_comm p b, hq]
    exact odd_blocks p g hflip q
  have hat : a t = 0 := by unfold a; rw [hzero]; simp
  have hmid : g t = 1 := by simp [g, hat, hu]
  have hmirror (j : ℕ) (hj : j<t) : g (t+1+j)=g (t-1-j) := by
    have ha : a (t+1+j) = a (t-1-j) := by
      have hc : ((2*(t+1+j)+1 : ℕ) : ZMod p) = -((2*(t-1-j)+1 : ℕ) : ZMod p) := by
        apply eq_neg_iff_add_eq_zero.mpr
        rw [← Nat.cast_add, show 2*(t+1+j)+1+(2*(t-1-j)+1)=p+p by omega]
        simp
      unfold a
      rw [hc, neg_sq]
    have hpar : (t+1+j)%2 = (t-1-j)%2 := by omega
    simp only [g, hpar, ha]
  have hlast : (∏ j ∈ Finset.range t, g (t+1+j)) = ∏ j ∈ Finset.range t, g j :=
    (Finset.prod_congr rfl fun j hj => hmirror j (Finset.mem_range.mp hj)).trans
      (Finset.prod_range_reflect g t)
  have hsplit : (∏ j ∈ Finset.range p, g j) = (∏ j ∈ Finset.range t, g j)^2 := by
    rw [show p=t+1+t by omega, Finset.prod_range_add, Finset.prod_range_succ, hmid, hlast,
      mul_one, pow_two]
  change (∏ j ∈ Finset.range (p*b), g j) *
          (∏ j ∈ (Finset.range t).filter (fun j => j % 2 ≠ 1), (u (a j))^2) =
         ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1), (u (a j))^2
  rw [hblock, hsplit]
  simp only [g, Finset.prod_ite, Finset.prod_inv_distrib, Finset.prod_pow]
  simp [mul_pow, inv_pow, mul_assoc]

end EulerOddSquares

namespace EulerOddSquares

open Polynomial EulerFiniteProduct

/-- The canonical integral-root approximant at each odd multiple of p gives
exactly the coefficient appearing in A280443.R1.H1. -/
theorem scaledProduct_residue_coeff (p b n : ℕ) [Fact p.Prime] (ho : Odd p) (hb : Odd b) :
    let t := (p-1)/2
    let Q : Polynomial (ZMod p) := ∏ j ∈ (Finset.range t).filter (fun j => j%2=1),
      (1+C (((2*j+1 : ℕ) : ZMod p)^2) * X)^2
    PowerSeries.coeff n (scaledProduct (1/4 : ZMod p) (p*b) : PowerSeries (ZMod p)) =
      ∑ i ∈ Finset.range (n/t+1), ((-1 : ZMod p)^t)^i * Q.coeff (n-i*t) := by
  classical
  let t := (p-1)/2
  let a (j : ℕ) := ((2*j+1 : ℕ) : ZMod p)^2
  let u (x : ZMod p) := root (x*(1/4))
  let f (j : ℕ) : Polynomial (ZMod p) := 1 + C (a j) * X
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    have hp := (Fact.out : p.Prime).two_le
    obtain ⟨v,hv⟩ := ho
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = (2 : ZMod p)^2 by norm_num]
    exact pow_ne_zero _ htwo
  have hu (j : ℕ) : (↑(u (a j)) : PowerSeries (ZMod p))^2 = ↑(f j) := by
    rw [show (↑(u (a j)) : PowerSeries (ZMod p))^2 = _ from root_sq _]
    have hs : (4 : ZMod p)*(a j*(1/4))=a j := by field_simp
    rw [show (4 : PowerSeries (ZMod p)) = PowerSeries.C (4 : ZMod p) from
      (map_ofNat (PowerSeries.C (R := ZMod p)) 4).symm,
      ← map_mul, hs]
    simp [f]
  let unitProd := ∏ j ∈ Finset.range (p*b),
    if j%2=1 then u (a j) else (u (a j))⁻¹
  have hroot : scaledProduct (1/4 : ZMod p) (p*b) = unitProd := by
    rw [scaledProduct_eq]
    apply Finset.prod_congr rfl
    intro j _
    unfold alternatingFactor
    by_cases h0 : j%2=0
    · simp [h0,u,a]
    · have h1 : j%2=1 := by omega
      simp [h1,u,a]
  have hgroup := alternating_residue_product p ho u (by simp [u, root_zero]) b hb
  change unitProd * (∏ j ∈ (Finset.range t).filter (fun j => j%2≠1), (u (a j))^2) =
    ∏ j ∈ (Finset.range t).filter (fun j => j%2=1), (u (a j))^2 at hgroup
  have hring := congrArg (Units.coeHom (PowerSeries (ZMod p))) hgroup
  simp only [map_mul, map_prod, map_pow, Units.coeHom_apply, hu] at hring
  apply signed_product_coeff p Fact.out ho _ n
  rw [hroot, mul_comm]
  change (↑unitProd : PowerSeries (ZMod p)) * Polynomial.coeToPowerSeries.ringHom
      (∏ j ∈ (Finset.range t).filter (fun j => j%2≠1), f j) =
    Polynomial.coeToPowerSeries.ringHom (∏ j ∈ (Finset.range t).filter (fun j => j%2=1), f j)
  simpa only [map_prod, Polynomial.coeToPowerSeries.ringHom_apply] using hring

end EulerOddSquares

open EulerCoefficientScaling EulerFiniteProduct EulerFiniteMoments

theorem OMA.solution : OMA.R_oeis_a280443_R1.H1 := by
  classical
  intro E c hE0 hE hc0 hc p n hprime hodd _
  let inst : Fact p.Prime := ⟨hprime⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hprime.two_le
    obtain ⟨v,hv⟩ := hodd
    omega
  have hfour : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2^2 by norm_num]
    exact pow_ne_zero _ htwo
  have hnz : scale n ≠ 0 := by rw [scale_eq]; positivity
  obtain ⟨a,h,hhodd,hscale⟩ := Nat.exists_eq_two_pow_mul_odd hnz
  have hh : h ≠ 0 := by obtain ⟨v,hv⟩ := hhodd; omega
  let M := p*h
  have hm : Odd M := hodd.mul hhodd
  choose u hu hmoment using moment_congruence E hE0 hE M hm
  have hc' : Recurs (fun i => (u i : ℚ)) c := by
    rw [show (fun i => (u i : ℚ)) = E from funext (fun i => (hu i).symm)]
    exact recurs_of_registered hc0 hc
  let d (k : ℕ) := PowerSeries.coeff k (scaledProduct (1/4 : ℚ) M : PowerSeries ℚ)
  let z : ℤ := PowerSeries.coeff n (integralProduct M : PowerSeries ℤ)
  obtain ⟨w, hw⟩ := scaled_transfer (m := M) u (moment M) c d hc' (finite_recurs M)
    (fun i => by simpa only [← neg_sub (moment M i) (u i), dvd_neg] using hmoment i) n
  have difference : ((2 : ℚ)^a*h)*(c n-d n) = (p*h : ℚ)*w := by
    simpa only [M,hscale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hw
  have dyadic : (4 : ℚ)^n*d n = (z : ℚ) := by
    dsimp only [d,z]
    rw [coeff_scaledProduct]
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [clear_transfer hh htwo (c n) (d n) z w difference dyadic]
  have hcoeff : PowerSeries.coeff n (scaledProduct (1/4 : ZMod p) M : PowerSeries (ZMod p)) = 0 ↔
      (z : ZMod p) = 0 := by
    rw [coeff_scaledProduct]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (div_ne_zero one_ne_zero hfour)))
  rw [← hcoeff, EulerOddSquares.scaledProduct_residue_coeff p h n hodd hhodd]
