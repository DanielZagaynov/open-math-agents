import OMAStatements.S_oeis_a356756

/-!
# A density-zero sieve for OEIS A356756

DanielZagaynov, November 2026. The definition of A356756 is due to
Marco Ripà. We use the official statement contributed by @unserus.
-/

/-! The natural density of the primes is zero, by Chebyshev's upper estimate. -/

namespace A356756

open Filter Real

theorem prime_sparse (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, K * Nat.primeCounting n ≤ n := by
  have bound := Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num)
  have large := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 ((K:ℝ)*(Real.log 4+1)))
  have combined : ∀ᶠ x : ℝ in atTop, (K:ℝ)*(Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x := by
    filter_upwards [bound,large,eventually_ge_atTop (0:ℝ)] with x h hlog hx
    have logpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hlog)
    have hK : 0 ≤ (K:ℝ) := by positivity
    calc
      _ ≤ (K:ℝ)*((Real.log 4+1)*x/Real.log x) := mul_le_mul_of_nonneg_left h hK
      _ = ((K:ℝ)*(Real.log 4+1))*x/Real.log x := by ring
      _ ≤ x := (div_le_iff₀ logpos).mpr (by
        rw [mul_comm x (Real.log x)]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlog) hx)
  have natural := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually combined
  obtain ⟨N,hN⟩ := eventually_atTop.mp natural
  refine ⟨N,fun n hn => ?_⟩
  have cmp := hN n hn
  simp only [Nat.floor_natCast] at cmp
  exact_mod_cast cmp

end A356756

open Finset OMA.S_oeis_a356756

namespace A356756

/-- The thick part of the exceptional coefficients up to a multiple of N is
bounded in terms of the ordinary prime-counting function. -/
theorem block_bound (N D : ℕ) (hD : 0 < D) :
    N * ((Icc (4*N) (D*N)).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m).card ≤
      Nat.primeCounting ((D*N)^2 + 2*(D*N)) * D := by
  let good := (Icc (4*N) (D*N)).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m
  let hi := fun m : ℕ => (Icc N m).filter fun x => (x^2+x+m).Prime
  have many (m : ℕ) (hm : m ∈ good) : N ≤ (hi m).card := by
    obtain ⟨hm', _, hmany⟩ := mem_filter.mp hm
    obtain ⟨hlarge, _⟩ := mem_Icc.mp hm'
    have hsub : ((Icc 1 m).filter fun x => (x^2+x+m).Prime) ⊆ range N ∪ hi m := by
      intro x hx
      obtain ⟨hxm, hp⟩ := mem_filter.mp hx
      by_cases hxN : x < N
      · exact mem_union_left _ (mem_range.mpr hxN)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp hxm).2⟩,hp⟩)
    have cb := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_range] at cb
    unfold primeCount at hmany
    omega
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun v => (v.2^2 + v.2 + v.1, v.2 % D)
  let cap := (D*N)^2+2*(D*N)
  have bnd : (good.sigma hi).card ≤ (cap.primesLE ×ˢ range D).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨m,x⟩ h
      obtain ⟨hm,hx⟩ := mem_sigma.mp h
      obtain ⟨hm', _⟩ := mem_filter.mp hm
      obtain ⟨hx', hp⟩ := mem_filter.mp hx
      have hmN := (mem_Icc.mp hm').2
      have hxN := (mem_Icc.mp hx').2.trans hmN
      apply mem_product.mpr
      constructor
      · exact Nat.mem_primesLE.mpr ⟨by dsimp [f,cap]; nlinarith [Nat.pow_le_pow_left hxN 2], hp⟩
      · exact mem_range.mpr (Nat.mod_lt _ hD)
    · rintro ⟨m,x⟩ h ⟨m',x'⟩ h' he
      obtain ⟨hm,hx⟩ := mem_sigma.mp h
      obtain ⟨hm',hx'⟩ := mem_sigma.mp h'
      have capm := (mem_Icc.mp (mem_filter.mp hm).1).2
      have capm' := (mem_Icc.mp (mem_filter.mp hm').1).2
      have minx := (mem_Icc.mp (mem_filter.mp hx).1).1
      have minx' := (mem_Icc.mp (mem_filter.mp hx').1).1
      have hq : x^2 + x + m = x'^2 + x' + m' := congrArg Prod.fst he
      have hr : x % D = x' % D := congrArg Prod.snd he
      have near (u v a b : ℕ) (hnu : N ≤ u) (ha : a ≤ D*N)
          (hs : u^2+u+a = v^2+v+b) : v < u+D := by
        by_contra! hbad
        have hsq := Nat.pow_le_pow_left hbad 2
        nlinarith [Nat.mul_le_mul_left D hnu, Nat.mul_le_mul_left D (show 1 ≤ D by omega)]
      have h1 := near x x' m m' minx capm hq
      have h2 := near x' x m' m minx' capm' hq.symm
      have eqx : x = x' := by
        have hxq := Nat.mod_add_div x D
        have hxq' := Nat.mod_add_div x' D
        rcases lt_trichotomy (x / D) (x' / D) with hlt | heq | hgt
        · have h := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hlt)
          rw [Nat.mul_succ] at h
          omega
        · rw [heq,hr] at hxq
          omega
        · have h := Nat.mul_le_mul_left D (Nat.succ_le_of_lt hgt)
          rw [Nat.mul_succ] at h
          omega
      subst x'
      have eqm : m=m' := by omega
      subst m'
      rfl
  calc
    N*good.card = ∑ _m ∈ good, N := by simp [mul_comm]
    _ ≤ ∑ m ∈ good, (hi m).card := sum_le_sum many
    _ = (good.sigma hi).card := (card_sigma _ _).symm
    _ ≤ _ := by simpa [card_product, Nat.primesLE_card_eq_primeCounting, cap] using bnd

end A356756

namespace A356756

open Finset OMA.S_oeis_a356756

/-- For every specified reciprocal density 1/K, the proportion of
coefficients producing at least half primes is eventually at most 1/K. -/
theorem sparse (K : ℕ) : ∃ N₀ : ℕ, ∀ X ≥ N₀,
    K * ((range X).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m).card ≤ X := by
  let d := 8*(K+1)
  let D := 2*d
  let C := 3*D^3
  have hd : 0 < d := by dsimp [d]; omega
  have hD : 0 < D := by dsimp [D]; omega
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T, hT⟩ := prime_sparse C
  refine ⟨d * (T+1),?_⟩
  intro X hX
  let N := X/d
  have hTn : T+1 ≤ N := (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hX)
  have hN : 0 < N := by omega
  have low : d*N ≤ X := by simpa [N,mul_comm] using Nat.div_mul_le_self X d
  have up : X ≤ D*N := by
    have rem := Nat.mod_add_div X d
    have small := Nat.mod_lt X hd
    have d_le : d ≤ d*N := by simpa using Nat.mul_le_mul_left d hN
    change X ≤ (2*d)*N
    rw [mul_assoc]
    change X ≤ 2*(d*(X/d))
    change d ≤ d*(X/d) at d_le
    omega
  let Q := (D*N)^2 + 2*(D*N)
  have dn : N ≤ D*N := by simpa using Nat.mul_le_mul_right N hD
  have dnp : 1 ≤ D*N := (show 1 ≤ N from hN).trans dn
  have hq : T ≤ Q := by dsimp [Q]; omega
  have hprime : C * Nat.primeCounting Q ≤ Q := hT Q hq
  let B := (Icc (4*N) (D*N)).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m
  have hb : N*B.card ≤ Nat.primeCounting Q * D := block_bound N D hD
  have hQbound : Q ≤ 3*(D*N)^2 := by
    dsimp [Q]
    nlinarith only [Nat.mul_le_mul_left (D*N) dnp]
  have bound : B.card ≤ N := by
    have h : (C*N)*B.card ≤ (C*N)*N := calc
      (C*N)*B.card = C*(N*B.card) := by ring
      _ ≤ C*(Nat.primeCounting Q * D) := Nat.mul_le_mul_left C hb
      _ = (C*Nat.primeCounting Q)*D := by ring
      _ ≤ Q*D := Nat.mul_le_mul_right D hprime
      _ ≤ (3*(D*N)^2)*D := Nat.mul_le_mul_right D hQbound
      _ = (C*N)*N := by dsimp [C]; ring
    exact le_of_mul_le_mul_left h (Nat.mul_pos hC hN)
  have incl : (range X).filter (fun m => 1 ≤ m ∧ m ≤ 2*primeCount m) ⊆ range (4*N) ∪ B := by
    intro m hm
    obtain ⟨hm, hs⟩ := mem_filter.mp hm
    by_cases h : m < 4*N
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, (mem_range.mp hm).le.trans up⟩,hs⟩)
  have hcard := (card_le_card incl).trans (card_union_le _ _)
  rw [card_range] at hcard
  have hsmall : K*5 ≤ d := by dsimp [d]; omega
  calc
    _ ≤ K * (5*N) := Nat.mul_le_mul_left _ (by omega)
    _ = (K*5)*N := by ring
    _ ≤ d*N := Nat.mul_le_mul_right _ hsmall
    _ ≤ X := low

end A356756

/-! Convert discrete reciprocal density bounds to convergence in the reals. -/

namespace A356756

theorem tendsto_zero_of_sparse (f : ℕ → ℕ)
    (h : ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K * f n ≤ n) :
    Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have posK : 0 < (K : ℝ) := (one_div_pos.mpr hε).trans hK
  have invK : 1 / (K : ℝ) < ε := by
    apply (div_lt_iff₀ posK).mpr
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hK
  obtain ⟨N, hN⟩ := h K
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have posn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have disc : K * f n ≤ n := hN n ((le_max_left N 1).trans hn)
  have scaled : (f n : ℝ) / n ≤ 1 / (K : ℝ) := by
    apply (div_le_div_iff₀ posn posK).mpr
    rw [one_mul, mul_comm]
    exact_mod_cast disc
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact scaled.trans_lt invK

end A356756

namespace A356756

open Finset

/-- Number of residues whose quadratic value is coprime to the modulus. -/
def row (W a : ℕ) : ℕ := ((range W).filter fun x => (x^2+x+a).Coprime W).card

/-- The necessary congruence tests on the parameter involve moduli at most
the square root of half the parameter. -/
def passes (m : ℕ) : Prop :=
  ∀ W ∈ Icc 1 m, 2*W^2 ≤ m → W ≤ 2*row W (m%W)

instance (m : ℕ) : Decidable (passes m) := by unfold passes; infer_instance

end A356756

/-! Count coprime quadratic residues by summing first over the additive parameter. -/

namespace A356756
open Finset

private theorem column_count (W t : ℕ) :
    ((range W).filter fun a => (t+a).Coprime W).card = W.totient := by
  rw [←Nat.filter_coprime_Ico_eq_totient W t]
  refine card_bij (fun a _ => t+a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hcop⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp ha) t⟩, hcop.symm⟩
  · intro a _ a' _ eq
    omega
  · intro b hb
    obtain ⟨hin,hcop⟩ := mem_filter.mp hb
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hin
    have eq : t+(b-t)=b := by omega
    refine ⟨b-t,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,eq⟩
    rw [eq]
    exact hcop.symm

theorem row_count (W : ℕ) (hW : 0<W) :
    ((range W).filter fun a => W ≤ 2*row W a).card ≤ 2*W.totient := by
  have total : ∑ a ∈ range W, row W a = W*W.totient := by
    calc
      _ = ∑ a ∈ range W, ∑ x ∈ range W, if (x^2+x+a).Coprime W then 1 else 0 := by
        simp only [row,card_eq_sum_ones,sum_filter]
      _ = ∑ x ∈ range W, ∑ a ∈ range W, if (x^2+x+a).Coprime W then 1 else 0 := sum_comm
      _ = ∑ _x ∈ range W, W.totient := by
        apply sum_congr rfl
        intro x _
        simpa only [card_eq_sum_ones,sum_filter] using column_count W (x^2+x)
      _ = _ := by simp
  let good := (range W).filter fun a => W ≤ 2*row W a
  have bound : good.card*W ≤ 2*(W*W.totient) := by
    calc
      _ = ∑ _a ∈ good, W := by simp
      _ ≤ ∑ a ∈ good, 2*row W a := sum_le_sum (fun _ ha => (mem_filter.mp ha).2)
      _ ≤ ∑ a ∈ range W, 2*row W a :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [←mul_sum,total]
  exact Nat.le_of_mul_le_mul_right (show good.card*W ≤ (2*W.totient)*W by nlinarith only [bound]) hW

end A356756

/-! Factorials have totient-to-integer ratio arbitrarily close to zero. -/

namespace A356756

open Filter Finset

private theorem totient_mul_upper : ∀ j t : ℕ, (j*t).totient ≤ j*t.totient := by
  apply induction_on_primes
  · simp
  · simp
  · intro p j hp ih t
    rw [mul_assoc,mul_assoc]
    by_cases divides : p ∣ j*t
    · rw [Nat.totient_mul_of_prime_of_dvd hp divides]
      exact Nat.mul_le_mul_left _ (ih t)
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp divides]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (ih t)

theorem totient_sparse (K : ℕ) : ∃ W : ℕ, 0<W ∧ K * Nat.totient W ≤ W := by
  have high := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop (K:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp high
  have hreal : (K:ℝ) ≤ (harmonic N : ℚ) :=
    (hN (N+1) (Nat.le_succ _)).trans (log_add_one_le_harmonic N)
  have hk : (K:ℚ) ≤ harmonic N := by exact_mod_cast hreal
  let W := N.factorial
  have positive : 0<W := Nat.factorial_pos _
  have incl : Icc 1 N ⊆ W.divisors := by
    intro j hj
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (mem_Icc.mp hj).1 (mem_Icc.mp hj).2,positive.ne'⟩
  refine ⟨W,positive,?_⟩
  suffices goal : (K:ℚ)*(W.totient:ℚ) ≤ (W:ℚ) by exact_mod_cast goal
  calc
    _ ≤ harmonic N*(W.totient:ℚ) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = ∑ j∈Icc 1 N, (W.totient:ℚ)/(j:ℚ) := by
      rw [harmonic_eq_sum_Icc,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j∈Icc 1 N, ((W/j).totient:ℚ) := by
      apply sum_le_sum
      intro j hj
      have div := (Nat.mem_divisors.mp (incl hj)).1
      have h := totient_mul_upper j (W/j)
      rw [Nat.mul_div_cancel' div] at h
      apply (div_le_iff₀ (by exact_mod_cast (mem_Icc.mp hj).1 : 0<(j:ℚ))).mpr
      rw [mul_comm]
      exact_mod_cast h
    _ ≤ ∑ j∈W.divisors, ((W/j).totient:ℚ) :=
      sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
    _ = W := by
      norm_cast
      rw [Nat.sum_div_divisors, Nat.sum_totient]

end A356756

namespace A356756

open Finset OMA.S_oeis_a356756

/-- A set of integers at most m supported on specified residue classes
occupies at most one copy of those classes in each full or partial block. -/
theorem count_residues {m W : ℕ} (s R : Finset ℕ)
    (hs : ∀ x ∈ s, x ≤ m ∧ x%W ∈ R) : s.card ≤ (m/W+1)*R.card := by
  let f := fun x : ℕ => (x/W,x%W)
  have b : s.card ≤ (range (m/W+1) ×ˢ R).card := by
    apply card_le_card_of_injOn f
    · intro x hx
      have h := hs x hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.1)),h.2⟩
    · intro x hx y hy e
      have hq : x/W=y/W := congrArg Prod.fst e
      have hr : x%W=y%W := congrArg Prod.snd e
      simpa only [hq,hr,Nat.mod_add_div] using (Nat.mod_add_div x W).symm
  simpa only [card_product,card_range] using b

theorem candidate_passes {m : ℕ} (hm : m ∈ a356756Set) : passes m := by
  obtain ⟨hmpos,hmany⟩ := hm
  intro W hW hcut
  obtain ⟨hWpos,hWm⟩ := mem_Icc.mp hW
  let R := (range W).filter fun x => (x^2+x+m%W).Coprime W
  have b : primeCount m ≤ (m/W+1)*R.card := by
    apply count_residues
    intro x hx
    obtain ⟨hx, hp⟩ := mem_filter.mp hx
    obtain ⟨hxpos,hxm⟩ := mem_Icc.mp hx
    have hlt : W < x^2+x+m := by omega
    have hc : (x^2+x+m).Coprime W :=
      hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd hWpos hd))
    refine ⟨hxm,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hWpos),?_⟩⟩
    have ex := Nat.mod_modEq x W
    have e : ((x%W)^2 + x%W + m%W) % W = (x^2+x+m)%W :=
      ((ex.pow 2).add ex).add (Nat.mod_modEq m W)
    change Nat.gcd ((x%W)^2+x%W+m%W) W = 1
    rwa [Nat.gcd_comm, Nat.gcd_rec, e, ← Nat.gcd_rec, Nat.gcd_comm]
  change W ≤ 2*R.card
  by_contra! fail
  have strict : 2*R.card+1 ≤ W := fail
  have quotient : 2*W ≤ m/W := (Nat.le_div_iff_mul_le hWpos).mpr (by nlinarith)
  have base := Nat.div_mul_le_self m W
  have left := Nat.mul_le_mul_left (m/W+1) strict
  have right : (m/W+1)*(2*R.card) < m := by
    rw [Nat.mul_add, Nat.mul_one] at left
    rw [show (m/W+1)*W = (m/W)*W+W by ring] at left
    omega
  nlinarith

end A356756

namespace A356756
open Finset Filter

/-- Even the set surviving the bounded congruence tests has zero density. -/
theorem sieve_sparse (K : ℕ) : ∃ N : ℕ, ∀ n ≥ N, K*((range n).filter passes).card ≤ n := by
  obtain ⟨W,hW,ht⟩ := totient_sparse (4*K)
  let A := 2*W^2
  let R := (range W).filter fun a => W ≤ 2*row W a
  have hR : R.card ≤ 2*W.totient := row_count W hW
  refine ⟨W + 2*K*A,?_⟩
  intro n hn
  let large := ((range n).filter passes).filter fun m => A ≤ m
  have hit (m : ℕ) (hm : m ∈ large) : m ≤ n ∧ m%W ∈ R := by
    obtain ⟨hpass,hA⟩ := mem_filter.mp hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hpass
    have hwA : W ≤ A := by dsimp [A]; nlinarith [Nat.mul_le_mul_left W hW]
    exact ⟨(mem_range.mp hm).le,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW),
        hp W (mem_Icc.mpr ⟨hW,hwA.trans hA⟩) hA⟩⟩
  have b := (count_residues large R hit).trans (Nat.mul_le_mul_left (n/W+1) hR)
  have incl : (range n).filter passes ⊆ range A ∪ large := by
    intro m hm
    by_cases h : m<A
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,by omega⟩)
  have hc := (card_le_card incl).trans (card_union_le _ _)
  rw [card_range] at hc
  have bl : 2*K*large.card ≤ n+W := calc
    _ ≤ (2*K)*((n/W+1)*(2*W.totient)) := Nat.mul_le_mul_left _ b
    _ = ((4*K)*W.totient)*(n/W+1) := by ring
    _ ≤ W*(n/W+1) := Nat.mul_le_mul_right _ ht
    _ = (n/W)*W + W := by ring
    _ ≤ n+W := Nat.add_le_add_right (Nat.div_mul_le_self n W) W
  have bound := Nat.mul_le_mul_left (2*K) hc
  rw [Nat.mul_add] at bound
  simp only [Nat.mul_assoc] at bound bl hn
  omega

theorem sieve_density : Tendsto (fun n : ℕ => (((range n).filter passes).card : ℝ)/n)
    atTop (nhds 0) := tendsto_zero_of_sparse _ sieve_sparse

end A356756


namespace A356756
open Finset Filter OMA.S_oeis_a356756

/-- The proportion of exceptional parameters among the first n naturals tends to zero. -/
theorem parameter_density :
    Tendsto (fun n : ℕ => (((range n).filter fun m => 1 ≤ m ∧ m ≤ 2*primeCount m).card : ℝ)/n)
      atTop (nhds 0) := tendsto_zero_of_sparse _ sparse

end A356756

#print axioms A356756.block_bound
#print axioms A356756.parameter_density
#print axioms A356756.candidate_passes
#print axioms A356756.sieve_density
