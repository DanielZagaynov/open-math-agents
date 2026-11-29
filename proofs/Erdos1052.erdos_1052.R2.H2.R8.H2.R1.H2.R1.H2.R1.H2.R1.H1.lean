import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1

/-!
The eight-prime cancellation for the odd part 3^7 times 139^2 leaves the
abundance of the residual primes at least 1565001/1048577. Assign each
nonterminal prime a smaller residual divisor of its successor. No two primes
can use the same divisor, so the product along a path starting at p is at
most (p+1)/(p-1). At the terminals, all odd factors of the successors
together divide 3^4 times 139^2.

The two finite certificates omit 7 and 11 in turn. Each uses exact rational
upper bounds and a geometric bound for all remaining Mersenne primes.
Both contradict the required abundance. The certificate applies to every
binary exponent at least 20 in the normalized equation.

The eight-prime normalization is from the R8 work of jakubkrcmar and
collaborators. Titan-MP previously treated the height-four binary residue.
-/

namespace Core139

private def A (p : ℕ) : ℚ := ((p : ℚ)+1)/p

private def G (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

private theorem A_pos {p : ℕ} (hp : 2 ≤ p) : 0 < A p := by
  unfold A
  positivity

private theorem A_le_G {p : ℕ} (h : 2 ≤ p) : A p ≤ G p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  unfold A G
  apply div_le_div_of_nonneg_left <;> linarith

private theorem steps_down {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p+1) : r < p := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two hr2
  by_contra! hge
  have heq : r = p := by omega
  rw [heq] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)

private theorem G_step {p r : ℕ} (hr : 2 ≤ r) (hlt : r < p) (hd : r ∣ p+1) :
    G p ≤ G r / A r := by
  obtain ⟨k,hk⟩ := hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
    omega
  have hb : 2*r ≤ p+1 := by nlinarith
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℚ) < p := by exact_mod_cast hlt
  have hb' : 2*(r : ℚ) ≤ p+1 := by exact_mod_cast hb
  rw [le_div_iff₀ (A_pos hr)]
  unfold A G
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem path_cap
    (S L : Finset ℕ) (A F : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ S)
    (hA : ∀ p ∈ S, 0 < A p)
    (hAF : ∀ p ∈ S, A p ≤ F p)
    (hmem : ∀ p ∈ S \ L, f p ∈ S)
    (hinj : Set.InjOn f (↑(S \ L) : Set ℕ))
    (hstep : ∀ p ∈ S \ L, F p ≤ F (f p) / A (f p)) :
    (∏ p ∈ S, A p) ≤ ∏ p ∈ L, F p := by
  have hF (p : ℕ) (hp : p ∈ S) : 0 < F p := (hA p hp).trans_le (hAF p hp)
  have hD : ∀ p ∈ S \ L, 0 < F p :=
    fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hI : (S \ L).image f ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmem p hp
  have hratio (p : ℕ) (hp : p ∈ S) : 1 ≤ F p / A p := by
    apply (le_div_iff₀ (hA p hp)).2
    simpa using hAF p hp
  have hprod : (∏ p ∈ S \ L, F p) ≤ (∏ p ∈ S, F p) / ∏ p ∈ S, A p := calc
    (∏ p ∈ S \ L, F p) ≤ ∏ p ∈ S \ L, F (f p) / A (f p) :=
      Finset.prod_le_prod (fun p hp => (hD p hp).le) hstep
    _ = ∏ q ∈ (S \ L).image f, F q / A q :=
      (Finset.prod_image (f := fun p => F p / A p) hinj).symm
    _ ≤ ∏ p ∈ S, F p / A p :=
      Finset.prod_le_prod_of_subset_of_one_le hI
        (fun p hp => zero_le_one.trans (hratio p (hI hp))) (fun p hp _ => hratio p hp)
    _ = _ := Finset.prod_div_distrib ..
  have hcancel := (le_div_iff₀ (Finset.prod_pos hA)).mp hprod
  rw [← Finset.prod_sdiff hL (f := F)] at hcancel
  exact le_of_mul_le_mul_left hcancel (Finset.prod_pos hD)

private theorem unique_supplier {S : Finset ℕ} {a D p r t : ℕ}
    (hD : 0 < D) (hS : ∀ s ∈ S, s.Prime ∧ 3 < s ∧ ¬s∣D)
    (H : (∏ s ∈ S,(s+1)) ∣ 2^a*D*(∏ s ∈ S,s))
    (ht : t∈S) (hp : p∈S) (hr : r∈S) (hdp : t∣p+1) (hdr : t∣r+1) : p=r := by
  have hS0 : ∀ s∈S, s ≠ 0 := fun s hs => (hS s hs).1.ne_zero
  have hprod0 := Finset.prod_ne_zero_iff.mpr hS0
  have ht' := hS t ht
  have hn2 : t ≠ 2 := by have := ht'.2.1; omega
  have hz := Nat.factorization_eq_zero_of_not_dvd ht'.2.2
  have hprod : (∏ s∈S,s).factorization t = 1 := by
    rw [Nat.factorization_prod_apply hS0]
    calc
      ∑ s∈S, s.factorization t = ∑ s∈S, if t=s then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [(hS s hs).1,Finsupp.single_apply,eq_comm]
      _ = 1 := by simp [ht]
  have hsucc : ∀ s∈S,s+1 ≠ 0 := fun s _ => Nat.succ_ne_zero s
  have hval := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hsucc)
    (by positivity)).mpr H t
  rw [Nat.factorization_prod_apply hsucc,Nat.factorization_mul (by positivity) hprod0,
    Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_apply,if_neg (Ne.symm hn2),hz,hprod] at hval
  have h₁ := ht'.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) hdp
  have h₂ := ht'.1.factorization_pos_of_dvd (Nat.succ_ne_zero r) hdr
  change 0 < (p + 1).factorization t at h₁
  change 0 < (r + 1).factorization t at h₂
  by_contra hne
  have hsub : ({p,r} : Finset ℕ) ⊆ S := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact hp
    · exact hr
  have hle := Finset.sum_le_sum_of_subset (f := fun s : ℕ => (s+1).factorization t) hsub
  simp [hne] at hle
  omega

private theorem smooth_resources {B E : Finset ℕ} {a D : ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 3 < p ∧ ¬p ∣ D)
    (H : (∏ p ∈ B, (p+1)) ∣ 2^a * D * ∏ p ∈ B, p)
    (hE : E ⊆ B) (none : ∀ p ∈ E, ∀ q ∈ B, ¬q ∣ p+1) :
    (∏ p ∈ E, ordCompl[2] (p+1)) ∣ D := by
  let v := ∏ p ∈ E, ordCompl[2] (p+1)
  have hdiv : v ∣ 2^a * D * ∏ p ∈ B, p := by
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (p+1) 2)).trans
      ((Finset.prod_dvd_prod_of_subset E B (fun p : ℕ => p+1) hE).trans H)
  have htwo : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p _ => (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero p)).symm
  have hsimple : v.Coprime (∏ q ∈ B, q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p hp => ((hB q hq).1.coprime_iff_not_dvd.mpr
      (fun hd => none p hp q hq (hd.trans (Nat.ordCompl_dvd (p+1) 2)))).symm
  exact (htwo.pow_right a).dvd_of_dvd_mul_left (hsimple.dvd_of_dvd_mul_right hdiv)

theorem forest_leaves {B : Finset ℕ} {D a : ℕ} (hD : 0 < D)
    (hB : ∀ p ∈ B, p.Prime ∧ 3 < p ∧ ¬p ∣ D)
    (H : (∏ p ∈ B, (p+1)) ∣ 2^a * D * ∏ p ∈ B, p) :
    ∃ E : Finset ℕ, E ⊆ B ∧ (∏ p ∈ E, ordCompl[2] (p+1)) ∣ D ∧
      (∏ p ∈ B, (((p:ℚ)+1)/p)) ≤ ∏ p ∈ E, (((p:ℚ)+1)/(p-1)) := by
  classical
  let L := B.filter (fun p => ∀ t∈B, ¬t∣p+1)
  have hL : L ⊆ B := Finset.filter_subset _ _
  refine ⟨L, hL, smooth_resources hB H hL (fun _ hp => (Finset.mem_filter.mp hp).2), ?_⟩
  have hex (p : ℕ) (hp : p ∈ B \ L) : ∃ t∈B,t∣p+1 := by
    obtain ⟨hp',h⟩ := Finset.mem_sdiff.mp hp
    by_contra! hh
    exact h (Finset.mem_filter.mpr ⟨hp',hh⟩)
  let f (p : ℕ) := if hp : p ∈ B \ L then (hex p hp).choose else 0
  have hf (p : ℕ) (hp : p ∈ B \ L) : f p ∈ B ∧ f p ∣ p+1 := by
    simpa only [f, dif_pos hp] using (hex p hp).choose_spec
  change (∏ p ∈ B, A p) ≤ ∏ p ∈ L, G p
  apply path_cap B L A G f hL (fun p hp => A_pos ((hB p hp).1.two_le))
    (fun p hp => A_le_G ((hB p hp).1.two_le)) (fun p hp => (hf p hp).1)
  · intro p hp r hr heq
    obtain ⟨ht,hd⟩ := hf p hp
    exact unique_supplier hD hB H ht (Finset.mem_sdiff.mp hp).1
      (Finset.mem_sdiff.mp hr).1 hd (heq ▸ (hf r hr).2)
  · intro p hp
    obtain ⟨ht,hd⟩ := hf p hp
    have hpp := hB p (Finset.mem_sdiff.mp hp).1
    have htp := hB (f p) ht
    exact G_step htp.1.two_le
      (steps_down hpp.1 (by have := hpp.2.1; omega) htp.1 (by have := htp.2.1; omega) hd) hd

theorem least_resource {B : Finset ℕ} {D a q : ℕ}
    (hB : ∀ p ∈ B, p.Prime ∧ 3 < p ∧ ¬p ∣ D)
    (H : (∏ p ∈ B, (p+1)) ∣ 2^a * D * ∏ p ∈ B, p)
    (hq : q ∈ B) (least : ∀ s ∈ B, q ≤ s) : ordCompl[2] (q+1) ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ B := Finset.singleton_subset_iff.mpr hq
  have hno (p : ℕ) (hp : p ∈ ({q} : Finset ℕ)) (s : ℕ) (hs : s ∈ B) : ¬s ∣ p+1 := by
    have heq := Finset.mem_singleton.mp hp
    subst p
    have h1 := hB q hq
    have h2 := hB s hs
    intro hd
    exact (not_lt_of_ge (least s hs)) (steps_down h1.1 (by have := h1.2.1; omega)
      h2.1 (by have := h2.2.1; omega) hd)
  simpa only [Finset.prod_singleton] using smooth_resources hB H hs hno

end Core139



namespace Core139

private def mersG (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

private theorem mersG_pos {p : ℕ} (hp : 3 ≤ p) : 0 < mersG p := by
  have h : (3 : ℚ) ≤ p := by exact_mod_cast hp
  unfold mersG
  exact div_pos (by positivity) (by linarith)


private def tailFactor (j : ℕ) : ℚ :=
  let d := 1048576 * (2 : ℚ)^j
  d / (d - 2)

private theorem tail_range (k : ℕ) :
    (∏ j ∈ Finset.range k, tailFactor j) ≤
      (262144/262143) * ((1048576 * (2 : ℚ)^k - 4) / (1048576 * 2^k)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hd : 0 < 1048576 * (2 : ℚ)^k - 2 := by linarith
    rw [Finset.prod_range_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ tailFactor k by
      unfold tailFactor
      exact div_nonneg (by positivity) hd.le)).trans
    unfold tailFactor
    dsimp only
    field_simp
    nlinarith

private theorem tail_cap (T : Finset ℕ)
    (hT : ∀ p ∈ T, ∃ j, p+1 = 2^(j+20)) : (∏ p ∈ T, mersG p) ≤ 262144/262143 := by
  classical
  let idx (p : ℕ) := if hp : p ∈ T then (hT p hp).choose else 0
  have hidx (p) (hp : p ∈ T) : p+1 = 2^(idx p+20) := by
    simpa [idx, hp] using (hT p hp).choose_spec
  have hf (p) (hp : p ∈ T) : mersG p ≤ tailFactor (idx p) := by
    have h : (p : ℚ)+1 = 1048576 * (2 : ℚ)^(idx p) := by
      have hh : p+1 = 2^(idx p) * 2^20 := by rw [← pow_add]; exact hidx p hp
      exact_mod_cast (by simpa [mul_comm] using hh : p+1 = 1048576 * 2^(idx p))
    unfold mersG tailFactor
    dsimp only
    rw [← h]
    ring_nf
    exact le_rfl
  have htpos (i : ℕ) : 1 ≤ tailFactor i := by
    have h : (1 : ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)
    unfold tailFactor
    apply (le_div_iff₀ (by linarith)).2
    linarith
  let k := T.sup idx + 1
  have hsub : T.image idx ⊆ Finset.range k := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  calc
    (∏ p ∈ T, mersG p) ≤ ∏ p ∈ T, tailFactor (idx p) := by
      apply Finset.prod_le_prod _ hf
      intro p hp
      have he := hidx p hp
      have hh : 1048576 ≤ 2^(idx p+20) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ idx p+20 by omega))
      exact (mersG_pos (by omega)).le
    _ = ∏ j ∈ T.image idx, tailFactor j := by
      symm
      apply Finset.prod_image
      intro p hp q hq he
      have h1 := hidx p hp
      have h2 := hidx q hq
      rw [he] at h1
      omega
    _ ≤ ∏ j ∈ Finset.range k, tailFactor j := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun j _ => zero_le_one.trans (htpos j)) (fun j _ _ => htpos j)
    _ ≤ _ := (tail_range k).trans (by
      have h : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have h' : (1048576 * (2 : ℚ)^k - 4) / (1048576 * 2^k) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
      linarith)


/-- The Mersenne primes exceeding 3 at exponents below 20. -/
def smallMersenne : Finset ℕ := {7, 31, 127, 8191, 131071, 524287}

private theorem small_class : ∀ i : Fin 20, (2 ^ i.val - 1 : ℕ) ≤ 3 ∨
    (2 ^ i.val - 1 : ℕ) ∈ smallMersenne ∨ ¬ Nat.Prime (2 ^ i.val - 1) := by
  intro i
  fin_cases i <;> first
    | exact Or.inl (by decide +kernel)
    | exact Or.inr (Or.inl (by decide +kernel))
    | exact Or.inr (Or.inr (by norm_num))

/-- A finite product of Mersenne path weights, retaining exactly the small
primes above the threshold. The geometric bound accounts for all exponents from 20 on. -/
theorem mersenne_tail {L : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ L ≤ p ∧ ∃ j : ℕ, p + 1 = 2 ^ j) :
    (∏ p ∈ S, ((p : ℚ) + 1) / (p - 1)) ≤
      (∏ p ∈ smallMersenne.filter (L ≤ ·), ((p : ℚ) + 1) / (p - 1)) *
        (1 + 1 / (2 : ℚ) ^ 17) := by
  classical
  change (∏ p ∈ S, mersG p) ≤ (∏ p ∈ smallMersenne.filter (L ≤ ·), mersG p) * _
  let small (p : ℕ) : Prop := p ∈ smallMersenne
  rw [← Finset.prod_filter_mul_prod_filter_not S small mersG]
  have nonneg (p : ℕ) (hp : p ∈ smallMersenne) : 1 ≤ mersG p := by
    have h : 3 < p := by
      simp only [smallMersenne, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq : (3 : ℚ) < p := by exact_mod_cast h
    unfold mersG
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have hs : S.filter small ⊆ smallMersenne.filter (L ≤ ·) := by
    intro p hp
    have h := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h.2, (hprime p h.1).2.2.1⟩
  have hsmall : (∏ p ∈ S.filter small, mersG p) ≤
      ∏ p ∈ smallMersenne.filter (L ≤ ·), mersG p :=
    Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p hp => zero_le_one.trans (nonneg p (Finset.mem_filter.mp hp).2))
      (fun p hp _ => nonneg p (Finset.mem_filter.mp hp).1)
  have ht := tail_cap (S.filter (fun p => ¬ small p)) (by
    intro p hp
    obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr, h3, _, j, hj⟩ := hprime p hpS
    have h20 : 20 ≤ j := by
      by_contra! hlt
      have eqp : 2 ^ j - 1 = p := by omega
      have z := small_class ⟨j,hlt⟩
      change 2 ^ j - 1 ≤ 3 ∨ 2 ^ j - 1 ∈ smallMersenne ∨ ¬ Nat.Prime (2 ^ j - 1) at z
      rw [eqp] at z
      rcases z with z | z | z
      · omega
      · exact hpL z
      · exact z pr
    exact ⟨j - 20, by simpa [Nat.sub_add_cancel h20] using hj⟩)
  exact mul_le_mul hsmall (ht.trans (by norm_num))
    (Finset.prod_nonneg fun p hp => (mersG_pos (by
      have := (hprime p (Finset.mem_filter.mp hp).1).2.1
      omega)).le)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (nonneg p (Finset.mem_filter.mp hp).1))

end Core139



namespace Core139

def potential (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
def ratio (p : ℕ) : ℚ := ((p : ℚ)+1)/p
def oddShift (p : ℕ) := ordCompl[2] (p+1)
def charge (cut : ℕ) (slots : List ℕ) : ℚ :=
  (slots.map (fun q => potential (max cut (2*q-1)))).prod

private theorem cost_mono {x y : ℕ} (h : 2 ≤ x) (hxy : x ≤ y) : potential y ≤ potential x := by
  have hx : (2:ℚ) ≤ x := by exact_mod_cast h
  have hy : (x:ℚ) ≤ y := by exact_mod_cast hxy
  unfold potential
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

private theorem cost_one {x : ℕ} (h : 2 ≤ x) : 1 ≤ potential x := by
  have hx : (2:ℚ) ≤ x := by exact_mod_cast h
  unfold potential
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem charge_one {cut : ℕ} (hc : 2 ≤ cut) (slots : List ℕ) : 1 ≤ charge cut slots := by
  induction slots with
  | nil => simp [charge]
  | cons q L ih =>
    change 1 ≤ potential (max cut (2*q-1)) * charge cut L
    exact one_le_mul_of_one_le_of_one_le (cost_one (hc.trans (le_max_left _ _))) ih

private theorem prime_slot {q : ℕ} (hq : q.Prime) {L : List ℕ}
    (hL : ∀ v ∈ L, v.Prime) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => simp only [List.prod_nil, Nat.dvd_one] at hd; exact (hq.ne_one hd).elim
  | cons v L ih =>
    rcases hq.dvd_mul.mp hd with dv|dv
    · have he := (Nat.prime_dvd_prime_iff_eq hq (hL v (by simp))).mp dv
      simp [he]
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) dv)

/-- Each non-Mersenne leaf uses at least one slot from the available odd factors.
The first possible use of the prime q has size at least both cut and 2q-1. -/
theorem smooth_charge {cut : ℕ} (hc : 2 ≤ cut) (E : Finset ℕ) (slots : List ℕ)
    (hL : ∀ q ∈ slots, q.Prime ∧ 3 ≤ q)
    (hE : ∀ p ∈ E, p.Prime ∧ 3 < p ∧ cut ≤ p ∧ oddShift p ≠ 1)
    (H : (∏ p ∈ E, oddShift p) ∣ slots.prod) : (∏ p ∈ E, potential p) ≤ charge cut slots := by
  classical
  induction E using Finset.induction_on generalizing slots with
  | empty => simpa using charge_one hc slots
  | @insert p E hp ih =>
    obtain ⟨pp,hp3,lower,hnot⟩ := hE p (by simp)
    rw [Finset.prod_insert hp] at H ⊢
    let q := (oddShift p).minFac
    have prime : q.Prime := Nat.minFac_prime hnot
    have dodd : q ∣ oddShift p := Nat.minFac_dvd _
    have dvd : q ∣ slots.prod := (dvd_mul_of_dvd_left dodd _).trans H
    have qm := prime_slot prime (fun x hx => (hL x hx).1) dvd
    have perm := List.perm_cons_erase qm
    have peq : q * (slots.erase q).prod = slots.prod := perm.prod_eq.symm
    have cutq : 2*q-1 ≤ p := by
      have dq : q ∣ p+1 := dodd.trans (Nat.ordCompl_dvd _ _)
      have d2 : 2 ∣ p+1 := by obtain ⟨i,h⟩ := pp.odd_of_ne_two (by omega); exact ⟨i+1,by omega⟩
      have hcq : Nat.Coprime 2 q :=
        (Nat.coprime_primes Nat.prime_two prime).mpr (by have := (hL q qm).2; omega)
      have two := Nat.le_of_dvd (show 0<p+1 by omega) (hcq.mul_dvd_of_dvd_of_dvd d2 dq)
      omega
    obtain ⟨u,hu⟩ := dodd
    have rest : (∏ v ∈ E, oddShift v) ∣ (slots.erase q).prod := by
      rw [← peq, hu, Nat.mul_assoc] at H
      exact (dvd_mul_left _ _).trans (Nat.dvd_of_mul_dvd_mul_left prime.pos H)
    have tail := ih (slots.erase q) (fun x hx => hL x (List.mem_of_mem_erase hx))
      (fun x hx => hE x (Finset.mem_insert_of_mem hx)) rest
    have hcharge : potential (max cut (2*q-1)) * charge cut (slots.erase q) = charge cut slots :=
      (perm.map (fun v => potential (max cut (2*v-1)))).prod_eq.symm
    rw [← hcharge]
    apply mul_le_mul (cost_mono (hc.trans (le_max_left _ _)) (max_le lower cutq)) tail
      (Finset.prod_nonneg (fun v hv => (cost_one (by have := (hE v (Finset.mem_insert_of_mem hv)).2.1; omega)).trans' (by norm_num)))
      ((cost_one (hc.trans (le_max_left _ _))).trans' (by norm_num))

end Core139

namespace Core139

def feasible (F : Finset ℕ) (slots : List ℕ) (cut : ℕ) (need : ℚ) : Prop :=
  ∃ (a : ℕ) (B : Finset ℕ), (∀ p ∈ B, p.Prime ∧ 3 < p ∧ cut ≤ p ∧ p ∉ F ∧ ¬p ∣ slots.prod) ∧
    (∏ p ∈ B, (p+1)) ∣ 2^a * slots.prod * ∏ p ∈ B,p ∧ need ≤ ∏ p ∈ B, ratio p

def mersenneCost (cut : ℕ) : ℚ :=
  ((∏ p ∈ smallMersenne.filter (cut ≤ ·), potential p) * (1 + 1 / (2 : ℚ)^17))

theorem close_cost {F : Finset ℕ} {slots : List ℕ} {cut : ℕ} {need : ℚ}
    (hc : 2 ≤ cut) (hs : ∀ q ∈ slots, q.Prime ∧ 3 ≤ q)
    (bad : mersenneCost cut * charge cut slots < need) : ¬feasible F slots cut need := by
  classical
  rintro ⟨a,B,pp,H,hneed⟩
  have pr (p : ℕ) (hp : p ∈ B) : p.Prime ∧ 3 < p ∧ ¬p ∣ slots.prod :=
    ⟨(pp p hp).1,(pp p hp).2.1,(pp p hp).2.2.2.2⟩
  have pos : 0 < slots.prod := List.prod_pos (fun q hq => (hs q hq).1.pos)
  obtain ⟨E,sub,resources,hcap⟩ := forest_leaves pos pr H
  let M := E.filter (fun p => oddShift p = 1)
  have msub : M ⊆ E := Finset.filter_subset _ _
  have norm : ∀ p ∈ M, p.Prime ∧ 3 < p ∧ cut ≤ p ∧ ∃ j : ℕ, p+1=2^j := by
    intro p hp
    have hpB := pp _ (sub (msub hp))
    refine ⟨hpB.1,hpB.2.1,hpB.2.2.1,(p+1).factorization 2,?_⟩
    have hv : ordCompl[2] (p+1) = 1 := (Finset.mem_filter.mp hp).2
    have h := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    rw [hv, mul_one] at h
    exact h.symm
  have mb : (∏ p ∈ M, potential p) ≤ mersenneCost cut := mersenne_tail M norm
  have rest : (∏ p ∈ E \ M, oddShift p) ∣ slots.prod := by
    change (∏ p ∈ E, oddShift p) ∣ slots.prod at resources
    exact ((dvd_mul_right _ _).trans ((Finset.prod_sdiff msub (f := oddShift)) ▸ resources))
  have cb := smooth_charge hc (E \ M) slots hs (fun p hp => by
    obtain ⟨he,hm⟩ := Finset.mem_sdiff.mp hp
    have actual := pp p (sub he)
    exact ⟨actual.1,actual.2.1,actual.2.2.1,fun e => hm (Finset.mem_filter.mpr ⟨he,e⟩)⟩) rest
  have ge : (∏ p ∈ E,potential p) ≤ mersenneCost cut * charge cut slots := by
    rw [← Finset.prod_sdiff msub (f := potential), mul_comm]
    have posM : 0 ≤ ∏ p ∈ M, potential p := Finset.prod_nonneg fun p hp =>
      le_trans (by norm_num : (0:ℚ) ≤ 1) (cost_one (by have := (norm p hp).2.1; omega))
    refine mul_le_mul mb cb ?_ (posM.trans mb)
    exact Finset.prod_nonneg fun p hp => le_trans (by norm_num : (0:ℚ) ≤ 1)
      (cost_one (by have := (pp p (sub (Finset.mem_sdiff.mp hp).1)).2.1; omega))
  exact (not_lt_of_ge (hneed.trans (hcap.trans ge))) bad

theorem advance {F : Finset ℕ} {slots : List ℕ} {cut front : ℕ} {need : ℚ}
    (gap : ∀ q : Fin front, cut ≤ q.val →
      q.val ∈ F ∨ ¬q.val.Prime ∨ ¬ oddShift q.val ∣ slots.prod)
    (atFront : ¬feasible F slots front need) : ¬feasible F slots cut need := by
  classical
  rintro ⟨a,B,pp,H,hneed⟩
  apply atFront
  refine ⟨a,B,?_,H,hneed⟩
  intro p hp
  have full := pp p hp
  refine ⟨full.1,full.2.1,?_,full.2.2.2⟩
  let m := B.min' ⟨p,hp⟩
  have hm : m ∈ B := B.min'_mem _
  have small (t : ℕ) (ht : t ∈ B) : m ≤ t := B.min'_le t ht
  have lower : front ≤ m := by
    by_contra! short
    have info := pp m hm
    have hd := least_resource (fun q hq => ⟨(pp q hq).1,(pp q hq).2.1,(pp q hq).2.2.2.2⟩) H hm small
    rcases gap ⟨m,short⟩ info.2.2.1 with h|h|h
    · exact info.2.2.2.1 h
    · exact h info.1
    · exact h hd
  exact lower.trans (small _ hp)

theorem branch {F : Finset ℕ} {slots next : List ℕ} {p : ℕ} {need : ℚ}
    (pgt : 3 < p)
    (spos : 0 < oddShift p)
    (divide : oddShift p * next.prod = slots.prod * p)
    (no : ¬feasible F slots (p+1) need)
    (yes : ¬feasible F next (p+1) (need/ratio p)) : ¬feasible F slots p need := by
  classical
  rintro ⟨a,B,pr,H,hneed⟩
  by_cases mem : p ∈ B
  · apply yes
    let C := B.erase p
    have hb0 := Finset.mul_prod_erase B (fun x : ℕ => x+1) mem
    have hb1 := Finset.mul_prod_erase B (fun x : ℕ => x) mem
    have hb2 := Finset.mul_prod_erase B ratio mem
    have part : (oddShift p) ∣ p+1 := Nat.ordCompl_dvd _ _
    have factor : (oddShift p)*(∏ q ∈ C, (q+1)) ∣ 2^a*slots.prod*(∏ q ∈ B,q) := by
      apply dvd_trans _ H
      rw [← hb0]
      exact mul_dvd_mul_right part _
    have ht : 2^a * slots.prod * (∏ q ∈ B,q) = oddShift p*(2^a * next.prod * ∏ q ∈ C,q) := by
      calc
        _ = (slots.prod*p) * (2^a * ∏ q ∈ C,q) := by rw [←hb1]; ring
        _ = _ := by rw [←divide]; ring
    rw [ht] at factor
    refine ⟨a,C,?_,Nat.dvd_of_mul_dvd_mul_left spos factor,?_⟩
    · intro q hq
      obtain ⟨neq, qb⟩ := Finset.mem_erase.mp hq
      obtain ⟨prime,big,least,out,forbid⟩ := pr q qb
      refine ⟨prime,big,by omega,out,?_⟩
      intro hd
      have dd := hd.trans (dvd_mul_left next.prod (oddShift p))
      rw [divide] at dd
      rcases prime.dvd_mul.mp dd with bad|bad
      · exact forbid bad
      · exact neq ((Nat.prime_dvd_prime_iff_eq prime (pr p mem).1).mp bad)
    · have pos : 0 < ratio p := by unfold ratio; positivity
      apply (div_le_iff₀ pos).mpr
      rw [mul_comm]
      exact hb2.symm ▸ hneed
  · exact no ⟨a,B,(fun q hq => by
      obtain ⟨prime,big,least,out,forbid⟩ := pr q hq
      have ne : p ≠ q := by intro e; exact mem (e ▸ hq)
      exact ⟨prime,big,by omega,out,forbid⟩),H,hneed⟩

end Core139

namespace Core139


private theorem shift_dvd_scaled {q d : ℕ} (hq : q < 1024)
    (h : oddShift q ∣ d) : q+1 ∣ 1024*d := by
  have hproj := Nat.ordProj_dvd (q+1) 2
  have hp : 2^(q+1).factorization 2 ≤ q+1 := Nat.le_of_dvd (Nat.succ_pos q) hproj
  have hx : (q+1).factorization 2 ≤ 10 := by
    by_contra! hx
    have hlarge : 2^11 ≤ 2^(q+1).factorization 2 := Nat.pow_le_pow_right (by decide) hx
    omega
  have hpow : 2^(q+1).factorization 2 ∣ 2^10 := pow_dvd_pow 2 hx
  have hprod := Nat.mul_dvd_mul hpow h
  rw [← Nat.ordProj_mul_ordCompl_eq_self (q+1) 2]
  exact hprod

private theorem advance_interval {F : Finset ℕ} {slots : List ℕ} {cut front : ℕ} {need : ℚ}
    (bound : front ≤ 1024)
    (gap : (List.range' cut (front-cut)).all (fun q =>
        decide (¬(q+1 ∣ 1024 * slots.prod) ∨ q ∈ F ∨ ¬ q.Prime)) = true)
    (atFront : ¬feasible F slots front need) : ¬feasible F slots cut need := by
  apply advance (front := front) _ atFront
  intro q lo
  have hlt := q.isLt
  have hit : q.val ∈ List.range' cut (front-cut) := by
    apply List.mem_range'.2
    exact ⟨q.val-cut, by omega, by omega⟩
  have checked := of_decide_eq_true (List.all_eq_true.mp gap q.val hit)
  rcases checked with no | contained | composite
  · right; right
    intro divides
    exact no (shift_dvd_scaled (by omega) divides)
  · exact Or.inl contained
  · exact Or.inr (Or.inl composite)

private theorem no_slots : ∀ q ∈ ([] : List ℕ), q.Prime ∧ 3 ≤ q := by simp

private theorem add_slot {p : ℕ} {S : List ℕ} (hp : p.Prime ∧ 3 ≤ p)
    (hs : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) : ∀ q ∈ p :: S, q.Prime ∧ 3 ≤ q := by
  intro q h
  rcases List.mem_cons.mp h with h | h
  · exact h ▸ hp
  · exact hs q h

private theorem prime_slot_3 : Nat.Prime 3 ∧ 3 ≤ 3 := by decide +kernel

private theorem prime_slot_7 : Nat.Prime 7 ∧ 3 ≤ 7 := by decide +kernel

private theorem prime_slot_11 : Nat.Prime 11 ∧ 3 ≤ 11 := by decide +kernel

private theorem prime_slot_13 : Nat.Prime 13 ∧ 3 ≤ 13 := by decide +kernel

private theorem prime_slot_17 : Nat.Prime 17 ∧ 3 ≤ 17 := by decide +kernel

private theorem prime_slot_31 : Nat.Prime 31 ∧ 3 ≤ 31 := by decide +kernel

private theorem prime_slot_41 : Nat.Prime 41 ∧ 3 ≤ 41 := by decide +kernel

private theorem prime_slot_47 : Nat.Prime 47 ∧ 3 ≤ 47 := by decide +kernel

private theorem prime_slot_53 : Nat.Prime 53 ∧ 3 ≤ 53 := by decide +kernel

private theorem prime_slot_61 : Nat.Prime 61 ∧ 3 ≤ 61 := by decide +kernel

private theorem prime_slot_67 : Nat.Prime 67 ∧ 3 ≤ 67 := by decide +kernel

private theorem prime_slot_71 : Nat.Prime 71 ∧ 3 ≤ 71 := by decide +kernel

private theorem prime_slot_83 : Nat.Prime 83 ∧ 3 ≤ 83 := by decide +kernel

private theorem prime_slot_101 : Nat.Prime 101 ∧ 3 ≤ 101 := by decide +kernel

private theorem prime_slot_103 : Nat.Prime 103 ∧ 3 ≤ 103 := by decide +kernel

private theorem prime_slot_107 : Nat.Prime 107 ∧ 3 ≤ 107 := by decide +kernel

private theorem prime_slot_127 : Nat.Prime 127 ∧ 3 ≤ 127 := by decide +kernel

private theorem prime_slot_139 : Nat.Prime 139 ∧ 3 ≤ 139 := by decide +kernel

private theorem prime_slot_191 : Nat.Prime 191 ∧ 3 ≤ 191 := by decide +kernel

private theorem prime_slot_233 : Nat.Prime 233 ∧ 3 ≤ 233 := by decide +kernel

private theorem prime_slot_271 : Nat.Prime 271 ∧ 3 ≤ 271 := by decide +kernel

private theorem prime_slot_277 : Nat.Prime 277 ∧ 3 ≤ 277 := by decide +kernel

private theorem prime_slot_281 : Nat.Prime 281 ∧ 3 ≤ 281 := by decide +kernel

private theorem prime_slot_283 : Nat.Prime 283 ∧ 3 ≤ 283 := by decide +kernel

private theorem prime_slot_311 : Nat.Prime 311 ∧ 3 ≤ 311 := by decide +kernel

private theorem prime_slot_383 : Nat.Prime 383 ∧ 3 ≤ 383 := by decide +kernel

private theorem prime_slot_401 : Nat.Prime 401 ∧ 3 ≤ 401 := by decide +kernel

private theorem prime_slot_487 : Nat.Prime 487 ∧ 3 ≤ 487 := by decide +kernel

private def forbid7 : Finset ℕ := {2,3,5,7,19,23,137,139,151,547,4831,9661}

set_option maxRecDepth 8192 in
private theorem forbid7_node2 : ¬feasible forbid7 [3,3,3,3,139,139] 18 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 27) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node3 : ¬feasible forbid7 [3,3,17,139,139] 18 (173889/123362 : ℚ) := by
  apply advance_interval (front := 22) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node4 : ¬feasible forbid7 [3,3,3,3,139,139] 12 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid7_node2
  · rw [show (1565001/1048577 : ℚ) / ratio 17 = (173889/123362 : ℚ) by decide +kernel]
    exact forbid7_node3

set_option maxRecDepth 8192 in
private theorem forbid7_node5 : ¬feasible forbid7 [3,3,3,11,139,139] 32 (5738337/4194308 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_11 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node6 : ¬feasible forbid7 [3,3,3,11,31,139,139] 32 (177888447/134217856 : ℚ) := by
  apply advance_interval (front := 37) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_11 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node7 : ¬feasible forbid7 [3,3,3,11,139,139] 18 (5738337/4194308 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,11,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid7_node5
  · rw [show (5738337/4194308 : ℚ) / ratio 31 = (177888447/134217856 : ℚ) by decide +kernel]
    exact forbid7_node6

set_option maxRecDepth 8192 in
private theorem forbid7_node8 : ¬feasible forbid7 [3,11,17,139,139] 32 (637593/493448 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_11 (add_slot prime_slot_17 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node9 : ¬feasible forbid7 [3,11,17,31,139,139] 32 (19765383/15790336 : ℚ) := by
  apply advance_interval (front := 38) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_11 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid7_node10 : ¬feasible forbid7 [3,11,17,139,139] 18 (637593/493448 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,11,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid7_node8
  · rw [show (637593/493448 : ℚ) / ratio 31 = (19765383/15790336 : ℚ) by decide +kernel]
    exact forbid7_node9

set_option maxRecDepth 8192 in
private theorem forbid7_node11 : ¬feasible forbid7 [3,3,3,11,139,139] 12 (5738337/4194308 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,11,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid7_node7
  · rw [show (5738337/4194308 : ℚ) / ratio 17 = (637593/493448 : ℚ) by decide +kernel]
    exact forbid7_node10

set_option maxRecDepth 8192 in
private theorem forbid7_node12 : ¬feasible forbid7 [3,3,3,3,139,139] 4 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 11) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,11,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid7_node4
  · rw [show (1565001/1048577 : ℚ) / ratio 11 = (5738337/4194308 : ℚ) by decide +kernel]
    exact forbid7_node11

private def forbid11 : Finset ℕ := {2,3,5,11,19,23,137,139,151,547,4831,9661}

set_option maxRecDepth 8192 in
private theorem forbid11_node14 : ¬feasible forbid11 [3,3,3,3,139,139] 18 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 27) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node15 : ¬feasible forbid11 [3,3,17,139,139] 18 (173889/123362 : ℚ) := by
  apply advance_interval (front := 22) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node16 : ¬feasible forbid11 [3,3,3,3,139,139] 8 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node14
  · rw [show (1565001/1048577 : ℚ) / ratio 17 = (173889/123362 : ℚ) by decide +kernel]
    exact forbid11_node15

set_option maxRecDepth 8192 in
private theorem forbid11_node17 : ¬feasible forbid11 [3,3,3,3,7,139,139] 42 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node18 : ¬feasible forbid11 [3,3,3,41,139,139] 42 (21388347/16777232 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_41 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node19 : ¬feasible forbid11 [3,3,3,3,7,139,139] 32 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node17
  · rw [show (10955007/8388616 : ℚ) / ratio 41 = (21388347/16777232 : ℚ) by decide +kernel]
    exact forbid11_node18

set_option maxRecDepth 8192 in
private theorem forbid11_node20 : ¬feasible forbid11 [3,3,3,3,7,31,139,139] 54 (339605217/268435712 : ℚ) := by
  apply advance_interval (front := 59) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node21 : ¬feasible forbid11 [3,7,31,53,139,139] 54 (666632463/536871424 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node22 : ¬feasible forbid11 [3,3,3,3,7,31,139,139] 48 (339605217/268435712 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node20
  · rw [show (339605217/268435712 : ℚ) / ratio 53 = (666632463/536871424 : ℚ) by decide +kernel]
    exact forbid11_node21

set_option maxRecDepth 8192 in
private theorem forbid11_node23 : ¬feasible forbid11 [3,3,3,7,31,47,139,139] 62 (5320481733/4294971392 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node24 : ¬feasible forbid11 [3,3,3,7,47,61,139,139] 62 (10469335023/8589942784 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node25 : ¬feasible forbid11 [3,3,3,7,31,47,139,139] 54 (5320481733/4294971392 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,7,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node23
  · rw [show (5320481733/4294971392 : ℚ) / ratio 61 = (10469335023/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node24

set_option maxRecDepth 8192 in
private theorem forbid11_node26 : ¬feasible forbid11 [7,31,47,53,139,139] 54 (10443908587/8589942784 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node27 : ¬feasible forbid11 [3,3,3,7,31,47,139,139] 48 (5320481733/4294971392 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [7,31,47,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node25
  · rw [show (5320481733/4294971392 : ℚ) / ratio 53 = (10443908587/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node26

set_option maxRecDepth 8192 in
private theorem forbid11_node28 : ¬feasible forbid11 [3,3,3,3,7,31,139,139] 42 (339605217/268435712 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,7,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node22
  · rw [show (339605217/268435712 : ℚ) / ratio 47 = (5320481733/4294971392 : ℚ) by decide +kernel]
    exact forbid11_node27

set_option maxRecDepth 8192 in
private theorem forbid11_node29 : ¬feasible forbid11 [3,3,3,31,41,139,139] 48 (663038757/536871424 : ℚ) := by
  apply advance_interval (front := 49) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_41 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node30 : ¬feasible forbid11 [3,3,31,41,47,139,139] 48 (10387607193/8589942784 : ℚ) := by
  apply advance_interval (front := 50) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_41 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node31 : ¬feasible forbid11 [3,3,3,31,41,139,139] 42 (663038757/536871424 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,3,31,41,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node29
  · rw [show (663038757/536871424 : ℚ) / ratio 47 = (10387607193/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node30

set_option maxRecDepth 8192 in
private theorem forbid11_node32 : ¬feasible forbid11 [3,3,3,3,7,31,139,139] 32 (339605217/268435712 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node28
  · rw [show (339605217/268435712 : ℚ) / ratio 41 = (663038757/536871424 : ℚ) by decide +kernel]
    exact forbid11_node31

set_option maxRecDepth 8192 in
private theorem forbid11_node33 : ¬feasible forbid11 [3,3,3,3,7,139,139] 18 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,3,7,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node19
  · rw [show (10955007/8388616 : ℚ) / ratio 31 = (339605217/268435712 : ℚ) by decide +kernel]
    exact forbid11_node32

set_option maxRecDepth 8192 in
private theorem forbid11_node34 : ¬feasible forbid11 [3,3,7,17,139,139] 42 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 45) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_17 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node35 : ¬feasible forbid11 [3,17,41,139,139] 42 (2376483/1973792 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_41 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node36 : ¬feasible forbid11 [3,3,7,17,139,139] 32 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,17,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node34
  · rw [show (1217223/986896 : ℚ) / ratio 41 = (2376483/1973792 : ℚ) by decide +kernel]
    exact forbid11_node35

set_option maxRecDepth 8192 in
private theorem forbid11_node37 : ¬feasible forbid11 [3,3,7,17,31,139,139] 68 (37733913/31580672 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node38 : ¬feasible forbid11 [3,3,7,31,67,139,139] 68 (2528172171/2147485696 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node39 : ¬feasible forbid11 [3,3,7,17,31,139,139] 62 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,31,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node37
  · rw [show (37733913/31580672 : ℚ) / ratio 67 = (2528172171/2147485696 : ℚ) by decide +kernel]
    exact forbid11_node38

set_option maxRecDepth 8192 in
private theorem forbid11_node40 : ¬feasible forbid11 [3,3,7,17,61,139,139] 68 (74250603/63161344 : ℚ) := by
  apply advance_interval (front := 70) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node41 : ¬feasible forbid11 [3,3,7,61,67,139,139] 68 (4974790401/4294971392 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node42 : ¬feasible forbid11 [3,3,7,17,61,139,139] 62 (74250603/63161344 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node40
  · rw [show (74250603/63161344 : ℚ) / ratio 67 = (4974790401/4294971392 : ℚ) by decide +kernel]
    exact forbid11_node41

set_option maxRecDepth 8192 in
private theorem forbid11_node43 : ¬feasible forbid11 [3,3,7,17,31,139,139] 48 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,17,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node39
  · rw [show (37733913/31580672 : ℚ) / ratio 61 = (74250603/63161344 : ℚ) by decide +kernel]
    exact forbid11_node42

set_option maxRecDepth 8192 in
private theorem forbid11_node44 : ¬feasible forbid11 [3,7,17,31,47,139,139] 68 (591164637/505290752 : ℚ) := by
  apply advance_interval (front := 77) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node45 : ¬feasible forbid11 [3,7,31,47,67,139,139] 68 (39608030679/34359771136 : ℚ) := by
  apply advance_interval (front := 80) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node46 : ¬feasible forbid11 [3,7,17,31,47,139,139] 62 (591164637/505290752 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,47,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node44
  · rw [show (591164637/505290752 : ℚ) / ratio 67 = (39608030679/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node45

set_option maxRecDepth 8192 in
private theorem forbid11_node47 : ¬feasible forbid11 [3,7,17,47,61,139,139] 84 (1163259447/1010581504 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node48 : ¬feasible forbid11 [17,47,61,83,139,139] 84 (4597644481/4042326016 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_83 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node49 : ¬feasible forbid11 [3,7,17,47,61,139,139] 68 (1163259447/1010581504 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [17,47,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node47
  · rw [show (1163259447/1010581504 : ℚ) / ratio 83 = (4597644481/4042326016 : ℚ) by decide +kernel]
    exact forbid11_node48

set_option maxRecDepth 8192 in
private theorem forbid11_node50 : ¬feasible forbid11 [3,7,47,61,67,139,139] 84 (77938382949/68719542272 : ℚ) := by
  apply advance_interval (front := 94) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_7 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node51 : ¬feasible forbid11 [47,61,67,83,139,139] 84 (308042180227/274878169088 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_83 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node52 : ¬feasible forbid11 [3,7,47,61,67,139,139] 68 (77938382949/68719542272 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node50
  · rw [show (77938382949/68719542272 : ℚ) / ratio 83 = (308042180227/274878169088 : ℚ) by decide +kernel]
    exact forbid11_node51

set_option maxRecDepth 8192 in
private theorem forbid11_node53 : ¬feasible forbid11 [3,7,17,47,61,139,139] 62 (1163259447/1010581504 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,7,47,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node49
  · rw [show (1163259447/1010581504 : ℚ) / ratio 67 = (77938382949/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node52

set_option maxRecDepth 8192 in
private theorem forbid11_node54 : ¬feasible forbid11 [3,7,17,31,47,139,139] 48 (591164637/505290752 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,17,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node46
  · rw [show (591164637/505290752 : ℚ) / ratio 61 = (1163259447/1010581504 : ℚ) by decide +kernel]
    exact forbid11_node53

set_option maxRecDepth 8192 in
private theorem forbid11_node55 : ¬feasible forbid11 [3,3,7,17,31,139,139] 42 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,7,17,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node43
  · rw [show (37733913/31580672 : ℚ) / ratio 47 = (591164637/505290752 : ℚ) by decide +kernel]
    exact forbid11_node54

set_option maxRecDepth 8192 in
private theorem forbid11_node56 : ¬feasible forbid11 [3,17,31,41,139,139] 48 (73670973/63161344 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_41 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node57 : ¬feasible forbid11 [17,31,41,47,139,139] 68 (1154178577/1010581504 : ℚ) := by
  apply advance_interval (front := 72) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_41 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node58 : ¬feasible forbid11 [31,41,47,67,139,139] 68 (77329964659/68719542272 : ℚ) := by
  apply advance_interval (front := 76) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_41 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node59 : ¬feasible forbid11 [17,31,41,47,139,139] 62 (1154178577/1010581504 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [31,41,47,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node57
  · rw [show (1154178577/1010581504 : ℚ) / ratio 67 = (77329964659/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node58

set_option maxRecDepth 8192 in
private theorem forbid11_node60 : ¬feasible forbid11 [17,41,47,61,139,139] 68 (2271125587/2021163008 : ℚ) := by
  apply advance_interval (front := 84) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_41 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node61 : ¬feasible forbid11 [41,47,61,67,139,139] 68 (152165414329/137439084544 : ℚ) := by
  apply advance_interval (front := 101) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_41 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node62 : ¬feasible forbid11 [17,41,47,61,139,139] 62 (2271125587/2021163008 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [41,47,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node60
  · rw [show (2271125587/2021163008 : ℚ) / ratio 67 = (152165414329/137439084544 : ℚ) by decide +kernel]
    exact forbid11_node61

set_option maxRecDepth 8192 in
private theorem forbid11_node63 : ¬feasible forbid11 [17,31,41,47,139,139] 48 (1154178577/1010581504 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [17,41,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node59
  · rw [show (1154178577/1010581504 : ℚ) / ratio 61 = (2271125587/2021163008 : ℚ) by decide +kernel]
    exact forbid11_node62

set_option maxRecDepth 8192 in
private theorem forbid11_node64 : ¬feasible forbid11 [3,17,31,41,139,139] 42 (73670973/63161344 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [17,31,41,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node56
  · rw [show (73670973/63161344 : ℚ) / ratio 47 = (1154178577/1010581504 : ℚ) by decide +kernel]
    exact forbid11_node63

set_option maxRecDepth 8192 in
private theorem forbid11_node65 : ¬feasible forbid11 [3,3,7,17,31,139,139] 32 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,17,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node55
  · rw [show (37733913/31580672 : ℚ) / ratio 41 = (73670973/63161344 : ℚ) by decide +kernel]
    exact forbid11_node64

set_option maxRecDepth 8192 in
private theorem forbid11_node66 : ¬feasible forbid11 [3,3,7,17,139,139] 18 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node36
  · rw [show (1217223/986896 : ℚ) / ratio 31 = (37733913/31580672 : ℚ) by decide +kernel]
    exact forbid11_node65

set_option maxRecDepth 8192 in
private theorem forbid11_node67 : ¬feasible forbid11 [3,3,3,3,7,139,139] 14 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node33
  · rw [show (10955007/8388616 : ℚ) / ratio 17 = (1217223/986896 : ℚ) by decide +kernel]
    exact forbid11_node66

set_option maxRecDepth 8192 in
private theorem forbid11_node68 : ¬feasible forbid11 [3,3,3,3,13,139,139] 54 (20345013/16777232 : ℚ) := by
  apply advance_interval (front := 62) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node69 : ¬feasible forbid11 [3,13,53,139,139] 54 (39936507/33554464 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node70 : ¬feasible forbid11 [3,3,3,3,13,139,139] 48 (20345013/16777232 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [3,13,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node68
  · rw [show (20345013/16777232 : ℚ) / ratio 53 = (39936507/33554464 : ℚ) by decide +kernel]
    exact forbid11_node69

set_option maxRecDepth 8192 in
private theorem forbid11_node71 : ¬feasible forbid11 [3,3,3,13,47,139,139] 54 (318738537/268435712 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node72 : ¬feasible forbid11 [13,47,53,139,139] 54 (625671943/536871424 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node73 : ¬feasible forbid11 [3,3,3,13,47,139,139] 48 (318738537/268435712 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [13,47,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node71
  · rw [show (318738537/268435712 : ℚ) / ratio 53 = (625671943/536871424 : ℚ) by decide +kernel]
    exact forbid11_node72

set_option maxRecDepth 8192 in
private theorem forbid11_node74 : ¬feasible forbid11 [3,3,3,3,13,139,139] 32 (20345013/16777232 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,13,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node70
  · rw [show (20345013/16777232 : ℚ) / ratio 47 = (318738537/268435712 : ℚ) by decide +kernel]
    exact forbid11_node73

set_option maxRecDepth 8192 in
private theorem forbid11_node75 : ¬feasible forbid11 [3,3,3,3,13,31,139,139] 72 (630695403/536871424 : ℚ) := by
  apply advance_interval (front := 92) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node76 : ¬feasible forbid11 [3,3,13,31,71,139,139] 72 (4975485957/4294971392 : ℚ) := by
  apply advance_interval (front := 79) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node77 : ¬feasible forbid11 [3,3,3,3,13,31,139,139] 62 (630695403/536871424 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,31,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node75
  · rw [show (630695403/536871424 : ℚ) / ratio 71 = (4975485957/4294971392 : ℚ) by decide +kernel]
    exact forbid11_node76

set_option maxRecDepth 8192 in
private theorem forbid11_node78 : ¬feasible forbid11 [3,3,3,3,13,61,139,139] 72 (1241045793/1073742848 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node79 : ¬feasible forbid11 [3,3,13,61,71,139,139] 72 (9790472367/8589942784 : ℚ) := by
  apply advance_interval (front := 87) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node80 : ¬feasible forbid11 [3,3,3,3,13,61,139,139] 62 (1241045793/1073742848 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node78
  · rw [show (1241045793/1073742848 : ℚ) / ratio 71 = (9790472367/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node79

set_option maxRecDepth 8192 in
private theorem forbid11_node81 : ¬feasible forbid11 [3,3,3,3,13,31,139,139] 54 (630695403/536871424 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,3,13,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node77
  · rw [show (630695403/536871424 : ℚ) / ratio 61 = (1241045793/1073742848 : ℚ) by decide +kernel]
    exact forbid11_node80

set_option maxRecDepth 8192 in
private theorem forbid11_node82 : ¬feasible forbid11 [3,13,31,53,139,139] 62 (1238031717/1073742848 : ℚ) := by
  apply advance_interval (front := 65) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node83 : ¬feasible forbid11 [3,13,53,61,139,139] 62 (2436126927/2147485696 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_53 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node84 : ¬feasible forbid11 [3,13,31,53,139,139] 54 (1238031717/1073742848 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,13,53,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node82
  · rw [show (1238031717/1073742848 : ℚ) / ratio 61 = (2436126927/2147485696 : ℚ) by decide +kernel]
    exact forbid11_node83

set_option maxRecDepth 8192 in
private theorem forbid11_node85 : ¬feasible forbid11 [3,3,3,3,13,31,139,139] 48 (630695403/536871424 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [3,13,31,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node81
  · rw [show (630695403/536871424 : ℚ) / ratio 53 = (1238031717/1073742848 : ℚ) by decide +kernel]
    exact forbid11_node84

set_option maxRecDepth 8192 in
private theorem forbid11_node86 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 108 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 110) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node87 : ¬feasible forbid11 [13,31,47,107,139,139] 108 (39157619527/34359771136 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_107 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node88 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 104 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 107) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,107,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node86
  · rw [show (9880894647/8589942784 : ℚ) / ratio 107 = (39157619527/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node87

set_option maxRecDepth 8192 in
private theorem forbid11_node89 : ¬feasible forbid11 [3,3,3,31,47,103,139,139] 108 (78287088357/68719542272 : ℚ) := by
  apply advance_interval (front := 111) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node90 : ¬feasible forbid11 [31,47,103,107,139,139] 108 (310248831637/274878169088 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_103 (add_slot prime_slot_107 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node91 : ¬feasible forbid11 [3,3,3,31,47,103,139,139] 104 (78287088357/68719542272 : ℚ) := by
  apply advance_interval (front := 107) (by decide) (by decide +kernel)
  apply branch (next := [31,47,103,107,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node89
  · rw [show (78287088357/68719542272 : ℚ) / ratio 107 = (310248831637/274878169088 : ℚ) by decide +kernel]
    exact forbid11_node90

set_option maxRecDepth 8192 in
private theorem forbid11_node92 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 72 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,31,47,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node88
  · rw [show (9880894647/8589942784 : ℚ) / ratio 103 = (78287088357/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node91

set_option maxRecDepth 8192 in
private theorem forbid11_node93 : ¬feasible forbid11 [3,13,31,47,71,139,139] 72 (77949279993/68719542272 : ℚ) := by
  apply advance_interval (front := 99) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node94 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 62 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [3,13,31,47,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node92
  · rw [show (9880894647/8589942784 : ℚ) / ratio 71 = (77949279993/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node93

set_option maxRecDepth 8192 in
private theorem forbid11_node95 : ¬feasible forbid11 [3,3,3,13,47,61,139,139] 128 (19443050757/17179885568 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node96 : ¬feasible forbid11 [3,3,3,13,47,61,127,139,139] 128 (2469267446139/2199025352704 : ℚ) := by
  apply advance_interval (front := 129) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node97 : ¬feasible forbid11 [3,3,3,13,47,61,139,139] 108 (19443050757/17179885568 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,13,47,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node95
  · rw [show (19443050757/17179885568 : ℚ) / ratio 127 = (2469267446139/2199025352704 : ℚ) by decide +kernel]
    exact forbid11_node96

set_option maxRecDepth 8192 in
private theorem forbid11_node98 : ¬feasible forbid11 [13,47,61,107,139,139] 108 (77052090037/68719542272 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_107 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node99 : ¬feasible forbid11 [3,3,3,13,47,61,139,139] 104 (19443050757/17179885568 : ℚ) := by
  apply advance_interval (front := 107) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,107,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node97
  · rw [show (19443050757/17179885568 : ℚ) / ratio 107 = (77052090037/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node98

set_option maxRecDepth 8192 in
private theorem forbid11_node100 : ¬feasible forbid11 [3,3,3,47,61,103,139,139] 128 (154048786767/137439084544 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node101 : ¬feasible forbid11 [3,3,3,47,61,103,127,139,139] 128 (19564195919409/17592202821632 : ℚ) := by
  apply advance_interval (front := 136) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node102 : ¬feasible forbid11 [3,3,3,47,61,103,139,139] 108 (154048786767/137439084544 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,47,61,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node100
  · rw [show (154048786767/137439084544 : ℚ) / ratio 127 = (19564195919409/17592202821632 : ℚ) by decide +kernel]
    exact forbid11_node101

set_option maxRecDepth 8192 in
private theorem forbid11_node103 : ¬feasible forbid11 [47,61,103,107,139,139] 108 (610489636447/549756338176 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_107 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node104 : ¬feasible forbid11 [3,3,3,47,61,103,139,139] 104 (154048786767/137439084544 : ℚ) := by
  apply advance_interval (front := 107) (by decide) (by decide +kernel)
  apply branch (next := [47,61,103,107,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node102
  · rw [show (154048786767/137439084544 : ℚ) / ratio 107 = (610489636447/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node103

set_option maxRecDepth 8192 in
private theorem forbid11_node105 : ¬feasible forbid11 [3,3,3,13,47,61,139,139] 72 (19443050757/17179885568 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,47,61,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node99
  · rw [show (19443050757/17179885568 : ℚ) / ratio 103 = (154048786767/137439084544 : ℚ) by decide +kernel]
    exact forbid11_node104

set_option maxRecDepth 8192 in
private theorem forbid11_node106 : ¬feasible forbid11 [3,13,47,61,71,139,139] 104 (153384067083/137439084544 : ℚ) := by
  apply advance_interval (front := 123) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node107 : ¬feasible forbid11 [3,47,61,71,103,139,139] 128 (1215273762273/1099512676352 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node108 : ¬feasible forbid11 [3,47,61,71,103,127,139,139] 128 (154339767808671/140737622573056 : ℚ) := by
  apply advance_interval (front := 132) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node109 : ¬feasible forbid11 [3,47,61,71,103,139,139] 104 (1215273762273/1099512676352 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,71,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node107
  · rw [show (1215273762273/1099512676352 : ℚ) / ratio 127 = (154339767808671/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node108

set_option maxRecDepth 8192 in
private theorem forbid11_node110 : ¬feasible forbid11 [3,13,47,61,71,139,139] 72 (153384067083/137439084544 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,71,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node106
  · rw [show (153384067083/137439084544 : ℚ) / ratio 103 = (1215273762273/1099512676352 : ℚ) by decide +kernel]
    exact forbid11_node109

set_option maxRecDepth 8192 in
private theorem forbid11_node111 : ¬feasible forbid11 [3,3,3,13,47,61,139,139] 62 (19443050757/17179885568 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node105
  · rw [show (19443050757/17179885568 : ℚ) / ratio 71 = (153384067083/137439084544 : ℚ) by decide +kernel]
    exact forbid11_node110

set_option maxRecDepth 8192 in
private theorem forbid11_node112 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 54 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,13,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node94
  · rw [show (9880894647/8589942784 : ℚ) / ratio 61 = (19443050757/17179885568 : ℚ) by decide +kernel]
    exact forbid11_node111

set_option maxRecDepth 8192 in
private theorem forbid11_node113 : ¬feasible forbid11 [13,31,47,53,139,139] 62 (19395830233/17179885568 : ℚ) := by
  apply advance_interval (front := 80) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_53 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node114 : ¬feasible forbid11 [13,47,53,61,139,139] 62 (38165988523/34359771136 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_53 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node115 : ¬feasible forbid11 [13,31,47,53,139,139] 54 (19395830233/17179885568 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [13,47,53,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node113
  · rw [show (19395830233/17179885568 : ℚ) / ratio 61 = (38165988523/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node114

set_option maxRecDepth 8192 in
private theorem forbid11_node116 : ¬feasible forbid11 [3,3,3,13,31,47,139,139] 48 (9880894647/8589942784 : ℚ) := by
  apply advance_interval (front := 53) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,53,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node112
  · rw [show (9880894647/8589942784 : ℚ) / ratio 53 = (19395830233/17179885568 : ℚ) by decide +kernel]
    exact forbid11_node115

set_option maxRecDepth 8192 in
private theorem forbid11_node117 : ¬feasible forbid11 [3,3,3,3,13,31,139,139] 32 (630695403/536871424 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,13,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node85
  · rw [show (630695403/536871424 : ℚ) / ratio 47 = (9880894647/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node116

set_option maxRecDepth 8192 in
private theorem forbid11_node118 : ¬feasible forbid11 [3,3,3,3,13,139,139] 18 (20345013/16777232 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,3,13,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node74
  · rw [show (20345013/16777232 : ℚ) / ratio 31 = (630695403/536871424 : ℚ) by decide +kernel]
    exact forbid11_node117

set_option maxRecDepth 8192 in
private theorem forbid11_node119 : ¬feasible forbid11 [3,3,13,17,139,139] 72 (2260557/1973792 : ℚ) := by
  apply advance_interval (front := 77) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node120 : ¬feasible forbid11 [13,17,71,139,139] 72 (17833283/15790336 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node121 : ¬feasible forbid11 [3,3,13,17,139,139] 68 (2260557/1973792 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,17,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node119
  · rw [show (2260557/1973792 : ℚ) / ratio 71 = (17833283/15790336 : ℚ) by decide +kernel]
    exact forbid11_node120

set_option maxRecDepth 8192 in
private theorem forbid11_node122 : ¬feasible forbid11 [3,3,13,67,139,139] 72 (151457319/134217856 : ℚ) := by
  apply advance_interval (front := 80) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node123 : ¬feasible forbid11 [13,67,71,139,139] 72 (1194829961/1073742848 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node124 : ¬feasible forbid11 [3,3,13,67,139,139] 68 (151457319/134217856 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,67,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node122
  · rw [show (151457319/134217856 : ℚ) / ratio 71 = (1194829961/1073742848 : ℚ) by decide +kernel]
    exact forbid11_node123

set_option maxRecDepth 8192 in
private theorem forbid11_node125 : ¬feasible forbid11 [3,3,13,17,139,139] 48 (2260557/1973792 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node121
  · rw [show (2260557/1973792 : ℚ) / ratio 67 = (151457319/134217856 : ℚ) by decide +kernel]
    exact forbid11_node124

set_option maxRecDepth 8192 in
private theorem forbid11_node126 : ¬feasible forbid11 [3,13,17,47,139,139] 68 (35415393/31580672 : ℚ) := by
  apply advance_interval (front := 96) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node127 : ¬feasible forbid11 [3,13,47,67,139,139] 104 (2372831331/2147485696 : ℚ) := by
  apply advance_interval (front := 111) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node128 : ¬feasible forbid11 [3,47,67,103,139,139] 104 (18800125161/17179885568 : ℚ) := by
  apply advance_interval (front := 115) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node129 : ¬feasible forbid11 [3,13,47,67,139,139] 68 (2372831331/2147485696 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,47,67,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node127
  · rw [show (2372831331/2147485696 : ℚ) / ratio 103 = (18800125161/17179885568 : ℚ) by decide +kernel]
    exact forbid11_node128

set_option maxRecDepth 8192 in
private theorem forbid11_node130 : ¬feasible forbid11 [3,13,17,47,139,139] 48 (35415393/31580672 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node126
  · rw [show (35415393/31580672 : ℚ) / ratio 67 = (2372831331/2147485696 : ℚ) by decide +kernel]
    exact forbid11_node129

set_option maxRecDepth 8192 in
private theorem forbid11_node131 : ¬feasible forbid11 [3,3,13,17,139,139] 32 (2260557/1973792 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,13,17,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node125
  · rw [show (2260557/1973792 : ℚ) / ratio 47 = (35415393/31580672 : ℚ) by decide +kernel]
    exact forbid11_node130

set_option maxRecDepth 8192 in
private theorem forbid11_node132 : ¬feasible forbid11 [3,3,13,17,31,139,139] 128 (70077267/63161344 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node133 : ¬feasible forbid11 [3,3,13,17,31,127,139,139] 128 (8899812909/8084652032 : ℚ) := by
  apply advance_interval (front := 137) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node134 : ¬feasible forbid11 [3,3,13,17,31,139,139] 104 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,17,31,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node132
  · rw [show (70077267/63161344 : ℚ) / ratio 127 = (8899812909/8084652032 : ℚ) by decide +kernel]
    exact forbid11_node133

set_option maxRecDepth 8192 in
private theorem forbid11_node135 : ¬feasible forbid11 [3,3,17,31,103,139,139] 128 (555227577/505290752 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node136 : ¬feasible forbid11 [3,3,17,31,103,127,139,139] 128 (70513902279/64677216256 : ℚ) := by
  apply advance_interval (front := 149) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node137 : ¬feasible forbid11 [3,3,17,31,103,139,139] 104 (555227577/505290752 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,31,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node135
  · rw [show (555227577/505290752 : ℚ) / ratio 127 = (70513902279/64677216256 : ℚ) by decide +kernel]
    exact forbid11_node136

set_option maxRecDepth 8192 in
private theorem forbid11_node138 : ¬feasible forbid11 [3,3,13,17,31,139,139] 102 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,31,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node134
  · rw [show (70077267/63161344 : ℚ) / ratio 103 = (555227577/505290752 : ℚ) by decide +kernel]
    exact forbid11_node137

set_option maxRecDepth 8192 in
private theorem forbid11_node139 : ¬feasible forbid11 [3,13,31,101,139,139] 104 (2359267989/2147485696 : ℚ) := by
  apply advance_interval (front := 112) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_101 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node140 : ¬feasible forbid11 [3,31,101,103,139,139] 104 (18692661759/17179885568 : ℚ) := by
  apply advance_interval (front := 117) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node141 : ¬feasible forbid11 [3,13,31,101,139,139] 102 (2359267989/2147485696 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,31,101,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node139
  · rw [show (2359267989/2147485696 : ℚ) / ratio 103 = (18692661759/17179885568 : ℚ) by decide +kernel]
    exact forbid11_node140

set_option maxRecDepth 8192 in
private theorem forbid11_node142 : ¬feasible forbid11 [3,3,13,17,31,139,139] 72 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 101) (by decide) (by decide +kernel)
  apply branch (next := [3,13,31,101,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node138
  · rw [show (70077267/63161344 : ℚ) / ratio 101 = (2359267989/2147485696 : ℚ) by decide +kernel]
    exact forbid11_node141

set_option maxRecDepth 8192 in
private theorem forbid11_node143 : ¬feasible forbid11 [13,17,31,71,139,139] 128 (552831773/505290752 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node144 : ¬feasible forbid11 [13,17,31,71,127,139,139] 128 (70209635171/64677216256 : ℚ) := by
  apply advance_interval (front := 133) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_71 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node145 : ¬feasible forbid11 [13,17,31,71,139,139] 104 (552831773/505290752 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,17,31,71,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node143
  · rw [show (552831773/505290752 : ℚ) / ratio 127 = (70209635171/64677216256 : ℚ) by decide +kernel]
    exact forbid11_node144

set_option maxRecDepth 8192 in
private theorem forbid11_node146 : ¬feasible forbid11 [17,31,71,103,139,139] 128 (4380128663/4042326016 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node147 : ¬feasible forbid11 [17,31,71,103,127,139,139] 128 (556276340201/517417730048 : ℚ) := by
  apply advance_interval (front := 150) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node148 : ¬feasible forbid11 [17,31,71,103,139,139] 104 (4380128663/4042326016 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [17,31,71,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node146
  · rw [show (4380128663/4042326016 : ℚ) / ratio 127 = (556276340201/517417730048 : ℚ) by decide +kernel]
    exact forbid11_node147

set_option maxRecDepth 8192 in
private theorem forbid11_node149 : ¬feasible forbid11 [13,17,31,71,139,139] 72 (552831773/505290752 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [17,31,71,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node145
  · rw [show (552831773/505290752 : ℚ) / ratio 103 = (4380128663/4042326016 : ℚ) by decide +kernel]
    exact forbid11_node148

set_option maxRecDepth 8192 in
private theorem forbid11_node150 : ¬feasible forbid11 [3,3,13,17,31,139,139] 68 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,17,31,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node142
  · rw [show (70077267/63161344 : ℚ) / ratio 71 = (552831773/505290752 : ℚ) by decide +kernel]
    exact forbid11_node149

set_option maxRecDepth 8192 in
private theorem forbid11_node151 : ¬feasible forbid11 [3,3,13,31,67,139,139] 128 (4695176889/4294971392 : ℚ) := by
  apply advance_interval (front := 135) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node152 : ¬feasible forbid11 [3,3,13,31,67,127,139,139] 128 (596287464903/549756338176 : ℚ) := by
  apply advance_interval (front := 171) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node153 : ¬feasible forbid11 [3,3,13,31,67,139,139] 104 (4695176889/4294971392 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,31,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node151
  · rw [show (4695176889/4294971392 : ℚ) / ratio 127 = (596287464903/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node152

set_option maxRecDepth 8192 in
private theorem forbid11_node154 : ¬feasible forbid11 [3,3,31,67,103,139,139] 128 (37200247659/34359771136 : ℚ) := by
  apply advance_interval (front := 146) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node155 : ¬feasible forbid11 [3,3,31,67,103,127,139,139] 192 (4724431452693/4398050705408 : ℚ) := by
  apply advance_interval (front := 205) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node156 : ¬feasible forbid11 [3,31,67,103,127,139,139,191] 192 (300788802488121/281475245146112 : ℚ) := by
  apply advance_interval (front := 208) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node157 : ¬feasible forbid11 [3,3,31,67,103,127,139,139] 128 (4724431452693/4398050705408 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [3,31,67,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node155
  · rw [show (4724431452693/4398050705408 : ℚ) / ratio 191 = (300788802488121/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node156

set_option maxRecDepth 8192 in
private theorem forbid11_node158 : ¬feasible forbid11 [3,3,31,67,103,139,139] 104 (37200247659/34359771136 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,31,67,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node154
  · rw [show (37200247659/34359771136 : ℚ) / ratio 127 = (4724431452693/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node157

set_option maxRecDepth 8192 in
private theorem forbid11_node159 : ¬feasible forbid11 [3,3,13,31,67,139,139] 72 (4695176889/4294971392 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,31,67,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node153
  · rw [show (4695176889/4294971392 : ℚ) / ratio 103 = (37200247659/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node158

set_option maxRecDepth 8192 in
private theorem forbid11_node160 : ¬feasible forbid11 [13,31,67,71,139,139] 128 (37039728791/34359771136 : ℚ) := by
  apply advance_interval (front := 129) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node161 : ¬feasible forbid11 [13,31,67,71,127,139,139] 128 (4704045556457/4398050705408 : ℚ) := by
  apply advance_interval (front := 180) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node162 : ¬feasible forbid11 [13,31,67,71,139,139] 104 (37039728791/34359771136 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,31,67,71,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node160
  · rw [show (37039728791/34359771136 : ℚ) / ratio 127 = (4704045556457/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node161

set_option maxRecDepth 8192 in
private theorem forbid11_node163 : ¬feasible forbid11 [31,67,71,103,139,139] 128 (293468620421/274878169088 : ℚ) := by
  apply advance_interval (front := 147) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node164 : ¬feasible forbid11 [31,67,71,103,127,139,139] 128 (37270514793467/35184405643264 : ℚ) := by
  apply advance_interval (front := 229) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node165 : ¬feasible forbid11 [31,67,71,103,139,139] 104 (293468620421/274878169088 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [31,67,71,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node163
  · rw [show (293468620421/274878169088 : ℚ) / ratio 127 = (37270514793467/35184405643264 : ℚ) by decide +kernel]
    exact forbid11_node164

set_option maxRecDepth 8192 in
private theorem forbid11_node166 : ¬feasible forbid11 [13,31,67,71,139,139] 72 (37039728791/34359771136 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [31,67,71,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node162
  · rw [show (37039728791/34359771136 : ℚ) / ratio 103 = (293468620421/274878169088 : ℚ) by decide +kernel]
    exact forbid11_node165

set_option maxRecDepth 8192 in
private theorem forbid11_node167 : ¬feasible forbid11 [3,3,13,31,67,139,139] 68 (4695176889/4294971392 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,31,67,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node159
  · rw [show (4695176889/4294971392 : ℚ) / ratio 71 = (37039728791/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node166

set_option maxRecDepth 8192 in
private theorem forbid11_node168 : ¬feasible forbid11 [3,3,13,17,31,139,139] 62 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,31,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node150
  · rw [show (70077267/63161344 : ℚ) / ratio 67 = (4695176889/4294971392 : ℚ) by decide +kernel]
    exact forbid11_node167

set_option maxRecDepth 8192 in
private theorem forbid11_node169 : ¬feasible forbid11 [3,3,13,17,61,139,139] 128 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 138) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node170 : ¬feasible forbid11 [3,3,13,17,61,127,139,139] 128 (17512535079/16169304064 : ℚ) := by
  apply advance_interval (front := 175) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node171 : ¬feasible forbid11 [3,3,13,17,61,139,139] 104 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,17,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node169
  · rw [show (137893977/126322688 : ℚ) / ratio 127 = (17512535079/16169304064 : ℚ) by decide +kernel]
    exact forbid11_node170

set_option maxRecDepth 8192 in
private theorem forbid11_node172 : ¬feasible forbid11 [3,3,17,61,103,139,139] 128 (1092544587/1010581504 : ℚ) := by
  apply advance_interval (front := 150) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node173 : ¬feasible forbid11 [3,3,17,61,103,127,139,139] 192 (138753162549/129354432512 : ℚ) := by
  apply advance_interval (front := 211) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node174 : ¬feasible forbid11 [3,17,61,103,127,139,139,191] 192 (8833951348953/8278683680768 : ℚ) := by
  apply advance_interval (front := 216) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node175 : ¬feasible forbid11 [3,3,17,61,103,127,139,139] 128 (138753162549/129354432512 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [3,17,61,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node173
  · rw [show (138753162549/129354432512 : ℚ) / ratio 191 = (8833951348953/8278683680768 : ℚ) by decide +kernel]
    exact forbid11_node174

set_option maxRecDepth 8192 in
private theorem forbid11_node176 : ¬feasible forbid11 [3,3,17,61,103,139,139] 104 (1092544587/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,61,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node172
  · rw [show (1092544587/1010581504 : ℚ) / ratio 127 = (138753162549/129354432512 : ℚ) by decide +kernel]
    exact forbid11_node175

set_option maxRecDepth 8192 in
private theorem forbid11_node177 : ¬feasible forbid11 [3,3,13,17,61,139,139] 102 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,17,61,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node171
  · rw [show (137893977/126322688 : ℚ) / ratio 103 = (1092544587/1010581504 : ℚ) by decide +kernel]
    exact forbid11_node176

set_option maxRecDepth 8192 in
private theorem forbid11_node178 : ¬feasible forbid11 [3,13,61,101,139,139] 128 (4642430559/4294971392 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node179 : ¬feasible forbid11 [3,13,61,101,127,139,139] 128 (589588680993/549756338176 : ℚ) := by
  apply advance_interval (front := 161) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node180 : ¬feasible forbid11 [3,13,61,101,139,139] 104 (4642430559/4294971392 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,13,61,101,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node178
  · rw [show (4642430559/4294971392 : ℚ) / ratio 127 = (589588680993/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node179

set_option maxRecDepth 8192 in
private theorem forbid11_node181 : ¬feasible forbid11 [3,61,101,103,139,139] 128 (36782334429/34359771136 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node182 : ¬feasible forbid11 [3,61,101,103,127,139,139] 192 (4671356472483/4398050705408 : ℚ) := by
  apply advance_interval (front := 213) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node183 : ¬feasible forbid11 [61,101,103,127,139,139,191] 192 (297409695414751/281475245146112 : ℚ) := by
  apply advance_interval (front := 221) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node184 : ¬feasible forbid11 [3,61,101,103,127,139,139] 128 (4671356472483/4398050705408 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [61,101,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node182
  · rw [show (4671356472483/4398050705408 : ℚ) / ratio 191 = (297409695414751/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node183

set_option maxRecDepth 8192 in
private theorem forbid11_node185 : ¬feasible forbid11 [3,61,101,103,139,139] 104 (36782334429/34359771136 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,61,101,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node181
  · rw [show (36782334429/34359771136 : ℚ) / ratio 127 = (4671356472483/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node184

set_option maxRecDepth 8192 in
private theorem forbid11_node186 : ¬feasible forbid11 [3,13,61,101,139,139] 102 (4642430559/4294971392 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,61,101,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node180
  · rw [show (4642430559/4294971392 : ℚ) / ratio 103 = (36782334429/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node185

set_option maxRecDepth 8192 in
private theorem forbid11_node187 : ¬feasible forbid11 [3,3,13,17,61,139,139] 72 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 101) (by decide) (by decide +kernel)
  apply branch (next := [3,13,61,101,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node177
  · rw [show (137893977/126322688 : ℚ) / ratio 101 = (4642430559/4294971392 : ℚ) by decide +kernel]
    exact forbid11_node186

set_option maxRecDepth 8192 in
private theorem forbid11_node188 : ¬feasible forbid11 [13,17,61,71,139,139] 128 (1087830263/1010581504 : ℚ) := by
  apply advance_interval (front := 135) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node189 : ¬feasible forbid11 [13,17,61,71,127,139,139] 128 (138154443401/129354432512 : ℚ) := by
  apply advance_interval (front := 186) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node190 : ¬feasible forbid11 [13,17,61,71,139,139] 104 (1087830263/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,17,61,71,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node188
  · rw [show (1087830263/1010581504 : ℚ) / ratio 127 = (138154443401/129354432512 : ℚ) by decide +kernel]
    exact forbid11_node189

set_option maxRecDepth 8192 in
private theorem forbid11_node191 : ¬feasible forbid11 [17,61,71,103,139,139] 128 (8618962853/8084652032 : ℚ) := by
  apply advance_interval (front := 152) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node192 : ¬feasible forbid11 [17,61,71,103,127,139,139] 128 (1094608282331/1034835460096 : ℚ) := by
  apply advance_interval (front := 239) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node193 : ¬feasible forbid11 [17,61,71,103,139,139] 104 (8618962853/8084652032 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [17,61,71,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node191
  · rw [show (8618962853/8084652032 : ℚ) / ratio 127 = (1094608282331/1034835460096 : ℚ) by decide +kernel]
    exact forbid11_node192

set_option maxRecDepth 8192 in
private theorem forbid11_node194 : ¬feasible forbid11 [13,17,61,71,139,139] 72 (1087830263/1010581504 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [17,61,71,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node190
  · rw [show (1087830263/1010581504 : ℚ) / ratio 103 = (8618962853/8084652032 : ℚ) by decide +kernel]
    exact forbid11_node193

set_option maxRecDepth 8192 in
private theorem forbid11_node195 : ¬feasible forbid11 [3,3,13,17,61,139,139] 68 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,17,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node187
  · rw [show (137893977/126322688 : ℚ) / ratio 71 = (1087830263/1010581504 : ℚ) by decide +kernel]
    exact forbid11_node194

set_option maxRecDepth 8192 in
private theorem forbid11_node196 : ¬feasible forbid11 [3,3,13,61,67,139,139] 128 (9238896459/8589942784 : ℚ) := by
  apply advance_interval (front := 173) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node197 : ¬feasible forbid11 [3,3,13,61,67,127,139,139] 234 (1173339850293/1099512676352 : ℚ) := by
  apply advance_interval (front := 237) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node198 : ¬feasible forbid11 [61,67,127,139,139,233] 234 (2336651154857/2199025352704 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_233 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node199 : ¬feasible forbid11 [3,3,13,61,67,127,139,139] 192 (1173339850293/1099512676352 : ℚ) := by
  apply advance_interval (front := 233) (by decide) (by decide +kernel)
  apply branch (next := [61,67,127,139,139,233]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node197
  · rw [show (1173339850293/1099512676352 : ℚ) / ratio 233 = (2336651154857/2199025352704 : ℚ) by decide +kernel]
    exact forbid11_node198

set_option maxRecDepth 8192 in
private theorem forbid11_node200 : ¬feasible forbid11 [3,13,61,67,127,139,139,191] 192 (74702637135321/70368811286528 : ℚ) := by
  apply advance_interval (front := 251) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node201 : ¬feasible forbid11 [3,3,13,61,67,127,139,139] 128 (1173339850293/1099512676352 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [3,13,61,67,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node199
  · rw [show (1173339850293/1099512676352 : ℚ) / ratio 191 = (74702637135321/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node200

set_option maxRecDepth 8192 in
private theorem forbid11_node202 : ¬feasible forbid11 [3,3,13,61,67,139,139] 104 (9238896459/8589942784 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,61,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node196
  · rw [show (9238896459/8589942784 : ℚ) / ratio 127 = (1173339850293/1099512676352 : ℚ) by decide +kernel]
    exact forbid11_node201

set_option maxRecDepth 8192 in
private theorem forbid11_node203 : ¬feasible forbid11 [3,3,61,67,103,139,139] 192 (73200487329/68719542272 : ℚ) := by
  apply advance_interval (front := 207) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node204 : ¬feasible forbid11 [3,61,67,103,139,139,191] 192 (4660431026613/4398050705408 : ℚ) := by
  apply advance_interval (front := 211) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node205 : ¬feasible forbid11 [3,3,61,67,103,139,139] 128 (73200487329/68719542272 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [3,61,67,103,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node203
  · rw [show (73200487329/68719542272 : ℚ) / ratio 191 = (4660431026613/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node204

set_option maxRecDepth 8192 in
private theorem forbid11_node206 : ¬feasible forbid11 [3,3,61,67,103,127,139,139] 278 (9296461890783/8796101410816 : ℚ) := by
  apply advance_interval (front := 291) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node207 : ¬feasible forbid11 [3,3,61,67,103,127,139,277] 278 (18526042760769/17592202821632 : ℚ) := by
  apply advance_interval (front := 293) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node208 : ¬feasible forbid11 [3,3,61,67,103,127,139,139] 192 (9296461890783/8796101410816 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,3,61,67,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node206
  · rw [show (9296461890783/8796101410816 : ℚ) / ratio 277 = (18526042760769/17592202821632 : ℚ) by decide +kernel]
    exact forbid11_node207

set_option maxRecDepth 8192 in
private theorem forbid11_node209 : ¬feasible forbid11 [3,61,67,103,127,139,139,191] 278 (591874740379851/562950490292224 : ℚ) := by
  apply advance_interval (front := 315) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node210 : ¬feasible forbid11 [3,61,67,103,127,139,191,277] 278 (1179491389102293/1125900980584448 : ℚ) := by
  apply advance_interval (front := 322) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node211 : ¬feasible forbid11 [3,61,67,103,127,139,139,191] 192 (591874740379851/562950490292224 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,61,67,103,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node209
  · rw [show (591874740379851/562950490292224 : ℚ) / ratio 277 = (1179491389102293/1125900980584448 : ℚ) by decide +kernel]
    exact forbid11_node210

set_option maxRecDepth 8192 in
private theorem forbid11_node212 : ¬feasible forbid11 [3,3,61,67,103,127,139,139] 128 (9296461890783/8796101410816 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [3,61,67,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node208
  · rw [show (9296461890783/8796101410816 : ℚ) / ratio 191 = (591874740379851/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node211

set_option maxRecDepth 8192 in
private theorem forbid11_node213 : ¬feasible forbid11 [3,3,61,67,103,139,139] 104 (73200487329/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,3,61,67,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node205
  · rw [show (73200487329/68719542272 : ℚ) / ratio 127 = (9296461890783/8796101410816 : ℚ) by decide +kernel]
    exact forbid11_node212

set_option maxRecDepth 8192 in
private theorem forbid11_node214 : ¬feasible forbid11 [3,3,13,61,67,139,139] 72 (9238896459/8589942784 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,3,61,67,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node202
  · rw [show (9238896459/8589942784 : ℚ) / ratio 103 = (73200487329/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node213

set_option maxRecDepth 8192 in
private theorem forbid11_node215 : ¬feasible forbid11 [13,61,67,71,139,139] 128 (72884627621/68719542272 : ℚ) := by
  apply advance_interval (front := 182) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node216 : ¬feasible forbid11 [13,61,67,71,127,139,139] 128 (9256347707867/8796101410816 : ℚ) := by
  apply advance_interval (front := 276) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node217 : ¬feasible forbid11 [13,61,67,71,139,139] 104 (72884627621/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,61,67,71,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node215
  · rw [show (72884627621/68719542272 : ℚ) / ratio 127 = (9256347707867/8796101410816 : ℚ) by decide +kernel]
    exact forbid11_node216

set_option maxRecDepth 8192 in
private theorem forbid11_node218 : ¬feasible forbid11 [61,67,71,103,139,139] 128 (577470511151/549756338176 : ℚ) := by
  apply advance_interval (front := 233) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node219 : ¬feasible forbid11 [61,67,71,103,127,139,139] 284 (73338754916177/70368811286528 : ℚ) := by
  apply advance_interval (front := 341) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node220 : ¬feasible forbid11 [61,67,103,127,139,139,283] 284 (292322079454621/281475245146112 : ℚ) := by
  apply advance_interval (front := 353) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_283 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node221 : ¬feasible forbid11 [61,67,71,103,127,139,139] 278 (73338754916177/70368811286528 : ℚ) := by
  apply advance_interval (front := 283) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,127,139,139,283]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node219
  · rw [show (73338754916177/70368811286528 : ℚ) / ratio 283 = (292322079454621/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node220

set_option maxRecDepth 8192 in
private theorem forbid11_node222 : ¬feasible forbid11 [61,67,71,103,127,139,277] 284 (146149892890511/140737622573056 : ℚ) := by
  apply advance_interval (front := 355) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_71 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node223 : ¬feasible forbid11 [61,67,103,127,139,277,283] 284 (582541122366403/562950490292224 : ℚ) := by
  apply advance_interval (front := 374) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_283 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node224 : ¬feasible forbid11 [61,67,71,103,127,139,277] 278 (146149892890511/140737622573056 : ℚ) := by
  apply advance_interval (front := 283) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,127,139,277,283]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node222
  · rw [show (146149892890511/140737622573056 : ℚ) / ratio 283 = (582541122366403/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node223

set_option maxRecDepth 8192 in
private theorem forbid11_node225 : ¬feasible forbid11 [61,67,71,103,127,139,139] 128 (73338754916177/70368811286528 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [61,67,71,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node221
  · rw [show (73338754916177/70368811286528 : ℚ) / ratio 277 = (146149892890511/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node224

set_option maxRecDepth 8192 in
private theorem forbid11_node226 : ¬feasible forbid11 [61,67,71,103,139,139] 104 (577470511151/549756338176 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [61,67,71,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node218
  · rw [show (577470511151/549756338176 : ℚ) / ratio 127 = (73338754916177/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node225

set_option maxRecDepth 8192 in
private theorem forbid11_node227 : ¬feasible forbid11 [13,61,67,71,139,139] 72 (72884627621/68719542272 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [61,67,71,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node217
  · rw [show (72884627621/68719542272 : ℚ) / ratio 103 = (577470511151/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node226

set_option maxRecDepth 8192 in
private theorem forbid11_node228 : ¬feasible forbid11 [3,3,13,61,67,139,139] 68 (9238896459/8589942784 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [13,61,67,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node214
  · rw [show (9238896459/8589942784 : ℚ) / ratio 71 = (72884627621/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node227

set_option maxRecDepth 8192 in
private theorem forbid11_node229 : ¬feasible forbid11 [3,3,13,17,61,139,139] 62 (137893977/126322688 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node195
  · rw [show (137893977/126322688 : ℚ) / ratio 67 = (9238896459/8589942784 : ℚ) by decide +kernel]
    exact forbid11_node228

set_option maxRecDepth 8192 in
private theorem forbid11_node230 : ¬feasible forbid11 [3,3,13,17,31,139,139] 48 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,17,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node168
  · rw [show (70077267/63161344 : ℚ) / ratio 61 = (137893977/126322688 : ℚ) by decide +kernel]
    exact forbid11_node229

set_option maxRecDepth 8192 in
private theorem forbid11_node231 : ¬feasible forbid11 [3,13,17,31,47,139,139] 128 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 147) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node232 : ¬feasible forbid11 [3,13,17,31,47,127,139,139] 128 (139430402241/129354432512 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node233 : ¬feasible forbid11 [3,13,17,31,47,139,139] 104 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,13,17,31,47,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node231
  · rw [show (1097877183/1010581504 : ℚ) / ratio 127 = (139430402241/129354432512 : ℚ) by decide +kernel]
    exact forbid11_node232

set_option maxRecDepth 8192 in
private theorem forbid11_node234 : ¬feasible forbid11 [3,17,31,47,103,139,139] 128 (8698565373/8084652032 : ℚ) := by
  apply advance_interval (front := 165) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node235 : ¬feasible forbid11 [3,17,31,47,103,127,139,139] 192 (1104717802371/1034835460096 : ℚ) := by
  apply advance_interval (front := 235) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node236 : ¬feasible forbid11 [17,31,47,103,127,139,139,191] 192 (70333700084287/66229469446144 : ℚ) := by
  apply advance_interval (front := 248) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node237 : ¬feasible forbid11 [3,17,31,47,103,127,139,139] 128 (1104717802371/1034835460096 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [17,31,47,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node235
  · rw [show (1104717802371/1034835460096 : ℚ) / ratio 191 = (70333700084287/66229469446144 : ℚ) by decide +kernel]
    exact forbid11_node236

set_option maxRecDepth 8192 in
private theorem forbid11_node238 : ¬feasible forbid11 [3,17,31,47,103,139,139] 104 (8698565373/8084652032 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,17,31,47,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node234
  · rw [show (8698565373/8084652032 : ℚ) / ratio 127 = (1104717802371/1034835460096 : ℚ) by decide +kernel]
    exact forbid11_node237

set_option maxRecDepth 8192 in
private theorem forbid11_node239 : ¬feasible forbid11 [3,13,17,31,47,139,139] 102 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,17,31,47,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node233
  · rw [show (1097877183/1010581504 : ℚ) / ratio 103 = (8698565373/8084652032 : ℚ) by decide +kernel]
    exact forbid11_node238

set_option maxRecDepth 8192 in
private theorem forbid11_node240 : ¬feasible forbid11 [13,31,47,101,139,139] 128 (36961865161/34359771136 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_101 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node241 : ¬feasible forbid11 [13,31,47,101,127,139,139] 128 (4694156875447/4398050705408 : ℚ) := by
  apply advance_interval (front := 185) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_101 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node242 : ¬feasible forbid11 [13,31,47,101,139,139] 104 (36961865161/34359771136 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,101,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node240
  · rw [show (36961865161/34359771136 : ℚ) / ratio 127 = (4694156875447/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node241

set_option maxRecDepth 8192 in
private theorem forbid11_node243 : ¬feasible forbid11 [31,47,101,103,139,139] 128 (292851700891/274878169088 : ℚ) := by
  apply advance_interval (front := 139) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node244 : ¬feasible forbid11 [31,47,101,103,127,139,139] 128 (37192166013157/35184405643264 : ℚ) := by
  apply advance_interval (front := 244) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node245 : ¬feasible forbid11 [31,47,101,103,139,139] 104 (292851700891/274878169088 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [31,47,101,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node243
  · rw [show (292851700891/274878169088 : ℚ) / ratio 127 = (37192166013157/35184405643264 : ℚ) by decide +kernel]
    exact forbid11_node244

set_option maxRecDepth 8192 in
private theorem forbid11_node246 : ¬feasible forbid11 [13,31,47,101,139,139] 102 (36961865161/34359771136 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [31,47,101,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node242
  · rw [show (36961865161/34359771136 : ℚ) / ratio 103 = (292851700891/274878169088 : ℚ) by decide +kernel]
    exact forbid11_node245

set_option maxRecDepth 8192 in
private theorem forbid11_node247 : ¬feasible forbid11 [3,13,17,31,47,139,139] 68 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 101) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,101,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node239
  · rw [show (1097877183/1010581504 : ℚ) / ratio 101 = (36961865161/34359771136 : ℚ) by decide +kernel]
    exact forbid11_node246

set_option maxRecDepth 8192 in
private theorem forbid11_node248 : ¬feasible forbid11 [3,13,31,47,67,139,139] 128 (73557771261/68719542272 : ℚ) := by
  apply advance_interval (front := 188) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node249 : ¬feasible forbid11 [3,13,31,47,67,127,139,139] 192 (9341836950147/8796101410816 : ℚ) := by
  apply advance_interval (front := 264) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node250 : ¬feasible forbid11 [13,31,47,67,127,139,139,191] 278 (594763619159359/562950490292224 : ℚ) := by
  apply advance_interval (front := 284) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node251 : ¬feasible forbid11 [13,31,47,67,127,139,191,277] 278 (1185248363360737/1125900980584448 : ℚ) := by
  apply advance_interval (front := 285) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node252 : ¬feasible forbid11 [13,31,47,67,127,139,139,191] 192 (594763619159359/562950490292224 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,67,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node250
  · rw [show (594763619159359/562950490292224 : ℚ) / ratio 277 = (1185248363360737/1125900980584448 : ℚ) by decide +kernel]
    exact forbid11_node251

set_option maxRecDepth 8192 in
private theorem forbid11_node253 : ¬feasible forbid11 [3,13,31,47,67,127,139,139] 128 (9341836950147/8796101410816 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [13,31,47,67,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node249
  · rw [show (9341836950147/8796101410816 : ℚ) / ratio 191 = (594763619159359/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node252

set_option maxRecDepth 8192 in
private theorem forbid11_node254 : ¬feasible forbid11 [3,13,31,47,67,139,139] 104 (73557771261/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,13,31,47,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node248
  · rw [show (73557771261/68719542272 : ℚ) / ratio 127 = (9341836950147/8796101410816 : ℚ) by decide +kernel]
    exact forbid11_node253

set_option maxRecDepth 8192 in
private theorem forbid11_node255 : ¬feasible forbid11 [3,31,47,67,103,139,139] 192 (582803879991/549756338176 : ℚ) := by
  apply advance_interval (front := 230) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node256 : ¬feasible forbid11 [31,47,67,103,139,139,191] 192 (37105180359427/35184405643264 : ℚ) := by
  apply advance_interval (front := 242) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node257 : ¬feasible forbid11 [3,31,47,67,103,139,139] 128 (582803879991/549756338176 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [31,47,67,103,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node255
  · rw [show (582803879991/549756338176 : ℚ) / ratio 191 = (37105180359427/35184405643264 : ℚ) by decide +kernel]
    exact forbid11_node256

set_option maxRecDepth 8192 in
private theorem forbid11_node258 : ¬feasible forbid11 [3,31,47,67,103,127,139,139] 282 (74016092758857/70368811286528 : ℚ) := by
  apply advance_interval (front := 319) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node259 : ¬feasible forbid11 [31,67,103,127,139,139,281] 282 (147507248689637/140737622573056 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node260 : ¬feasible forbid11 [3,31,47,67,103,127,139,139] 278 (74016092758857/70368811286528 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [31,67,103,127,139,139,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node258
  · rw [show (74016092758857/70368811286528 : ℚ) / ratio 281 = (147507248689637/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node259

set_option maxRecDepth 8192 in
private theorem forbid11_node261 : ¬feasible forbid11 [3,31,47,67,103,127,139,277] 282 (147499695641751/140737622573056 : ℚ) := by
  apply advance_interval (front := 326) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node262 : ¬feasible forbid11 [31,67,103,127,139,277,281] 282 (293953294151291/281475245146112 : ℚ) := by
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node263 : ¬feasible forbid11 [3,31,47,67,103,127,139,277] 278 (147499695641751/140737622573056 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [31,67,103,127,139,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node261
  · rw [show (147499695641751/140737622573056 : ℚ) / ratio 281 = (293953294151291/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node262

set_option maxRecDepth 8192 in
private theorem forbid11_node264 : ¬feasible forbid11 [3,31,47,67,103,127,139,139] 192 (74016092758857/70368811286528 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,31,47,67,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node260
  · rw [show (74016092758857/70368811286528 : ℚ) / ratio 277 = (147499695641751/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node263

set_option maxRecDepth 8192 in
private theorem forbid11_node265 : ¬feasible forbid11 [31,47,67,103,127,139,139,191] 278 (4712357905647229/4503603922337792 : ℚ) := by
  apply advance_interval (front := 352) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node266 : ¬feasible forbid11 [31,47,67,103,127,139,191,277] 278 (9390813955858147/9007207844675584 : ℚ) := by
  apply advance_interval (front := 369) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_31 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node267 : ¬feasible forbid11 [31,47,67,103,127,139,139,191] 192 (4712357905647229/4503603922337792 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [31,47,67,103,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node265
  · rw [show (4712357905647229/4503603922337792 : ℚ) / ratio 277 = (9390813955858147/9007207844675584 : ℚ) by decide +kernel]
    exact forbid11_node266

set_option maxRecDepth 8192 in
private theorem forbid11_node268 : ¬feasible forbid11 [3,31,47,67,103,127,139,139] 128 (74016092758857/70368811286528 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [31,47,67,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node264
  · rw [show (74016092758857/70368811286528 : ℚ) / ratio 191 = (4712357905647229/4503603922337792 : ℚ) by decide +kernel]
    exact forbid11_node267

set_option maxRecDepth 8192 in
private theorem forbid11_node269 : ¬feasible forbid11 [3,31,47,67,103,139,139] 104 (582803879991/549756338176 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,31,47,67,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node257
  · rw [show (582803879991/549756338176 : ℚ) / ratio 127 = (74016092758857/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node268

set_option maxRecDepth 8192 in
private theorem forbid11_node270 : ¬feasible forbid11 [3,13,31,47,67,139,139] 68 (73557771261/68719542272 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,31,47,67,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node254
  · rw [show (73557771261/68719542272 : ℚ) / ratio 103 = (582803879991/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node269

set_option maxRecDepth 8192 in
private theorem forbid11_node271 : ¬feasible forbid11 [3,13,17,31,47,139,139] 62 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,13,31,47,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node247
  · rw [show (1097877183/1010581504 : ℚ) / ratio 67 = (73557771261/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node270

set_option maxRecDepth 8192 in
private theorem forbid11_node272 : ¬feasible forbid11 [3,13,17,47,61,139,139] 192 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 193) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node273 : ¬feasible forbid11 [13,17,47,61,139,139,191] 192 (137541581281/129354432512 : ℚ) := by
  apply advance_interval (front := 194) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node274 : ¬feasible forbid11 [3,13,17,47,61,139,139] 128 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [13,17,47,61,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node272
  · rw [show (2160338973/2021163008 : ℚ) / ratio 191 = (137541581281/129354432512 : ℚ) by decide +kernel]
    exact forbid11_node273

set_option maxRecDepth 8192 in
private theorem forbid11_node275 : ¬feasible forbid11 [3,13,17,47,61,127,139,139] 272 (274363049571/258708865024 : ℚ) := by
  apply advance_interval (front := 273) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node276 : ¬feasible forbid11 [3,13,47,61,127,139,139,271] 272 (74352386433741/70368811286528 : ℚ) := by
  apply advance_interval (front := 273) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_271 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node277 : ¬feasible forbid11 [3,13,17,47,61,127,139,139] 192 (274363049571/258708865024 : ℚ) := by
  apply advance_interval (front := 271) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,61,127,139,139,271]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node275
  · rw [show (274363049571/258708865024 : ℚ) / ratio 271 = (74352386433741/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node276

set_option maxRecDepth 8192 in
private theorem forbid11_node278 : ¬feasible forbid11 [13,17,47,61,127,139,139,191] 278 (17467780822687/16557367361536 : ℚ) := by
  apply advance_interval (front := 292) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node279 : ¬feasible forbid11 [13,17,47,61,127,139,191,277] 278 (34809894157441/33114734723072 : ℚ) := by
  apply advance_interval (front := 295) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node280 : ¬feasible forbid11 [13,17,47,61,127,139,139,191] 272 (17467780822687/16557367361536 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,17,47,61,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node278
  · rw [show (17467780822687/16557367361536 : ℚ) / ratio 277 = (34809894157441/33114734723072 : ℚ) by decide +kernel]
    exact forbid11_node279

set_option maxRecDepth 8192 in
private theorem forbid11_node281 : ¬feasible forbid11 [13,47,61,127,139,139,191,271] 278 (4733768602948177/4503603922337792 : ℚ) := by
  apply advance_interval (front := 296) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_271 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node282 : ¬feasible forbid11 [13,47,61,127,139,191,271,277] 278 (9433481316666511/9007207844675584 : ℚ) := by
  apply advance_interval (front := 300) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_271 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node283 : ¬feasible forbid11 [13,47,61,127,139,139,191,271] 272 (4733768602948177/4503603922337792 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,127,139,191,271,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node281
  · rw [show (4733768602948177/4503603922337792 : ℚ) / ratio 277 = (9433481316666511/9007207844675584 : ℚ) by decide +kernel]
    exact forbid11_node282

set_option maxRecDepth 8192 in
private theorem forbid11_node284 : ¬feasible forbid11 [13,17,47,61,127,139,139,191] 192 (17467780822687/16557367361536 : ℚ) := by
  apply advance_interval (front := 271) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,127,139,139,191,271]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node280
  · rw [show (17467780822687/16557367361536 : ℚ) / ratio 271 = (4733768602948177/4503603922337792 : ℚ) by decide +kernel]
    exact forbid11_node283

set_option maxRecDepth 8192 in
private theorem forbid11_node285 : ¬feasible forbid11 [3,13,17,47,61,127,139,139] 128 (274363049571/258708865024 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [13,17,47,61,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node277
  · rw [show (274363049571/258708865024 : ℚ) / ratio 191 = (17467780822687/16557367361536 : ℚ) by decide +kernel]
    exact forbid11_node284

set_option maxRecDepth 8192 in
private theorem forbid11_node286 : ¬feasible forbid11 [3,13,17,47,61,139,139] 104 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,13,17,47,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node274
  · rw [show (2160338973/2021163008 : ℚ) / ratio 127 = (274363049571/258708865024 : ℚ) by decide +kernel]
    exact forbid11_node285

set_option maxRecDepth 8192 in
private theorem forbid11_node287 : ¬feasible forbid11 [3,17,47,61,103,139,139] 192 (17116531863/16169304064 : ℚ) := by
  apply advance_interval (front := 237) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node288 : ¬feasible forbid11 [17,47,61,103,139,139,191] 192 (1089752528611/1034835460096 : ℚ) := by
  apply advance_interval (front := 252) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node289 : ¬feasible forbid11 [3,17,47,61,103,139,139] 128 (17116531863/16169304064 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [17,47,61,103,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node287
  · rw [show (17116531863/16169304064 : ℚ) / ratio 191 = (1089752528611/1034835460096 : ℚ) by decide +kernel]
    exact forbid11_node288

set_option maxRecDepth 8192 in
private theorem forbid11_node290 : ¬feasible forbid11 [3,17,47,61,103,127,139,139] 282 (2173799546601/2069670920192 : ℚ) := by
  apply advance_interval (front := 328) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node291 : ¬feasible forbid11 [17,61,103,127,139,139,281] 282 (4332182075141/4139341840384 : ℚ) := by
  apply advance_interval (front := 288) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node292 : ¬feasible forbid11 [3,17,47,61,103,127,139,139] 278 (2173799546601/2069670920192 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [17,61,103,127,139,139,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node290
  · rw [show (2173799546601/2069670920192 : ℚ) / ratio 281 = (4332182075141/4139341840384 : ℚ) by decide +kernel]
    exact forbid11_node291

set_option maxRecDepth 8192 in
private theorem forbid11_node293 : ¬feasible forbid11 [3,17,47,61,103,127,139,277] 282 (4331960247543/4139341840384 : ℚ) := by
  apply advance_interval (front := 337) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node294 : ¬feasible forbid11 [17,61,103,127,139,277,281] 282 (8633197372763/8278683680768 : ℚ) := by
  apply advance_interval (front := 291) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node295 : ¬feasible forbid11 [3,17,47,61,103,127,139,277] 278 (4331960247543/4139341840384 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [17,61,103,127,139,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node293
  · rw [show (4331960247543/4139341840384 : ℚ) / ratio 281 = (8633197372763/8278683680768 : ℚ) by decide +kernel]
    exact forbid11_node294

set_option maxRecDepth 8192 in
private theorem forbid11_node296 : ¬feasible forbid11 [3,17,47,61,103,127,139,139] 272 (2173799546601/2069670920192 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,17,47,61,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node292
  · rw [show (2173799546601/2069670920192 : ℚ) / ratio 277 = (4331960247543/4139341840384 : ℚ) by decide +kernel]
    exact forbid11_node295

set_option maxRecDepth 8192 in
private theorem forbid11_node297 : ¬feasible forbid11 [3,47,61,103,127,139,139,271] 282 (589099677128871/562950490292224 : ℚ) := by
  apply advance_interval (front := 338) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_271 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node298 : ¬feasible forbid11 [61,103,127,139,139,271,281] 282 (1174021342363211/1125900980584448 : ℚ) := by
  apply advance_interval (front := 292) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_271 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node299 : ¬feasible forbid11 [3,47,61,103,127,139,139,271] 278 (589099677128871/562950490292224 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,103,127,139,139,271,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node297
  · rw [show (589099677128871/562950490292224 : ℚ) / ratio 281 = (1174021342363211/1125900980584448 : ℚ) by decide +kernel]
    exact forbid11_node298

set_option maxRecDepth 8192 in
private theorem forbid11_node300 : ¬feasible forbid11 [3,47,61,103,127,139,271,277] 282 (1173961227084153/1125900980584448 : ℚ) := by
  apply advance_interval (front := 351) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_271 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node301 : ¬feasible forbid11 [61,103,127,139,271,277,281] 282 (2339596488018773/2251801961168896 : ℚ) := by
  apply advance_interval (front := 296) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_271 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node302 : ¬feasible forbid11 [3,47,61,103,127,139,271,277] 278 (1173961227084153/1125900980584448 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,103,127,139,271,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node300
  · rw [show (1173961227084153/1125900980584448 : ℚ) / ratio 281 = (2339596488018773/2251801961168896 : ℚ) by decide +kernel]
    exact forbid11_node301

set_option maxRecDepth 8192 in
private theorem forbid11_node303 : ¬feasible forbid11 [3,47,61,103,127,139,139,271] 272 (589099677128871/562950490292224 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,103,127,139,271,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node299
  · rw [show (589099677128871/562950490292224 : ℚ) / ratio 277 = (1173961227084153/1125900980584448 : ℚ) by decide +kernel]
    exact forbid11_node302

set_option maxRecDepth 8192 in
private theorem forbid11_node304 : ¬feasible forbid11 [3,17,47,61,103,127,139,139] 192 (2173799546601/2069670920192 : ℚ) := by
  apply advance_interval (front := 271) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,103,127,139,139,271]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node296
  · rw [show (2173799546601/2069670920192 : ℚ) / ratio 271 = (589099677128871/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node303

set_option maxRecDepth 8192 in
private theorem forbid11_node305 : ¬feasible forbid11 [17,47,61,103,127,139,139,191] 278 (138398571133597/132458938892288 : ℚ) := by
  apply advance_interval (front := 366) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node306 : ¬feasible forbid11 [17,47,61,103,127,139,191,277] 278 (275801469093571/264917877784576 : ℚ) := by
  apply advance_interval (front := 385) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_17 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node307 : ¬feasible forbid11 [17,47,61,103,127,139,139,191] 272 (138398571133597/132458938892288 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [17,47,61,103,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node305
  · rw [show (138398571133597/132458938892288 : ℚ) / ratio 277 = (275801469093571/264917877784576 : ℚ) by decide +kernel]
    exact forbid11_node306

set_option maxRecDepth 8192 in
private theorem forbid11_node308 : ¬feasible forbid11 [47,61,103,127,139,139,191,271] 278 (37506012777204787/36028831378702336 : ℚ) := by
  apply advance_interval (front := 387) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_271 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node309 : ¬feasible forbid11 [47,61,103,127,139,191,271,277] 278 (74742198124357741/72057662757404672 : ℚ) := by
  apply advance_interval (front := 414) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_271 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node310 : ¬feasible forbid11 [47,61,103,127,139,139,191,271] 272 (37506012777204787/36028831378702336 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [47,61,103,127,139,191,271,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node308
  · rw [show (37506012777204787/36028831378702336 : ℚ) / ratio 277 = (74742198124357741/72057662757404672 : ℚ) by decide +kernel]
    exact forbid11_node309

set_option maxRecDepth 8192 in
private theorem forbid11_node311 : ¬feasible forbid11 [17,47,61,103,127,139,139,191] 192 (138398571133597/132458938892288 : ℚ) := by
  apply advance_interval (front := 271) (by decide) (by decide +kernel)
  apply branch (next := [47,61,103,127,139,139,191,271]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node307
  · rw [show (138398571133597/132458938892288 : ℚ) / ratio 271 = (37506012777204787/36028831378702336 : ℚ) by decide +kernel]
    exact forbid11_node310

set_option maxRecDepth 8192 in
private theorem forbid11_node312 : ¬feasible forbid11 [3,17,47,61,103,127,139,139] 128 (2173799546601/2069670920192 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [17,47,61,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node304
  · rw [show (2173799546601/2069670920192 : ℚ) / ratio 191 = (138398571133597/132458938892288 : ℚ) by decide +kernel]
    exact forbid11_node311

set_option maxRecDepth 8192 in
private theorem forbid11_node313 : ¬feasible forbid11 [3,17,47,61,103,139,139] 104 (17116531863/16169304064 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,17,47,61,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node289
  · rw [show (17116531863/16169304064 : ℚ) / ratio 127 = (2173799546601/2069670920192 : ℚ) by decide +kernel]
    exact forbid11_node312

set_option maxRecDepth 8192 in
private theorem forbid11_node314 : ¬feasible forbid11 [3,13,17,47,61,139,139] 102 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,17,47,61,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node286
  · rw [show (2160338973/2021163008 : ℚ) / ratio 103 = (17116531863/16169304064 : ℚ) by decide +kernel]
    exact forbid11_node313

set_option maxRecDepth 8192 in
private theorem forbid11_node315 : ¬feasible forbid11 [13,47,61,101,139,139] 128 (72731412091/68719542272 : ℚ) := by
  apply advance_interval (front := 188) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node316 : ¬feasible forbid11 [13,47,61,101,127,139,139] 278 (9236889335557/8796101410816 : ℚ) := by
  apply advance_interval (front := 288) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node317 : ¬feasible forbid11 [13,47,61,101,127,139,277] 278 (18407326229851/17592202821632 : ℚ) := by
  apply advance_interval (front := 290) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node318 : ¬feasible forbid11 [13,47,61,101,127,139,139] 128 (9236889335557/8796101410816 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,101,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node316
  · rw [show (9236889335557/8796101410816 : ℚ) / ratio 277 = (18407326229851/17592202821632 : ℚ) by decide +kernel]
    exact forbid11_node317

set_option maxRecDepth 8192 in
private theorem forbid11_node319 : ¬feasible forbid11 [13,47,61,101,139,139] 104 (72731412091/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,101,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node315
  · rw [show (72731412091/68719542272 : ℚ) / ratio 127 = (9236889335557/8796101410816 : ℚ) by decide +kernel]
    exact forbid11_node318

set_option maxRecDepth 8192 in
private theorem forbid11_node320 : ¬feasible forbid11 [47,61,101,103,139,139] 128 (576256572721/549756338176 : ℚ) := by
  apply advance_interval (front := 248) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node321 : ¬feasible forbid11 [47,61,101,103,127,139,139] 278 (73184584735567/70368811286528 : ℚ) := by
  apply advance_interval (front := 360) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node322 : ¬feasible forbid11 [47,61,101,103,127,139,277] 278 (145842661667281/140737622573056 : ℚ) := by
  apply advance_interval (front := 379) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_101 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node323 : ¬feasible forbid11 [47,61,101,103,127,139,139] 128 (73184584735567/70368811286528 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [47,61,101,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node321
  · rw [show (73184584735567/70368811286528 : ℚ) / ratio 277 = (145842661667281/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node322

set_option maxRecDepth 8192 in
private theorem forbid11_node324 : ¬feasible forbid11 [47,61,101,103,139,139] 104 (576256572721/549756338176 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [47,61,101,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node320
  · rw [show (576256572721/549756338176 : ℚ) / ratio 127 = (73184584735567/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node323

set_option maxRecDepth 8192 in
private theorem forbid11_node325 : ¬feasible forbid11 [13,47,61,101,139,139] 102 (72731412091/68719542272 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [47,61,101,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node319
  · rw [show (72731412091/68719542272 : ℚ) / ratio 103 = (576256572721/549756338176 : ℚ) by decide +kernel]
    exact forbid11_node324

set_option maxRecDepth 8192 in
private theorem forbid11_node326 : ¬feasible forbid11 [3,13,17,47,61,139,139] 68 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 101) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,101,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node314
  · rw [show (2160338973/2021163008 : ℚ) / ratio 101 = (72731412091/68719542272 : ℚ) by decide +kernel]
    exact forbid11_node325

set_option maxRecDepth 8192 in
private theorem forbid11_node327 : ¬feasible forbid11 [3,13,47,61,67,139,139] 192 (144742711191/137439084544 : ℚ) := by
  apply advance_interval (front := 270) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node328 : ¬feasible forbid11 [13,47,61,67,139,139,191] 278 (9215285945827/8796101410816 : ℚ) := by
  apply advance_interval (front := 293) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node329 : ¬feasible forbid11 [13,47,61,67,139,191,277] 278 (18364274870461/17592202821632 : ℚ) := by
  apply advance_interval (front := 296) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node330 : ¬feasible forbid11 [13,47,61,67,139,139,191] 192 (9215285945827/8796101410816 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,67,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node328
  · rw [show (9215285945827/8796101410816 : ℚ) / ratio 277 = (18364274870461/17592202821632 : ℚ) by decide +kernel]
    exact forbid11_node329

set_option maxRecDepth 8192 in
private theorem forbid11_node331 : ¬feasible forbid11 [3,13,47,61,67,139,139] 128 (144742711191/137439084544 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,67,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node327
  · rw [show (144742711191/137439084544 : ℚ) / ratio 191 = (9215285945827/8796101410816 : ℚ) by decide +kernel]
    exact forbid11_node330

set_option maxRecDepth 8192 in
private theorem forbid11_node332 : ¬feasible forbid11 [3,13,47,61,67,127,139,139] 312 (18382324321257/17592202821632 : ℚ) := by
  apply advance_interval (front := 367) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node333 : ¬feasible forbid11 [47,61,67,127,139,139,311] 312 (146587252920793/140737622573056 : ℚ) := by
  apply advance_interval (front := 323) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_311 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node334 : ¬feasible forbid11 [3,13,47,61,67,127,139,139] 282 (18382324321257/17592202821632 : ℚ) := by
  apply advance_interval (front := 311) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,127,139,139,311]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node332
  · rw [show (18382324321257/17592202821632 : ℚ) / ratio 311 = (146587252920793/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node333

set_option maxRecDepth 8192 in
private theorem forbid11_node335 : ¬feasible forbid11 [13,61,67,127,139,139,281] 282 (36634277548037/35184405643264 : ℚ) := by
  apply advance_interval (front := 329) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node336 : ¬feasible forbid11 [3,13,47,61,67,127,139,139] 278 (18382324321257/17592202821632 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [13,61,67,127,139,139,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node334
  · rw [show (18382324321257/17592202821632 : ℚ) / ratio 281 = (36634277548037/35184405643264 : ℚ) by decide +kernel]
    exact forbid11_node335

set_option maxRecDepth 8192 in
private theorem forbid11_node337 : ¬feasible forbid11 [3,13,47,61,67,127,139,277] 384 (36632401704951/35184405643264 : ℚ) := by
  apply advance_interval (front := 385) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node338 : ¬feasible forbid11 [13,47,61,67,127,139,277,383] 384 (4676736617665411/4503603922337792 : ℚ) := by
  apply advance_interval (front := 385) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_383 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node339 : ¬feasible forbid11 [3,13,47,61,67,127,139,277] 312 (36632401704951/35184405643264 : ℚ) := by
  apply advance_interval (front := 383) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,67,127,139,277,383]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node337
  · rw [show (36632401704951/35184405643264 : ℚ) / ratio 383 = (4676736617665411/4503603922337792 : ℚ) by decide +kernel]
    exact forbid11_node338

set_option maxRecDepth 8192 in
private theorem forbid11_node340 : ¬feasible forbid11 [47,61,67,127,139,277,311] 312 (292119921288199/281475245146112 : ℚ) := by
  apply advance_interval (front := 334) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_311 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node341 : ¬feasible forbid11 [3,13,47,61,67,127,139,277] 282 (36632401704951/35184405643264 : ℚ) := by
  apply advance_interval (front := 311) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,127,139,277,311]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node339
  · rw [show (36632401704951/35184405643264 : ℚ) / ratio 311 = (292119921288199/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node340

set_option maxRecDepth 8192 in
private theorem forbid11_node342 : ¬feasible forbid11 [13,61,67,127,139,277,281] 282 (73004999142491/70368811286528 : ℚ) := by
  apply advance_interval (front := 342) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node343 : ¬feasible forbid11 [3,13,47,61,67,127,139,277] 278 (36632401704951/35184405643264 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [13,61,67,127,139,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node341
  · rw [show (36632401704951/35184405643264 : ℚ) / ratio 281 = (73004999142491/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node342

set_option maxRecDepth 8192 in
private theorem forbid11_node344 : ¬feasible forbid11 [3,13,47,61,67,127,139,139] 192 (18382324321257/17592202821632 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,61,67,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node336
  · rw [show (18382324321257/17592202821632 : ℚ) / ratio 277 = (36632401704951/35184405643264 : ℚ) by decide +kernel]
    exact forbid11_node343

set_option maxRecDepth 8192 in
private theorem forbid11_node345 : ¬feasible forbid11 [13,47,61,67,127,139,139,191] 278 (1170341315120029/1125900980584448 : ℚ) := by
  apply advance_interval (front := 417) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node346 : ¬feasible forbid11 [13,47,61,67,127,139,191,277] 278 (2332262908548547/2251801961168896 : ℚ) := by
  apply advance_interval (front := 449) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_13 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node347 : ¬feasible forbid11 [13,47,61,67,127,139,139,191] 192 (1170341315120029/1125900980584448 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,67,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node345
  · rw [show (1170341315120029/1125900980584448 : ℚ) / ratio 277 = (2332262908548547/2251801961168896 : ℚ) by decide +kernel]
    exact forbid11_node346

set_option maxRecDepth 8192 in
private theorem forbid11_node348 : ¬feasible forbid11 [3,13,47,61,67,127,139,139] 128 (18382324321257/17592202821632 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [13,47,61,67,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node344
  · rw [show (18382324321257/17592202821632 : ℚ) / ratio 191 = (1170341315120029/1125900980584448 : ℚ) by decide +kernel]
    exact forbid11_node347

set_option maxRecDepth 8192 in
private theorem forbid11_node349 : ¬feasible forbid11 [3,13,47,61,67,139,139] 104 (144742711191/137439084544 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,61,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node331
  · rw [show (144742711191/137439084544 : ℚ) / ratio 127 = (18382324321257/17592202821632 : ℚ) by decide +kernel]
    exact forbid11_node348

set_option maxRecDepth 8192 in
private theorem forbid11_node350 : ¬feasible forbid11 [3,47,61,67,103,139,139] 282 (1146807634821/1099512676352 : ℚ) := by
  apply advance_interval (front := 335) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node351 : ¬feasible forbid11 [61,67,103,139,139,281] 282 (2285481882161/2199025352704 : ℚ) := by
  apply advance_interval (front := 288) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_281 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node352 : ¬feasible forbid11 [3,47,61,67,103,139,139] 278 (1146807634821/1099512676352 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,139,139,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node350
  · rw [show (1146807634821/1099512676352 : ℚ) / ratio 281 = (2285481882161/2199025352704 : ℚ) by decide +kernel]
    exact forbid11_node351

set_option maxRecDepth 8192 in
private theorem forbid11_node353 : ¬feasible forbid11 [3,47,61,67,103,139,277] 282 (2285364855003/2199025352704 : ℚ) := by
  apply advance_interval (front := 347) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node354 : ¬feasible forbid11 [61,67,103,139,277,281] 282 (4554521448623/4398050705408 : ℚ) := by
  apply advance_interval (front := 291) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node355 : ¬feasible forbid11 [3,47,61,67,103,139,277] 278 (2285364855003/2199025352704 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,139,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node353
  · rw [show (2285364855003/2199025352704 : ℚ) / ratio 281 = (4554521448623/4398050705408 : ℚ) by decide +kernel]
    exact forbid11_node354

set_option maxRecDepth 8192 in
private theorem forbid11_node356 : ¬feasible forbid11 [3,47,61,67,103,139,139] 192 (1146807634821/1099512676352 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,67,103,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node352
  · rw [show (1146807634821/1099512676352 : ℚ) / ratio 277 = (2285364855003/2199025352704 : ℚ) by decide +kernel]
    exact forbid11_node355

set_option maxRecDepth 8192 in
private theorem forbid11_node357 : ¬feasible forbid11 [47,61,67,103,139,139,191] 278 (73013419416937/70368811286528 : ℚ) := by
  apply advance_interval (front := 383) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node358 : ¬feasible forbid11 [47,61,67,103,139,191,277] 278 (145501562435191/140737622573056 : ℚ) := by
  apply advance_interval (front := 409) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node359 : ¬feasible forbid11 [47,61,67,103,139,139,191] 192 (73013419416937/70368811286528 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node357
  · rw [show (73013419416937/70368811286528 : ℚ) / ratio 277 = (145501562435191/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node358

set_option maxRecDepth 8192 in
private theorem forbid11_node360 : ¬feasible forbid11 [3,47,61,67,103,139,139] 128 (1146807634821/1099512676352 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node356
  · rw [show (1146807634821/1099512676352 : ℚ) / ratio 191 = (73013419416937/70368811286528 : ℚ) by decide +kernel]
    exact forbid11_node359

set_option maxRecDepth 8192 in
private theorem forbid11_node361 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 402 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 471) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node362 : ¬feasible forbid11 [47,61,103,127,139,139,401] 402 (290564539395667/281475245146112 : ℚ) := by
  apply advance_interval (front := 414) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_401 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node363 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 384 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 401) (by decide) (by decide +kernel)
  apply branch (next := [47,61,103,127,139,139,401]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node361
  · rw [show (145644569622267/140737622573056 : ℚ) / ratio 401 = (290564539395667/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node362

set_option maxRecDepth 8192 in
private theorem forbid11_node364 : ¬feasible forbid11 [47,61,67,103,127,139,139,383] 384 (18593956721776087/18014415689351168 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_383 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node365 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 282 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 383) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,127,139,139,383]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node363
  · rw [show (145644569622267/140737622573056 : ℚ) / ratio 383 = (18593956721776087/18014415689351168 : ℚ) by decide +kernel]
    exact forbid11_node364

set_option maxRecDepth 8192 in
private theorem forbid11_node366 : ¬feasible forbid11 [61,67,103,127,139,139,281] 282 (290256199034447/281475245146112 : ℚ) := by
  apply advance_interval (front := 447) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node367 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 278 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,127,139,139,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node365
  · rw [show (145644569622267/140737622573056 : ℚ) / ratio 281 = (290256199034447/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node366

set_option maxRecDepth 8192 in
private theorem forbid11_node368 : ¬feasible forbid11 [3,47,61,67,103,127,139,277] 488 (290241336585381/281475245146112 : ℚ) := by
  apply advance_interval (front := 523) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node369 : ¬feasible forbid11 [3,47,67,103,127,139,277,487] 488 (2317172637984927/2251801961168896 : ℚ) := by
  apply advance_interval (front := 530) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_3 (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_487 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node370 : ¬feasible forbid11 [3,47,61,67,103,127,139,277] 402 (290241336585381/281475245146112 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [3,47,67,103,127,139,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node368
  · rw [show (290241336585381/281475245146112 : ℚ) / ratio 487 = (2317172637984927/2251801961168896 : ℚ) by decide +kernel]
    exact forbid11_node369

set_option maxRecDepth 8192 in
private theorem forbid11_node371 : ¬feasible forbid11 [47,61,103,127,139,277,401] 402 (579038686421581/562950490292224 : ℚ) := by
  apply advance_interval (front := 459) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_401 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node372 : ¬feasible forbid11 [3,47,61,67,103,127,139,277] 384 (290241336585381/281475245146112 : ℚ) := by
  apply advance_interval (front := 401) (by decide) (by decide +kernel)
  apply branch (next := [47,61,103,127,139,277,401]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node370
  · rw [show (290241336585381/281475245146112 : ℚ) / ratio 401 = (579038686421581/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node371

set_option maxRecDepth 8192 in
private theorem forbid11_node373 : ¬feasible forbid11 [47,61,67,103,127,139,277,383] 488 (37054143970733641/36028831378702336 : ℚ) := by
  apply advance_interval (front := 557) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_383 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node374 : ¬feasible forbid11 [47,67,103,127,139,277,383,487] 488 (295825706782742347/288230651029618688 : ℚ) := by
  apply advance_interval (front := 570) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_383 (add_slot prime_slot_487 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node375 : ¬feasible forbid11 [47,61,67,103,127,139,277,383] 384 (37054143970733641/36028831378702336 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [47,67,103,127,139,277,383,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node373
  · rw [show (37054143970733641/36028831378702336 : ℚ) / ratio 487 = (295825706782742347/288230651029618688 : ℚ) by decide +kernel]
    exact forbid11_node374

set_option maxRecDepth 8192 in
private theorem forbid11_node376 : ¬feasible forbid11 [3,47,61,67,103,127,139,277] 282 (290241336585381/281475245146112 : ℚ) := by
  apply advance_interval (front := 383) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,127,139,277,383]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node372
  · rw [show (290241336585381/281475245146112 : ℚ) / ratio 383 = (37054143970733641/36028831378702336 : ℚ) by decide +kernel]
    exact forbid11_node375

set_option maxRecDepth 8192 in
private theorem forbid11_node377 : ¬feasible forbid11 [61,67,103,127,139,277,281] 488 (578424223975121/562950490292224 : ℚ) := by
  apply advance_interval (front := 509) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node378 : ¬feasible forbid11 [67,103,127,139,277,281,487] 488 (4617911427473507/4503603922337792 : ℚ) := by
  apply advance_interval (front := 515) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_277 (add_slot prime_slot_281 (add_slot prime_slot_487 no_slots))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node379 : ¬feasible forbid11 [61,67,103,127,139,277,281] 282 (578424223975121/562950490292224 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [67,103,127,139,277,281,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node377
  · rw [show (578424223975121/562950490292224 : ℚ) / ratio 487 = (4617911427473507/4503603922337792 : ℚ) by decide +kernel]
    exact forbid11_node378

set_option maxRecDepth 8192 in
private theorem forbid11_node380 : ¬feasible forbid11 [3,47,61,67,103,127,139,277] 278 (290241336585381/281475245146112 : ℚ) := by
  apply advance_interval (front := 281) (by decide) (by decide +kernel)
  apply branch (next := [61,67,103,127,139,277,281]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node376
  · rw [show (290241336585381/281475245146112 : ℚ) / ratio 281 = (578424223975121/562950490292224 : ℚ) by decide +kernel]
    exact forbid11_node379

set_option maxRecDepth 8192 in
private theorem forbid11_node381 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 192 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,67,103,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node367
  · rw [show (145644569622267/140737622573056 : ℚ) / ratio 277 = (290241336585381/281475245146112 : ℚ) by decide +kernel]
    exact forbid11_node380

set_option maxRecDepth 8192 in
private theorem forbid11_node382 : ¬feasible forbid11 [47,61,67,103,127,139,139,191] 488 (9272704265950999/9007207844675584 : ℚ) := by
  apply advance_interval (front := 556) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node383 : ¬feasible forbid11 [47,67,103,127,139,139,191,487] 488 (74029622582264533/72057662757404672 : ℚ) := by
  apply advance_interval (front := 568) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_487 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node384 : ¬feasible forbid11 [47,61,67,103,127,139,139,191] 278 (9272704265950999/9007207844675584 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [47,67,103,127,139,139,191,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node382
  · rw [show (9272704265950999/9007207844675584 : ℚ) / ratio 487 = (74029622582264533/72057662757404672 : ℚ) by decide +kernel]
    exact forbid11_node383

set_option maxRecDepth 8192 in
private theorem forbid11_node385 : ¬feasible forbid11 [47,61,67,103,127,139,191,277] 488 (18478698429269257/18014415689351168 : ℚ) := by
  apply advance_interval (front := 636) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_61 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node386 : ¬feasible forbid11 [47,67,103,127,139,191,277,487] 488 (147526657951707019/144115325514809344 : ℚ) := by
  apply advance_interval (front := 665) (by decide) (by decide +kernel)
  apply close_cost (by decide) (add_slot prime_slot_47 (add_slot prime_slot_67 (add_slot prime_slot_103 (add_slot prime_slot_127 (add_slot prime_slot_139 (add_slot prime_slot_191 (add_slot prime_slot_277 (add_slot prime_slot_487 no_slots)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem forbid11_node387 : ¬feasible forbid11 [47,61,67,103,127,139,191,277] 278 (18478698429269257/18014415689351168 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [47,67,103,127,139,191,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node385
  · rw [show (18478698429269257/18014415689351168 : ℚ) / ratio 487 = (147526657951707019/144115325514809344 : ℚ) by decide +kernel]
    exact forbid11_node386

set_option maxRecDepth 8192 in
private theorem forbid11_node388 : ¬feasible forbid11 [47,61,67,103,127,139,139,191] 192 (9272704265950999/9007207844675584 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,127,139,191,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node384
  · rw [show (9272704265950999/9007207844675584 : ℚ) / ratio 277 = (18478698429269257/18014415689351168 : ℚ) by decide +kernel]
    exact forbid11_node387

set_option maxRecDepth 8192 in
private theorem forbid11_node389 : ¬feasible forbid11 [3,47,61,67,103,127,139,139] 128 (145644569622267/140737622573056 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [47,61,67,103,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node381
  · rw [show (145644569622267/140737622573056 : ℚ) / ratio 191 = (9272704265950999/9007207844675584 : ℚ) by decide +kernel]
    exact forbid11_node388

set_option maxRecDepth 8192 in
private theorem forbid11_node390 : ¬feasible forbid11 [3,47,61,67,103,139,139] 104 (1146807634821/1099512676352 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,67,103,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node360
  · rw [show (1146807634821/1099512676352 : ℚ) / ratio 127 = (145644569622267/140737622573056 : ℚ) by decide +kernel]
    exact forbid11_node389

set_option maxRecDepth 8192 in
private theorem forbid11_node391 : ¬feasible forbid11 [3,13,47,61,67,139,139] 68 (144742711191/137439084544 : ℚ) := by
  apply advance_interval (front := 103) (by decide) (by decide +kernel)
  apply branch (next := [3,47,61,67,103,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node349
  · rw [show (144742711191/137439084544 : ℚ) / ratio 103 = (1146807634821/1099512676352 : ℚ) by decide +kernel]
    exact forbid11_node390

set_option maxRecDepth 8192 in
private theorem forbid11_node392 : ¬feasible forbid11 [3,13,17,47,61,139,139] 62 (2160338973/2021163008 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [3,13,47,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node326
  · rw [show (2160338973/2021163008 : ℚ) / ratio 67 = (144742711191/137439084544 : ℚ) by decide +kernel]
    exact forbid11_node391

set_option maxRecDepth 8192 in
private theorem forbid11_node393 : ¬feasible forbid11 [3,13,17,31,47,139,139] 48 (1097877183/1010581504 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,13,17,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node271
  · rw [show (1097877183/1010581504 : ℚ) / ratio 61 = (2160338973/2021163008 : ℚ) by decide +kernel]
    exact forbid11_node392

set_option maxRecDepth 8192 in
private theorem forbid11_node394 : ¬feasible forbid11 [3,3,13,17,31,139,139] 32 (70077267/63161344 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,13,17,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node230
  · rw [show (70077267/63161344 : ℚ) / ratio 47 = (1097877183/1010581504 : ℚ) by decide +kernel]
    exact forbid11_node393

set_option maxRecDepth 8192 in
private theorem forbid11_node395 : ¬feasible forbid11 [3,3,13,17,139,139] 18 (2260557/1973792 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node131
  · rw [show (2260557/1973792 : ℚ) / ratio 31 = (70077267/63161344 : ℚ) by decide +kernel]
    exact forbid11_node394

set_option maxRecDepth 8192 in
private theorem forbid11_node396 : ¬feasible forbid11 [3,3,3,3,13,139,139] 14 (20345013/16777232 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,3,13,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node118
  · rw [show (20345013/16777232 : ℚ) / ratio 17 = (2260557/1973792 : ℚ) by decide +kernel]
    exact forbid11_node395

set_option maxRecDepth 8192 in
private theorem forbid11_node397 : ¬feasible forbid11 [3,3,3,3,7,139,139] 8 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 13) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,3,13,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node67
  · rw [show (10955007/8388616 : ℚ) / ratio 13 = (20345013/16777232 : ℚ) by decide +kernel]
    exact forbid11_node396

set_option maxRecDepth 8192 in
private theorem forbid11_node398 : ¬feasible forbid11 [3,3,3,3,139,139] 4 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 7) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,3,7,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid11_node16
  · rw [show (1565001/1048577 : ℚ) / ratio 7 = (10955007/8388616 : ℚ) by decide +kernel]
    exact forbid11_node397

end Core139

namespace Core139

/-- The eight-prime cancellation for the core 3^7 · 139^2 leaves this equation.
The bound uses every remaining prime, without a size or residue restriction. -/
theorem forces_seven_and_eleven {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) :
    7 ∈ P ∧ 11 ∈ P := by
  have shift : (∏ p ∈ P,(p+1)) ∣ 2^(a+1)*1565001*(∏ p ∈ P,p) := by
    rw [←balance]
    exact dvd_mul_left _ _
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := by
    exact Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have hsplit : (∏ p ∈ P,ratio p)*(∏ p ∈ P,(p:ℚ)) = ∏ p ∈ P,((p:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    exact div_mul_cancel₀ _ (by exact_mod_cast (pr p hp).1.ne_zero)
  have balQ : ((2:ℚ)^a+1)*2^21*(∏ p ∈ P,((p:ℚ)+1)) = 2^(a+1)*1565001*(∏ p ∈ P,(p:ℚ)) := by
    have z := congrArg (fun x : ℕ => (x : ℚ)) balance
    push_cast at z
    exact z
  rw [←hsplit,pow_succ (2:ℚ) a] at balQ
  have ratio_eq : (((2:ℚ)^a+1)*2^21)*(∏ p ∈ P, ratio p) = (2^a*2)*1565001 := by
    apply mul_right_cancel₀ hprod.ne'
    rwa [mul_assoc] 
  have large : (2:ℚ)^20 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have need : (1565001/1048577:ℚ) ≤ ∏ p ∈ P,ratio p := by
    have pos : 0 < ((2:ℚ)^a+1)*2^21 := by positivity
    apply (le_of_mul_le_mul_left _ pos)
    rw [ratio_eq]
    norm_num at large ⊢
    linarith
  let L : List ℕ := [3,3,3,3,139,139]
  have heq : L.prod = 1565001 := by decide
  have base (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 < p ∧ ¬p ∣ L.prod := by
    obtain ⟨prime,excluded⟩ := pr p hp
    have p2 : p ≠ 2 := fun e => excluded (by simp [e])
    have p3 : p ≠ 3 := fun e => excluded (by simp [e])
    have p139 : p ≠ 139 := fun e => excluded (by simp [e])
    refine ⟨prime,by have := prime.two_le; omega,?_⟩
    intro hd
    have factors := prime_slot prime (L:=L) (by decide) hd
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at factors
    tauto
  have witness (F : Finset ℕ) (hh : ∀ p ∈ P, p ∉ F) :
      feasible F [3,3,3,3,139,139] 4 (1565001/1048577:ℚ) := by
    refine ⟨a+1,P,fun p hp => ?_,?_,need⟩
    · obtain ⟨prime,big,coprime⟩ := base p hp
      exact ⟨prime,big,big,hh p hp,coprime⟩
    · simpa only [←heq] using shift
  constructor
  · by_contra h
    apply forbid7_node12
    apply witness
    intro p hp hF
    have e : forbid7 = insert 7 ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by decide
    rw [e,Finset.mem_insert] at hF
    exact hF.elim (fun eq => h (eq ▸ hp)) (pr p hp).2
  · by_contra h
    apply forbid11_node398
    apply witness
    intro p hp hF
    have e : forbid11 = insert 11 ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by decide
    rw [e,Finset.mem_insert] at hF
    exact hF.elim (fun eq => h (eq ▸ hp)) (pr p hp).2

end Core139

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a P ha hP hbalance
  exact Core139.forces_seven_and_eleven ha hP hbalance
