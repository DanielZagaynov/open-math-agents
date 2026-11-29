import Mathlib

/-! The exact unitary-perfect equation with odd powerful core 3^7·139² forces 13
in the squarefree support if the exponent of 2 is at least 20 and is odd, is
4 modulo 8, or is 8 modulo 16. See Erdos1052Core139.support_thirteen.

The eight-prime cancellation is due to the project's previous fixed-core work.
We use the forest bound from the proof that 7 and 11 are forced in this core.
Here the binary factors 3, 17, and 257 give three separate contradictions
when 13 is absent. Removing the already-paid chains of primes before the
search leaves 99, 117, and 51 states. Each terminal bound covers primes
of unrestricted size. All finite decisions are checked by the Lean kernel. -/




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

def climb (F : Finset ℕ) (q i : ℕ) : ℕ → ℕ
  | 0 => i
  | n+1 => if 2*q*i-1 ∈ F ∨ ¬ (2*q*i-1).Prime then climb F q (i+1) n else i

def floorFor (F : Finset ℕ) (cut q : ℕ) : ℕ :=
  max cut (2*q*climb F q (cut/(2*q)+1) 4-1)

private theorem climb_le {F : Finset ℕ} {q j i : ℕ} (hj : (2*q*j-1).Prime)
    (notF : 2*q*j-1 ∉ F) (hi : i ≤ j) (n : ℕ) : climb F q i n ≤ j := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    rw [climb]
    split
    next h =>
      apply ih
      have : i ≠ j := by rintro rfl; exact h.elim notF (fun h => h hj)
      omega
    next => exact hi

private theorem floor_below {F : Finset ℕ} {cut q p : ℕ} (prime : p.Prime)
    (notF : p ∉ F) (hcut : cut ≤ p) (hq : 0<q) (dv : 2*q ∣ p+1) :
    floorFor F cut q ≤ p := by
  obtain ⟨j,hj⟩ := dv
  have val : 2*q*j-1 = p := by omega
  have base : cut/(2*q)+1 ≤ j := by
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*q)).mpr
    rw [Nat.mul_comm j,←hj]
    omega
  have bound := climb_le (F:=F) (q:=q) (j:=j) (val ▸ prime) (val ▸ notF) base 4
  exact max_le hcut (by have := Nat.mul_le_mul_left (2*q) bound; omega)


def charge (F : Finset ℕ) (cut : ℕ) (slots : List ℕ) : ℚ :=
  (slots.map (fun q => potential (floorFor F cut q))).prod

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

theorem charge_one (F : Finset ℕ) {cut : ℕ} (hc : 2 ≤ cut) (slots : List ℕ) : 1 ≤ charge F cut slots := by
  induction slots with
  | nil => simp [charge]
  | cons q L ih =>
    change 1 ≤ potential (floorFor F cut q) * charge F cut L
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
theorem smooth_charge (F : Finset ℕ) {cut : ℕ} (hc : 2 ≤ cut) (E : Finset ℕ) (slots : List ℕ)
    (hL : ∀ q ∈ slots, q.Prime ∧ 3 ≤ q)
    (hE : ∀ p ∈ E, p.Prime ∧ 3 < p ∧ cut ≤ p ∧ p ∉ F ∧ oddShift p ≠ 1)
    (H : (∏ p ∈ E, oddShift p) ∣ slots.prod) : (∏ p ∈ E, potential p) ≤ charge F cut slots := by
  classical
  induction E using Finset.induction_on generalizing slots with
  | empty => simpa using charge_one F hc slots
  | @insert p E hp ih =>
    obtain ⟨pp,hp3,lower,out,hnot⟩ := hE p (by simp)
    rw [Finset.prod_insert hp] at H ⊢
    let q := (oddShift p).minFac
    have prime : q.Prime := Nat.minFac_prime hnot
    have dodd : q ∣ oddShift p := Nat.minFac_dvd _
    have dvd : q ∣ slots.prod := (dvd_mul_of_dvd_left dodd _).trans H
    have qm := prime_slot prime (fun x hx => (hL x hx).1) dvd
    have perm := List.perm_cons_erase qm
    have peq : q * (slots.erase q).prod = slots.prod := perm.prod_eq.symm
    have cutq : floorFor F cut q ≤ p := by
      have dq : q ∣ p+1 := dodd.trans (Nat.ordCompl_dvd _ _)
      have d2 : 2 ∣ p+1 := by obtain ⟨i,h⟩ := pp.odd_of_ne_two (by omega); exact ⟨i+1,by omega⟩
      have hcq : Nat.Coprime 2 q :=
        (Nat.coprime_primes Nat.prime_two prime).mpr (by have := (hL q qm).2; omega)
      exact floor_below pp out lower prime.pos (hcq.mul_dvd_of_dvd_of_dvd d2 dq)
    obtain ⟨u,hu⟩ := dodd
    have rest : (∏ v ∈ E, oddShift v) ∣ (slots.erase q).prod := by
      rw [← peq, hu, Nat.mul_assoc] at H
      exact (dvd_mul_left _ _).trans (Nat.dvd_of_mul_dvd_mul_left prime.pos H)
    have tail := ih (slots.erase q) (fun x hx => hL x (List.mem_of_mem_erase hx))
      (fun x hx => hE x (Finset.mem_insert_of_mem hx)) rest
    have hcharge : potential (floorFor F cut q) * charge F cut (slots.erase q) = charge F cut slots :=
      (perm.map (fun v => potential (floorFor F cut v))).prod_eq.symm
    rw [← hcharge]
    apply mul_le_mul (cost_mono (hc.trans (le_max_left _ _)) cutq) tail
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
    (bad : mersenneCost cut * charge F cut slots < need) : ¬feasible F slots cut need := by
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
  have cb := smooth_charge F hc (E \ M) slots hs (fun p hp => by
    obtain ⟨he,hm⟩ := Finset.mem_sdiff.mp hp
    have actual := pp p (sub he)
    exact ⟨actual.1,actual.2.1,actual.2.2.1,actual.2.2.2.1,fun e => hm (Finset.mem_filter.mpr ⟨he,e⟩)⟩) rest
  have ge : (∏ p ∈ E,potential p) ≤ mersenneCost cut * charge F cut slots := by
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

private theorem list_primes_bool (L : List ℕ)
    (h : L.all (fun q => decide (q.Prime ∧ 3 ≤ q)) = true) :
    ∀ q ∈ L, q.Prime ∧ 3 ≤ q := fun q hq =>
  of_decide_eq_true ((List.all_eq_true.mp h) q hq)


private def forbid3 : Finset ℕ := {2,3,5,13,19,23,137,139,151,547,4831,9661}

set_option maxRecDepth 30000 in
private theorem forbid3_node2 : ¬feasible forbid3 [3,3,3,139,139] 18 (1565001/1048577 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node3 : ¬feasible forbid3 [3,17,139,139] 18 (173889/123362 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node4 : ¬feasible forbid3 [3,3,3,139,139] 12 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node2
  · rw [show (1565001/1048577 : ℚ) / ratio 17 = (173889/123362 : ℚ) by decide +kernel]
    exact forbid3_node3

set_option maxRecDepth 30000 in
private theorem forbid3_node5 : ¬feasible forbid3 [3,3,11,139,139] 18 (5738337/4194308 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node6 : ¬feasible forbid3 [11,17,139,139] 18 (637593/493448 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node7 : ¬feasible forbid3 [3,3,11,139,139] 12 (5738337/4194308 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [11,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node5
  · rw [show (5738337/4194308 : ℚ) / ratio 17 = (637593/493448 : ℚ) by decide +kernel]
    exact forbid3_node6

set_option maxRecDepth 30000 in
private theorem forbid3_node8 : ¬feasible forbid3 [3,3,3,139,139] 8 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 11) (by decide) (by decide +kernel)
  apply branch (next := [3,3,11,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node4
  · rw [show (1565001/1048577 : ℚ) / ratio 11 = (5738337/4194308 : ℚ) by decide +kernel]
    exact forbid3_node7

set_option maxRecDepth 30000 in
private theorem forbid3_node9 : ¬feasible forbid3 [3,3,3,7,139,139] 32 (10955007/8388616 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node10 : ¬feasible forbid3 [3,3,3,7,31,139,139] 42 (339605217/268435712 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node11 : ¬feasible forbid3 [3,3,31,41,139,139] 42 (663038757/536871424 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node12 : ¬feasible forbid3 [3,3,3,7,31,139,139] 32 (339605217/268435712 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,3,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node10
  · rw [show (339605217/268435712 : ℚ) / ratio 41 = (663038757/536871424 : ℚ) by decide +kernel]
    exact forbid3_node11

set_option maxRecDepth 30000 in
private theorem forbid3_node13 : ¬feasible forbid3 [3,3,3,7,139,139] 18 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,7,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node9
  · rw [show (10955007/8388616 : ℚ) / ratio 31 = (339605217/268435712 : ℚ) by decide +kernel]
    exact forbid3_node12

set_option maxRecDepth 30000 in
private theorem forbid3_node14 : ¬feasible forbid3 [3,7,17,139,139] 32 (1217223/986896 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node15 : ¬feasible forbid3 [3,7,17,31,139,139] 42 (37733913/31580672 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node16 : ¬feasible forbid3 [17,31,41,139,139] 42 (73670973/63161344 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node17 : ¬feasible forbid3 [3,7,17,31,139,139] 32 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [17,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node15
  · rw [show (37733913/31580672 : ℚ) / ratio 41 = (73670973/63161344 : ℚ) by decide +kernel]
    exact forbid3_node16

set_option maxRecDepth 30000 in
private theorem forbid3_node18 : ¬feasible forbid3 [3,7,17,139,139] 18 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,7,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node14
  · rw [show (1217223/986896 : ℚ) / ratio 31 = (37733913/31580672 : ℚ) by decide +kernel]
    exact forbid3_node17

set_option maxRecDepth 30000 in
private theorem forbid3_node19 : ¬feasible forbid3 [3,3,3,7,139,139] 12 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [3,7,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node13
  · rw [show (10955007/8388616 : ℚ) / ratio 17 = (1217223/986896 : ℚ) by decide +kernel]
    exact forbid3_node18

set_option maxRecDepth 30000 in
private theorem forbid3_node20 : ¬feasible forbid3 [3,3,7,11,139,139] 44 (40168359/33554464 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node21 : ¬feasible forbid3 [3,3,7,43,139,139] 44 (157021767/134217856 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node22 : ¬feasible forbid3 [3,3,7,11,139,139] 42 (40168359/33554464 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node20
  · rw [show (40168359/33554464 : ℚ) / ratio 43 = (157021767/134217856 : ℚ) by decide +kernel]
    exact forbid3_node21

set_option maxRecDepth 30000 in
private theorem forbid3_node23 : ¬feasible forbid3 [3,11,41,139,139] 42 (78423939/67108928 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node24 : ¬feasible forbid3 [3,3,7,11,139,139] 32 (40168359/33554464 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,11,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node22
  · rw [show (40168359/33554464 : ℚ) / ratio 41 = (78423939/67108928 : ℚ) by decide +kernel]
    exact forbid3_node23

set_option maxRecDepth 30000 in
private theorem forbid3_node25 : ¬feasible forbid3 [3,3,7,11,31,139,139] 62 (1245219129/1073742848 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node26 : ¬feasible forbid3 [3,3,7,11,61,139,139] 72 (2450269899/2147485696 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node27 : ¬feasible forbid3 [7,11,61,71,139,139] 72 (19329906981/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node28 : ¬feasible forbid3 [3,3,7,11,61,139,139] 62 (2450269899/2147485696 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [7,11,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node26
  · rw [show (2450269899/2147485696 : ℚ) / ratio 71 = (19329906981/17179885568 : ℚ) by decide +kernel]
    exact forbid3_node27

set_option maxRecDepth 30000 in
private theorem forbid3_node29 : ¬feasible forbid3 [3,3,7,11,31,139,139] 48 (1245219129/1073742848 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,11,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node25
  · rw [show (1245219129/1073742848 : ℚ) / ratio 61 = (2450269899/2147485696 : ℚ) by decide +kernel]
    exact forbid3_node28

set_option maxRecDepth 30000 in
private theorem forbid3_node30 : ¬feasible forbid3 [3,7,11,31,47,139,139] 62 (19508433021/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node31 : ¬feasible forbid3 [3,7,11,47,61,139,139] 62 (38387561751/34359771136 : ℚ) := by
  apply advance_interval (front := 72) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node32 : ¬feasible forbid3 [3,7,11,31,47,139,139] 48 (19508433021/17179885568 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node30
  · rw [show (19508433021/17179885568 : ℚ) / ratio 61 = (38387561751/34359771136 : ℚ) by decide +kernel]
    exact forbid3_node31

set_option maxRecDepth 30000 in
private theorem forbid3_node33 : ¬feasible forbid3 [3,3,7,11,31,139,139] 44 (1245219129/1073742848 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node29
  · rw [show (1245219129/1073742848 : ℚ) / ratio 47 = (19508433021/17179885568 : ℚ) by decide +kernel]
    exact forbid3_node32

set_option maxRecDepth 30000 in
private theorem forbid3_node34 : ¬feasible forbid3 [3,3,7,31,43,139,139] 62 (4867674777/4294971392 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node35 : ¬feasible forbid3 [3,3,7,43,61,139,139] 84 (9578327787/8589942784 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node36 : ¬feasible forbid3 [3,43,61,83,139,139] 84 (37857200301/34359771136 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node37 : ¬feasible forbid3 [3,3,7,43,61,139,139] 72 (9578327787/8589942784 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [3,43,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node35
  · rw [show (9578327787/8589942784 : ℚ) / ratio 83 = (37857200301/34359771136 : ℚ) by decide +kernel]
    exact forbid3_node36

set_option maxRecDepth 30000 in
private theorem forbid3_node38 : ¬feasible forbid3 [7,43,61,71,139,139] 72 (75562363653/68719542272 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node39 : ¬feasible forbid3 [3,3,7,43,61,139,139] 62 (9578327787/8589942784 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [7,43,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node37
  · rw [show (9578327787/8589942784 : ℚ) / ratio 71 = (75562363653/68719542272 : ℚ) by decide +kernel]
    exact forbid3_node38

set_option maxRecDepth 30000 in
private theorem forbid3_node40 : ¬feasible forbid3 [3,3,7,31,43,139,139] 48 (4867674777/4294971392 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,43,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node34
  · rw [show (4867674777/4294971392 : ℚ) / ratio 61 = (9578327787/8589942784 : ℚ) by decide +kernel]
    exact forbid3_node39

set_option maxRecDepth 30000 in
private theorem forbid3_node41 : ¬feasible forbid3 [3,7,31,43,47,139,139] 62 (76260238173/68719542272 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node42 : ¬feasible forbid3 [3,7,43,47,61,139,139] 84 (150060468663/137439084544 : ℚ) := by
  apply advance_interval (front := 98) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node43 : ¬feasible forbid3 [43,47,61,83,139,139] 84 (593096138049/549756338176 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node44 : ¬feasible forbid3 [3,7,43,47,61,139,139] 62 (150060468663/137439084544 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [43,47,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node42
  · rw [show (150060468663/137439084544 : ℚ) / ratio 83 = (593096138049/549756338176 : ℚ) by decide +kernel]
    exact forbid3_node43

set_option maxRecDepth 30000 in
private theorem forbid3_node45 : ¬feasible forbid3 [3,7,31,43,47,139,139] 48 (76260238173/68719542272 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,43,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node41
  · rw [show (76260238173/68719542272 : ℚ) / ratio 61 = (150060468663/137439084544 : ℚ) by decide +kernel]
    exact forbid3_node44

set_option maxRecDepth 30000 in
private theorem forbid3_node46 : ¬feasible forbid3 [3,3,7,31,43,139,139] 44 (4867674777/4294971392 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,43,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node40
  · rw [show (4867674777/4294971392 : ℚ) / ratio 47 = (76260238173/68719542272 : ℚ) by decide +kernel]
    exact forbid3_node45

set_option maxRecDepth 30000 in
private theorem forbid3_node47 : ¬feasible forbid3 [3,3,7,11,31,139,139] 42 (1245219129/1073742848 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,31,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node33
  · rw [show (1245219129/1073742848 : ℚ) / ratio 43 = (4867674777/4294971392 : ℚ) by decide +kernel]
    exact forbid3_node46

set_option maxRecDepth 30000 in
private theorem forbid3_node48 : ¬feasible forbid3 [3,11,31,41,139,139] 48 (2431142109/2147485696 : ℚ) := by
  apply advance_interval (front := 60) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node49 : ¬feasible forbid3 [11,31,41,47,139,139] 48 (38087893041/34359771136 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node50 : ¬feasible forbid3 [3,11,31,41,139,139] 44 (2431142109/2147485696 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [11,31,41,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node48
  · rw [show (2431142109/2147485696 : ℚ) / ratio 47 = (38087893041/34359771136 : ℚ) by decide +kernel]
    exact forbid3_node49

set_option maxRecDepth 30000 in
private theorem forbid3_node51 : ¬feasible forbid3 [3,31,41,43,139,139] 62 (9503555517/8589942784 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node52 : ¬feasible forbid3 [3,41,43,61,139,139] 62 (18700544727/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node53 : ¬feasible forbid3 [3,31,41,43,139,139] 48 (9503555517/8589942784 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,41,43,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node51
  · rw [show (9503555517/8589942784 : ℚ) / ratio 61 = (18700544727/17179885568 : ℚ) by decide +kernel]
    exact forbid3_node52

set_option maxRecDepth 30000 in
private theorem forbid3_node54 : ¬feasible forbid3 [31,41,43,47,139,139] 62 (148889036433/137439084544 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node55 : ¬feasible forbid3 [41,43,47,61,139,139] 62 (292975200723/274878169088 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node56 : ¬feasible forbid3 [31,41,43,47,139,139] 48 (148889036433/137439084544 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [41,43,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node54
  · rw [show (148889036433/137439084544 : ℚ) / ratio 61 = (292975200723/274878169088 : ℚ) by decide +kernel]
    exact forbid3_node55

set_option maxRecDepth 30000 in
private theorem forbid3_node57 : ¬feasible forbid3 [3,31,41,43,139,139] 44 (9503555517/8589942784 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [31,41,43,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node53
  · rw [show (9503555517/8589942784 : ℚ) / ratio 47 = (148889036433/137439084544 : ℚ) by decide +kernel]
    exact forbid3_node56

set_option maxRecDepth 30000 in
private theorem forbid3_node58 : ¬feasible forbid3 [3,11,31,41,139,139] 42 (2431142109/2147485696 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [3,31,41,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node50
  · rw [show (2431142109/2147485696 : ℚ) / ratio 43 = (9503555517/8589942784 : ℚ) by decide +kernel]
    exact forbid3_node57

set_option maxRecDepth 30000 in
private theorem forbid3_node59 : ¬feasible forbid3 [3,3,7,11,31,139,139] 32 (1245219129/1073742848 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,11,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node47
  · rw [show (1245219129/1073742848 : ℚ) / ratio 41 = (2431142109/2147485696 : ℚ) by decide +kernel]
    exact forbid3_node58

set_option maxRecDepth 30000 in
private theorem forbid3_node60 : ¬feasible forbid3 [3,3,7,11,139,139] 18 (40168359/33554464 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,11,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node24
  · rw [show (40168359/33554464 : ℚ) / ratio 31 = (1245219129/1073742848 : ℚ) by decide +kernel]
    exact forbid3_node59

set_option maxRecDepth 30000 in
private theorem forbid3_node61 : ¬feasible forbid3 [7,11,17,139,139] 44 (4463151/3947584 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node62 : ¬feasible forbid3 [7,17,43,139,139] 44 (17446863/15790336 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node63 : ¬feasible forbid3 [7,11,17,139,139] 32 (4463151/3947584 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [7,17,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node61
  · rw [show (4463151/3947584 : ℚ) / ratio 43 = (17446863/15790336 : ℚ) by decide +kernel]
    exact forbid3_node62

set_option maxRecDepth 30000 in
private theorem forbid3_node64 : ¬feasible forbid3 [7,11,17,31,139,139] 68 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 98) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node65 : ¬feasible forbid3 [7,11,31,67,139,139] 68 (9269964627/8589942784 : ℚ) := by
  apply advance_interval (front := 98) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node66 : ¬feasible forbid3 [7,11,17,31,139,139] 62 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,11,31,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node64
  · rw [show (138357681/126322688 : ℚ) / ratio 67 = (9269964627/8589942784 : ℚ) by decide +kernel]
    exact forbid3_node65

set_option maxRecDepth 30000 in
private theorem forbid3_node67 : ¬feasible forbid3 [7,11,17,61,139,139] 68 (272252211/252645376 : ℚ) := by
  apply advance_interval (front := 102) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node68 : ¬feasible forbid3 [7,11,61,67,139,139] 128 (18240898137/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node69 : ¬feasible forbid3 [7,11,61,67,127,139,139] 128 (2316594063399/2199025352704 : ℚ) := by
  apply advance_interval (front := 132) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node70 : ¬feasible forbid3 [7,11,61,67,139,139] 68 (18240898137/17179885568 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,11,61,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node68
  · rw [show (18240898137/17179885568 : ℚ) / ratio 127 = (2316594063399/2199025352704 : ℚ) by decide +kernel]
    exact forbid3_node69

set_option maxRecDepth 30000 in
private theorem forbid3_node71 : ¬feasible forbid3 [7,11,17,61,139,139] 62 (272252211/252645376 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,11,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node67
  · rw [show (272252211/252645376 : ℚ) / ratio 67 = (18240898137/17179885568 : ℚ) by decide +kernel]
    exact forbid3_node70

set_option maxRecDepth 30000 in
private theorem forbid3_node72 : ¬feasible forbid3 [7,11,17,31,139,139] 44 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [7,11,17,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node66
  · rw [show (138357681/126322688 : ℚ) / ratio 61 = (272252211/252645376 : ℚ) by decide +kernel]
    exact forbid3_node71

set_option maxRecDepth 30000 in
private theorem forbid3_node73 : ¬feasible forbid3 [7,17,31,43,139,139] 68 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 102) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node74 : ¬feasible forbid3 [7,31,43,67,139,139] 128 (36237134451/34359771136 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node75 : ¬feasible forbid3 [7,31,43,67,127,139,139] 128 (4602116075277/4398050705408 : ℚ) := by
  apply advance_interval (front := 182) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node76 : ¬feasible forbid3 [7,31,43,67,139,139] 68 (36237134451/34359771136 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,31,43,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node74
  · rw [show (36237134451/34359771136 : ℚ) / ratio 127 = (4602116075277/4398050705408 : ℚ) by decide +kernel]
    exact forbid3_node75

set_option maxRecDepth 30000 in
private theorem forbid3_node77 : ¬feasible forbid3 [7,17,31,43,139,139] 62 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,31,43,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node73
  · rw [show (540852753/505290752 : ℚ) / ratio 67 = (36237134451/34359771136 : ℚ) by decide +kernel]
    exact forbid3_node76

set_option maxRecDepth 30000 in
private theorem forbid3_node78 : ¬feasible forbid3 [7,17,43,61,139,139] 128 (1064258643/1010581504 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node79 : ¬feasible forbid3 [7,17,43,61,127,139,139] 224 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 252) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node80 : ¬feasible forbid3 [17,43,61,127,139,139,223] 224 (4305838432629/4139341840384 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node81 : ¬feasible forbid3 [7,17,43,61,127,139,139] 128 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [17,43,61,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node79
  · rw [show (135160847661/129354432512 : ℚ) / ratio 223 = (4305838432629/4139341840384 : ℚ) by decide +kernel]
    exact forbid3_node80

set_option maxRecDepth 30000 in
private theorem forbid3_node82 : ¬feasible forbid3 [7,17,43,61,139,139] 68 (1064258643/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,17,43,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node78
  · rw [show (1064258643/1010581504 : ℚ) / ratio 127 = (135160847661/129354432512 : ℚ) by decide +kernel]
    exact forbid3_node81

set_option maxRecDepth 30000 in
private theorem forbid3_node83 : ¬feasible forbid3 [7,43,61,67,139,139] 224 (71305329081/68719542272 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node84 : ¬feasible forbid3 [43,61,67,139,139,223] 224 (2271584055009/2199025352704 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node85 : ¬feasible forbid3 [7,43,61,67,139,139] 128 (71305329081/68719542272 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [43,61,67,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node83
  · rw [show (71305329081/68719542272 : ℚ) / ratio 223 = (2271584055009/2199025352704 : ℚ) by decide +kernel]
    exact forbid3_node84

set_option maxRecDepth 30000 in
private theorem forbid3_node86 : ¬feasible forbid3 [7,43,61,67,127,139,139] 278 (9055776793287/8796101410816 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node87 : ¬feasible forbid3 [7,43,61,67,127,139,277] 278 (18046404113241/17592202821632 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node88 : ¬feasible forbid3 [7,43,61,67,127,139,139] 224 (9055776793287/8796101410816 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [7,43,61,67,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node86
  · rw [show (9055776793287/8796101410816 : ℚ) / ratio 277 = (18046404113241/17592202821632 : ℚ) by decide +kernel]
    exact forbid3_node87

set_option maxRecDepth 30000 in
private theorem forbid3_node89 : ¬feasible forbid3 [43,61,67,127,139,139,223] 278 (288491174986143/281475245146112 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node90 : ¬feasible forbid3 [43,61,67,127,139,223,277] 278 (574906873893249/562950490292224 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid3_node91 : ¬feasible forbid3 [43,61,67,127,139,139,223] 224 (288491174986143/281475245146112 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [43,61,67,127,139,223,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node89
  · rw [show (288491174986143/281475245146112 : ℚ) / ratio 277 = (574906873893249/562950490292224 : ℚ) by decide +kernel]
    exact forbid3_node90

set_option maxRecDepth 30000 in
private theorem forbid3_node92 : ¬feasible forbid3 [7,43,61,67,127,139,139] 128 (9055776793287/8796101410816 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [43,61,67,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node88
  · rw [show (9055776793287/8796101410816 : ℚ) / ratio 223 = (288491174986143/281475245146112 : ℚ) by decide +kernel]
    exact forbid3_node91

set_option maxRecDepth 30000 in
private theorem forbid3_node93 : ¬feasible forbid3 [7,43,61,67,139,139] 68 (71305329081/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,43,61,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node85
  · rw [show (71305329081/68719542272 : ℚ) / ratio 127 = (9055776793287/8796101410816 : ℚ) by decide +kernel]
    exact forbid3_node92

set_option maxRecDepth 30000 in
private theorem forbid3_node94 : ¬feasible forbid3 [7,17,43,61,139,139] 62 (1064258643/1010581504 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,43,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node82
  · rw [show (1064258643/1010581504 : ℚ) / ratio 67 = (71305329081/68719542272 : ℚ) by decide +kernel]
    exact forbid3_node93

set_option maxRecDepth 30000 in
private theorem forbid3_node95 : ¬feasible forbid3 [7,17,31,43,139,139] 44 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [7,17,43,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node77
  · rw [show (540852753/505290752 : ℚ) / ratio 61 = (1064258643/1010581504 : ℚ) by decide +kernel]
    exact forbid3_node94

set_option maxRecDepth 30000 in
private theorem forbid3_node96 : ¬feasible forbid3 [7,11,17,31,139,139] 32 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [7,17,31,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node72
  · rw [show (138357681/126322688 : ℚ) / ratio 43 = (540852753/505290752 : ℚ) by decide +kernel]
    exact forbid3_node95

set_option maxRecDepth 30000 in
private theorem forbid3_node97 : ¬feasible forbid3 [7,11,17,139,139] 18 (4463151/3947584 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [7,11,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node63
  · rw [show (4463151/3947584 : ℚ) / ratio 31 = (138357681/126322688 : ℚ) by decide +kernel]
    exact forbid3_node96

set_option maxRecDepth 30000 in
private theorem forbid3_node98 : ¬feasible forbid3 [3,3,7,11,139,139] 12 (40168359/33554464 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [7,11,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node60
  · rw [show (40168359/33554464 : ℚ) / ratio 17 = (4463151/3947584 : ℚ) by decide +kernel]
    exact forbid3_node97

set_option maxRecDepth 30000 in
private theorem forbid3_node99 : ¬feasible forbid3 [3,3,3,7,139,139] 8 (10955007/8388616 : ℚ) := by
  apply advance_interval (front := 11) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,11,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node19
  · rw [show (10955007/8388616 : ℚ) / ratio 11 = (40168359/33554464 : ℚ) by decide +kernel]
    exact forbid3_node98

set_option maxRecDepth 30000 in
private theorem forbid3_node100 : ¬feasible forbid3 [3,3,3,139,139] 4 (1565001/1048577 : ℚ) := by
  apply advance_interval (front := 7) (by decide) (by decide +kernel)
  apply branch (next := [3,3,3,7,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid3_node8
  · rw [show (1565001/1048577 : ℚ) / ratio 7 = (10955007/8388616 : ℚ) by decide +kernel]
    exact forbid3_node99

private def forbid17 : Finset ℕ := {2,3,5,13,17,19,23,137,139,151,547,4831,9661}

set_option maxRecDepth 30000 in
private theorem forbid17_node102 : ¬feasible forbid17 [3,3,139,139] 12 (173889/123362 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node103 : ¬feasible forbid17 [3,11,139,139] 12 (637593/493448 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node104 : ¬feasible forbid17 [3,3,139,139] 8 (173889/123362 : ℚ) := by
  apply advance_interval (front := 11) (by decide) (by decide +kernel)
  apply branch (next := [3,11,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node102
  · rw [show (173889/123362 : ℚ) / ratio 11 = (637593/493448 : ℚ) by decide +kernel]
    exact forbid17_node103

set_option maxRecDepth 30000 in
private theorem forbid17_node105 : ¬feasible forbid17 [3,3,7,139,139] 32 (1217223/986896 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node106 : ¬feasible forbid17 [3,3,7,31,139,139] 42 (37733913/31580672 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node107 : ¬feasible forbid17 [3,31,41,139,139] 42 (73670973/63161344 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node108 : ¬feasible forbid17 [3,3,7,31,139,139] 32 (37733913/31580672 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node106
  · rw [show (37733913/31580672 : ℚ) / ratio 41 = (73670973/63161344 : ℚ) by decide +kernel]
    exact forbid17_node107

set_option maxRecDepth 30000 in
private theorem forbid17_node109 : ¬feasible forbid17 [3,3,7,139,139] 12 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node105
  · rw [show (1217223/986896 : ℚ) / ratio 31 = (37733913/31580672 : ℚ) by decide +kernel]
    exact forbid17_node108

set_option maxRecDepth 30000 in
private theorem forbid17_node110 : ¬feasible forbid17 [3,7,11,139,139] 44 (4463151/3947584 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node111 : ¬feasible forbid17 [3,7,43,139,139] 48 (17446863/15790336 : ℚ) := by
  apply advance_interval (front := 54) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node112 : ¬feasible forbid17 [7,43,47,139,139] 48 (273334187/252645376 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node113 : ¬feasible forbid17 [3,7,43,139,139] 44 (17446863/15790336 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node111
  · rw [show (17446863/15790336 : ℚ) / ratio 47 = (273334187/252645376 : ℚ) by decide +kernel]
    exact forbid17_node112

set_option maxRecDepth 30000 in
private theorem forbid17_node114 : ¬feasible forbid17 [3,7,11,139,139] 42 (4463151/3947584 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [3,7,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node110
  · rw [show (4463151/3947584 : ℚ) / ratio 43 = (17446863/15790336 : ℚ) by decide +kernel]
    exact forbid17_node113

set_option maxRecDepth 30000 in
private theorem forbid17_node115 : ¬feasible forbid17 [11,41,139,139] 42 (8713771/7895168 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node116 : ¬feasible forbid17 [3,7,11,139,139] 32 (4463151/3947584 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [11,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node114
  · rw [show (4463151/3947584 : ℚ) / ratio 41 = (8713771/7895168 : ℚ) by decide +kernel]
    exact forbid17_node115

set_option maxRecDepth 30000 in
private theorem forbid17_node117 : ¬feasible forbid17 [3,7,11,31,139,139] 84 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 98) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node118 : ¬feasible forbid17 [11,31,83,139,139] 84 (546842263/505290752 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node119 : ¬feasible forbid17 [3,7,11,31,139,139] 62 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [11,31,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node117
  · rw [show (138357681/126322688 : ℚ) / ratio 83 = (546842263/505290752 : ℚ) by decide +kernel]
    exact forbid17_node118

set_option maxRecDepth 30000 in
private theorem forbid17_node120 : ¬feasible forbid17 [3,7,11,61,139,139] 128 (272252211/252645376 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node121 : ¬feasible forbid17 [3,7,11,61,127,139,139] 128 (34576030797/32338608128 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node122 : ¬feasible forbid17 [3,7,11,61,139,139] 84 (272252211/252645376 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node120
  · rw [show (272252211/252645376 : ℚ) / ratio 127 = (34576030797/32338608128 : ℚ) by decide +kernel]
    exact forbid17_node121

set_option maxRecDepth 30000 in
private theorem forbid17_node123 : ¬feasible forbid17 [11,61,83,139,139] 84 (1076044453/1010581504 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node124 : ¬feasible forbid17 [3,7,11,61,139,139] 62 (272252211/252645376 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [11,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node122
  · rw [show (272252211/252645376 : ℚ) / ratio 83 = (1076044453/1010581504 : ℚ) by decide +kernel]
    exact forbid17_node123

set_option maxRecDepth 30000 in
private theorem forbid17_node125 : ¬feasible forbid17 [3,7,11,31,139,139] 48 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node119
  · rw [show (138357681/126322688 : ℚ) / ratio 61 = (272252211/252645376 : ℚ) by decide +kernel]
    exact forbid17_node124

set_option maxRecDepth 30000 in
private theorem forbid17_node126 : ¬feasible forbid17 [7,11,31,47,139,139] 62 (2167603669/2021163008 : ℚ) := by
  apply advance_interval (front := 124) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node127 : ¬feasible forbid17 [7,11,47,61,139,139] 128 (4265284639/4042326016 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node128 : ¬feasible forbid17 [7,11,47,61,127,139,139] 128 (541691149153/517417730048 : ℚ) := by
  apply advance_interval (front := 198) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node129 : ¬feasible forbid17 [7,11,47,61,139,139] 62 (4265284639/4042326016 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,11,47,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node127
  · rw [show (4265284639/4042326016 : ℚ) / ratio 127 = (541691149153/517417730048 : ℚ) by decide +kernel]
    exact forbid17_node128

set_option maxRecDepth 30000 in
private theorem forbid17_node130 : ¬feasible forbid17 [7,11,31,47,139,139] 48 (2167603669/2021163008 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [7,11,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node126
  · rw [show (2167603669/2021163008 : ℚ) / ratio 61 = (4265284639/4042326016 : ℚ) by decide +kernel]
    exact forbid17_node129

set_option maxRecDepth 30000 in
private theorem forbid17_node131 : ¬feasible forbid17 [3,7,11,31,139,139] 44 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [7,11,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node125
  · rw [show (138357681/126322688 : ℚ) / ratio 47 = (2167603669/2021163008 : ℚ) by decide +kernel]
    exact forbid17_node130

set_option maxRecDepth 30000 in
private theorem forbid17_node132 : ¬feasible forbid17 [3,7,31,43,139,139] 128 (540852753/505290752 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node133 : ¬feasible forbid17 [3,7,31,43,127,139,139] 128 (68688299631/64677216256 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node134 : ¬feasible forbid17 [3,7,31,43,139,139] 84 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,43,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node132
  · rw [show (540852753/505290752 : ℚ) / ratio 127 = (68688299631/64677216256 : ℚ) by decide +kernel]
    exact forbid17_node133

set_option maxRecDepth 30000 in
private theorem forbid17_node135 : ¬feasible forbid17 [31,43,83,139,139] 84 (2137656119/2021163008 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node136 : ¬feasible forbid17 [3,7,31,43,139,139] 62 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [31,43,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node134
  · rw [show (540852753/505290752 : ℚ) / ratio 83 = (2137656119/2021163008 : ℚ) by decide +kernel]
    exact forbid17_node135

set_option maxRecDepth 30000 in
private theorem forbid17_node137 : ¬feasible forbid17 [3,7,43,61,139,139] 128 (1064258643/1010581504 : ℚ) := by
  apply advance_interval (front := 150) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node138 : ¬feasible forbid17 [3,7,43,61,127,139,139] 224 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 252) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node139 : ¬feasible forbid17 [3,43,61,127,139,139,223] 224 (4305838432629/4139341840384 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node140 : ¬feasible forbid17 [3,7,43,61,127,139,139] 192 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [3,43,61,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node138
  · rw [show (135160847661/129354432512 : ℚ) / ratio 223 = (4305838432629/4139341840384 : ℚ) by decide +kernel]
    exact forbid17_node139

set_option maxRecDepth 30000 in
private theorem forbid17_node141 : ¬feasible forbid17 [7,43,61,127,139,139,191] 224 (8605240634417/8278683680768 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node142 : ¬feasible forbid17 [43,61,127,139,139,191,223] 224 (274138380210713/264917877784576 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node143 : ¬feasible forbid17 [7,43,61,127,139,139,191] 192 (8605240634417/8278683680768 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [43,61,127,139,139,191,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node141
  · rw [show (8605240634417/8278683680768 : ℚ) / ratio 223 = (274138380210713/264917877784576 : ℚ) by decide +kernel]
    exact forbid17_node142

set_option maxRecDepth 30000 in
private theorem forbid17_node144 : ¬feasible forbid17 [3,7,43,61,127,139,139] 168 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 191) (by decide) (by decide +kernel)
  apply branch (next := [7,43,61,127,139,139,191]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node140
  · rw [show (135160847661/129354432512 : ℚ) / ratio 191 = (8605240634417/8278683680768 : ℚ) by decide +kernel]
    exact forbid17_node143

set_option maxRecDepth 30000 in
private theorem forbid17_node145 : ¬feasible forbid17 [43,61,127,139,139,167] 168 (1074850550447/1034835460096 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node146 : ¬feasible forbid17 [3,7,43,61,127,139,139] 128 (135160847661/129354432512 : ℚ) := by
  apply advance_interval (front := 167) (by decide) (by decide +kernel)
  apply branch (next := [43,61,127,139,139,167]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node144
  · rw [show (135160847661/129354432512 : ℚ) / ratio 167 = (1074850550447/1034835460096 : ℚ) by decide +kernel]
    exact forbid17_node145

set_option maxRecDepth 30000 in
private theorem forbid17_node147 : ¬feasible forbid17 [3,7,43,61,139,139] 84 (1064258643/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [3,7,43,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node137
  · rw [show (1064258643/1010581504 : ℚ) / ratio 127 = (135160847661/129354432512 : ℚ) by decide +kernel]
    exact forbid17_node146

set_option maxRecDepth 30000 in
private theorem forbid17_node148 : ¬feasible forbid17 [43,61,83,139,139] 128 (4206355589/4042326016 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node149 : ¬feasible forbid17 [43,61,83,127,139,139] 128 (534207159803/517417730048 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node150 : ¬feasible forbid17 [43,61,83,139,139] 84 (4206355589/4042326016 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [43,61,83,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node148
  · rw [show (4206355589/4042326016 : ℚ) / ratio 127 = (534207159803/517417730048 : ℚ) by decide +kernel]
    exact forbid17_node149

set_option maxRecDepth 30000 in
private theorem forbid17_node151 : ¬feasible forbid17 [3,7,43,61,139,139] 62 (1064258643/1010581504 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [43,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node147
  · rw [show (1064258643/1010581504 : ℚ) / ratio 83 = (4206355589/4042326016 : ℚ) by decide +kernel]
    exact forbid17_node150

set_option maxRecDepth 30000 in
private theorem forbid17_node152 : ¬feasible forbid17 [3,7,31,43,139,139] 48 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,43,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node136
  · rw [show (540852753/505290752 : ℚ) / ratio 61 = (1064258643/1010581504 : ℚ) by decide +kernel]
    exact forbid17_node151

set_option maxRecDepth 30000 in
private theorem forbid17_node153 : ¬feasible forbid17 [7,31,43,47,139,139] 128 (8473359797/8084652032 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node154 : ¬feasible forbid17 [7,31,43,47,127,139,139] 278 (1076116694219/1034835460096 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node155 : ¬feasible forbid17 [7,31,43,47,127,139,277] 278 (2144491541717/2069670920192 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node156 : ¬feasible forbid17 [7,31,43,47,127,139,139] 224 (1076116694219/1034835460096 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [7,31,43,47,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node154
  · rw [show (1076116694219/1034835460096 : ℚ) / ratio 277 = (2144491541717/2069670920192 : ℚ) by decide +kernel]
    exact forbid17_node155

set_option maxRecDepth 30000 in
private theorem forbid17_node157 : ¬feasible forbid17 [31,43,47,127,139,139,223] 224 (34282003258691/33114734723072 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node158 : ¬feasible forbid17 [7,31,43,47,127,139,139] 128 (1076116694219/1034835460096 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [31,43,47,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node156
  · rw [show (1076116694219/1034835460096 : ℚ) / ratio 223 = (34282003258691/33114734723072 : ℚ) by decide +kernel]
    exact forbid17_node157

set_option maxRecDepth 30000 in
private theorem forbid17_node159 : ¬feasible forbid17 [7,31,43,47,139,139] 62 (8473359797/8084652032 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,31,43,47,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node153
  · rw [show (8473359797/8084652032 : ℚ) / ratio 127 = (1076116694219/1034835460096 : ℚ) by decide +kernel]
    exact forbid17_node158

set_option maxRecDepth 30000 in
private theorem forbid17_node160 : ¬feasible forbid17 [7,43,47,61,139,139] 278 (16673385407/16169304064 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node161 : ¬feasible forbid17 [7,43,47,61,139,277] 278 (33226818401/32338608128 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node162 : ¬feasible forbid17 [7,43,47,61,139,139] 224 (16673385407/16169304064 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,61,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node160
  · rw [show (16673385407/16169304064 : ℚ) / ratio 277 = (33226818401/32338608128 : ℚ) by decide +kernel]
    exact forbid17_node161

set_option maxRecDepth 30000 in
private theorem forbid17_node163 : ¬feasible forbid17 [43,47,61,139,139,223] 278 (531166420823/517417730048 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node164 : ¬feasible forbid17 [43,47,61,139,223,277] 278 (1058511500489/1034835460096 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node165 : ¬feasible forbid17 [43,47,61,139,139,223] 224 (531166420823/517417730048 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [43,47,61,139,223,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node163
  · rw [show (531166420823/517417730048 : ℚ) / ratio 277 = (1058511500489/1034835460096 : ℚ) by decide +kernel]
    exact forbid17_node164

set_option maxRecDepth 30000 in
private theorem forbid17_node166 : ¬feasible forbid17 [7,43,47,61,139,139] 128 (16673385407/16169304064 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [43,47,61,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node162
  · rw [show (16673385407/16169304064 : ℚ) / ratio 223 = (531166420823/517417730048 : ℚ) by decide +kernel]
    exact forbid17_node165

set_option maxRecDepth 30000 in
private theorem forbid17_node167 : ¬feasible forbid17 [7,43,47,61,127,139,139] 278 (2117519946689/2069670920192 : ℚ) := by
  apply advance_interval (front := 294) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node168 : ¬feasible forbid17 [7,43,47,61,127,139,277] 488 (4219805936927/4139341840384 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node169 : ¬feasible forbid17 [7,43,47,127,139,277,487] 488 (33689270348909/33114734723072 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node170 : ¬feasible forbid17 [7,43,47,61,127,139,277] 278 (4219805936927/4139341840384 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,127,139,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node168
  · rw [show (4219805936927/4139341840384 : ℚ) / ratio 487 = (33689270348909/33114734723072 : ℚ) by decide +kernel]
    exact forbid17_node169

set_option maxRecDepth 30000 in
private theorem forbid17_node171 : ¬feasible forbid17 [7,43,47,61,127,139,139] 224 (2117519946689/2069670920192 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,61,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node167
  · rw [show (2117519946689/2069670920192 : ℚ) / ratio 277 = (4219805936927/4139341840384 : ℚ) by decide +kernel]
    exact forbid17_node170

set_option maxRecDepth 30000 in
private theorem forbid17_node172 : ¬feasible forbid17 [43,47,61,127,139,139,223] 278 (67458135444521/66229469446144 : ℚ) := by
  apply advance_interval (front := 282) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node173 : ¬feasible forbid17 [43,47,61,127,139,223,277] 488 (134430960562103/132458938892288 : ℚ) := by
  apply advance_interval (front := 564) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node174 : ¬feasible forbid17 [43,47,127,139,223,277,487] 488 (1073243898258101/1059671511138304 : ℚ) := by
  apply advance_interval (front := 564) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node175 : ¬feasible forbid17 [43,47,61,127,139,223,277] 278 (134430960562103/132458938892288 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [43,47,127,139,223,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node173
  · rw [show (134430960562103/132458938892288 : ℚ) / ratio 487 = (1073243898258101/1059671511138304 : ℚ) by decide +kernel]
    exact forbid17_node174

set_option maxRecDepth 30000 in
private theorem forbid17_node176 : ¬feasible forbid17 [43,47,61,127,139,139,223] 224 (67458135444521/66229469446144 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [43,47,61,127,139,223,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node172
  · rw [show (67458135444521/66229469446144 : ℚ) / ratio 277 = (134430960562103/132458938892288 : ℚ) by decide +kernel]
    exact forbid17_node175

set_option maxRecDepth 30000 in
private theorem forbid17_node177 : ¬feasible forbid17 [7,43,47,61,127,139,139] 128 (2117519946689/2069670920192 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [43,47,61,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node171
  · rw [show (2117519946689/2069670920192 : ℚ) / ratio 223 = (67458135444521/66229469446144 : ℚ) by decide +kernel]
    exact forbid17_node176

set_option maxRecDepth 30000 in
private theorem forbid17_node178 : ¬feasible forbid17 [7,43,47,61,139,139] 62 (16673385407/16169304064 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node166
  · rw [show (16673385407/16169304064 : ℚ) / ratio 127 = (2117519946689/2069670920192 : ℚ) by decide +kernel]
    exact forbid17_node177

set_option maxRecDepth 30000 in
private theorem forbid17_node179 : ¬feasible forbid17 [7,31,43,47,139,139] 48 (8473359797/8084652032 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [7,43,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node159
  · rw [show (8473359797/8084652032 : ℚ) / ratio 61 = (16673385407/16169304064 : ℚ) by decide +kernel]
    exact forbid17_node178

set_option maxRecDepth 30000 in
private theorem forbid17_node180 : ¬feasible forbid17 [3,7,31,43,139,139] 44 (540852753/505290752 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [7,31,43,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node152
  · rw [show (540852753/505290752 : ℚ) / ratio 47 = (8473359797/8084652032 : ℚ) by decide +kernel]
    exact forbid17_node179

set_option maxRecDepth 30000 in
private theorem forbid17_node181 : ¬feasible forbid17 [3,7,11,31,139,139] 42 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node131
  · rw [show (138357681/126322688 : ℚ) / ratio 43 = (540852753/505290752 : ℚ) by decide +kernel]
    exact forbid17_node180

set_option maxRecDepth 30000 in
private theorem forbid17_node182 : ¬feasible forbid17 [11,31,41,139,139] 62 (270126901/252645376 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node183 : ¬feasible forbid17 [11,41,61,139,139] 128 (531540031/505290752 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node184 : ¬feasible forbid17 [11,41,61,127,139,139] 164 (67505583937/64677216256 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node185 : ¬feasible forbid17 [11,61,127,139,139,163] 164 (268375858091/258708865024 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node186 : ¬feasible forbid17 [11,41,61,127,139,139] 128 (67505583937/64677216256 : ℚ) := by
  apply advance_interval (front := 163) (by decide) (by decide +kernel)
  apply branch (next := [11,61,127,139,139,163]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node184
  · rw [show (67505583937/64677216256 : ℚ) / ratio 163 = (268375858091/258708865024 : ℚ) by decide +kernel]
    exact forbid17_node185

set_option maxRecDepth 30000 in
private theorem forbid17_node187 : ¬feasible forbid17 [11,41,61,139,139] 62 (531540031/505290752 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [11,41,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node183
  · rw [show (531540031/505290752 : ℚ) / ratio 127 = (67505583937/64677216256 : ℚ) by decide +kernel]
    exact forbid17_node186

set_option maxRecDepth 30000 in
private theorem forbid17_node188 : ¬feasible forbid17 [11,31,41,139,139] 44 (270126901/252645376 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [11,41,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node182
  · rw [show (270126901/252645376 : ℚ) / ratio 61 = (531540031/505290752 : ℚ) by decide +kernel]
    exact forbid17_node187

set_option maxRecDepth 30000 in
private theorem forbid17_node189 : ¬feasible forbid17 [31,41,43,139,139] 128 (1055950613/1010581504 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node190 : ¬feasible forbid17 [31,41,43,127,139,139] 164 (134105727851/129354432512 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node191 : ¬feasible forbid17 [31,43,127,139,139,163] 164 (533152039993/517417730048 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node192 : ¬feasible forbid17 [31,41,43,127,139,139] 128 (134105727851/129354432512 : ℚ) := by
  apply advance_interval (front := 163) (by decide) (by decide +kernel)
  apply branch (next := [31,43,127,139,139,163]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node190
  · rw [show (134105727851/129354432512 : ℚ) / ratio 163 = (533152039993/517417730048 : ℚ) by decide +kernel]
    exact forbid17_node191

set_option maxRecDepth 30000 in
private theorem forbid17_node193 : ¬feasible forbid17 [31,41,43,139,139] 62 (1055950613/1010581504 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [31,41,43,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node189
  · rw [show (1055950613/1010581504 : ℚ) / ratio 127 = (134105727851/129354432512 : ℚ) by decide +kernel]
    exact forbid17_node192

set_option maxRecDepth 30000 in
private theorem forbid17_node194 : ¬feasible forbid17 [41,43,61,139,139] 164 (2077838303/2021163008 : ℚ) := by
  apply advance_interval (front := 258) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node195 : ¬feasible forbid17 [43,61,139,139,163] 278 (8260674229/8084652032 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node196 : ¬feasible forbid17 [43,61,139,163,277] 278 (16461919147/16169304064 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node197 : ¬feasible forbid17 [43,61,139,139,163] 164 (8260674229/8084652032 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [43,61,139,163,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node195
  · rw [show (8260674229/8084652032 : ℚ) / ratio 277 = (16461919147/16169304064 : ℚ) by decide +kernel]
    exact forbid17_node196

set_option maxRecDepth 30000 in
private theorem forbid17_node198 : ¬feasible forbid17 [41,43,61,139,139] 128 (2077838303/2021163008 : ℚ) := by
  apply advance_interval (front := 163) (by decide) (by decide +kernel)
  apply branch (next := [43,61,139,139,163]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node194
  · rw [show (2077838303/2021163008 : ℚ) / ratio 163 = (8260674229/8084652032 : ℚ) by decide +kernel]
    exact forbid17_node197

set_option maxRecDepth 30000 in
private theorem forbid17_node199 : ¬feasible forbid17 [41,43,61,127,139,139] 278 (263885464481/258708865024 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node200 : ¬feasible forbid17 [41,43,61,127,139,277] 488 (525872472383/517417730048 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node201 : ¬feasible forbid17 [41,43,127,139,277,487] 488 (4198358918861/4139341840384 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node202 : ¬feasible forbid17 [41,43,61,127,139,277] 278 (525872472383/517417730048 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [41,43,127,139,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node200
  · rw [show (525872472383/517417730048 : ℚ) / ratio 487 = (4198358918861/4139341840384 : ℚ) by decide +kernel]
    exact forbid17_node201

set_option maxRecDepth 30000 in
private theorem forbid17_node203 : ¬feasible forbid17 [41,43,61,127,139,139] 164 (263885464481/258708865024 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [41,43,61,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node199
  · rw [show (263885464481/258708865024 : ℚ) / ratio 277 = (525872472383/517417730048 : ℚ) by decide +kernel]
    exact forbid17_node202

set_option maxRecDepth 30000 in
private theorem forbid17_node204 : ¬feasible forbid17 [43,61,127,139,139,163] 488 (1049105627083/1034835460096 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node205 : ¬feasible forbid17 [43,127,139,139,163,487] 488 (8375646563761/8278683680768 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node206 : ¬feasible forbid17 [43,61,127,139,139,163] 278 (1049105627083/1034835460096 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [43,127,139,139,163,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node204
  · rw [show (1049105627083/1034835460096 : ℚ) / ratio 487 = (8375646563761/8278683680768 : ℚ) by decide +kernel]
    exact forbid17_node205

set_option maxRecDepth 30000 in
private theorem forbid17_node207 : ¬feasible forbid17 [43,61,127,139,163,277] 488 (2090663731669/2069670920192 : ℚ) := by
  apply advance_interval (front := 854) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node208 : ¬feasible forbid17 [43,127,139,163,277,487] 488 (16691036677423/16557367361536 : ℚ) := by
  apply advance_interval (front := 860) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid17_node209 : ¬feasible forbid17 [43,61,127,139,163,277] 278 (2090663731669/2069670920192 : ℚ) := by
  apply advance_interval (front := 487) (by decide) (by decide +kernel)
  apply branch (next := [43,127,139,163,277,487]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node207
  · rw [show (2090663731669/2069670920192 : ℚ) / ratio 487 = (16691036677423/16557367361536 : ℚ) by decide +kernel]
    exact forbid17_node208

set_option maxRecDepth 30000 in
private theorem forbid17_node210 : ¬feasible forbid17 [43,61,127,139,139,163] 164 (1049105627083/1034835460096 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [43,61,127,139,163,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node206
  · rw [show (1049105627083/1034835460096 : ℚ) / ratio 277 = (2090663731669/2069670920192 : ℚ) by decide +kernel]
    exact forbid17_node209

set_option maxRecDepth 30000 in
private theorem forbid17_node211 : ¬feasible forbid17 [41,43,61,127,139,139] 128 (263885464481/258708865024 : ℚ) := by
  apply advance_interval (front := 163) (by decide) (by decide +kernel)
  apply branch (next := [43,61,127,139,139,163]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node203
  · rw [show (263885464481/258708865024 : ℚ) / ratio 163 = (1049105627083/1034835460096 : ℚ) by decide +kernel]
    exact forbid17_node210

set_option maxRecDepth 30000 in
private theorem forbid17_node212 : ¬feasible forbid17 [41,43,61,139,139] 62 (2077838303/2021163008 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [41,43,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node198
  · rw [show (2077838303/2021163008 : ℚ) / ratio 127 = (263885464481/258708865024 : ℚ) by decide +kernel]
    exact forbid17_node211

set_option maxRecDepth 30000 in
private theorem forbid17_node213 : ¬feasible forbid17 [31,41,43,139,139] 44 (1055950613/1010581504 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [41,43,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node193
  · rw [show (1055950613/1010581504 : ℚ) / ratio 61 = (2077838303/2021163008 : ℚ) by decide +kernel]
    exact forbid17_node212

set_option maxRecDepth 30000 in
private theorem forbid17_node214 : ¬feasible forbid17 [11,31,41,139,139] 42 (270126901/252645376 : ℚ) := by
  apply advance_interval (front := 43) (by decide) (by decide +kernel)
  apply branch (next := [31,41,43,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node188
  · rw [show (270126901/252645376 : ℚ) / ratio 43 = (1055950613/1010581504 : ℚ) by decide +kernel]
    exact forbid17_node213

set_option maxRecDepth 30000 in
private theorem forbid17_node215 : ¬feasible forbid17 [3,7,11,31,139,139] 32 (138357681/126322688 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [11,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node181
  · rw [show (138357681/126322688 : ℚ) / ratio 41 = (270126901/252645376 : ℚ) by decide +kernel]
    exact forbid17_node214

set_option maxRecDepth 30000 in
private theorem forbid17_node216 : ¬feasible forbid17 [3,7,11,139,139] 12 (4463151/3947584 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node116
  · rw [show (4463151/3947584 : ℚ) / ratio 31 = (138357681/126322688 : ℚ) by decide +kernel]
    exact forbid17_node215

set_option maxRecDepth 30000 in
private theorem forbid17_node217 : ¬feasible forbid17 [3,3,7,139,139] 8 (1217223/986896 : ℚ) := by
  apply advance_interval (front := 11) (by decide) (by decide +kernel)
  apply branch (next := [3,7,11,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node109
  · rw [show (1217223/986896 : ℚ) / ratio 11 = (4463151/3947584 : ℚ) by decide +kernel]
    exact forbid17_node216

set_option maxRecDepth 30000 in
private theorem forbid17_node218 : ¬feasible forbid17 [3,3,139,139] 4 (173889/123362 : ℚ) := by
  apply advance_interval (front := 7) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid17_node104
  · rw [show (173889/123362 : ℚ) / ratio 7 = (1217223/986896 : ℚ) by decide +kernel]
    exact forbid17_node217

private def forbid257 : Finset ℕ := {2,3,5,11,13,19,23,43,137,139,151,257,547,4831,9661}

set_option maxRecDepth 30000 in
private theorem forbid257_node220 : ¬feasible forbid257 [3,3,139,139] 18 (44689473/33554464 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node221 : ¬feasible forbid257 [17,139,139] 18 (4965497/3947584 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node222 : ¬feasible forbid257 [3,3,139,139] 8 (44689473/33554464 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node220
  · rw [show (44689473/33554464 : ℚ) / ratio 17 = (4965497/3947584 : ℚ) by decide +kernel]
    exact forbid257_node221

set_option maxRecDepth 30000 in
private theorem forbid257_node223 : ¬feasible forbid257 [3,3,7,139,139] 42 (312826311/268435712 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node224 : ¬feasible forbid257 [3,41,139,139] 42 (610756131/536871424 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node225 : ¬feasible forbid257 [3,3,7,139,139] 32 (312826311/268435712 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node223
  · rw [show (312826311/268435712 : ℚ) / ratio 41 = (610756131/536871424 : ℚ) by decide +kernel]
    exact forbid257_node224

set_option maxRecDepth 30000 in
private theorem forbid257_node226 : ¬feasible forbid257 [3,3,7,31,139,139] 62 (9697615641/8589942784 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node227 : ¬feasible forbid257 [3,3,7,61,139,139] 84 (19082404971/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node228 : ¬feasible forbid257 [3,61,83,139,139] 84 (75420933933/68719542272 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node229 : ¬feasible forbid257 [3,3,7,61,139,139] 72 (19082404971/17179885568 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [3,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node227
  · rw [show (19082404971/17179885568 : ℚ) / ratio 83 = (75420933933/68719542272 : ℚ) by decide +kernel]
    exact forbid257_node228

set_option maxRecDepth 30000 in
private theorem forbid257_node230 : ¬feasible forbid257 [7,61,71,139,139] 72 (150538972549/137439084544 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node231 : ¬feasible forbid257 [3,3,7,61,139,139] 62 (19082404971/17179885568 : ℚ) := by
  apply advance_interval (front := 71) (by decide) (by decide +kernel)
  apply branch (next := [7,61,71,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node229
  · rw [show (19082404971/17179885568 : ℚ) / ratio 71 = (150538972549/137439084544 : ℚ) by decide +kernel]
    exact forbid257_node230

set_option maxRecDepth 30000 in
private theorem forbid257_node232 : ¬feasible forbid257 [3,3,7,31,139,139] 48 (9697615641/8589942784 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node226
  · rw [show (9697615641/8589942784 : ℚ) / ratio 61 = (19082404971/17179885568 : ℚ) by decide +kernel]
    exact forbid257_node231

set_option maxRecDepth 30000 in
private theorem forbid257_node233 : ¬feasible forbid257 [3,7,31,47,139,139] 62 (151929311709/137439084544 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node234 : ¬feasible forbid257 [3,7,47,61,139,139] 84 (298957677879/274878169088 : ℚ) := by
  apply advance_interval (front := 90) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node235 : ¬feasible forbid257 [47,61,83,139,139] 84 (1181594631617/1099512676352 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node236 : ¬feasible forbid257 [3,7,47,61,139,139] 62 (298957677879/274878169088 : ℚ) := by
  apply advance_interval (front := 83) (by decide) (by decide +kernel)
  apply branch (next := [47,61,83,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node234
  · rw [show (298957677879/274878169088 : ℚ) / ratio 83 = (1181594631617/1099512676352 : ℚ) by decide +kernel]
    exact forbid257_node235

set_option maxRecDepth 30000 in
private theorem forbid257_node237 : ¬feasible forbid257 [3,7,31,47,139,139] 48 (151929311709/137439084544 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,7,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node233
  · rw [show (151929311709/137439084544 : ℚ) / ratio 61 = (298957677879/274878169088 : ℚ) by decide +kernel]
    exact forbid257_node236

set_option maxRecDepth 30000 in
private theorem forbid257_node238 : ¬feasible forbid257 [3,3,7,31,139,139] 42 (9697615641/8589942784 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [3,7,31,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node232
  · rw [show (9697615641/8589942784 : ℚ) / ratio 47 = (151929311709/137439084544 : ℚ) by decide +kernel]
    exact forbid257_node237

set_option maxRecDepth 30000 in
private theorem forbid257_node239 : ¬feasible forbid257 [3,31,41,139,139] 62 (18933440061/17179885568 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node240 : ¬feasible forbid257 [3,41,61,139,139] 62 (37256123991/34359771136 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node241 : ¬feasible forbid257 [3,31,41,139,139] 48 (18933440061/17179885568 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [3,41,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node239
  · rw [show (18933440061/17179885568 : ℚ) / ratio 61 = (37256123991/34359771136 : ℚ) by decide +kernel]
    exact forbid257_node240

set_option maxRecDepth 30000 in
private theorem forbid257_node242 : ¬feasible forbid257 [31,41,47,139,139] 62 (296623894289/274878169088 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node243 : ¬feasible forbid257 [41,47,61,139,139] 62 (583679275859/549756338176 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node244 : ¬feasible forbid257 [31,41,47,139,139] 48 (296623894289/274878169088 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [41,47,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node242
  · rw [show (296623894289/274878169088 : ℚ) / ratio 61 = (583679275859/549756338176 : ℚ) by decide +kernel]
    exact forbid257_node243

set_option maxRecDepth 30000 in
private theorem forbid257_node245 : ¬feasible forbid257 [3,31,41,139,139] 42 (18933440061/17179885568 : ℚ) := by
  apply advance_interval (front := 47) (by decide) (by decide +kernel)
  apply branch (next := [31,41,47,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node241
  · rw [show (18933440061/17179885568 : ℚ) / ratio 47 = (296623894289/274878169088 : ℚ) by decide +kernel]
    exact forbid257_node244

set_option maxRecDepth 30000 in
private theorem forbid257_node246 : ¬feasible forbid257 [3,3,7,31,139,139] 32 (9697615641/8589942784 : ℚ) := by
  apply advance_interval (front := 41) (by decide) (by decide +kernel)
  apply branch (next := [3,31,41,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node238
  · rw [show (9697615641/8589942784 : ℚ) / ratio 41 = (18933440061/17179885568 : ℚ) by decide +kernel]
    exact forbid257_node245

set_option maxRecDepth 30000 in
private theorem forbid257_node247 : ¬feasible forbid257 [3,3,7,139,139] 18 (312826311/268435712 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node225
  · rw [show (312826311/268435712 : ℚ) / ratio 31 = (9697615641/8589942784 : ℚ) by decide +kernel]
    exact forbid257_node246

set_option maxRecDepth 30000 in
private theorem forbid257_node248 : ¬feasible forbid257 [7,17,139,139] 32 (34758479/31580672 : ℚ) := by
  apply advance_interval (front := 42) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node249 : ¬feasible forbid257 [7,17,31,139,139] 68 (1077512849/1010581504 : ℚ) := by
  apply advance_interval (front := 102) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node250 : ¬feasible forbid257 [7,31,67,139,139] 128 (72193360883/68719542272 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node251 : ¬feasible forbid257 [7,31,67,127,139,139] 128 (9168556832141/8796101410816 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node252 : ¬feasible forbid257 [7,31,67,139,139] 68 (72193360883/68719542272 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,31,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node250
  · rw [show (72193360883/68719542272 : ℚ) / ratio 127 = (9168556832141/8796101410816 : ℚ) by decide +kernel]
    exact forbid257_node251

set_option maxRecDepth 30000 in
private theorem forbid257_node253 : ¬feasible forbid257 [7,17,31,139,139] 62 (1077512849/1010581504 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,31,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node249
  · rw [show (1077512849/1010581504 : ℚ) / ratio 67 = (72193360883/68719542272 : ℚ) by decide +kernel]
    exact forbid257_node252

set_option maxRecDepth 30000 in
private theorem forbid257_node254 : ¬feasible forbid257 [7,17,61,139,139] 128 (2120267219/2021163008 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node255 : ¬feasible forbid257 [7,17,61,127,139,139] 128 (269273936813/258708865024 : ℚ) := by
  apply advance_interval (front := 168) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node256 : ¬feasible forbid257 [7,17,61,139,139] 68 (2120267219/2021163008 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,17,61,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node254
  · rw [show (2120267219/2021163008 : ℚ) / ratio 127 = (269273936813/258708865024 : ℚ) by decide +kernel]
    exact forbid257_node255

set_option maxRecDepth 30000 in
private theorem forbid257_node257 : ¬feasible forbid257 [7,61,67,139,139] 128 (142057903673/137439084544 : ℚ) := by
  apply advance_interval (front := 182) (by decide) (by decide +kernel)
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node258 : ¬feasible forbid257 [7,61,67,127,139,139] 278 (18041353766471/17592202821632 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node259 : ¬feasible forbid257 [7,61,67,127,139,277] 278 (35952913620953/35184405643264 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node260 : ¬feasible forbid257 [7,61,67,127,139,139] 224 (18041353766471/17592202821632 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [7,61,67,127,139,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node258
  · rw [show (18041353766471/17592202821632 : ℚ) / ratio 277 = (35952913620953/35184405643264 : ℚ) by decide +kernel]
    exact forbid257_node259

set_option maxRecDepth 30000 in
private theorem forbid257_node261 : ¬feasible forbid257 [61,67,127,139,139,223] 278 (574745984274719/562950490292224 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node262 : ¬feasible forbid257 [61,67,127,139,223,277] 278 (1145357105353217/1125900980584448 : ℚ) := by
  apply close_cost (by decide) (list_primes_bool _ (by decide +kernel)) (by decide +kernel)

set_option maxRecDepth 30000 in
private theorem forbid257_node263 : ¬feasible forbid257 [61,67,127,139,139,223] 224 (574745984274719/562950490292224 : ℚ) := by
  apply advance_interval (front := 277) (by decide) (by decide +kernel)
  apply branch (next := [61,67,127,139,223,277]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node261
  · rw [show (574745984274719/562950490292224 : ℚ) / ratio 277 = (1145357105353217/1125900980584448 : ℚ) by decide +kernel]
    exact forbid257_node262

set_option maxRecDepth 30000 in
private theorem forbid257_node264 : ¬feasible forbid257 [7,61,67,127,139,139] 128 (18041353766471/17592202821632 : ℚ) := by
  apply advance_interval (front := 223) (by decide) (by decide +kernel)
  apply branch (next := [61,67,127,139,139,223]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node260
  · rw [show (18041353766471/17592202821632 : ℚ) / ratio 223 = (574745984274719/562950490292224 : ℚ) by decide +kernel]
    exact forbid257_node263

set_option maxRecDepth 30000 in
private theorem forbid257_node265 : ¬feasible forbid257 [7,61,67,139,139] 68 (142057903673/137439084544 : ℚ) := by
  apply advance_interval (front := 127) (by decide) (by decide +kernel)
  apply branch (next := [7,61,67,127,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node257
  · rw [show (142057903673/137439084544 : ℚ) / ratio 127 = (18041353766471/17592202821632 : ℚ) by decide +kernel]
    exact forbid257_node264

set_option maxRecDepth 30000 in
private theorem forbid257_node266 : ¬feasible forbid257 [7,17,61,139,139] 62 (2120267219/2021163008 : ℚ) := by
  apply advance_interval (front := 67) (by decide) (by decide +kernel)
  apply branch (next := [7,61,67,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node256
  · rw [show (2120267219/2021163008 : ℚ) / ratio 67 = (142057903673/137439084544 : ℚ) by decide +kernel]
    exact forbid257_node265

set_option maxRecDepth 30000 in
private theorem forbid257_node267 : ¬feasible forbid257 [7,17,31,139,139] 32 (1077512849/1010581504 : ℚ) := by
  apply advance_interval (front := 61) (by decide) (by decide +kernel)
  apply branch (next := [7,17,61,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node253
  · rw [show (1077512849/1010581504 : ℚ) / ratio 61 = (2120267219/2021163008 : ℚ) by decide +kernel]
    exact forbid257_node266

set_option maxRecDepth 30000 in
private theorem forbid257_node268 : ¬feasible forbid257 [7,17,139,139] 18 (34758479/31580672 : ℚ) := by
  apply advance_interval (front := 31) (by decide) (by decide +kernel)
  apply branch (next := [7,17,31,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node248
  · rw [show (34758479/31580672 : ℚ) / ratio 31 = (1077512849/1010581504 : ℚ) by decide +kernel]
    exact forbid257_node267

set_option maxRecDepth 30000 in
private theorem forbid257_node269 : ¬feasible forbid257 [3,3,7,139,139] 8 (312826311/268435712 : ℚ) := by
  apply advance_interval (front := 17) (by decide) (by decide +kernel)
  apply branch (next := [7,17,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node247
  · rw [show (312826311/268435712 : ℚ) / ratio 17 = (34758479/31580672 : ℚ) by decide +kernel]
    exact forbid257_node268

set_option maxRecDepth 30000 in
private theorem forbid257_node270 : ¬feasible forbid257 [3,3,139,139] 4 (44689473/33554464 : ℚ) := by
  apply advance_interval (front := 7) (by decide) (by decide +kernel)
  apply branch (next := [3,3,7,139,139]) (by decide) (by decide +kernel) (by decide +kernel)
  · exact forbid257_node222
  · rw [show (44689473/33554464 : ℚ) / ratio 7 = (312826311/268435712 : ℚ) by decide +kernel]
    exact forbid257_node269

end Core139

namespace Core139

private theorem abundance {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) : (1565001/1048577:ℚ) ≤ ∏ p ∈ P,ratio p := by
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
  exact need

private theorem forced_member {a : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ 1565001)
    (hd : q ∣ (2^a+1)*2^21*(∏ p ∈ P,(p+1))) : q ∈ P := by
  rw [balance] at hd
  rcases hpr.dvd_mul.mp hd with h|h
  · rcases hpr.dvd_mul.mp h with h|h
    · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
    · exact (hc h).elim
  · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hpr (pr r hr).1).mp hdq]

private theorem fermat_seed {a k : ℕ} (ho : Odd (a/k)) (hk : k ∣ a) :
    2^k+1 ∣ (2:ℕ)^a+1 := by
  have d := ho.nat_add_dvd_pow_add_pow ((2:ℕ)^k) 1
  simpa only [one_pow, ←pow_mul, Nat.mul_div_cancel' hk] using d

set_option maxRecDepth 30000 in
private theorem of_seed_3 {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (seed : 3 ∣ 2^a+1) : 13 ∈ P := by
  let C : Finset ℕ := ∅
  have sub : C ⊆ P := Finset.empty_subset P
  obtain ⟨v,hv⟩ := seed
  have reduced : (∏ p ∈ P \ C,(p+1)) ∣ 2^(a+1)*521667*(∏ p ∈ P \ C,p) := by
    have h := balance
    rw [← Finset.prod_sdiff sub (f := fun p : ℕ => p+1),
      ← Finset.prod_sdiff sub (f := fun p : ℕ => p),hv,
      show (∏ p ∈ C,(p+1)) = 1 by decide, show (∏ p ∈ C,p) = 1 by decide] at h
    have eq : v*1*2^21*(∏ p ∈ P \ C,(p+1)) = 2^(a+1)*521667*(∏ p ∈ P \ C,p) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
      linear_combination h
    exact ⟨v*1*2^21, eq.symm.trans (by ring)⟩
  have req := abundance ha pr balance
  rw [← Finset.prod_sdiff sub (f := ratio),
      show (∏ p ∈ C,ratio p) = (1/1:ℚ) by decide +kernel] at req
  let L : List ℕ := [3,3,3,139,139]
  have heq : L.prod = 521667 := by decide
  by_contra danger
  apply forbid3_node100
  refine ⟨a+1,P \ C,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hP,hC⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,exc⟩ := pr p hP
    have h2 : p ≠ 2 := fun e => exc (by simp [e])
    have h3 : p ≠ 3 := fun e => exc (by simp [e])
    have h139 : p ≠ 139 := fun e => exc (by simp [e])
    have hgt : 3 < p := by have := hpr.two_le; omega
    refine ⟨hpr,hgt,hgt,?_,?_⟩
    · have hF : forbid3 = insert 13 (({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∪ C) := by decide
      rw [hF,Finset.mem_insert,Finset.mem_union]
      exact fun e => e.elim (fun eq => danger (eq ▸ hP)) (fun u => u.elim exc hC)
    · intro hd
      have h := prime_slot hpr (L:=L) (by decide) hd
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
      tauto
  · simpa only [← heq] using reduced
  · linarith

set_option maxRecDepth 30000 in
private theorem of_seed_17 {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (seed : 17 ∣ 2^a+1) : 13 ∈ P := by
  let C : Finset ℕ := {17}
  have h17 := forced_member pr balance 17 (by decide +kernel) (by decide) (by decide)
    ((seed.mul_right _).mul_right _)
  have sub : C ⊆ P := by simpa only [C, Finset.insert_subset_iff, Finset.singleton_subset_iff] using h17
  obtain ⟨v,hv⟩ := seed
  have reduced : (∏ p ∈ P \ C,(p+1)) ∣ 2^(a+1)*173889*(∏ p ∈ P \ C,p) := by
    have h := balance
    rw [← Finset.prod_sdiff sub (f := fun p : ℕ => p+1),
      ← Finset.prod_sdiff sub (f := fun p : ℕ => p),hv,
      show (∏ p ∈ C,(p+1)) = 18 by decide, show (∏ p ∈ C,p) = 17 by decide] at h
    have eq : v*2*2^21*(∏ p ∈ P \ C,(p+1)) = 2^(a+1)*173889*(∏ p ∈ P \ C,p) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 153 by decide)
      linear_combination h
    exact ⟨v*2*2^21, eq.symm.trans (by ring)⟩
  have req := abundance ha pr balance
  rw [← Finset.prod_sdiff sub (f := ratio),
      show (∏ p ∈ C,ratio p) = (18/17:ℚ) by decide +kernel] at req
  let L : List ℕ := [3,3,139,139]
  have heq : L.prod = 173889 := by decide
  by_contra danger
  apply forbid17_node218
  refine ⟨a+1,P \ C,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hP,hC⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,exc⟩ := pr p hP
    have h2 : p ≠ 2 := fun e => exc (by simp [e])
    have h3 : p ≠ 3 := fun e => exc (by simp [e])
    have h139 : p ≠ 139 := fun e => exc (by simp [e])
    have hgt : 3 < p := by have := hpr.two_le; omega
    refine ⟨hpr,hgt,hgt,?_,?_⟩
    · have hF : forbid17 = insert 13 (({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∪ C) := by decide
      rw [hF,Finset.mem_insert,Finset.mem_union]
      exact fun e => e.elim (fun eq => danger (eq ▸ hP)) (fun u => u.elim exc hC)
    · intro hd
      have h := prime_slot hpr (L:=L) (by decide) hd
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
      tauto
  · simpa only [← heq] using reduced
  · linarith

set_option maxRecDepth 30000 in
private theorem of_seed_257 {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p))
    (seed : 257 ∣ 2^a+1) : 13 ∈ P := by
  let C : Finset ℕ := {257,43,11}
  have h257 := forced_member pr balance 257 (by decide +kernel) (by decide) (by decide)
    ((seed.mul_right _).mul_right _)
  have h43 := forced_member pr balance 43 (by decide) (by decide) (by decide)
    (((show 43 ∣ 257+1 by decide).trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) h257)).mul_left _)
  have h11 := forced_member pr balance 11 (by decide) (by decide) (by decide)
    (((show 11 ∣ 43+1 by decide).trans (Finset.dvd_prod_of_mem (fun z : ℕ => z+1) h43)).mul_left _)
  have sub : C ⊆ P := by simpa only [C, Finset.insert_subset_iff, Finset.singleton_subset_iff] using ⟨h257,h43,h11⟩
  obtain ⟨v,hv⟩ := seed
  have reduced : (∏ p ∈ P \ C,(p+1)) ∣ 2^(a+1)*173889*(∏ p ∈ P \ C,p) := by
    have h := balance
    rw [← Finset.prod_sdiff sub (f := fun p : ℕ => p+1),
      ← Finset.prod_sdiff sub (f := fun p : ℕ => p),hv,
      show (∏ p ∈ C,(p+1)) = 136224 by decide, show (∏ p ∈ C,p) = 121561 by decide] at h
    have eq : v*32*2^21*(∏ p ∈ P \ C,(p+1)) = 2^(a+1)*173889*(∏ p ∈ P \ C,p) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 1094049 by decide)
      linear_combination h
    exact ⟨v*32*2^21, eq.symm.trans (by ring)⟩
  have req := abundance ha pr balance
  rw [← Finset.prod_sdiff sub (f := ratio),
      show (∏ p ∈ C,ratio p) = (288/257:ℚ) by decide +kernel] at req
  let L : List ℕ := [3,3,139,139]
  have heq : L.prod = 173889 := by decide
  by_contra danger
  apply forbid257_node270
  refine ⟨a+1,P \ C,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hP,hC⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr,exc⟩ := pr p hP
    have h2 : p ≠ 2 := fun e => exc (by simp [e])
    have h3 : p ≠ 3 := fun e => exc (by simp [e])
    have h139 : p ≠ 139 := fun e => exc (by simp [e])
    have hgt : 3 < p := by have := hpr.two_le; omega
    refine ⟨hpr,hgt,hgt,?_,?_⟩
    · have hF : forbid257 = insert 13 (({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) ∪ C) := by decide
      rw [hF,Finset.mem_insert,Finset.mem_union]
      exact fun e => e.elim (fun eq => danger (eq ▸ hP)) (fun u => u.elim exc hC)
    · intro hd
      have h := prime_slot hpr (L:=L) (by decide) hd
      simp only [L,List.mem_cons,List.not_mem_nil,or_false] at h
      tauto
  · simpa only [← heq] using reduced
  · linarith

/-- Under the reduced fixed-core equation, each of these three binary
exponent classes forces the additional squarefree prime 13. -/
theorem forces_thirteen {a : ℕ} {P : Finset ℕ} (ha : 20 ≤ a)
    (residue : Odd a ∨ a%8=4 ∨ a%16=8)
    (pr : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)) : 13 ∈ P := by
  rcases residue with odd|four|eight
  · apply of_seed_3 ha pr balance
    exact fermat_seed (k:=1) (by simpa using odd) (one_dvd a)
  · apply of_seed_17 ha pr balance
    apply fermat_seed (k:=4)
    · exact ⟨a/8, by omega⟩
    · exact ⟨a/4, by omega⟩
  · apply of_seed_257 ha pr balance
    apply fermat_seed (k:=8)
    · exact ⟨a/16, by omega⟩
    · exact ⟨a/8, by omega⟩

end Core139

/- Core evaluation and the eight-prime cancellation are from the public project
reduction R2.H2.R9 by @jakubkrcmar, following the support partition of @ubuwaits. -/
namespace Erdos1052Core139

/- The unitary divisor sum of the odd powerful core, evaluated from
its two prime-power factors. -/
theorem core_sum_eq :
    (∏ q ∈ (3^7*139^2 : ℕ).primeFactors, (1+q^(3^7*139^2 : ℕ).factorization q)) = ((1+3^7)*(1+139^2) : ℕ) := by
  have p3 : Nat.Prime 3 := by norm_num
  have p139 : Nat.Prime 139 := by norm_num
  have h3 : (3:ℕ)^7 ≠ 0 := by decide
  have h139 : (139:ℕ)^2 ≠ 0 := by decide
  have hs : (3^7*139^2 : ℕ).primeFactors = ({3,139} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h3 h139, Nat.primeFactors_prime_pow (by decide) p3,
      Nat.primeFactors_prime_pow (by decide) p139, Finset.singleton_union]
  have hf : (3^7*139^2 : ℕ).factorization =
      Finsupp.single 3 7 + Finsupp.single 139 2 := by
    rw [Nat.factorization_mul h3 h139,p3.factorization_pow,p139.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (3:ℕ)≠139)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (3:ℕ) ≠ 139), if_neg (by decide : (139:ℕ) ≠ 3), add_zero,zero_add]

-- Core-factor split from @ubuwaits (R2.H2.R3), as used in the fixed-core work.
theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem balance_of_test {a : ℕ} {S : Finset ℕ}
    (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({3,139} : Finset ℕ)) ∧
    (2^a+1)*((1+3^7)*(1+139^2) : ℕ)*(∏ p ∈ S, (p+1)) = 2^(a+1)*(3^7*139^2 : ℕ)*(∏ p ∈ S,p) := by
  have h2 : 2 ∣ 2^a*(3^7*139^2 : ℕ) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(hp p h).1, fun he => (hp p h).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({3,139} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ (3^7*139^2 : ℕ) := by
      rcases Finset.mem_insert.mp hx with rfl|hh
      · decide
      · rw [Finset.mem_singleton.mp hh]
        decide
    exact (hp p hm).2 (hd.mul_left _)
  rw [sigma_power_two_times (c:=(3^7*139^2 : ℕ)) ha (Nat.odd_iff.mpr (by decide)) (by decide),
    core_sum_eq] at E
  have eprod : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, (p+1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p) := E
    _ = _ := by rw [pow_succ (2:ℕ) a]; ac_rfl

end Erdos1052Core139

namespace Erdos1052Core139

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p)) :
    ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7*139^2 : ℕ))
      (hd : q ∣ ((1+3^7)*(1+139^2) : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^7*139^2 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h547 := source 547 (by norm_num1) (by decide) (by decide) (by decide)
  have h137 := shift 547 137 h547 (by norm_num1) (by decide) (by decide) (by decide)
  have h23 := shift 137 23 h137 (by norm_num1) (by decide) (by decide) (by decide)
  have h9661 := source 9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h4831 := shift 9661 4831 h9661 (by norm_num1) (by decide) (by decide) (by decide)
  have h151 := shift 4831 151 h4831 (by norm_num1) (by decide) (by decide) (by decide)
  have h19 := shift 151 19 h151 (by norm_num1) (by decide) (by decide) (by decide)
  have h5 := shift 19 5 h19 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro h5 ⟨h19,h23,h137,h151,h547,h4831,h9661⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*((1+3^7)*(1+139^2))*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7*139^2)*(∏ p ∈ S,p))
    (hf : ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ⊆ S) :
    let P := S \ {5,19,23,137,151,547,4831,9661}
    (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1545573558783836160 by decide,
      show (∏ p ∈ F,p) = 1153972346669178815 by decide] at E
  change (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 31157253360067828005)
  calc
    _ = (2^a+1)*((1+3^7)*(1+139^2))*((∏ p ∈ P, (p+1))*1545573558783836160) := by ring
    _ = 2^(a+1)*(3^7*139^2)*((∏ p ∈ P,p)*1153972346669178815) := E
    _ = _ := by ring

/-- An exact unitary-perfect test with odd powerful core 3^7·139² forces
13 in its squarefree support whenever a ≥ 20 and v₂(a) is 0, 2, or 3. -/
theorem support_thirteen {a : ℕ} {S : Finset ℕ} (ha : 20 ≤ a)
    (residue : Odd a ∨ a%8=4 ∨ a%16=8)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*(3^7*139^2 : ℕ))
    (E : (∏ q ∈ (2^a*(3^7*139^2 : ℕ)).primeFactors,
        (1+q^(2^a*(3^7*139^2 : ℕ)).factorization q)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*(3^7*139^2 : ℕ)))*(∏ p ∈ S,p)) : 13 ∈ S := by
  obtain ⟨hpr,hcore,bal⟩ := balance_of_test (by omega) hp E
  have hf := block_subset (fun p h => (hpr p h).1) bal
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  have hbal : (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p) := nat_balance bal hf
  have hP : ∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    intro p h
    obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp h
    refine ⟨(hpr p hS).1,?_⟩
    have eq : ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) = insert 2 (({3,139} : Finset ℕ) ∪ F) := by decide
    rw [eq,Finset.mem_insert,Finset.mem_union]
    exact fun e => e.elim (hpr p hS).2 (fun u => u.elim (hcore p hS) hF)
  exact (Finset.mem_sdiff.mp (Core139.forces_thirteen ha residue hP hbal)).1

end Erdos1052Core139
