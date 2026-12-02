import Seed23Donor

/-! Every simple source of the Fermat divisor 167772161 is at least
1492501144255 in the six-candidate branch. Daniel Zagaynov with OpenAI Codex.
The simple-source collision argument is from CodeWhale44's PR 55291 and
Daniel's earlier case-specific formalization. -/
namespace Seed23DonorFloor

private theorem conflict {n f r q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (r2 : r≠2) (sq : ¬r^2∣n) (fmem : f∈n.primeFactors) (qmem : q∈n.primeFactors)
    (f1 : n.factorization f=1) (q1 : n.factorization q=1) (diff : f≠q)
    (fr : r∣f+1) (qr : r∣q+1) : False := by
  obtain ⟨hn,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at bal
  have sub : ({f,q}:Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset fmem (Finset.singleton_subset_iff.mpr qmem)
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun k => 1+k^n.factorization k) sub
  rw [Finset.prod_pair diff,bal,f1,q1,pow_one,pow_one] at both
  have sq2n : r^2∣2*n := by rw [pow_two]; exact (Nat.mul_dvd_mul (by simpa only [add_comm] using fr) (by simpa only [add_comm] using qr)).trans both
  exact sq (((Nat.coprime_primes hr Nat.prime_two).mpr r2).pow_left 2 |>.dvd_of_dvd_mul_left sq2n)

private def cert : List (List ℕ) := [[2,2],[3,3],[1483,557],[3,3],[5,13],[3,3],[85121,0],[3,0],[5,0],[3,0],[7,0],[3,0],[5,0],[3,0]]

private theorem finite_factors (i : ℕ) (ir : i∈Finset.range 14) (j : ℕ) (jr : j∈Finset.range 2)
    (bd : 2^i*223^j<8896) :
    ∃ d : ℕ, 1<d ∧ d<167772161*(2^i*223^j)-1 ∧ d∣167772161*(2^i*223^j)-1 := by
  refine ⟨(cert[i]!)[j]!, ?_⟩
  have h : ∀i∈Finset.range 14, ∀j∈Finset.range 2, 2^i*223^j<8896 →
    let d := (cert[i]!)[j]!
    1<d ∧ d<167772161*(2^i*223^j)-1 ∧ d∣167772161*(2^i*223^j)-1 := by decide +kernel
  exact h i ir j jr bd

private theorem classified {m p n : ℕ} (pm : p.Prime) (mpos : 0 < m) (bound : m < 8896)
    (lin : p+1=167772161*m) (mem : ∀r, r.Prime → r≠2 → r∣m → r∣n)
    (small : ∀r, r.Prime → r∣n → r<2224 → r∈({2,3,5,7,19,31,223,607}:Finset ℕ))
    (unique : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (spent : ∀r∈({3,5,7,19,31,607}:Finset ℕ), ¬ r∣m) : False := by
  have big : 19423 < p := by
    have b : 167772161≤p+1 := lin ▸ Nat.le_mul_of_pos_right _ mpos
    clear * - b
    omega
  have mo : 2∣m := by
    have pd := pm.odd_of_ne_two (by clear * - big; omega)
    have two : 2∣p+1 := by obtain ⟨i,hi⟩ := pd; exact ⟨i+1,by rw [hi]; ring⟩
    rw [lin] at two
    exact (Nat.prime_two.dvd_mul.mp two).resolve_left (by decide)
  have facs (r : ℕ) (pr : r.Prime) (dv : r∣m) : r=2 ∨ r=223 := by
    have rb := Nat.le_of_dvd mpos dv
    by_cases r2 : r=2
    · exact Or.inl r2
    have rn := mem r pr r2 dv
    by_cases cut : r < 2224
    · have choices := small r pr rn cut
      simp only [Finset.mem_insert,Finset.mem_singleton] at choices
      by_contra bad
      exact (spent r (by simp only [Finset.mem_insert,Finset.mem_singleton]; tauto) dv)
    have m2r := ((Nat.coprime_primes Nat.prime_two pr).mpr (Ne.symm r2)).mul_dvd_of_dvd_of_dvd mo dv
    obtain ⟨k,hk⟩ := m2r
    have k1 : k=1 := by
      by_contra h
      have kp : 0<k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; exact mpos.ne' hk)
      have low := Nat.mul_le_mul_left (2*r) (show 2≤k by clear * - h kp; omega)
      clear * - low hk bound cut
      omega
    simp only [k1,mul_one] at hk
    have r03 : r%3≠0 := fun hh => (by clear * - cut; omega : r≠3)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_iff_mod_eq_zero.mpr hh)).symm
    have r23 : r%3≠2 := fun hh => (by clear * - rb bound; omega : r≠167772161)
      (unique r pr r2 (by clear * - cut; omega) hh rn)
    have r3 : r%3=1 := by clear * - r03 r23; omega
    have sm : (p+1)%3=1 := by
      rw [lin,hk,Nat.mul_mod 167772161,Nat.mul_mod 2 r,r3]
    have p3 : 3∣p := by clear * - sm; omega
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pm).mp p3
    exact False.elim ((by clear * - big; omega : (3:ℕ)≠p) eq)
  have sub : m.primeFactors⊆({2,223}:Finset ℕ) := by
    intro r rm
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      facs r (Nat.prime_of_mem_primeFactors rm) (Nat.dvd_of_mem_primeFactors rm)
  have rep : m = 2^m.factorization 2 * 223^m.factorization 223 := by
    calc
      m = ∏q∈m.primeFactors,q^m.factorization q := Nat.prod_primeFactors_pow_factorization mpos.ne'
      _ = ∏q∈({2,223}:Finset ℕ),q^m.factorization q := by
        apply Finset.prod_subset sub
        intro q _ hn
        have ez : m.factorization q=0 := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hn
        rw [ez,pow_zero]
      _ = _ := by rw [Finset.prod_pair (by decide : (2:ℕ)≠223)]
  let i := m.factorization 2
  let j := m.factorization 223
  change m = 2^i*223^j at rep
  have lo2 : 0<2^i := by positivity
  have lo223 : 0<223^j := by positivity
  have ilt : i<14 := by
    by_contra! hi
    have a := Nat.pow_le_pow_right (by decide : 0<2) hi
    have b := Nat.le_mul_of_pos_right (2^i) lo223
    clear * - a b rep bound
    omega
  have jlt : j<2 := by
    by_contra! hj
    have a := Nat.pow_le_pow_right (by decide : 0<223) hj
    have b := Nat.le_mul_of_pos_left (223^j) lo2
    clear * - a b rep bound
    omega
  have table := finite_factors i (Finset.mem_range.mpr ilt) j (Finset.mem_range.mpr jlt)
    (rep ▸ bound)
  obtain ⟨d,hd1,hd2,dv⟩ := table
  have pe : p=167772161*(2^i*223^j)-1 := by rw [←rep,←lin]; omega
  rw [←pe] at hd2 dv
  exact ((Nat.dvd_prime pm).mp dv).elim (by clear * - hd1; omega) (by clear * - hd2; omega)

theorem floor_of_donor {n w p : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀q, q∈({3967,167772161,w}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (low : 15000<w)
    (d5 : 5∣n) (d19 : 19∣n) (d223 : 223∣n) (d607 : 607∣n)
    (d19423 : 19423∣n) (v19423 : n.factorization 19423=1)
    (small : ∀q, q.Prime → q∣n → q<2224 → q∈({2,3,5,7,19,31,223,607}:Finset ℕ))
    (unique : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (no31 : ∀ q∈n.primeFactors, q≠3967 → ¬31∣1+q^n.factorization q)
    (pm : p∈n.primeFactors) (pe : n.factorization p=1) (donor : 167772161∣p+1) :
    1492501144256≤p+1 := by
  obtain ⟨m,lin⟩ := donor
  by_contra! bad
  have mpos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at lin; exact Nat.succ_ne_zero _ lin)
  have b : 167772161≤p+1 := lin ▸ Nat.le_mul_of_pos_right _ mpos
  have pbig : 19423<p := by clear * - b; omega
  have mcut : m<8896 := by
    rw [lin] at bad
    exact (Nat.mul_lt_mul_left (by decide : 0<167772161)).mp
      (show 167772161*m<167772161*8896 from bad)
  have pp := Nat.prime_of_mem_primeFactors pm
  obtain ⟨np,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod np.ne'] at bal
  have shift : p+1 ∣ 2*n := by
    have hd := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) pm
    rw [bal,pe,pow_one,add_comm] at hd
    exact hd
  have mshift : m∣p+1 := lin ▸ dvd_mul_left _ _
  have sqfree {r : ℕ} (pr : r.Prime) (lo : 2<r) (hi : r<3967) : ¬r^2∣n := by
    intro hd
    have inside := (supp r).mpr ⟨pr,by clear * - lo; omega,hd⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at inside
    clear * - inside hi low
    omega
  have used {r f : ℕ} (pr : r.Prime) (lo : 2<r) (hi : r<3967)
      (pf : f.Prime) (fl : 2<f) (fh : f<3967) (fd : f∣n) (fr : r∣f+1) : ¬r∣m := by
    have f1 : n.factorization f=1 := by
      have po := pf.factorization_pos_of_dvd np.ne' fd
      have ns := sqfree pf fl fh
      rw [pf.pow_dvd_iff_le_factorization np.ne'] at ns
      clear * - po ns
      omega
    intro rm
    exact conflict hu pr (by clear * - lo; omega) (sqfree pr lo hi) (Nat.mem_primeFactors.mpr ⟨pf,fd,np.ne'⟩)
      pm f1 pe (by clear * - fh pbig; omega) fr (rm.trans mshift)
  apply classified pp mpos mcut lin (fun r hr h2 hd =>
    (hr.dvd_mul.mp (hd.trans (mshift.trans shift))).resolve_left (fun h =>
      h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))) small unique
  intro r hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact used (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) d5 (by decide)
  · exact used (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) d19 (by decide)
  · exact used (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) d223 (by decide)
  · exact used (by norm_num1) (by decide) (by decide) (by norm_num1) (by decide) (by decide) d607 (by decide)
  · have hno := no31 p pm (by clear * - pbig; omega)
    rw [pe,pow_one,add_comm] at hno
    exact fun d => hno (d.trans mshift)
  · intro d
    exact conflict hu (r:=607) (by norm_num1) (by decide) (sqfree (by norm_num1) (by decide) (by decide))
      (Nat.mem_primeFactors.mpr ⟨by norm_num1,d19423,np.ne'⟩) pm v19423 pe (by clear * - pbig; omega) (by decide) (d.trans mshift)

theorem floor_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →
      q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →
    n.factorization 3967 % 2 = 1 → 7 ≤ n.factorization 3967 →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 137, 173, 193, 233, 281, 443, 491} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    64 ∣ padicValNat 2 n → padicValNat 2 n % 4096 ≠ 2048 → padicValNat 2 n % 8192 ≠ 4096 →
    S.card = 3 → 7933 ∣ n → 8191 ∣ n → 16381 ∣ n → 19423 ∣ n →
    n.factorization 7933 = 1 → n.factorization 8191 = 1 → n.factorization 16381 = 1 →
    n.factorization 19423 = 1 →
    ∀ z0 w : ℕ, (S = {3967, z0, w} ∧ z0 % 3 = 2 ∧ z0 ∣ 2 ^ padicValNat 2 n + 1 ∧
      Even (n.factorization z0) ∧ 2097153 ≤ z0 ∧
      w ∈ ({15391, 15619, 16651, 17029, 17839, 18121} : Finset ℕ) ∧
      (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384) ∣ n.factorization w) → z0 = 167772161 →
    ∀p∈n.primeFactors, n.factorization p=1 → z0∣p+1 → 1492501144256≤p+1 := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness hseed

  subst z
  obtain ⟨hs,_,hb,he,_,hw,hww⟩ := witness
  have wb : w<167772161 ∧ w%3=1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have unique (q : ℕ) (hp : q.Prime) (h2 : q≠2) (h5 : q≠5)
      (hr : q%3=2) (hd : q∣n) : q=167772161 := by
    have hmem := (hres q hp h2 h5 hr hd).1
    rw [hs] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | heq | rfl
    · exact False.elim ((by decide : 3967 % 3 ≠ 2) hr)
    · exact heq
    · exact False.elim ((by decide : 1 ≠ 2) (wb.2.symm.trans hr))
  intro p pm pe donor
  apply floor_of_donor hu (hs ▸ hS) ?_ h5 h19 h223 h607 h19423 e19423
    (fun q hq hd cut => by simpa only [Finset.mem_insert,Finset.mem_singleton] using hsmall q hq hd cut) unique hnocross pm pe donor
  simp only [Finset.mem_insert,Finset.mem_singleton] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Seed23DonorFloor

#print axioms Seed23DonorFloor.floor_of_donor
#print axioms Seed23DonorFloor.floor_of_six_candidate_witness
