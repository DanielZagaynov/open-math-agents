import Seed23Repeat

/-! The exceptional seed has no donor in the w or 3967 components.
Daniel Zagaynov with OpenAI Codex. The square-shift Wieferich lemma
is due to @cubejod. The binary seed-index lemma, modular arithmetic and case
lift routines are from Daniel's prior work, including PR 141674. The large-seed
branch originates with KevinBigham and The HOMIES BOARD. -/
namespace Seed23Donor
private theorem prime_factor_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases hr : p % 3 = 2
    · exact ⟨p,hp,hr,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu, Nat.mul_mod] at hm
    have hr1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hr1] using hmu
    have hlt : u < m := by
      rw [hu]
      exact lt_mul_of_one_lt_left (show 0 < u by omega) hp.one_lt
    obtain ⟨q,hq,hqr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hqr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

private theorem force_prime {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (h2 : ¬ q ∣ 2)
    (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
  obtain ⟨hn, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.ne'] at hsum
  have h : 1 + p ^ n.factorization p ∣ 2*n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem _ hp
  rw [add_comm] at hd
  exact (hq.dvd_mul.mp (hd.trans h)).resolve_left h2

theorem wieferich_of_square_shift {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : ¬p ∣ e) (hd : p ^ 2 ∣ z ^ e + 1) : z ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hpz : ¬p ∣ z := by
    intro h
    have hz := h.trans (dvd_pow_self z he0)
    have hshift := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp hshift)
  let x : ZMod (p ^ 2) := z
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (z ^ e + 1) (p ^ 2)).mpr hd
    push_cast at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; ring
  have hcop : z.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpz).symm.pow_right 2
  have heuler : x ^ (p * (p - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at h
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact h
  have hprimecop : p.Coprime (2 * e) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr hp2, hp.coprime_iff_not_dvd.mpr he⟩
  have horder : orderOf x ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hcop' : (orderOf x).Coprime p := (hprimecop.coprime_dvd_right horder).symm
  have hfinal := hcop'.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
  have hpow : x ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hfinal
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hpow

private def repeatedSquare (w m : ℕ) : ℕ → ℕ
  | 0 => w % m
  | k+1 => let a := repeatedSquare w m k; (a*a)%m

private theorem repeatedSquare_eq (k w m : ℕ) : repeatedSquare w m k = w^(2^k)%m := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => simp only [repeatedSquare,ih,←Nat.mul_mod,pow_succ _ k,pow_mul,sq]

private theorem prime_two_mod_three (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p,hp,h,hd⟩
    obtain ⟨u,hu⟩ := hd
    have hmu : (p % 3 * (u % 3)) % 3 = 2 := by rwa [hu,Nat.mul_mod] at hm
    have hp1 : p % 3 = 1 := by
      by_contra hn
      have hz : p % 3 = 0 := by omega
      simp [hz] at hmu
    have hu2 : u % 3 = 2 := by simpa [hp1] using hmu
    have hlt : u < m := by rw [hu]; exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨q,hq,hr,hqd⟩ := ih u hlt hu2
    exact ⟨q,hq,hr,hu ▸ dvd_mul_of_dvd_right hqd p⟩

/-- A prime congruent to two modulo three cannot be the sole such prime divisor
of x^z+1 when x is one modulo three and z is that prime. -/
theorem second_prime {x z : ℕ} (hz : z.Prime) (hzo : Odd z)
    (hz3 : z % 3 = 2) (hx3 : x % 3 = 1) :
    ∃ q : ℕ, q.Prime ∧ q % 3 = 2 ∧ q ≠ z ∧ q ∣ x^z+1 := by
  let inst : Fact z.Prime := ⟨hz⟩
  have hdiv : x+1 ∣ x^z+1 := by simpa using hzo.nat_add_dvd_pow_add_pow x 1
  have hx13 : (x+1)%3=2 := by omega
  by_cases hzx : z ∣ x+1
  · have hnx : ¬ z ∣ x := by
      intro hd
      exact hz.not_dvd_one ((Nat.dvd_add_iff_right hd).2 hzx)
    obtain ⟨t,ht⟩ := hdiv
    have ht0 : t ≠ 0 := by intro h; rw [h,mul_zero] at ht; omega
    have hval := padicValNat.pow_add_pow (p:=z) hzo (x:=x) (y:=1) hzx hnx hzo
    simp only [one_pow,ht,padicValNat.mul (by omega : x+1 ≠ 0) ht0,
      padicValNat.self hz.one_lt] at hval
    have hv : padicValNat z t = 1 := by omega
    obtain ⟨u,hu⟩ := dvd_of_one_le_padicValNat (p:=z) (n:=t) (by omega)
    have hu0 : u ≠ 0 := by intro h; simp [hu,h] at ht0
    have hzu : ¬ z ∣ u := by
      intro hd
      have hn := (dvd_iff_padicValNat_ne_zero hu0).mp hd
      rw [hu, padicValNat.mul hz.ne_zero hu0, padicValNat.self hz.one_lt] at hv
      omega
    have h1 : x^z % 3 = 1 := by rw [Nat.pow_mod,hx3]; simp
    have h2 : (x^z+1)%3=2 := by omega
    rw [ht,hu,Nat.mul_mod,hx13,Nat.mul_mod z u,hz3] at h2
    have hu3 : u % 3=2 := by omega
    obtain ⟨q,hq,hr,hd⟩ := prime_two_mod_three u hu3
    refine ⟨q,hq,hr,fun h => hzu (h ▸ hd),?_⟩
    rw [ht,hu]
    exact hd.trans ((dvd_mul_left u z).trans (dvd_mul_left (z*u) (x+1)))
  · obtain ⟨q,hq,hr,hd⟩ := prime_two_mod_three (x+1) hx13
    exact ⟨q,hq,hr,fun h => hzx (h ▸ hd),hd.trans hdiv⟩

/-- A single exceptional prime of the binary shift cannot divide its exponent. -/
theorem seed_not_dvd_index {a z : ℕ} (ha : 4 ∣ a) (hz : z.Prime)
    (hzo : Odd z) (hz3 : z % 3=2)
    (hunique : ∀ q : ℕ, q.Prime → q % 3=2 → q ∣ 2^a+1 → q=z) :
    ¬ z ∣ a := by
  rintro ⟨b,hb⟩
  have h2 : 2 ∣ a := (by decide : 2∣4).trans ha
  rw [hb] at h2
  have hb2 := (Nat.prime_two.dvd_mul.mp h2).resolve_left hzo.not_two_dvd_nat
  obtain ⟨k,hk⟩ := hb2
  have hx3 : 2^b % 3=1 := by
    rw [hk,pow_mul,Nat.pow_mod]
    norm_num
  obtain ⟨q,hq,hr,hne,hd⟩ := second_prime hz hzo hz3 hx3
  rw [← pow_mul, Nat.mul_comm b z, ← hb] at hd
  exact hne (hunique q hq hr hd)

private abbrev z : ℕ := 167772161
private theorem zprime : z.Prime := by change Nat.Prime 167772161; norm_num1

private theorem nonW (w : ℕ) (h : repeatedSquare (w^5) (z^2) 25 ≠ 1) :
    ¬ w^(z-1) ≡ 1 [MOD z^2] := by
  rw [repeatedSquare_eq,←pow_mul] at h
  exact h

set_option maxHeartbeats 1500000 in
private theorem primitive {w e n : ℕ} (e4 : 4∣e) (w3 : w%3=1)
    (w4 : w^4%4=1) (w5 : w^4%5=1)
    (nw : ¬ w^(z-1) ≡ 1 [MOD z^2])
    (uniq : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z)
    (comp : w^e+1∣2*n) : ¬z∣w^e+1 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro dv
    by_cases de : z∣e
    · obtain ⟨k,hk⟩ := de
      have ene : e≠0 := by rintro rfl; norm_num [z] at dv
      have klt : k<e := by
        rw [hk]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (fun h => ene (by simp [hk,h]))) (by decide)
      have k4 : 4∣k := (by decide : Nat.Coprime 4 z).dvd_of_dvd_mul_left (hk ▸ e4)
      have hs := (by decide : Odd z).nat_add_dvd_pow_add_pow (w^k) 1
      simp only [one_pow,←pow_mul,mul_comm k z,←hk] at hs
      apply ih k klt k4 (hs.trans comp)
      let : Fact z.Prime := ⟨zprime⟩
      apply (ZMod.natCast_eq_zero_iff _ z).mp
      have hh := (ZMod.natCast_eq_zero_iff _ z).mpr dv
      rw [hk,mul_comm z k,pow_mul] at hh
      push_cast at hh ⊢
      rwa [ZMod.pow_card] at hh
    · have ns : ¬z^2∣w^e+1 := fun h => nw (wieferich_of_square_shift zprime (by decide) de h)
      obtain ⟨u,hu⟩ := dv
      have h4 : (w^e+1)%4=2 := by
        obtain ⟨k,hk⟩ := e4
        rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod,w4]; simp
      have h5 : (w^e+1)%5=2 := by
        obtain ⟨k,hk⟩ := e4
        rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod,w5]; simp
      have h3 : (w^e+1)%3=2 := by rw [Nat.add_mod,Nat.pow_mod,w3]; simp
      rw [hu,Nat.mul_mod] at h4 h3
      change (1 * (u%4))%4=2 at h4
      change (2 * (u%3))%3=2 at h3
      have ud : 2∣u := by omega
      obtain ⟨v,hv⟩ := ud
      have v3 : v%3=2 := by omega
      obtain ⟨q,hq,q3,qd⟩ := prime_factor_two_mod_three v v3
      have q2 : q≠2 := by rintro rfl; omega
      have vs : v∣w^e+1 := by rw [hu,hv]; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
      have q5 : q≠5 := by
        rintro rfl
        have := Nat.mod_eq_zero_of_dvd (qd.trans vs)
        omega
      have qn := (hq.dvd_mul.mp (qd.trans (vs.trans comp))).resolve_left
        (fun hh => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh))
      obtain rfl := uniq q hq q2 q5 q3 qn
      obtain ⟨r,hr⟩ := qd
      exact ns ⟨2*r,by rw [hu,hv,hr]; ring⟩

theorem six_no_w {w e n : ℕ} (e4 : 4∣e)
    (ws : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ))
    (uniq : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=167772161)
    (comp : w^e+1∣2*n) : ¬167772161∣w^e+1 := by
  apply primitive e4 (n:=n) (w:=w) (uniq:=uniq) (comp:=comp)
  all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at ws
  all_goals rcases ws with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (apply nonW; decide +kernel) | decide

theorem source3967 {e : ℕ} (odd : Odd e) : ¬167772161∣3967^e+1 := by
  intro d
  have hz := (ZMod.natCast_eq_zero_iff _ 167772161).mpr d
  push_cast at hz
  have h : (3967 : ZMod 167772161)^e = -1 := eq_neg_iff_add_eq_zero.mpr hz
  have hleg : (3967 : ZMod 167772161)^83886080 = -1 := by reduce_mod_char
  have eq := congrArg (fun x : ZMod 167772161 => x^83886080) h
  change ((3967 : ZMod 167772161)^e)^83886080 = (-1)^83886080 at eq
  rw [pow_right_comm,hleg,odd.neg_one_pow] at eq
  have hn : (-1 : ZMod 167772161) ≠ 1 := by decide
  rw [(by decide : Even 83886080).neg_one_pow] at eq
  exact hn eq

private theorem binary_one {e n : ℕ} (e4 : 4∣e) (has : z∣2^e+1) (comp : 2^e+1∣2*n)
    (uniq : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z) :
    (2^e+1).factorization z=1 := by
  have epos : e≠0 := by rintro rfl; norm_num [z] at has
  have uniqueB (q : ℕ) (hq : q.Prime) (q3 : q%3=2) (qd : q∣2^e+1) : q=z := by
    have q2 : q≠2 := by
      rintro rfl
      have := (Nat.dvd_add_iff_right (dvd_pow_self 2 epos)).mp qd
      omega
    have q5 : q≠5 := by
      rintro rfl
      obtain ⟨k,hk⟩ := e4
      have hh := Nat.mod_eq_zero_of_dvd qd
      rw [hk,pow_mul,Nat.add_mod,Nat.pow_mod] at hh
      norm_num at hh
    exact uniq q hq q2 q5 q3 ((hq.dvd_mul.mp (qd.trans comp)).resolve_left
      (fun hh => q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hh)))
  have de := seed_not_dvd_index e4 zprime (by decide) (by decide) uniqueB
  have nw := nonW 2 (by decide +kernel)
  have ns : ¬z^2 ∣ 2^e+1 := fun h => nw (wieferich_of_square_shift zprime (by decide) de h)
  have pos := zprime.factorization_pos_of_dvd (by positivity : 2^e+1≠0) has
  rw [zprime.pow_dvd_iff_le_factorization (by positivity : 2^e+1≠0)] at ns
  omega

private theorem own {p e : ℕ} (hp : p.Prime) (he : e≠0) : ¬p∣p^e+1 :=
  fun hd => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p he)).mp hd)

set_option maxRecDepth 4096 in
/-- Exact incoming balance. All but the single binary copy of z are supplied by
successors of simple odd primes. The sum has at least 127 valuation units. -/
theorem simple_total {n w : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ q, q∈({3967,167772161,w} : Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ws : w∈({15391,15619,16651,17029,17839,18121} : Finset ℕ))
    (e4 : 4∣n.factorization w) (a4 : 4∣n.factorization 2)
    (binary : z∣2^n.factorization 2+1) (evenZ : Even (n.factorization z))
    (odd3967 : Odd (n.factorization 3967))
    (uniq : ∀q, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q=z) :
    let T := ∑p∈(n.primeFactors.erase 2).filter (fun p => n.factorization p=1),
      (p+1).factorization 167772161
    T+1=n.factorization 167772161 ∧ 127≤T := by
  classical
  obtain ⟨np,bal⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hu
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod np.ne'] at bal
  have shd {p : ℕ} (pm : p∈n.primeFactors) : p^n.factorization p+1∣2*n := by
    rw [←bal,add_comm]
    exact Finset.dvd_prod_of_mem _ pm
  have epos : n.factorization 2≠0 := by intro h; rw [h] at binary; norm_num [z] at binary
  have mem2 : 2∈n.primeFactors := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff]
  have memw : w∈n.primeFactors := by
    obtain ⟨hp,_,hs⟩ := (supp w).mp (by simp)
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self _ (by decide : 2≠0)).trans hs,np.ne'⟩
  have wno := six_no_w e4 ws uniq (shd memw)
  have bz := binary_one a4 binary (shd mem2) uniq
  have eq := congrArg (fun m : ℕ => m.factorization z) bal
  change (∏p∈n.primeFactors,(1+p^n.factorization p)).factorization z = (2*n).factorization z at eq
  have compne (p : ℕ) (_ : p∈n.primeFactors) : 1+p^n.factorization p≠0 := by omega
  rw [Nat.factorization_prod_apply compne,Nat.factorization_mul (by decide : 2≠0) np.ne',
    Finsupp.add_apply,show (2:ℕ).factorization z=0 from Nat.factorization_eq_zero_of_not_dvd (by decide),zero_add,
    ←Finset.sum_erase_add _ _ mem2,add_comm 1 (2^_),bz] at eq
  let T := ∑p∈(n.primeFactors.erase 2).filter (fun p => n.factorization p=1), (p+1).factorization z
  have sum : T = ∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization z := by
    dsimp [T]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p pm => ?_
    obtain ⟨p2,hm⟩ := Finset.mem_erase.mp pm
    by_cases ep : n.factorization p=1
    · simp [ep,add_comm]
    rw [if_neg ep]
    symm
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    have hp := Nat.prime_of_mem_primeFactors hm
    have pos := hp.factorization_pos_of_dvd np.ne' (Nat.dvd_of_mem_primeFactors hm)
    have repeated := (supp p).mpr ⟨hp,p2,(hp.pow_dvd_iff_le_factorization np.ne').mpr (by omega)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at repeated
    rcases repeated with rfl|rfl|rfl
    · exact source3967 odd3967
    · exact own hp pos.ne'
    · exact wno
  have wb : w<z := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at ws
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have div := Seed23Repeat.divisor_128 hu supp wb uniq evenZ
  change 128 ∣ n.factorization z at div
  have nz := (zprime.pow_dvd_iff_le_factorization np.ne').mp ((supp z).mp (by simp [z])).2.2
  change T+1 = n.factorization z ∧ 127≤T
  rw [←sum] at eq
  exact ⟨eq,by omega⟩

theorem ordinary_supply_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    let T := ∑p∈(n.primeFactors.erase 2).filter (fun p => n.factorization p=1), (p+1).factorization z0
    T+1=n.factorization z0 ∧ 127≤T := by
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
  have e4 : 4 ∣ n.factorization w := by
    split at hww
    · exact (by decide : 4∣512).trans hww
    split at hww
    · exact (by decide : 4∣2048).trans hww
    · exact (by decide : 4∣16384).trans hww
  rw [← Nat.factorization_def n Nat.prime_two] at ha hb
  exact simple_total hu (hs ▸ hS) hw e4 ((by decide : 4∣64).trans ha) hb he (Nat.odd_iff.mpr hodd) unique

end Seed23Donor

#print axioms Seed23Donor.six_no_w
#print axioms Seed23Donor.source3967
#print axioms Seed23Donor.simple_total

#print axioms Seed23Donor.ordinary_supply_of_six_candidate_witness
