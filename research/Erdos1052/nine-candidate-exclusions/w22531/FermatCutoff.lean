import Sieve

/-! Seed extraction adapts the argument of KevinBigham and the HOMIES BOARD
from official PR #92981. -/

namespace Erdos1052SeedCutoff

private lemma exists_prime_mod3_dvd {m : ℕ} (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm2 : 2 ≤ m := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ m := Nat.minFac_dvd m
    by_cases hpm : p % 3 = 2
    · exact ⟨p, hp, hpm, hpd⟩
    · have hp3 : p ≠ 3 := by intro h; rw [h] at hpd; omega
      have hpm1 : p % 3 = 1 := by
        have h0ne : p % 3 ≠ 0 := by
          intro h0
          exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      obtain ⟨q, hq⟩ := hpd
      have hqlt : q < m := by
        have hp2 := hp.two_le
        have hqpos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
        nlinarith
      have hqm : q % 3 = 2 := by
        have : (p * q) % 3 = 2 := hq ▸ hm
        rw [Nat.mul_mod, hpm1] at this; omega
      obtain ⟨r, hrp, hrm, hrd⟩ := ih q hqlt hqm
      exact ⟨r, hrp, hrm, dvd_trans hrd ⟨p, by rw [mul_comm]; exact hq⟩⟩

private lemma fermat_mod3 (s : ℕ) (hs : 1 ≤ s) : Nat.fermatNumber s % 3 = 2 := by
  rw [Nat.fermatNumber]
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  rw [pow_succ', pow_mul]
  have h4 : (2 ^ 2) ^ (2 ^ k) % 3 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rw [Nat.add_mod, h4]

private lemma fermat_dvd_two_pow_add_one {a s u : ℕ} (hu : Odd u) (ha : a = 2 ^ s * u) :
    Nat.fermatNumber s ∣ 2 ^ a + 1 := by
  rw [Nat.fermatNumber, ha, pow_mul]
  simpa using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ s)) 1

/-- F₉ contains two relatively prime divisors that are 2 modulo 3, so no
single prime can supply all its prime divisors that are 2 modulo 3. -/
private theorem nonunique_ninth (z : ℕ)
    (hu : ∀ q : ℕ, q.Prime → q%3=2 → q∣Nat.fermatNumber 9 → q=z) : False := by
  let d : ℕ := 7455602825647884208337395736200454918783366342657
  obtain ⟨p,hp,hm,hd⟩ := exists_prime_mod3_dvd (m:=d) (by decide)
  obtain ⟨q,hq,hn,he⟩ := exists_prime_mod3_dvd (m:=2424833) (by decide)
  have h₁ := hu p hp hm (hd.trans (by decide +kernel : d ∣ Nat.fermatNumber 9))
  have h₂ := hu q hq hn (he.trans (by decide +kernel : 2424833 ∣ Nat.fermatNumber 9))
  have hs : p=q := h₁.trans h₂.symm
  rw [←hs] at he
  have hc : d.Coprime 2424833 := by decide +kernel
  exact hp.not_dvd_one (by simpa only [hc.gcd_eq_one] using Nat.dvd_gcd hd he)

/-- A unique prime congruent to two modulo three in the binary shift must
divide the Fermat number at the 2-adic valuation of the exponent. It has
exact binary order 2^(s+1) and, once at least 2097153, is at least ten million. -/
theorem binary_seed_cutoff {a z : ℕ} (ha : 0<a) (hd64 : 64∣a) (hz : 2097153≤z)
    (hu : ∀ p : ℕ, p.Prime → p%3=2 → p∣2^a+1 → p=z) :
    let s := padicValNat 2 a
    z∣Nat.fermatNumber s ∧ orderOf (2:ZMod z)=2^(s+1) ∧ 10000000≤z := by
  let s := padicValNat 2 a
  let u := ordCompl[2] a
  have he : a=2^s*u := by
    have hmul := Nat.ordProj_mul_ordCompl_eq_self a 2
    change 2^a.factorization 2 * u = a at hmul
    rw [Nat.factorization_def a Nat.prime_two] at hmul
    exact hmul.symm
  have hodd : Odd u := Nat.odd_iff.mpr (by
    have hnd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two ha.ne'
    omega)
  have hs6 : 6 ≤ s := by
    have h64 : 2^6 ∣ a := hd64
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp h64
    rwa [Nat.factorization_def a Nat.prime_two] at hle
  have hseed := fermat_dvd_two_pow_add_one hodd he
  have huF {q : ℕ} (hq : q.Prime) (rm : q%3=2) (hd : q∣Nat.fermatNumber s) :
      q=z := hu q hq rm (hd.trans hseed)
  obtain ⟨q,hp,hm,hf⟩ := exists_prime_mod3_dvd (fermat_mod3 s (by omega))
  have hqz := huF hp hm hf
  rw [hqz] at hp hm hf
  refine ⟨hf,seed_order hp (by omega) hf,?_⟩
  by_contra! small
  have hs := low_factor_index hs6 hp hz small hm hf
  apply nonunique_ninth z
  intro r h rm hd
  apply huF h rm
  rwa [hs]

end Erdos1052SeedCutoff

#print axioms Erdos1052SeedCutoff.binary_seed_cutoff

