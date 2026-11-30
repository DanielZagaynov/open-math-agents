import OMAReductions.R_Erdos1052_erdos_1052_R1
import FermatCutoff

/-! Bridge from the H2 hypotheses of PR #92981. -/

namespace Erdos1052SeedCutoff

private lemma unitary_two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne'] at hsum
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hsum]
    exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
  simpa [hv, add_comm] using hd

/-- Every nine-candidate branch seed is at least ten million.
The support implication, binary divisibility and prior cutoff all come from
the H2 hypotheses of the nine-candidate reduction. -/
theorem nine_candidate_lower_bound {n z w : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hmod : ∀ q : ℕ, q.Prime → q≠2 → q≠5 → q%3=2 → q∣n → q∈S)
    (ha : 64 ∣ padicValNat 2 n) (heq : S={3967,z,w}) (hw : w%3=1)
    (hd : z ∣ 2^padicValNat 2 n + 1) (hz : 2097153 ≤ z) :
    let s := padicValNat 2 (padicValNat 2 n)
    z ∣ Nat.fermatNumber s ∧ orderOf (2:ZMod z) = 2^(s+1) ∧ 10000000 ≤ z := by
  let a := padicValNat 2 n
  have hapos : 0<a := by
    by_contra! h
    have hzero : a=0 := by omega
    change z∣2^a+1 at hd
    have hz2 : z∣2 := by simpa [hzero] using hd
    have := Nat.le_of_dvd (by decide : 0<2) hz2
    omega
  have h4 : 4∣a := (by decide : 4∣64).trans ha
  have hu (q : ℕ) (hq : q.Prime) (hr : q%3=2) (hdq : q ∣ 2^a+1) : q=z := by
    have h2 : q ≠ 2 := by
      rintro rfl
      have hv : 2∣2^a := dvd_pow_self 2 hapos.ne'
      have := (Nat.dvd_add_iff_right hv).2 hdq
      omega
    have h5 : q ≠ 5 := by
      rintro rfl
      obtain ⟨b,hb⟩ := h4
      have := Nat.dvd_iff_mod_eq_zero.mp hdq
      rw [hb,pow_mul,Nat.add_mod,Nat.pow_mod] at this
      norm_num at this
    have hqn := (hq.dvd_mul.mp (hdq.trans (unitary_two_pow_add_one_dvd hn hapos))).resolve_left
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have hmem := hmod q hq h2 h5 hr hqn
    simp only [heq,Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with rfl|hz'|rfl
    · omega
    · exact hz'
    · omega
  exact binary_seed_cutoff hapos ha hz hu

end Erdos1052SeedCutoff

#print axioms Erdos1052SeedCutoff.nine_candidate_lower_bound
