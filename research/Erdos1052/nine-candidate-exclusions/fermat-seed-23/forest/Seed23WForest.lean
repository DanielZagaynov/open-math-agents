import WForest

/-! The third-prime forest valuation bounds under the complete six-candidate
branch hypotheses, with arbitrary exceptional prime. -/
namespace Seed23WForest
open UnitaryCut Seed23CutGroups
theorem outside_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
      (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384) ∣ n.factorization w) →
    let j := WForest.outside n z0 w
    2≤j ∧ (WCutNumerics.threshold w false≤j ∨ z0<w^j) ∧
      (z0=167772161 → WCutNumerics.threshold w true≤j) := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness

  obtain ⟨hs,_,hb,he,hz,hw,hww⟩ := witness
  let K := WForest.roots z w
  have two : 2∈K := by simp [K,WForest.roots]
  have fixed : 3967∈K := by simp [K,WForest.roots]
  have zk : z∈K := by simp [K,WForest.roots]
  have rangeW : 15000<w ∧ w<19000 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have supp : ∀q, q∈({3967,z,w}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n := hs ▸ hS
  have rm (p : ℕ) (pr : p∈({3967,z,w}:Finset ℕ)) : p∈n.primeFactors := by
    obtain ⟨prime,_,div⟩ := (supp p).mp pr
    exact Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 2≠0)).trans div,hu.2.ne'⟩
  have wm := rm w (by simp)
  have fm := rm 3967 (by simp)
  rw [←Nat.factorization_def n Nat.prime_two] at hb
  have tm : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    intro eq
    have dv : z∣2 := by simpa [eq] using hb
    have b := Nat.le_of_dvd (by decide : 0<2) dv
    clear * - b hz
    omega
  have simple : ∀q∈ordinary n K,n.factorization q=1 := by
    intro q qm
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp qm
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.factorization_pos_of_dvd hu.2.ne' (Nat.dvd_of_mem_primeFactors mem)
    have cap : ¬q^2∣n := by
      intro dv
      have eq := (supp q).mpr ⟨prime,fun h => miss (h ▸ two),dv⟩
      exact miss (Finset.mem_insert_of_mem eq)
    rw [prime.pow_dvd_iff_le_factorization hu.2.ne'] at cap
    clear * - pos cap
    omega
  have known : H⊆ordinary n K := by
    intro q qm
    have d : q∣n := by
      simp only [H,Finset.mem_insert,Finset.mem_singleton] at qm
      rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact h3
      · exact h5
      · exact h7
      · exact h19
      · exact h31
      · exact h223
      · exact h607
      · exact h7933
      · exact h8191
      · exact h16381
      · exact h19423
    have pr : q.Prime := by
      simp only [H,Finset.mem_insert,Finset.mem_singleton] at qm
      rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num1
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr,d,hu.2.ne'⟩,?_⟩
    have lowq := (by decide +kernel : ∀q∈H, q<20000) q qm
    have qz : q≠z := by clear * - hz lowq; omega
    have bad : q∉({2,3967,w}:Finset ℕ) := by
      have d : Disjoint H ({2,3967,w}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
      exact Finset.disjoint_left.mp d qm
    simp only [K,WForest.roots,Finset.mem_insert,Finset.mem_singleton]
    simp only [Finset.mem_insert,Finset.mem_singleton] at bad
    clear * - bad qz
    tauto
  exact WForest.outside_bounds hu hw (by clear * - hz rangeW; omega) wm tm fm
    (Nat.odd_iff.mpr hodd) simple known

end Seed23WForest
#print axioms Seed23WForest.outside_of_six_candidate_witness
