import CutAccounting
/-! A positive number of copies of 167772161 must originate outside the
whole simple-prime forest rooted at 167772161. -/
namespace Seed23Forest
open UnitaryCut Seed23CutGroups Seed23CutNumerics Seed23CutAccounting
theorem debt_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    let K : Finset ℕ := {2,3967,z0,w}
    incoming n z0 K z0 + debtFloor w ≤ n.factorization z0 := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness hseed

  subst z
  obtain ⟨hs,_,hb,he,_,hw,hww⟩ := witness
  let z : ℕ := 167772161
  let K : Finset ℕ := {2,3967,z,w}
  have two : 2∈K := by simp [K]
  have fixed : 3967∈K := by simp [K]
  have zk : z∈K := by simp [K]
  have rangeW : 15000<w ∧ w<19000 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have supp : ∀q, q∈({3967,z,w}:Finset ℕ) ↔ q.Prime ∧ q≠2 ∧ q^2∣n := hs ▸ hS
  have rm (p : ℕ) (pr : p∈({3967,z,w}:Finset ℕ)) : p∈n.primeFactors := by
    obtain ⟨prime,_,div⟩ := (supp p).mp pr
    exact Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 2≠0)).trans div,hu.2.ne'⟩
  have zm := rm z (by simp)
  have fm := rm 3967 (by simp)
  rw [←Nat.factorization_def n Nat.prime_two] at hb
  have tm : 2∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    intro eq
    rw [eq] at hb
    norm_num at hb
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
    simp only [K,Finset.mem_insert,Finset.mem_singleton]
    have dis : H∩K=∅ := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    intro bad
    have mk : q∈K := by simpa only [K,Finset.mem_insert,Finset.mem_singleton] using bad
    have := Finset.mem_inter.mpr ⟨qm,mk⟩
    rw [dis] at this
    exact Finset.notMem_empty q this
  let B := incoming n z K 2
  let c := incoming n z K 3967
  let d := incoming n z K w
  let h := incoming n z K z
  let e := n.factorization z
  have lt : h<e := cut_deficit_pos hu two tm zm zk (by decide)
    (by simpa [shift,add_comm 1] using hb)
  let j := e-h
  have jp : 0<j := Nat.sub_pos_of_lt lt
  have split : e=j+h := (Nat.sub_add_cancel lt.le).symm
  let v := (3967^c*w^d)*2^B
  have wtwo : w≠2 := by clear * - rangeW; omega
  have wfixed : w≠3967 := by clear * - rangeW; omega
  have wz : w≠z := by dsimp [z]; clear * - rangeW; omega
  have num : (∏k∈K,(k:ℚ)^incoming n z K k)=(v:ℚ)*(z:ℚ)^h := by
    simp [K,Finset.prod_insert,wtwo.symm,wfixed.symm,wz.symm,z,v,B,c,d,h]
    ring
  have rep : (v:ℚ)/(z^j:ℕ)=(∏k∈K,(k:ℚ)^incoming n z K k)/(z:ℚ)^e := by
    rw [num,split,pow_add]
    push_cast
    field_simp [show (z:ℚ)≠0 by dsimp [z]; norm_num]
  obtain ⟨lo,hi,tab⟩ := forest_admissible hu two fixed tm fm zm zk (by decide) (by decide)
    (Nat.odd_iff.mpr hodd) simple known (show 0<z^j by dsimp [z]; positivity) rep
  have bp : 0<B := by
    have ev : 2∣shift n z := by
      have hw' : Odd (z^e) := (by decide : Odd z).pow
      obtain ⟨k,hk⟩ := hw'
      exact ⟨k+1,by change 1+z^e=_; rw [hk]; ring⟩
    have p := Nat.prime_two.factorization_pos_of_dvd (show shift n z≠0 by dsimp [shift]; positivity) ev
    have le := Finset.single_le_sum (f:=fun q => (shift n q).factorization 2)
      (fun q _ => Nat.zero_le _) (Finset.mem_insert_self z (forest n z K))
    change 0 < ∑q∈insert z (forest n z K),(shift n q).factorization 2
    exact lt_of_lt_of_le p le
  have below := debt_bound w j B c d hw jp bp lo hi tab
  change h+debtFloor w≤e
  rw [split]
  exact by simpa [Nat.add_comm] using Nat.add_le_add_right below h

end Seed23Forest
#print axioms Seed23Forest.debt_of_six_candidate_witness
