import JointTransfer
import JointStrong
import Seed23Outside

/-! Simultaneous outside multiplicity in both forests, under the complete
six-candidate hypotheses of the Erdős 1052 reduction. -/
namespace Seed23JointNumerics
open Seed23CutNumerics
def sharpFloor (w : ℕ) : ℕ := if w=18121 then 44 else jointFloor w

theorem sharp_bound {w j k bz cz dz bw cw hw iz iw : ℕ}
    (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ))
    (zfloor : debtFloor w≤j) (wfloor : WCutNumerics.threshold w true≤k)
    (bzp : 0<bz) (bwp : 0<bw)
    (zlo : Z^j<(3967^cz*w^dz)*2^bz) (zhi : (3967^cz*w^dz)*2^bz<2*Z^j)
    (wlo : w^k<(3967^cw*Z^hw)*2^bw) (whi : (3967^cw*Z^hw)*2^bw<2*w^k)
    (izl : iz<16) (iwl : iw<16)
    (zok : allowed (Z^j) ((3967^cz*w^dz)*2^bz) bz cz (box iz)=true)
    (wok : allowed (w^k) ((3967^cw*Z^hw)*2^bw) bw cw (box iw)=true)
    (dis : (iz &&& iw)=0)
    (joint : ((3967^cz*w^dz)*2^bz)*((3967^cw*Z^hw)*2^bw)*17447050509549568*
      (box iz).lowerDen*(box iw).lowerDen < Z^j*w^k*17448605820327127*
      (box iz).lowerNum*(box iw).lowerNum) (cross : hw<j) : sharpFloor w+1≤j+k := by
  by_cases e : w=18121
  · subst w
    exact Seed23JointStrong.bound zfloor wfloor bzp bwp zlo zhi wlo whi izl iwl zok wok dis joint cross
  · simpa [sharpFloor,e] using
      (bound ws zfloor wfloor bzp bwp zlo zhi wlo whi izl iwl zok wok dis joint)

end Seed23JointNumerics

namespace Seed23JointWitness
open UnitaryCut Seed23CutGroups Seed23CutNumerics Seed23JointMask Seed23JointNumerics
set_option maxHeartbeats 1500000 in
theorem joint_outside_of_six_candidate_witness : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
    sharpFloor w ≤ (∑p∈(donors \ forest n z0 K),(p+1).factorization z0) + WForest.outside n z0 w := by
  intro n hu hn S hS hcap h3 h5 h7 h19 h31 h223 h607 hin hsmall hres hodd hpow
    hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381 h19423 e7933 e8191
    e16381 e19423 z w witness hseed

  have debt := Seed23Forest.debt_of_six_candidate_witness n hu hn S hS hcap h3 h5 h7 h19 h31
    h223 h607 hin hsmall hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381
    h19423 e7933 e8191 e16381 e19423 z w witness hseed
  have supply := Seed23Donor.ordinary_supply_of_six_candidate_witness n hu hn S hS hcap h3 h5 h7 h19 h31
    h223 h607 hin hsmall hres hodd hpow hforbid hnocross ha h4096 h8192 hcard h7933 h8191 h16381
    h19423 e7933 e8191 e16381 e19423 z w witness hseed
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

  have wm := rm w (by simp)
  have wk : w∈K := by simp [K]
  have zgt : 3967<z := by decide
  have wgt : 3967<w := by clear * - rangeW; omega
  have wz : w<z := by dsimp [z]; clear * - rangeW; omega
  have w2 : w≠2 := by clear * - wgt; omega
  have z2 : z≠2 := by decide
  let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
  let D := forest n z K
  let o := ∑q∈(donors \ D),(q+1).factorization z
  let j := o+1
  let k := WForest.outside n z w
  have through := Seed23Outside.complementary_sum two zk zm simple
  change o+incoming n z K z = ∑q∈donors,(q+1).factorization z at through
  change (∑q∈donors,(q+1).factorization z)+1=n.factorization z ∧ _ at supply
  have supplies := supply.1
  have zs : j+incoming n z K z=n.factorization z := by
    dsimp [j]
    clear * - through supplies
    omega
  have jf : debtFloor w≤j := by
    change incoming n z K z + debtFloor w≤n.factorization z at debt
    clear * - debt zs
    omega
  have ks : k+incoming n w K w=n.factorization w := outside_account hu wm w2
  have kf : WCutNumerics.threshold w true≤k :=
    (WForest.outside_bounds hu hw wz wm tm fm (Nat.odd_iff.mpr hodd) simple known).2.2 rfl
  let bz := incoming n z K 2
  let bw := incoming n w K 2
  let cz := incoming n z K 3967
  let cw := incoming n w K 3967
  let dz := incoming n z K w
  let dw := incoming n w K z
  let v := (3967^cz*w^dz)*2^bz
  let u := (3967^cw*z^dw)*2^bw
  have repz : (v:ℚ)/(z^j:ℕ) = forestRatio n z K := four_ratio rfl zgt wgt wz.ne' zs
  have swap : K={2,3967,w,z} := by
    ext x
    simp only [K,Finset.mem_insert,Finset.mem_singleton]
    exact or_congr_right (or_congr_right or_comm)
  have repw : (u:ℚ)/(w^k:ℕ) = forestRatio n w K := four_ratio swap wgt zgt wz.ne ks
  have findMask {r : ℕ} (root : r∈n.primeFactors) (rk : r∈K) (nf : r≠3967) :
      ∃m : Flag, forest n r K∩H=m.primes := by
    obtain ⟨a,b,c,e,mask⟩ := choice_set hu two fixed root rk nf fm (Nat.odd_iff.mpr hodd) simple known
    exact ⟨⟨a,b,c,e⟩,mask⟩
  obtain ⟨m,mr⟩ := findMask zm zk zgt.ne'
  obtain ⟨h,ms⟩ := findMask wm wk wgt.ne'
  have xp : 0<z^j := Nat.pow_pos (by clear * - zgt; omega)
  have yp : 0<w^k := Nat.pow_pos (by clear * - wgt; omega)
  obtain ⟨bzp,zlo,zhi,zok⟩ := exact_box hu two tm zm zk z2 simple known m mr xp repz
  obtain ⟨bwp,wlo,whi,wok⟩ := exact_box hu two tm wm wk w2 simple known h ms yp repw
  obtain ⟨dis,joined⟩ := paired_integral hu two tm zm wm zk wk wz.ne' z2 w2 simple known m h mr ms xp yp repz repw
  have all := shared_valuation hu two tm zm wm zk wk wz.ne' z2 w2 simple zm z2
  have shiftTwo : z∣shift n 2 := by simpa [shift,add_comm 1] using hb
  have vp := (Nat.prime_of_mem_primeFactors zm).factorization_pos_of_dvd
    (show shift n 2≠0 by dsimp [shift]; positivity) shiftTwo
  have hwj : dw<j := by
    change incoming n w K z<j
    clear * - vp all zs
    omega
  have finalBound := Seed23JointNumerics.sharp_bound (w:=w) (j:=j) (k:=k) (bz:=bz) (cz:=cz) (dz:=dz)
    (bw:=bw) (cw:=cw) (hw:=dw) (iz:=m.idx) (iw:=h.idx) hw jf kf bzp bwp zlo zhi wlo whi
    (idx_small m) (idx_small h) zok wok dis joined hwj
  change sharpFloor w≤o+k
  dsimp [j] at finalBound
  clear * - finalBound
  omega

end Seed23JointWitness
#print axioms Seed23JointWitness.joint_outside_of_six_candidate_witness
