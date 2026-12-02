import Seed23Forest
import Seed23Donor

/-! A lower bound for the multiplicity supplied by simple primes outside
the entire descendant forest, in the six-candidate Erdős 1052 branch. -/
namespace Seed23Outside
open UnitaryCut Seed23CutNumerics

theorem complementary_sum {n r : ℕ} {K : Finset ℕ} (two : 2∈K) (rk : r∈K)
    (rm : r∈n.primeFactors) (simple : ∀q∈ordinary n K,n.factorization q=1) :
    let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
    let D := forest n r K
    (∑q∈donors\D,(q+1).factorization r)+incoming n r K r =
      ∑q∈donors,(q+1).factorization r := by
  classical
  let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
  let D := forest n r K
  let v (q : ℕ) := (q+1).factorization r
  have ds : D⊆ordinary n K := fun _ h => (Finset.mem_filter.mp h).1
  have dd : D⊆donors := by
    intro q qd
    obtain ⟨pm,qk⟩ := Finset.mem_sdiff.mp (ds qd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun eq => qk (eq ▸ two),pm⟩,simple q (ds qd)⟩
  have rn : r∉D := fun h => (Finset.mem_sdiff.mp (ds h)).2 rk
  have ep : n.factorization r≠0 := by rwa [←Finsupp.mem_support_iff,Nat.support_factorization]
  have own : (shift n r).factorization r=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [shift,add_comm]
    exact fun hit => (Nat.prime_of_mem_primeFactors rm).not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r ep)).mp hit)
  change (∑q∈donors\D,v q)+(∑q∈insert r D,(shift n q).factorization r)=∑q∈donors,v q
  rw [Finset.sum_insert rn,own,zero_add]
  have through : (∑q∈D,(shift n q).factorization r)=∑q∈D,v q :=
    Finset.sum_congr rfl fun q h => by rw [shift,simple q (ds h),pow_one,add_comm]
  rw [through]
  exact Finset.sum_sdiff dd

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
      (if w=15391 ∨ w=15619 then 512 else if w=16651 ∨ w=17839 then 2048 else 16384) ∣ n.factorization w) → z0 = 167772161 →
    let K : Finset ℕ := {2,3967,z0,w}
    let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
    debtFloor w-1 ≤ ∑p∈(donors \ forest n z0 K),(p+1).factorization z0 := by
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
  let donors := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1)
  let D := forest n z K
  let v := fun p : ℕ => (p+1).factorization z
  have sum := complementary_sum two zk zm simple
  change (∑p∈donors\D,v p)+incoming n z K z=∑p∈donors,v p at sum
  change (∑p∈donors,v p)+1=n.factorization z ∧ _ at supply
  change incoming n z K z+debtFloor w≤n.factorization z at debt
  change debtFloor w-1≤∑p∈donors\D,v p
  obtain ⟨st,_⟩ := supply
  clear * - sum st debt
  omega

end Seed23Outside
#print axioms Seed23Outside.outside_of_six_candidate_witness
