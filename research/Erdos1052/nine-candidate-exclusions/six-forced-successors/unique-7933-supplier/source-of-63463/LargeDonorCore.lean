import LargeDonorMinimum
import OMAReductions.R_Erdos1052_erdos_1052_R1

/-! Localizing the ordinary source of a known divisor in a finite prime list. -/

namespace Erdos1052LargeDonor
open Finset
/-- Two distinct odd prime divisors of an even successor consume their full
product, including the factor of two. -/
theorem successor_size {r d q : ℕ} (hr : r.Prime) (hd : d.Prime)
    (different : r≠d) (ro : r≠2) (dodd : d≠2) (h2 : 2∣q+1)
    (rdiv : r∣q+1) (ddiv : d∣q+1) : 2*r*d ≤ q+1 := by
  have c1 : Nat.Coprime 2 r := (Nat.coprime_primes Nat.prime_two hr).mpr (Ne.symm ro)
  have c2 : Nat.Coprime (2*r) d :=
    ((Nat.coprime_primes Nat.prime_two hd).mpr (Ne.symm dodd)).mul_left
      ((Nat.coprime_primes hr hd).mpr different)
  exact Nat.le_of_dvd (by omega) (c2.mul_dvd_of_dvd_of_dvd (c1.mul_dvd_of_dvd_of_dvd h2 rdiv) ddiv)


abbrev Alternatives (z q : ℕ) (Q : Finset ℕ) : Prop :=
  10^12≤q+1 ∨ z∣q+1 ∨ ∃ d ∈ Q, d<q ∧ d∣q+1

theorem split_source {z q w : ℕ} {Q A : Finset ℕ}
    (decomp : ∃ (a u v e : ℕ) (I J : Finset ℕ), 0<a ∧ I⊆A ∧
      J⊆Q.filter (·<q) ∧ Disjoint I J ∧
      q+1=2^a*3967^u*w^v*z^e*(∏ d∈I,d)*∏ d∈J,d)
    (smooth : ∀ (a u v : ℕ) (I : Finset ℕ), 0<a → I⊆A →
      q+1=2^a*(3967^u*w^v*∏ d∈I,d) → 10^12≤q+1) : Alternatives z q Q := by
  obtain ⟨a,u,v,e,I,J,ha,hi,hj,_,eq⟩ := decomp
  by_cases empty : J=∅
  · by_cases ez : e=0
    · exact Or.inl (smooth a u v I ha hi (by simpa [empty,ez,mul_assoc] using eq))
    · right; left
      have pow : z∣z^e := dvd_pow_self z ez
      rw [eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right pow _) _) _
  · right; right
    obtain ⟨d,hd⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have mem := Finset.mem_filter.mp (hj hd)
    refine ⟨d,mem.1,mem.2,?_⟩
    rw [eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hd) _

theorem listed_or_outside {n q : ℕ} {S : Finset ℕ} (L : List ℕ)
    (nz : n≠0) (hq : q∈n.primeFactors) (simple : n.factorization q=1) (pays : 63463∣q+1)
    (supp : ∀ d, d∈S ↔ d.Prime ∧ d≠2 ∧ d^2∣n) :
    q∈L ∨ q∈n.primeFactors \ (({2,3,5,7,19,31,223,607}:Finset ℕ) ∪ S ∪ L.toFinset) := by
  by_cases list : q∈L
  · exact Or.inl list
  right
  refine Finset.mem_sdiff.mpr ⟨hq,?_⟩
  intro hit
  have big := Nat.le_of_dvd (Nat.succ_pos q) pays
  rcases Finset.mem_union.mp hit with core|mem
  · rcases Finset.mem_union.mp core with h|h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      clear * - h big
      omega
    · have sq := ((supp q).mp h).2.2
      have two := ((Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization nz).mp sq
      omega
  · exact list (List.mem_toFinset.mp mem)

theorem localize {q z : ℕ} {Q : Finset ℕ} {L choices : List ℕ}
    (primeQ : ∀ d∈Q, d.Prime) (primeZ : z.Prime) (hz : 10000000≤z)
    (step : ∀ t∈Q, Alternatives z t Q) (whereQ : q∈L ∨ q∈Q)
    (pq : q.Prime) (pays : 63463∣q+1) (cap : q<10^12)
    (table : L.filter (fun p => decide (63463∣p+1))=choices) : q∈choices := by
  rcases whereQ with listed|out
  · rw [←table]
    exact List.mem_filter.mpr ⟨listed,decide_eq_true pays⟩
  have big := Nat.le_of_dvd (Nat.succ_pos q) pays
  have eq2 : 2∣q+1 := by
    obtain ⟨k,hk⟩ := pq.odd_of_ne_two (by clear * - big; omega)
    exact ⟨k+1,by clear * - hk; omega⟩
  have large {d : ℕ} (pd : d.Prime) (lo : 9999999≤d) (dd : d∣q+1) : False := by
    have h := successor_size (by norm_num : Nat.Prime 63463) pd (by clear * - lo; omega)
      (by decide) (by clear * - lo; omega) eq2 pays dd
    clear * - h lo cap
    norm_num at cap
    omega
  exfalso
  rcases step q out with huge|divz|⟨d,hd,_,dd⟩
  · clear * - huge cap pays
    norm_num at huge cap
    omega
  · exact large primeZ (by omega) divz
  · have minBound := minimum_of_descent (Q:=Q) (z:=z) (M:=10^12)
        (fun t ht => (step t ht).imp_right (Or.imp_right fun ⟨d,hm,lt,_⟩=>⟨d,hm,lt⟩)) hd
    apply large (primeQ d hd) _ dd
    clear * - minBound hz
    omega

end Erdos1052LargeDonor
#print axioms Erdos1052LargeDonor.localize
