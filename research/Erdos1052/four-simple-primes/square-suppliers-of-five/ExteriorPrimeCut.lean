import CubeRepeatedLedger

/-! Every nonempty set of odd prime-power components must receive a prime
from a shifted component outside that set. -/
namespace Erdos1052Exterior

theorem outside_supplier {n : ℕ} (hn : 0<n)
    (bal : ∏p∈n.primeFactors,(1+p^n.factorization p)=2*n)
    {W : Finset ℕ} (sub : W⊆n.primeFactors.erase 2) (nonempty : W.Nonempty) :
    ∃p∈n.primeFactors\W, ∃q∈W,q∣1+p^n.factorization p := by
  classical
  let f := fun p : ℕ => p^n.factorization p
  let g := fun p : ℕ => (1+f p)/2
  let X := ∏q∈W,f q
  let G := ∏p∈W,g p
  let H := ∏p∈n.primeFactors\W,(1+f p)
  have subset : W⊆n.primeFactors := fun p pm => Finset.mem_of_mem_erase (sub pm)
  have pp (p : ℕ) (pm : p∈W) : p.Prime := Nat.prime_of_mem_primeFactors (subset pm)
  have no2 (p : ℕ) (pm : p∈W) : p≠2 := (Finset.mem_erase.mp (sub pm)).1
  have ep (p : ℕ) (pm : p∈W) : n.factorization p≠0 := by
    rw [←Finsupp.mem_support_iff,Nat.support_factorization]; exact subset pm
  have fp (p : ℕ) (pm : p∈W) : 1<f p := one_lt_pow₀ (pp p pm).one_lt (ep p pm)
  have mult (p : ℕ) (pm : p∈W) : 1+f p=2*g p := by
    have odd : Odd (f p) := ((pp p pm).odd_of_ne_two (no2 p pm)).pow
    obtain ⟨k,hk⟩ := odd
    dsimp only [g]
    omega
  have smaller : G<X := by
    apply Finset.prod_lt_prod_of_nonempty _ _ nonempty
    · intro p pm
      dsimp only [g]
      have := fp p pm
      omega
    · intro p pm
      dsimp only [g]
      have := fp p pm
      omega
  have xd : X∣n := by
    have h := Finset.prod_dvd_prod_of_subset W n.primeFactors f subset
    exact h.trans (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn.ne').symm)
  have whole : 2*n=H*(2^W.card*G) := by
    rw [←bal,←Finset.prod_sdiff (f:=fun p => 1+f p) subset]
    congr 1
    calc
      (∏p∈W,(1+f p)) = ∏p∈W,(2*g p) := Finset.prod_congr rfl mult
      _ = _ := by rw [Finset.prod_mul_distrib]; simp [G]
  have divides : X∣H*(2^W.card*G) := whole ▸ xd.trans (dvd_mul_left n 2)
  by_contra missing
  have cH : Nat.Coprime X H := by
    apply Nat.Coprime.prod_left
    intro q qm
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p pm
    exact (Nat.Prime.coprime_iff_not_dvd (pp q qm)).mpr (fun d => missing ⟨p,pm,q,qm,d⟩)
  have c2 : Nat.Coprime X 2 := by
    apply Nat.Coprime.prod_left
    intro q qm
    exact ((Nat.coprime_primes (pp q qm) Nat.prime_two).mpr (no2 q qm)).pow_left _
  have final := (c2.pow_right _).dvd_of_dvd_mul_left (cH.dvd_of_dvd_mul_left divides)
  have gp : 0<G := Finset.prod_pos fun p hp => by
    dsimp only [g]
    have := fp p hp
    omega
  exact (not_le_of_gt smaller) (Nat.le_of_dvd gp final)

#print axioms outside_supplier
end Erdos1052Exterior
