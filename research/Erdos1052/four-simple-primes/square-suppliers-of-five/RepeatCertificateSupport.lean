import DonorRow
import SevenSupport
import SevenProduct

/-! Valuation and counting rules for a finite case analysis of repeated odd primes. -/
namespace Erdos1052RepeatCertificate
open Erdos1052Seven

/-- Contributions from genuine components give a lower bound on the exponent of the receiver. -/
theorem incoming_le {n q : ℕ} (ctx : Context n) (hq : q.Prime) (odd : q ≠ 2)
    (D : Finset ℕ) (k v : ℕ → ℕ) (fixed : ∀ p∈D, n.factorization p=k p)
    (valid : ∀ p∈D, 0<k p ∧ q^(v p) ∣ 1+p^(k p)) : (∑ p∈D, v p) ≤ n.factorization q := by
  classical
  have bound := Erdos1052DonorCertificate.donor_row ctx.pos ctx.balance hq odd
    (n.factorization q) D k v valid
  have zero : (∑ p∈D, if n.factorization p=k p then 0 else v p)=0 :=
    Finset.sum_eq_zero (fun p hp => if_pos (fixed p hp))
  simpa [zero,Nat.sub_eq_zero_iff_le] using bound

/-- A forced small prime outside the prescribed four must repeat. -/
theorem forced_repeat {n q a : ℕ} (ctx : Context n) (hq : q.Prime) (odd : q≠2)
    (outside : q∉core) (contribution : a≤n.factorization q) (pos : 0<a)
    (condition : q<2000000 ∨ 2≤a) : q∈repeats n := by
  apply mem_repeat_of_exp hq odd
  rcases condition with small|second
  · have part : q∈odds n := by
      apply Finset.mem_erase.mpr
      refine ⟨odd,?_⟩
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    exact Erdos1052SevenSupport.extra_repeat part outside small ctx.low
  · exact second.trans contribution

/-- An extra component cannot supply more copies of a fixed prime than its
remaining exponent permits. The other components keep their assigned powers. -/
theorem exclude_power {n p q d a b : ℕ} (ctx : Context n)
    (prime : q.Prime) (odd : q≠2) (receiver : n.factorization q=a)
    (D : Finset ℕ) (fresh : p∉D) (k v : ℕ → ℕ)
    (fixed : ∀ s∈D, n.factorization s=k s)
    (valid : ∀ s∈D, 0<k s ∧ q^(v s) ∣ 1+s^(k s))
    (positive : 0<d) (divides : q^b ∣ 1+p^d)
    (too_many : a < b + ∑ s∈D,v s) : n.factorization p≠d := by
  classical
  intro assumed
  let K := fun s => if s=p then d else k s
  let V := fun s => if s=p then b else v s
  have other {s : ℕ} (hs : s∈D) : s≠p := by
    rintro rfl
    exact fresh hs
  have fixed' : ∀s∈insert p D, n.factorization s=K s := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hm
    · simpa [K] using assumed
    · simpa [K,other hm] using fixed s hm
  have valid' : ∀s∈insert p D, 0<K s ∧ q^(V s) ∣ 1+s^(K s) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl|hm
    · simpa [K,V] using And.intro positive divides
    · simpa [K,V,other hm] using valid s hm
  have cap := incoming_le ctx prime odd (insert p D) K V fixed' valid'
  have same : (∑s∈D,V s)=∑s∈D,v s := Finset.sum_congr rfl fun s hs => if_neg (other hs)
  rw [Finset.sum_insert fresh, same, receiver] at cap
  have self : V p=b := if_pos rfl
  rw [self] at cap
  exact (not_lt_of_ge cap) too_many

end Erdos1052RepeatCertificate
#print axioms Erdos1052RepeatCertificate.incoming_le
#print axioms Erdos1052RepeatCertificate.forced_repeat
#print axioms Erdos1052RepeatCertificate.exclude_power
