import RepeatCertificateSupport

/-! A divisibility test for an entire table of fixed prime powers. -/
namespace Erdos1052SeventeenLedger
open Erdos1052Seven

def components (F : Finset ℕ) (k : ℕ → ℕ) : ℕ := ∏ p∈F, (1+p^(k p))

def Agrees (n : ℕ) (F : Finset ℕ) (k : ℕ → ℕ) : Prop :=
  ∀ p∈F, 0<k p ∧ n.factorization p=k p

theorem fixed_subset {n : ℕ} {F : Finset ℕ} {k : ℕ → ℕ} (h : Agrees n F k) :
    F ⊆ n.primeFactors := by
  intro p hp
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,(h p hp).2]
  exact (h p hp).1.ne'

private theorem true_product {n : ℕ} {F : Finset ℕ} {k : ℕ → ℕ} (h : Agrees n F k) :
    components F k = ∏ p∈F, (1+p^n.factorization p) := by
  apply Finset.prod_congr rfl
  intro p hp
  rw [(h p hp).2]

theorem components_dvd {n : ℕ} (ctx : Context n) {F : Finset ℕ} {k : ℕ → ℕ}
    (h : Agrees n F k) : components F k ∣ 2*n := by
  rw [true_product h,←ctx.balance]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (fixed_subset h)

private theorem valuation {n q v : ℕ} (ctx : Context n) (pr : q.Prime) (odd : q≠2)
    (dv : q^v ∣ 2*n) : v≤n.factorization q := by
  have cap := (pr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide : 2≠0) ctx.pos.ne')).mp dv
  have zero : (2:ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun d => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
  simpa [Nat.factorization_mul (by decide : 2≠0) ctx.pos.ne',Finsupp.add_apply,zero] using cap

theorem component_contribution {n q v : ℕ} (ctx : Context n) {F : Finset ℕ} {k : ℕ→ℕ}
    (h : Agrees n F k) (hq : q.Prime) (odd : q≠2) (div : q^v ∣ components F k) :
    v≤n.factorization q := valuation ctx hq odd (div.trans (components_dvd ctx h))

theorem forbidden_exponent {n p q e : ℕ} (ctx : Context n) {F : Finset ℕ} {k : ℕ→ℕ}
    (h : Agrees n F k) (fresh : p∉F) (pos : 0<e)
    (qF : q∈F) (pr : q.Prime) (odd : q≠2)
    (excess : q^(k q+1) ∣ (1+p^e)*components F k) : n.factorization p≠e := by
  intro exactExp
  have pm : p∈n.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,exactExp]
    exact pos.ne'
  have sub := Finset.insert_subset pm (fixed_subset h)
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_insert fresh,exactExp,←true_product h,ctx.balance] at div
  have too := valuation ctx pr odd (excess.trans div)
  rw [(h q qF).2] at too
  omega

end Erdos1052SeventeenLedger
#print axioms Erdos1052SeventeenLedger.component_contribution
#print axioms Erdos1052SeventeenLedger.forbidden_exponent
