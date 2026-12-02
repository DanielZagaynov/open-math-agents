import NaturalAdmissible
import Data197

/-! Verify primality, first permissible exponents, and the loss bound in integer arithmetic. -/
namespace Erdos1052Data197
open Erdos1052Cost197
private instance (p e : ℕ) : Decidable (legal p e) := by unfold legal; infer_instance
private def factorialValue : ℕ := 0x327eab98b3ee3b307022c1b03d72df1dc6c6511f3dccca39d53d6d2a38b19094c5e2e76f471343b56335eab7f9db08b9df7cdea41ad15d88e823da638610f8162f89ba45f085412f245d69a04de364e86067fa4e7bfb5d70f229980280e3b50ee96821ba86cfd10ef498f0f708b6e83033b140bb643c1d64b091340feba8bd0b379cd6b3c28b3a825a4d9bd45470000000000000000000000000000000000000000000000000000
private theorem factorialValue_eq : factorialValue = Nat.factorial 212 := by decide +kernel

def fastPrime (p : ℕ) : Bool :=
  if p≤212 then decide p.Prime else decide (p<213^2 ∧ p.gcd factorialValue=1)

private theorem prime_of_fast {p : ℕ} (h : fastPrime p=true) : p.Prime := by
  unfold fastPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i above
    obtain ⟨hi,g⟩ := of_decide_eq_true h
    rw [factorialValue_eq] at g
    exact prime_from_factorial (by omega) hi g

def admissibleTest (p : ℕ) : Bool :=
  fastPrime p && decide (11≤p ∧ p≠13 ∧ legal p (k p) ∧
    (∀u:Fin (j p), legal p u.val → u.val=k p) ∧
    (p^(j p)+1)*(10^12+weight p)*p^(k p) ≤ (p^(k p)+1)*(p^(j p)*10^12))

theorem valid_of_test {p : ℕ} (h : admissibleTest p=true) : Admissible p (k p) (j p) (weight p) := by
  simp only [admissibleTest,Bool.and_eq_true] at h
  exact NatAdmissible.toAdmissible ⟨prime_of_fast h.1,of_decide_eq_true h.2⟩

end Erdos1052Data197
#print axioms Erdos1052Data197.valid_of_test
