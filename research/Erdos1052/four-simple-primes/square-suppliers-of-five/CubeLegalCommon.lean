import NaturalAdmissible
import CubeData173
import CubeCost173

/-! Verify primality, first permissible exponents, and the loss bound in integer arithmetic. -/
namespace Erdos1052CubeData
open Erdos1052Cost197
private instance (p e : ℕ) : Decidable (legal p e) := by unfold legal; infer_instance
private def factorialValue : ℕ := 0x1025ca080005cccf0f7af9738f29dd46cf79ae117322520a030da2b3c117a159e1b556b3c0c58e1239bc76a3c0e0d612db8784717e2b18848bdb5609948251871614d04cfcc5c2cedff0b2e3271490a6712ddce77afd4ff69ea03eb14ed26d0aa10577fdaf3cadfe038051d4e85164f4932ce0973c546e6178c3601b877c257ffa8fd4f42963a6fc4d2fad93097217a1281be2cdb198511029c9ce22b24cff10b47c97e608e3fbe125aea142636fe55342c0000000000000000000000000000000000000000000000000000000000000
private theorem factorialValue_eq : factorialValue = Nat.factorial 253 := by decide +kernel

def fastPrime (p : ℕ) : Bool :=
  if p≤253 then decide p.Prime else decide (p<254^2 ∧ p.gcd factorialValue=1)

private theorem prime_of_fast {p : ℕ} (h : fastPrime p=true) : p.Prime := by
  unfold fastPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i above
    obtain ⟨hi,g⟩ := of_decide_eq_true h
    rw [factorialValue_eq] at g
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0<p) np
    have small : p.minFac≤253 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 254≤p.minFac by omega) 2
      omega
    have divides := Nat.dvd_factorial (Nat.minFac_pos p) small
    have hit := Nat.dvd_gcd (Nat.minFac_dvd p) divides
    rw [g,Nat.dvd_one] at hit
    have := (Nat.minFac_prime (by omega : p≠1)).two_le
    omega

def admissibleTest (p : ℕ) : Bool :=
  fastPrime p && decide (11≤p ∧ p≠13 ∧ legal p (k p) ∧
    (∀u:Fin (j p), legal p u.val → u.val=k p) ∧
    (p^(j p)+1)*(10^12+weight p)*p^(k p) ≤ (p^(k p)+1)*(p^(j p)*10^12))

theorem valid_of_test {p : ℕ} (h : admissibleTest p=true) : Admissible p (k p) (j p) (weight p) := by
  simp only [admissibleTest,Bool.and_eq_true] at h
  exact NatAdmissible.toAdmissible ⟨prime_of_fast h.1,of_decide_eq_true h.2⟩

end Erdos1052CubeData
#print axioms Erdos1052CubeData.valid_of_test
