import Cost197

/-! Verify the Euler-factor correction with an inequality of natural numbers. -/
namespace Erdos1052Cost197

def NatAdmissible (p k j w : ℕ) : Prop :=
  p.Prime ∧ 11 ≤ p ∧ p ≠ 13 ∧ legal p k ∧ (∀ u : Fin j, legal p u.val → u.val = k) ∧
  (p^j+1)*(10^12+w)*p^k ≤ (p^k+1)*(p^j*10^12)

theorem NatAdmissible.toAdmissible {p k j w : ℕ} (h : NatAdmissible p k j w) :
    Admissible p k j w := by
  obtain ⟨hp,hmin,hd,hk,hj,hm⟩ := h
  refine ⟨hp,hmin,hd,hk,hj,?_⟩
  have hpos : (0:ℚ)<p := by exact_mod_cast hp.pos
  have mass : (((p:ℚ)^j+1)*(10^12+w))*(p:ℚ)^k ≤ ((p:ℚ)^k+1)*((p:ℚ)^j*10^12) := by
    exact_mod_cast hm
  calc
    (1+((p:ℚ)^j)⁻¹)*(1+(w:ℚ)/10^12) =
        (((p:ℚ)^j+1)*(10^12+w))/((p:ℚ)^j*10^12) := by field_simp
    _ ≤ ((p:ℚ)^k+1)/(p:ℚ)^k := (div_le_div_iff₀ (by positivity) (by positivity)).mpr mass
    _ = 1+((p:ℚ)^k)⁻¹ := by field_simp

/-- A single greatest-common-divisor test suffices for the large table entries. -/
theorem prime_from_factorial {p : ℕ} (lo : 212 < p) (hi : p < 213^2)
    (cop : p.gcd (Nat.factorial 212) = 1) : p.Prime := by
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega : 0 < p) np
  have small : p.minFac ≤ 212 := by
    by_contra! h
    have hx := Nat.pow_le_pow_left (show 213 ≤ p.minFac by omega) 2
    omega
  have divides := Nat.dvd_factorial (Nat.minFac_pos p) small
  have hit := Nat.dvd_gcd (Nat.minFac_dvd p) divides
  rw [cop,Nat.dvd_one] at hit
  have nontrivial := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  omega

end Erdos1052Cost197

#print axioms Erdos1052Cost197.NatAdmissible.toAdmissible
