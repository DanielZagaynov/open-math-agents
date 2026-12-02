import SignedSlice

/-! A second sufficient Eisenstein-norm interval for the A395008 spread bound. -/
namespace SignedCap
open SignedSlice

private theorem ordered {n : ℕ} {a b c : ℤ} (hc : |c|≤|b|) (hb : |b|≤|a|)
    (norm : (n:ℤ)=a^2+b^2+c^2) (hs : 645*(n:ℤ)≤296*(a+b+c)^2) : Narrow n := by
  have ca := hc.trans hb
  have tri := abs_add_le (a-c) c
  rw [sub_add_cancel] at tri
  have gap : |a|-|c| ≤ |a-c| := by linarith
  have aa := mul_self_le_mul_self (sub_nonneg.mpr ca) gap
  have bd : 3*(a-c)^2 ≤ 2*(3*(n:ℤ)-(a+b+c)^2) := by
    nlinarith [sq_nonneg (a-2*b+c)]
  have bound : 148*(|a|-|c|)^2 ≤ 81*(n:ℤ) := by
    nlinarith [sq_abs (a-c)]
  have hcx : c.natAbs ≤ b.natAbs := by exact_mod_cast (show (c.natAbs:ℤ)≤(b.natAbs:ℤ) by simpa using hc)
  have hbx : b.natAbs ≤ a.natAbs := by exact_mod_cast (show (b.natAbs:ℤ)≤(a.natAbs:ℤ) by simpa using hb)
  refine ⟨a.natAbs,b.natAbs,c.natAbs,hcx,hbx,?_,?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    simpa only [sq_abs] using norm
  · apply Int.ofNat_le.mp
    push_cast [Nat.cast_sub (hcx.trans hbx)]
    exact bound

theorem narrow_of_sum {n : ℕ} {a b c : ℤ} (hn : (n:ℤ)=a^2+b^2+c^2)
    (hs : 645*(n:ℤ)≤296*(a+b+c)^2) : Narrow n := by
  rcases le_total |a| |b| with ab | ba
  · rcases le_total |c| |a| with ca | ac
    · exact ordered ca ab (by linarith) (by convert hs using 1; ring)
    · rcases le_total |c| |b| with cb | bc
      · exact ordered ac cb (by linarith) (by convert hs using 1; ring)
      · exact ordered ab bc (by linarith) (by convert hs using 1; ring)
  · rcases le_total |c| |b| with cb | bc
    · exact ordered cb ba hn hs
    · rcases le_total |c| |a| with ca | ac
      · exact ordered bc ca (by linarith) (by convert hs using 1; ring)
      · exact ordered ba ac (by linarith) (by convert hs using 1; ring)

private theorem recover {n : ℕ} {t u v : ℤ} (h : 3*(n:ℤ)=t^2+2*(u^2+u*v+v^2))
    (hd : 3 ∣ t-u-2*v) (hs : 645*(n:ℤ)≤296*t^2) : Narrow n := by
  obtain ⟨z,hz⟩ := hd
  have ht : t=(z+v+u)+(z+v)+z := by omega
  have hn : (n:ℤ)=(z+v+u)^2+(z+v)^2+z^2 := by
    rw [ht] at h
    nlinarith
  exact narrow_of_sum hn (ht ▸ hs)

/-- A large absolute signed coordinate sum is available whenever the corresponding slice
is an Eisenstein norm. Negating both differences fixes the only mod-three ambiguity. -/
theorem narrow_of_eisenstein_slice {n : ℕ} {t u v : ℤ}
    (h : 3*(n:ℤ)=t^2+2*(u^2+u*v+v^2)) (hs : 645*(n:ℤ)≤296*t^2) : Narrow n := by
  have prod : (3:ℤ) ∣ (t-u-2*v)*(t+u+2*v) := by
    refine ⟨(n:ℤ)-u^2-2*u*v-2*v^2,?_⟩
    nlinarith
  have prime : Prime (3:ℤ) := by norm_num
  rcases prime.dvd_or_dvd prod with left | right
  · exact recover h left hs
  · apply recover (t:=t) (u:= -u) (v:= -v) (by nlinarith) _ hs
    rw [show t- -u-2* -v=t+u+2*v by ring]
    exact right

end SignedCap
#print axioms SignedCap.narrow_of_eisenstein_slice
