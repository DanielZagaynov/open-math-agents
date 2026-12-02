import Mathlib

/-! A sufficient condition for the squarefree sibling, valid for any radius. -/
namespace SignedSlice

def Narrow (n : ℕ) : Prop := ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧
  n=x^2+y^2+z^2 ∧ 148*(x-z)^2 ≤ 81*n

private theorem arithmetic {w c s n : ℤ} (hw : 0≤w)
    (hn : w^2+c^2≤n) (hs : 225*s^2≤n) (h : w≤c+s) : 148*w^2≤81*n := by
  by_contra! bad
  have csmall : 2000*c < 1819*w := by
    by_contra! hle
    have hh := mul_self_le_mul_self (by positivity : 0≤1819*w) hle
    nlinarith [sq_nonneg w]
  have slarge : 181*w < 2000*s := by omega
  have hh := mul_self_lt_mul_self (by positivity : 0≤181*w) slarge
  nlinarith [sq_nonneg w]

private theorem ordered {n : ℕ} {a b c : ℤ} (hc : |c|≤|b|) (hb : |b|≤|a|)
    (norm : (n:ℤ)=a^2+b^2+c^2) (hs : 225*(a+b+c)^2≤(n:ℤ)) : Narrow n := by
  have ca := hc.trans hb
  have mag : (|a|-|c|)^2+|b|^2 ≤ (n:ℤ) := by
    have hh := mul_self_le_mul_self (sub_nonneg.mpr ca) (show |a|-|c|≤|a| by linarith [abs_nonneg c])
    nlinarith [sq_abs a, sq_abs b, sq_nonneg c]
  have tri : |a|-|c| ≤ |b|+|a+b+c| := by
    have one := abs_add_le (a+b+c) (-b)
    have two := abs_add_le (a+c) (-c)
    have e1 : a+b+c+ -b = a+c := by ring
    have e2 : a+c+ -c = a := by ring
    rw [e1,abs_neg] at one
    rw [e2,abs_neg] at two
    linarith
  have hs' : 225*|a+b+c|^2≤(n:ℤ) := by rwa [sq_abs]
  have bound := arithmetic (sub_nonneg.mpr ca) mag hs' tri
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
    (hs : 225*(a+b+c)^2≤(n:ℤ)) : Narrow n := by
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
    (hd : 3 ∣ t-u-2*v) (hs : 225*t^2≤(n:ℤ)) : Narrow n := by
  obtain ⟨z,hz⟩ := hd
  have ht : t=(z+v+u)+(z+v)+z := by omega
  have hn : (n:ℤ)=(z+v+u)^2+(z+v)^2+z^2 := by
    rw [ht] at h
    nlinarith
  exact narrow_of_sum hn (ht ▸ hs)

/-- A small signed coordinate sum is available whenever the corresponding slice
is an Eisenstein norm. Negating both differences fixes the only mod-three ambiguity. -/
theorem narrow_of_eisenstein_slice {n : ℕ} {t u v : ℤ}
    (h : 3*(n:ℤ)=t^2+2*(u^2+u*v+v^2)) (hs : 225*t^2≤(n:ℤ)) : Narrow n := by
  have prod : (3:ℤ) ∣ (t-u-2*v)*(t+u+2*v) := by
    refine ⟨(n:ℤ)-u^2-2*u*v-2*v^2,?_⟩
    nlinarith
  have prime : Prime (3:ℤ) := by norm_num
  rcases prime.dvd_or_dvd prod with left | right
  · exact recover h left hs
  · apply recover (t:=t) (u:= -u) (v:= -v) (by nlinarith) _ hs
    rw [show t- -u-2* -v=t+u+2*v by ring]
    exact right

theorem narrow_double_eisenstein {m : ℕ} {u v : ℤ}
    (h : (m:ℤ)=u^2+u*v+v^2) : Narrow (2*m) := by
  apply narrow_of_sum (a:=u) (b:=v) (c:= -u-v)
  · push_cast
    nlinarith
  · rw [show u+v+(-u-v)=0 by ring]
    positivity

theorem narrow_unit_slice {n : ℕ} {u v : ℤ} (hn : 225≤n)
    (h : 3*(n:ℤ)-1=2*(u^2+u*v+v^2)) : Narrow n := by
  apply narrow_of_eisenstein_slice (t:=1) (u:=u) (v:=v) (by nlinarith)
  exact_mod_cast (by simpa using hn : 225*(1:ℕ)^2≤n)

end SignedSlice
#print axioms SignedSlice.narrow_of_eisenstein_slice
