import Mathlib

/-! Odd parts of the two-cube norm and the remaining inert exponent. -/

namespace PairDyadic

private theorem sq_mod_four (x : ℕ) : x^2%4 = x%2 := by
  rw [Nat.pow_mod]
  have bound : x%4<4 := Nat.mod_lt _ (by decide)
  interval_cases h : x%4 <;> omega

private theorem strip_four {v : ℕ} (h : ∃ x y : ℕ, 4*v=x^2+y^2) :
    ∃ x y : ℕ, v=x^2+y^2 := by
  obtain ⟨x,y,eq⟩ := h
  have hxy := congrArg (·%4) eq
  change 4*v%4=(x^2+y^2)%4 at hxy
  rw [Nat.mul_mod_right, Nat.add_mod, sq_mod_four, sq_mod_four] at hxy
  have hx : x=2*(x/2) := by omega
  have hy : y=2*(y/2) := by omega
  refine ⟨x/2,y/2,?_⟩
  conv at eq => rhs; rw [hx,hy]
  nlinarith only [eq]

private theorem odd_part_norm {v : ℕ} (k : ℕ) (hv : Odd v)
    (h : ∃ x y : ℕ, 4^k*v=x^2+y^2) : v%4=1 := by
  induction k with
  | zero =>
    obtain ⟨x,y,eq⟩ := h
    have hxy := congrArg (·%4) eq
    change 4^0*v%4=(x^2+y^2)%4 at hxy
    rw [pow_zero,one_mul,Nat.add_mod,sq_mod_four,sq_mod_four] at hxy
    rw [Nat.odd_iff] at hv
    omega
  | succ k ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (strip_four h)

private theorem odd_part_norm_two {v : ℕ} (k : ℕ) (hv : Odd v)
    (h : ∃ x y : ℕ, 2^k*v=x^2+y^2) : v%4=1 := by
  induction k using Nat.twoStepInduction with
  | zero => exact odd_part_norm 0 hv h
  | one =>
    obtain ⟨x,y,eq⟩ := h
    have hm := congrArg (·%8) eq
    change 2^1*v%8=(x^2+y^2)%8 at hm
    rw [pow_one, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y] at hm
    have hx : x%8<8 := Nat.mod_lt _ (by decide)
    have hy : y%8<8 := Nat.mod_lt _ (by decide)
    rw [Nat.odd_iff] at hv
    interval_cases h1 : x%8 <;> interval_cases h2 : y%8 <;> norm_num at hm <;> omega
  | more k ih _ =>
    rw [show k+2=2+k by omega,pow_add,mul_assoc] at h
    exact ih (strip_four h)

private theorem inert_quotient (u : ℕ) (hu : u%4=3) (k : ℕ) :
    ∃ w : ℕ, 1+u^(2*k+1)=(u+1)*w ∧ w%4=(2*k+1)%4 := by
  induction k with
  | zero => exact ⟨1, by simp [add_comm], rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, hr⟩ := ih
    let v := u^(2*k+1)
    have hu1 : u-1+1=u := by omega
    have hv : v%4=3 := by
      dsimp [v]
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (u^2), Nat.pow_mod u, hu]
      norm_num
    refine ⟨w+v*(u-1), ?_, ?_⟩
    · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]
      change 1+v*u^2=(u+1)*(w+v*(u-1))
      change 1+v=(u+1)*w at hw
      nlinarith only [hw, congrArg (fun a : ℕ => v*(u+1)*a) hu1]
    · have hsub : (u-1)%4=2 := by omega
      rw [Nat.add_mod,Nat.mul_mod,hv,hsub,hr]
      omega

private theorem split_quotient (s e : ℕ) (hs : s%4=1) (he : Odd e) :
    1+s^e = 2*((1+s^e)/2) ∧ ((1+s^e)/2)%4=((s+1)/2)%4 := by
  obtain ⟨k,hk⟩ := he
  have he' : e=2*k+1 := by omega
  have hs8 : s^2%8=1 := by
    rw [Nat.pow_mod]
    have h : s%8=1 ∨ s%8=5 := by omega
    rcases h with h|h <;> rw [h]
  have hv : s^e%8=s%8 := by
    rw [he',pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (s^2),hs8,one_pow]
    simp
  omega

/-- For a split base s and an inert base u to odd exponents e and d, the
two-cube norm determines d modulo four, independently of e. B is the
two-adic order of u+1, with odd cofactor w. -/
theorem exponent_mod_four {u s d e B w : ℕ}
    (hu : u%4=3) (hs : s%4=1) (hd : Odd d) (he : Odd e)
    (hw : Odd w) (huw : u+1=2^B*w)
    (h : ∃ x y : ℕ, 37767316247224*(u*(1+u^d))*(s*(1+s^e))=x^2+y^2) :
    d%4=(w*((s+1)/2))%4 := by
  obtain ⟨r,hr⟩ := hd
  have hdr : d=2*r+1 := by omega
  obtain ⟨z,hz,hzr⟩ := inert_quotient u hu r
  rw [←hdr] at hz hzr
  obtain ⟨hsp, hsm⟩ := split_quotient s e hs he
  let t := (1+s^e)/2
  change 1+s^e=2*t at hsp
  change t%4=((s+1)/2)%4 at hsm
  have ht : Odd t := by rw [Nat.odd_iff]; omega
  have hzodd : Odd z := by rw [Nat.odd_iff]; omega
  have huom : Odd u := Nat.odd_iff.mpr (by omega)
  have hsom : Odd s := Nat.odd_iff.mpr (by omega)
  let v := 4720914530903*u*w*z*s*t
  have hv : Odd v := by
    exact (((((by decide : Odd 4720914530903).mul huom).mul hw).mul hzodd).mul hsom).mul ht
  have eq : 37767316247224*(u*(1+u^d))*(s*(1+s^e))=2^(B+4)*v := by
    rw [hz,huw,hsp,pow_add]
    dsimp [v]
    ring
  rw [eq] at h
  have hc := odd_part_norm_two (B+4) hv h
  change (4720914530903*u*w*z*s*t)%4=1 at hc
  have reduced : (3 * (u%4)*(w%4)*(z%4)*(s%4)*(t%4))%4=1 := by
    simpa [Nat.mul_mod] using hc
  rw [hu,hs,hzr,hsm] at reduced
  rw [Nat.mul_mod]
  have wopts : w%4=1 ∨ w%4=3 := by rw [Nat.odd_iff] at hw; omega
  have dopts : d%4=1 ∨ d%4=3 := by omega
  have sopts : (s+1)/2%4=1 ∨ (s+1)/2%4=3 := by omega
  rcases wopts with h1|h1 <;> rcases dopts with h2|h2 <;> rcases sopts with h3|h3 <;>
    rw [h1,h2,h3] at reduced ⊢ <;> norm_num at *

/-- An odd power attaining residue two modulo five distinguishes the two
possible exponent residues modulo four. -/
theorem if_power_is_two {u d : ℕ} (hd : Odd d) (h : u^d%5=2) :
    (u%5=2 ∧ d%4=1) ∨ (u%5=3 ∧ d%4=3) := by
  have dp : 0<d := hd.pos
  have zero : u%5≠0 := by
    intro eq
    rw [Nat.pow_mod, eq, zero_pow dp.ne'] at h
    norm_num at h
  have ur : u%5<5 := Nat.mod_lt _ (by decide)
  have fourth : u^4%5=1 := by
    rw [Nat.pow_mod]
    interval_cases hu : u%5 <;> omega
  have hp : u^d%5 = (u%5)^(d%4)%5 := by
    conv_lhs => rw [show d=4*(d/4)+d%4 by omega,pow_add,pow_mul,Nat.mul_mod,
      Nat.pow_mod (u^4),fourth,one_pow]
    simpa using (Nat.pow_mod u (d%4) 5)
  rw [hp] at h
  have dr : d%4=1 ∨ d%4=3 := by rw [Nat.odd_iff] at hd; omega
  rcases dr with dr|dr <;> interval_cases hu : u%5 <;> rw [dr] at h <;> norm_num at * <;> omega

end PairDyadic

#print axioms PairDyadic.exponent_mod_four
#print axioms PairDyadic.if_power_is_two
