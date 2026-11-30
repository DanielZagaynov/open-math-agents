import Prefix22531
import Numerics22531

open Finset UnitaryPerfectCandidateBounds UnitaryPerfectTail22531

namespace UnitaryPerfectTail22531

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

set_option maxRecDepth 20000 in
private theorem allowed_eq : (available b22531).toFinset=allowed := by decide +kernel

private theorem pos_allowed {p : ℕ} (hp : p∈allowed) : 0<p := by
  have := available_mod p hp
  omega

/-- Small smooth successors are all captured by the enumerated list. This
version consumes the factorization tuple directly, even if it was selected
noncanonically. -/
theorem smooth_cutoff {q a u w : ℕ} {I : Finset ℕ} (prime : q.Prime) (low : 2224≤q)
    (mod3 : q%3=1) (ne1 : q≠3967) (ne2 : q≠22531) (no : q∉b22531)
    (ha : 0<a) (hi : I⊆allowed) (repr : q+1=2^a*(3967^u*22531^w*∏ p∈I,p)) :
    10^12 ≤ q+1 := by
  classical
  by_contra! small
  have le : q≤cutoff := by unfold cutoff; omega
  let l := (available b22531).filter fun p => p∈I
  have same : l.toFinset=I := by
    ext p
    simp only [l,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (allowed_eq ▸ hi h),h⟩⟩
  have nodup : (available b22531).Nodup := by decide +kernel
  have prod : (∏ p∈I,p)=l.prod := by
    rw [←same]
    have hn : l.Nodup := nodup.filter _
    simpa only [List.map_id,id_eq] using List.prod_toFinset id hn
  have pos : 0 < l.prod := prod ▸ Finset.prod_pos (fun p hp => pos_allowed (hi hp))
  rw [prod] at repr
  let y := 3967^u*22531^w*l.prod
  change q+1=2^a*y at repr
  have ypos : 0<y := by dsimp [y]; positivity
  have high (p j exp : ℕ) (hp : 1 ≤ p) (large : cutoff+1 < p^j) (dvd : p^exp ∣ q+1) : exp < j := by
    by_contra! bad
    have := (Nat.pow_le_pow_right hp bad).trans (Nat.le_of_dvd (by omega : 0<q+1) dvd)
    omega
  have du : 3967^u ∣ q+1 := by rw [repr]; dsimp [y]; exact ⟨2^a*22531^w*l.prod,by ring⟩
  have dw : 22531^w ∣ q+1 := by rw [repr]; dsimp [y]; exact ⟨2^a*3967^u*l.prod,by ring⟩
  have hu := high 3967 4 u (by decide) (by decide) du
  have hw := high 22531 4 w (by decide) (by decide) dw
  have hu2 := high 2 42 a (by decide) (by decide) (by rw [repr]; exact dvd_mul_right ..)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have cap : 2*y ≤ cutoff+1 := by
    have h2 : 2≤2^(i+1) := by rw [pow_succ]; have := Nat.two_pow_pos i; omega
    exact ((Nat.mul_le_mul_right y h2).trans repr.ge).trans (by omega)
  have mem := oddParts_complete 22531 b22531 l u w hu hw List.filter_sublist pos cap
  have covered' : covered 22531 b22531 divisors22531=true := by decide +kernel
  have expr : q=2^(i+1)*y-1 := by rw [←repr]; omega
  exact no (covered_sound 22531 b22531 divisors22531 covered' y mem i (by omega) q expr
    prime low le mod3 ne2 ne1)

end UnitaryPerfectTail22531

#print axioms UnitaryPerfectTail22531.smooth_cutoff
