import CutGroups
import CutNumerics
import CutStrict

/-! Relate the canonical group intervals to the prime valuations in the
simple-prime forest of the specified Fermat divisor. -/
namespace Seed23CutAccounting
open UnitaryCut Seed23CutGroups Seed23CutNumerics

def boxAt (a b c e : Bool) : Box :=
  (boxes[8*a.toNat+4*b.toNat+2*c.toNat+e.toNat]?).getD ⟨0,0,0,0,0,0⟩

private def members (a b c e : Bool) : List ℕ :=
  (if a then [3,5,19,607,19423] else [])++(if b then [7,223] else [])++
  (if c then [8191,16381] else [])++(if e then [7933] else [])
private def allMembers : List ℕ := [3,5,7,19,31,223,607,7933,8191,16381,19423]

private def twoTag (q : ℕ) : ℕ :=
  if q=3 ∨ q=19 then 2 else if q=7 then 3 else if q=31 ∨ q=223 ∨ q=607 ∨ q=19423 then 5
  else if q=8191 then 13 else 1
private def fixedTag (q : ℕ) : ℕ := if q=7933 then 1 else 0

private theorem val_from_powers {p m k : ℕ} (hp : p.Prime) (mp : m≠0) (lo : p^k∣m) (hi : ¬p^(k+1)∣m) :
    m.factorization p=k := by
  rw [hp.pow_dvd_iff_le_factorization mp] at lo hi
  omega

private theorem exact_tags (q : ℕ) (qm : q∈allMembers) :
    (1+q).factorization 2=twoTag q ∧ (1+q).factorization 3967=fixedTag q := by
  simp only [allMembers,List.mem_cons,List.not_mem_nil,or_false] at qm
  rcases qm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals constructor <;> apply val_from_powers (by norm_num1) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1500000 in
private theorem box_lookup (a b c e : Bool) :
    let s := choices a b c e
    let T := boxAt a b c e
    let I := ∏q∈s,(1+1/(q:ℚ))
    let G := ∏q∈H,(1+1/(q:ℚ))
    T∈boxes ∧ 0<T.lowerDen ∧ 0<T.upperDen ∧ 0<G ∧
    1≤I ∧ I≤G ∧ T.lowerNum/T.lowerDen=I ∧ T.upperNum/T.upperDen=2*I/G ∧
      T.minTwo=1+∑q∈s,(1+q).factorization 2 ∧ T.min3967=∑q∈s,(1+q).factorization 3967 := by
  have sets : ∀a b c e, choices a b c e = (members a b c e).toFinset ∧ (members a b c e).Nodup := by decide +kernel
  have heq : H = allMembers.toFinset := by decide +kernel
  have hn : allMembers.Nodup := by decide +kernel
  dsimp only
  rw [(sets a b c e).1,heq,List.prod_toFinset _ (sets a b c e).2,List.prod_toFinset _ hn,
    List.sum_toFinset _ (sets a b c e).2,List.sum_toFinset _ (sets a b c e).2]
  have sub : ∀a b c e : Bool, ∀q∈members a b c e,q∈allMembers := by decide +kernel
  rw [List.map_congr_left (fun q h => (exact_tags q (sub a b c e q h)).1),
    List.map_congr_left (fun q h => (exact_tags q (sub a b c e q h)).2)]
  cases a <;> cases b <;> cases c <;> cases e
  all_goals refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_,?_,?_,by decide +kernel,by decide +kernel⟩
  all_goals norm_num [members,allMembers,boxAt,boxes,List.map,List.prod_cons,List.prod_nil]

private theorem budget {n r k : ℕ} {K : Finset ℕ} (rk : r∈K)
    (simple : ∀q∈ordinary n K,n.factorization q=1) :
    (shift n r).factorization k + ∑q∈(forest n r K∩H),(1+q).factorization k ≤
      incoming n r K k := by
  classical
  let D := forest n r K
  have ds : D⊆ordinary n K := fun _ h => (Finset.mem_filter.mp h).1
  have rd : r∉D := fun h => (Finset.mem_sdiff.mp (ds h)).2 rk
  change _ ≤ ∑q∈insert r D,(shift n q).factorization k
  rw [Finset.sum_insert rd]
  apply Nat.add_le_add_left
  have sum : (∑q∈D∩H,(1+q).factorization k)=∑q∈D∩H,(shift n q).factorization k := by
    exact Finset.sum_congr rfl fun q h => by rw [shift,simple q (ds (Finset.mem_inter.mp h).1),pow_one]
  change (∑q∈D∩H,(1+q).factorization k)≤_
  rw [sum]
  exact Finset.sum_le_sum_of_subset Finset.inter_subset_left

theorem cut_deficit_pos {n r : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (two : 2∈K) (tm : 2∈n.primeFactors) (rm : r∈n.primeFactors) (_rk : r∈K) (r2 : r≠2)
    (bin : r∣shift n 2) :
    incoming n r K r < n.factorization r := by
  classical
  let D := forest n r K
  let V := insert r D
  have ds : D⊆ordinary n K := fun _ h => (Finset.mem_filter.mp h).1
  have vu : V⊆n.primeFactors := Finset.insert_subset rm (ds.trans Finset.sdiff_subset)
  have nov : 2∉V := by
    rintro h
    rcases Finset.mem_insert.mp h with eq|dm
    · exact r2 eq.symm
    · exact (Finset.mem_sdiff.mp (ds dm)).2 two
  have ps := Nat.prime_of_mem_primeFactors rm
  have shnz (q : ℕ) : shift n q ≠ 0 := by dsimp [shift]; omega
  have hbin := ps.factorization_pos_of_dvd (shnz 2) bin
  have le := Finset.sum_le_sum_of_subset (f:=fun x => (shift n x).factorization r)
    (Finset.insert_subset tm vu)
  rw [Finset.sum_insert nov] at le
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hu
  have m := congrArg (fun q : ℕ => q.factorization r) bal
  change (∏q∈n.primeFactors,shift n q).factorization r=(2*n).factorization r at m
  rw [Nat.factorization_prod_apply (fun x _ => by dsimp [shift]; omega),
    Nat.factorization_mul (by decide : 2≠0) hu.2.ne',Finsupp.add_apply,
    show (2:ℕ).factorization r=0 from Nat.factorization_eq_zero_of_not_dvd
      (fun h => r2 ((Nat.prime_dvd_prime_iff_eq ps Nat.prime_two).mp h)),zero_add] at m
  rw [m] at le
  change (∑x∈V,(shift n x).factorization r)<_
  omega

private theorem cert_bridge {x v b c : ℕ} (xp : 0<x) (a1 a2 a3 a4 : Bool)
    (lo : (∏q∈choices a1 a2 a3 a4,(1+1/(q:ℚ))) < (v:ℚ)/x)
    (hi : ((v:ℚ)/x) * (∏q∈H,(1+1/(q:ℚ))) < 2*(∏q∈choices a1 a2 a3 a4,(1+1/(q:ℚ))))
    (bmin : 1+∑q∈choices a1 a2 a3 a4,(1+q).factorization 2 ≤ b)
    (cmin : (∑q∈choices a1 a2 a3 a4,(1+q).factorization 3967) ≤ c) :
    x<v ∧ v<2*x ∧ ∃ T∈boxes, allowed x v b c T=true := by
  let T := boxAt a1 a2 a3 a4
  obtain ⟨tm,ld,ud,gp,ime,imG,L,U,mb,mc⟩ := box_lookup a1 a2 a3 a4
  have xx : 0<(x:ℚ) := by exact_mod_cast xp
  have lo' := (lt_div_iff₀ xx).mp (lt_of_le_of_lt ime lo)
  have upper := (lt_div_iff₀ gp).mpr hi
  have up2 := (div_le_iff₀ gp).mpr (mul_le_mul_of_nonneg_left imG (by norm_num : 0≤(2:ℚ)))
  have hi' := (div_lt_iff₀ xx).mp (lt_of_lt_of_le upper up2)
  refine ⟨by exact_mod_cast (by simpa only [one_mul] using lo' : (x:ℚ)<v),
    by exact_mod_cast hi',T,tm,?_⟩
  change decide (_ ∧ _ ∧ _ ∧ _) = true
  rw [decide_eq_true_eq]
  refine ⟨mb ▸ bmin,mc ▸ cmin,?_,?_⟩
  · rw [←L] at lo
    have t := (div_lt_div_iff₀ (by exact_mod_cast ld) xx).mp lo
    exact_mod_cast (by simpa only [mul_comm] using t :
      (x:ℚ)*(T.lowerNum:ℚ)<(v:ℚ)*(T.lowerDen:ℚ))
  · rw [←U] at upper
    have t := (div_lt_div_iff₀ xx (by exact_mod_cast ud)).mp upper
    exact_mod_cast (by simpa only [mul_comm] using t : (v:ℚ)*(T.upperDen:ℚ)<(x:ℚ)*(T.upperNum:ℚ))

theorem forest_admissible {n r x v : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (two : 2∈K) (fixed : 3967∈K) (tm : 2∈n.primeFactors) (fm : 3967∈n.primeFactors)
    (root : r∈n.primeFactors) (rk : r∈K) (r2 : r≠2) (ne : r≠3967)
    (odd : Odd (n.factorization 3967)) (simple : ∀q∈ordinary n K,n.factorization q=1)
    (known : H⊆ordinary n K) (xp : 0<x)
    (rep : (v:ℚ)/x = (∏k∈K,(k:ℚ)^incoming n r K k)/(r:ℚ)^n.factorization r) :
    x<v ∧ v<2*x ∧ ∃T∈boxes, allowed x v (incoming n r K 2) (incoming n r K 3967) T=true := by
  classical
  obtain ⟨a,b,c,e,mask⟩ := choice_set hu two fixed root rk ne fm odd simple known
  obtain ⟨lo,hi⟩ := forest_window hu two tm root rk r2 simple known
  rw [←rep,mask] at lo hi
  have dy := budget (k:=2) rk simple
  have other := budget (k:=3967) rk simple
  rw [mask] at dy other
  have evenr := (Nat.prime_of_mem_primeFactors root).odd_of_ne_two r2
  have evenShift : 2 ∣ shift n r := by
    have hw : Odd (r^n.factorization r) := evenr.pow
    obtain ⟨k,hk⟩ := hw
    exact ⟨k+1,by rw [shift,hk]; ring⟩
  have shnz : shift n r≠0 := by dsimp [shift]; omega
  have dy1 := Nat.prime_two.factorization_pos_of_dvd shnz evenShift
  exact cert_bridge xp a b c e lo hi (by omega) (by omega)

end Seed23CutAccounting
#print axioms Seed23CutAccounting.cut_deficit_pos
#print axioms Seed23CutAccounting.forest_admissible
