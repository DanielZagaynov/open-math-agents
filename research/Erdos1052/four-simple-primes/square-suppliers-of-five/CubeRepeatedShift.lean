import CubeRepeated173

/-! Prime-power obligations for the only remaining odd-exponent component. -/
namespace Erdos1052CubeData
open Erdos1052Seven Erdos1052GlobalTwoSquares
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

private theorem term_le_total {x : ℕ} (xs : List ℕ) (hx : x∈xs) : x≤xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|hm
    · omega
    · have := ih hm
      omega

private theorem fixed_inputs {n : ℕ} (h : Context n) (hr : 173∈odds n) (er : n.factorization 173=2) :
    ∀p∈constants,n.factorization p=k p := by
  classical
  have hn := h.pos; have hb := h.balance; have hcore := h.simple_core; have h24 := h.binary; have low := h.low
  let omitted := fun p : ℕ => if n.factorization p=k p then 0 else weight p
  have upper : (slots.map omitted).sum < 31209000 :=
    Erdos1052Cost173.loss_bound hn hb hcore h24 low hr er slots k j weight basics.2.1 valid_slots
  have forced (p : ℕ) (hp : p∈expensive) : n.factorization p=k p := by
    by_contra ne
    have hlist : p∈expensiveList := hp
    have hslot : p∈slots := List.mem_append.mpr (Or.inr hlist)
    have term := term_le_total (slots.map omitted) (List.mem_map_of_mem hslot (f:=omitted))
    have equal : omitted p=weight p := if_neg ne
    rw [equal] at term
    exact (not_lt_of_ge ((basics.2.2 p hp).trans term)) upper
  have hr5 : 5∣1+173^n.factorization 173 := by rw [er]; decide
  have fixed := Erdos1052FixedCore.mandatory_three hn hb hcore h24 low hr er (by decide) hr5
  let S : Finset ℕ := {3,5,7,13}
  let Q : Finset ℕ := {29,31,41}
  have partition : ∀ p∈constants, p∈S ∨ p∈Q ∨ p=173 ∨ p∈expensive := by decide +kernel
  have sc : ∀ p∈S, k p=1 := by decide +kernel
  have qc : ∀ p∈Q, k p=2 := by decide +kernel
  have target : k 173=2 := by decide +kernel
  have allfixed (p : ℕ) (hp : p∈constants) : n.factorization p=k p := by
    rcases partition p hp with hs|hq|rfl|he
    · exact (Finset.mem_filter.mp (hcore hs)).2.trans (sc p hs).symm
    · exact (fixed p hq).trans (qc p hq).symm
    · exact er.trans target.symm
    · exact forced p he
  exact allfixed

theorem exact_shift_valuations {n t : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (one : residual n={t}) :
    (1+t^n.factorization t).factorization 11=2 ∧
    (1+t^n.factorization t).factorization 19=1 ∧
    (1+t^n.factorization t).factorization 31=1 ∧
    (1+t^n.factorization t).factorization 59=2 ∧
    (1+t^n.factorization t).factorization 67=3 ∧
    (1+t^n.factorization t).factorization 71=2 ∧
    (1+t^n.factorization t).factorization 79=2 ∧
    (1+t^n.factorization t).factorization 131=2 ∧
    (1+t^n.factorization t).factorization 139=2 := by
  have fixed := fixed_inputs h hr er
  have h11 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 11) (by decide)
  rw [fixed 11 (by decide),show k 11=2 by decide +kernel] at h11
  have v11 : shiftedFixed.factorization 11=0 := by
    have lb := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 11^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 11 := fun g => (by decide : ¬11^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v11] at h11
  have h19 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 19) (by decide)
  rw [fixed 19 (by decide),show k 19=2 by decide +kernel] at h19
  have v19 : shiftedFixed.factorization 19=1 := by
    have lb := ((by norm_num1 : Nat.Prime 19).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 19^1∣shiftedFixed by decide)
    have ub : ¬ 2 ≤ shiftedFixed.factorization 19 := fun g => (by decide : ¬19^2∣shiftedFixed) (((by norm_num1 : Nat.Prime 19).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v19] at h19
  have h31 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 31) (by decide)
  rw [fixed 31 (by decide),show k 31=2 by decide +kernel] at h31
  have v31 : shiftedFixed.factorization 31=1 := by
    have lb := ((by norm_num1 : Nat.Prime 31).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 31^1∣shiftedFixed by decide)
    have ub : ¬ 2 ≤ shiftedFixed.factorization 31 := fun g => (by decide : ¬31^2∣shiftedFixed) (((by norm_num1 : Nat.Prime 31).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v31] at h31
  have h59 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 59) (by decide)
  rw [fixed 59 (by decide),show k 59=2 by decide +kernel] at h59
  have v59 : shiftedFixed.factorization 59=0 := by
    have lb := ((by norm_num1 : Nat.Prime 59).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 59^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 59 := fun g => (by decide : ¬59^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 59).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v59] at h59
  have h67 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 67) (by decide)
  rw [(forced_cubes h hr er).2] at h67
  have v67 : shiftedFixed.factorization 67=0 := by
    have lb := ((by norm_num1 : Nat.Prime 67).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 67^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 67 := fun g => (by decide : ¬67^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 67).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v67] at h67
  have h71 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 71) (by decide)
  rw [fixed 71 (by decide),show k 71=2 by decide +kernel] at h71
  have v71 : shiftedFixed.factorization 71=0 := by
    have lb := ((by norm_num1 : Nat.Prime 71).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 71^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 71 := fun g => (by decide : ¬71^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 71).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v71] at h71
  have h79 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 79) (by decide)
  rw [fixed 79 (by decide),show k 79=2 by decide +kernel] at h79
  have v79 : shiftedFixed.factorization 79=0 := by
    have lb := ((by norm_num1 : Nat.Prime 79).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 79^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 79 := fun g => (by decide : ¬79^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 79).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v79] at h79
  have h131 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 131) (by decide)
  rw [fixed 131 (by decide),show k 131=2 by decide +kernel] at h131
  have v131 : shiftedFixed.factorization 131=0 := by
    have lb := ((by norm_num1 : Nat.Prime 131).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 131^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 131 := fun g => (by decide : ¬131^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 131).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v131] at h131
  have h139 := exact_inert_ledger h hr er one (by norm_num1 : Nat.Prime 139) (by decide)
  rw [fixed 139 (by decide),show k 139=2 by decide +kernel] at h139
  have v139 : shiftedFixed.factorization 139=0 := by
    have lb := ((by norm_num1 : Nat.Prime 139).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mp (show 139^0∣shiftedFixed by decide)
    have ub : ¬ 1 ≤ shiftedFixed.factorization 139 := fun g => (by decide : ¬139^1∣shiftedFixed) (((by norm_num1 : Nat.Prime 139).pow_dvd_iff_le_factorization (by decide : shiftedFixed≠0)).mpr g)
    omega
  rw [v139] at h139
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem repeated_shift {n t : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (one : residual n={t}) (rep : 2≤n.factorization t) :
    296065333789808544597909545761431206 ∣ 1+t^n.factorization t := by
  have t8 := repeated_mod_eight h hr er one rep
  have tOdd : Odd t := Nat.odd_iff.mpr (by omega)
  obtain ⟨k,hk⟩ := (tOdd.pow : Odd (t^n.factorization t))
  have d2 : 2∣1+t^n.factorization t := by omega
  have tm : t∈residual n := by rw [one]; simp
  have pt := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp tm).1).1).1
  have other {q : ℕ} (mem : q∈({19,31,43,67,4423}:Finset ℕ)) (pq : q.Prime) (inert : q%4=3) :
      q∣1+t^n.factorization t := by
    have val := (supplier173_residual h hr er).2 q mem
    rw [one,Finset.prod_singleton,block,Nat.odd_iff] at val
    have dv := Nat.dvd_of_factorization_pos (show (t*(1+t^n.factorization t)).factorization q≠0 by omega)
    rcases pq.dvd_mul.mp dv with bad|good
    · have := (Nat.prime_dvd_prime_iff_eq pq pt).mp bad; omega
    · exact good
  have d43 := other (q:=43) (by decide) (by norm_num1) (by decide)
  have d4423 := other (q:=4423) (by decide) (by norm_num1) (by decide)
  obtain ⟨v11,v19,v31,v59,v67,v71,v79,v131,v139⟩ := exact_shift_valuations h hr er one
  have d11 := ((by norm_num1 : Nat.Prime 11).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v11.ge
  have d19 := ((by norm_num1 : Nat.Prime 19).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v19.ge
  have d31 := ((by norm_num1 : Nat.Prime 31).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v31.ge
  have d59 := ((by norm_num1 : Nat.Prime 59).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v59.ge
  have d67 := ((by norm_num1 : Nat.Prime 67).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v67.ge
  have d71 := ((by norm_num1 : Nat.Prime 71).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v71.ge
  have d79 := ((by norm_num1 : Nat.Prime 79).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v79.ge
  have d131 := ((by norm_num1 : Nat.Prime 131).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v131.ge
  have d139 := ((by norm_num1 : Nat.Prime 139).pow_dvd_iff_le_factorization (by positivity : 1+t^n.factorization t≠0)).mpr v139.ge
  have a11 : 242 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 2 121).mul_dvd_of_dvd_of_dvd d2 d11
  have a19 : 4598 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 242 19).mul_dvd_of_dvd_of_dvd a11 d19
  have a31 : 142538 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 4598 31).mul_dvd_of_dvd_of_dvd a19 d31
  have a59 : 496174778 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 142538 3481).mul_dvd_of_dvd_of_dvd a31 d59
  have a67 : 149231014755614 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 496174778 300763).mul_dvd_of_dvd_of_dvd a59 d67
  have a71 : 752273545383050174 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 149231014755614 5041).mul_dvd_of_dvd_of_dvd a67 d71
  have a79 : 4694939196735616135934 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 752273545383050174 6241).mul_dvd_of_dvd_of_dvd a71 d79
  have a131 : 80569851555179908508763374 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 4694939196735616135934 17161).mul_dvd_of_dvd_of_dvd a79 d131
  have a139 : 1556690101897631012297817149054 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 80569851555179908508763374 19321).mul_dvd_of_dvd_of_dvd a131 d139
  have a43 : 66937674381598133528806137409322 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 1556690101897631012297817149054 43).mul_dvd_of_dvd_of_dvd a139 d43
  have a4423 : 296065333789808544597909545761431206 ∣ 1+t^n.factorization t :=
    (by decide : Nat.Coprime 66937674381598133528806137409322 4423).mul_dvd_of_dvd_of_dvd a43 d4423
  exact a4423

#print axioms exact_shift_valuations
#print axioms repeated_shift
end Erdos1052CubeData
