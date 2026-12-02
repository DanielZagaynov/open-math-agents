import CubeClose173

/-! Exact inert-prime balance when there is a single residual odd exponent. -/
namespace Erdos1052CubeData
open Erdos1052Seven Erdos1052GlobalTwoSquares
set_option maxRecDepth 16000

theorem inert_no_even {q p e : ℕ} (prime : q.Prime) (inert : q%4=3)
    (even : Even e) : ¬ q∣1+p^e := by
  rintro div
  have cast := (ZMod.natCast_eq_zero_iff (1+p^e) q).mpr div
  obtain ⟨a,eq⟩ := even
  push_cast at cast
  rw [eq,pow_add] at cast
  have negative : IsSquare (-1 : ZMod q) := ⟨(p:ZMod q)^a,by linear_combination -cast⟩
  have mem : q∈q.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,dvd_rfl,prime.ne_zero⟩
  exact Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one mem negative inert

private abbrev fixedOdd : Finset ℕ := {3,5,7,13,37,67}
abbrev shiftedFixed : ℕ := 40951410275328

theorem exact_inert_ledger {n t q : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (one : residual n={t}) (pr : q.Prime) (qi : q%4=3) :
    n.factorization q = shiftedFixed.factorization q + (1+t^n.factorization t).factorization q := by
  classical
  obtain ⟨e37,e67⟩ := forced_cubes h hr er
  have tm : t∈residual n := by rw [one]; simp
  obtain ⟨out,ex⟩ := Finset.mem_sdiff.mp tm
  obtain ⟨base,coreEx⟩ := Finset.mem_sdiff.mp out
  obtain ⟨tn,_⟩ := Finset.mem_filter.mp base
  have ff : fixedOdd=core∪{37,67} := by decide
  have outside : t∉fixedOdd := by rw [ff,Finset.mem_union,not_or]; exact ⟨coreEx,ex⟩
  let A := insert t fixedOdd
  have sub : A⊆n.primeFactors := by
    intro p pm
    rcases Finset.mem_insert.mp pm with rfl|pm
    · exact tn
    have classes : p∈core ∨ p=37 ∨ p=67 := by
      simpa only [fixedOdd,core,Finset.mem_insert,Finset.mem_singleton,or_assoc] using pm
    rcases classes with ic|rfl|rfl
    · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (h.simple_core ic)).1
    · rw [←Nat.support_factorization,Finsupp.mem_support_iff,e37]; decide
    · rw [←Nat.support_factorization,Finsupp.mem_support_iff,e67]; decide
  let f := fun p : ℕ => 1+p^n.factorization p
  have zero : (∏p∈n.primeFactors\A,f p).factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro divides
    obtain ⟨p,mp,dv⟩ := (pr.prime.dvd_finsetProd_iff _).mp divides
    obtain ⟨pm,absent⟩ := Finset.mem_sdiff.mp mp
    have even : Even (n.factorization p) := by
      by_contra nev
      have odd := Nat.not_even_iff_odd.mp nev
      have nc : p∉core := fun ic => absent (Finset.mem_insert_of_mem
        (ff ▸ Finset.mem_union_left _ ic))
      have nex : p∉({37,67}:Finset ℕ) := fun ic => absent (Finset.mem_insert_of_mem
        (ff ▸ Finset.mem_union_right _ ic))
      have res : p∈residual n := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨pm,odd⟩,nc⟩,nex⟩
      rw [one,Finset.mem_singleton] at res
      exact absent (Finset.mem_insert.mpr (Or.inl res))
    exact inert_no_even pr qi even dv
  have simple (p : ℕ) (ip : p∈core) : n.factorization p=1 := (Finset.mem_filter.mp (h.simple_core ip)).2
  have known : (∏p∈fixedOdd,f p)=shiftedFixed := by
    norm_num [fixedOdd,Finset.prod_insert,f,simple 3 (by decide),simple 5 (by decide),
      simple 7 (by decide),simple 13 (by decide),e37,e67]
  have mass : (∏p∈A,f p)=f t * shiftedFixed := by rw [Finset.prod_insert outside,known]
  have bf := congrArg (fun m : ℕ => m.factorization q) h.balance
  change (∏p∈n.primeFactors, f p).factorization q=(2*n).factorization q at bf
  rw [←Finset.prod_sdiff (f:=f) sub,mass,Nat.factorization_mul, Finsupp.add_apply,zero,
    Nat.factorization_mul, Finsupp.add_apply,Nat.factorization_mul, Finsupp.add_apply] at bf
  · have q2 : (2:ℕ).factorization q=0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro dq
      have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dq
      omega)
    rw [q2] at bf
    change n.factorization q = shiftedFixed.factorization q+(f t).factorization q
    omega
  all_goals first | exact h.pos.ne' | decide | exact (show 0<f t by dsimp [f]; omega).ne' |
    apply Finset.prod_ne_zero_iff.mpr; intro p hp; dsimp [f]; omega |
    exact (mul_pos (show 0<f t by dsimp [f]; omega) (by decide)).ne'

#print axioms exact_inert_ledger
end Erdos1052CubeData
