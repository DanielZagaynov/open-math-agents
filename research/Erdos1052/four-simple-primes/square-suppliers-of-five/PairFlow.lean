import CubeRepeatedLedger

/-! The two remaining odd powers in the 173-square case cannot supply one
another in both directions. The signed-symbol argument generalizes the
simple-source reciprocity observation of official PR 100936. -/
namespace PairFlow
open Erdos1052CubeData Erdos1052Seven Erdos1052GlobalTwoSquares
set_option maxRecDepth 16000

private theorem at_odd_shift {p q e : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (od : Odd e) (d : q∣1+p^e) :
    @legendreSym q ⟨qp⟩ p = @legendreSym q ⟨qp⟩ (-1) := by
  let : Fact q.Prime := ⟨qp⟩
  have nz : ((p:ℤ):ZMod q)≠0 := by
    rw [Int.cast_natCast]
    exact fun h => ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp ((ZMod.natCast_eq_zero_iff p q).mp h)).symm
  have shift := (ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at shift
  have eq : (p:ZMod q)^e = -1 := by linear_combination shift
  have h := congrArg (fun x : ZMod q => quadraticChar (ZMod q) x) eq
  rw [map_pow] at h
  have hh : legendreSym q p ^e = legendreSym q (-1) := by
    simpa only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one] using h
  obtain ⟨k,he⟩ := od
  rw [he,pow_succ,pow_mul,legendreSym.sq_one q nz,one_pow,one_mul] at hh
  exact hh

theorem no_return {u s e f : ℕ} (up : u.Prime) (sp : s.Prime) (ui : u%4=3) (ss : s%4=1)
    (du : Odd e) (ds : Odd f) (hit : u∣1+s^f) : ¬s∣1+u^e := by
  intro back
  let : Fact u.Prime := ⟨up⟩
  let : Fact s.Prime := ⟨sp⟩
  have apart : u≠s := by omega
  have h := at_odd_shift sp up apart.symm ds hit
  have k := at_odd_shift up sp apart du back
  rw [legendreSym.at_neg_one (by omega : u≠2),ZMod.χ₄_nat_three_mod_four ui] at h
  rw [legendreSym.at_neg_one (by omega : s≠2),ZMod.χ₄_nat_one_mod_four ss] at k
  have recip := legendreSym.quadratic_reciprocity_one_mod_four ss (by omega : u≠2)
  omega

private theorem fixed_primes {p : ℕ} (pr : p.Prime) (d : p∣shiftedFixed) :
    p=2 ∨ p=3 ∨ p=7 ∨ p=17 ∨ p=19 ∨ p=31 ∨ p=43 ∨ p=4423 := by
  have ff : shiftedFixed=[2^10,3,7,17,19,31,43,4423].prod := by decide
  rw [ff] at d
  obtain ⟨t,mem,dt⟩ := (Prime.dvd_prod_iff pr.prime).mp d
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  have reduc {r : ℕ} (rp : r.Prime) (h : p∣r) := (Nat.prime_dvd_prime_iff_eq pr rp).mp h
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (reduc Nat.prime_two (pr.dvd_of_dvd_pow dt))
  all_goals have h := reduc (by norm_num1) dt; omega

private def coreSix : Finset ℕ := {3,5,7,13,37,67}

theorem even_sources {n u s : ℕ} (h : Context n) (hr : 173∈odds n)
    (er : n.factorization 173=2) (pair : residual n={s,u}) (ui : u%4=3) (ss : s%12=1)
    (ur : 2≤n.factorization u) :
    u ∣ 1+s^n.factorization s ∧ ¬s∣1+u^n.factorization u ∧
    s^n.factorization s ∣ ∏p∈n.primeFactors.filter (fun p => Even (n.factorization p)), (1+p^n.factorization p) := by
  classical
  obtain ⟨e37,e67⟩ := forced_cubes h hr er
  let f := fun p : ℕ => 1+p^n.factorization p
  let E := n.primeFactors.filter (fun p => Even (n.factorization p))
  let O := insert s (insert u coreSix)
  have split : s%4=1 := by omega
  have su : s≠u := by omega
  have fixed : coreSix=core∪{37,67} := by decide
  have desc {p : ℕ} (pm : p∈residual n) :
      p∈n.primeFactors ∧ Odd (n.factorization p) ∧ p∉coreSix := by
    obtain ⟨out,extra⟩ := Finset.mem_sdiff.mp pm
    obtain ⟨odd,coreOut⟩ := Finset.mem_sdiff.mp out
    obtain ⟨m,od⟩ := Finset.mem_filter.mp odd
    exact ⟨m,od,by rw [fixed,Finset.mem_union,not_or]; exact ⟨coreOut,extra⟩⟩
  have ⟨sm,so,sf⟩ := desc (p:=s) (by rw [pair]; simp)
  have ⟨um,uo,uf⟩ := desc (p:=u) (by rw [pair]; simp)
  have sp := Nat.prime_of_mem_primeFactors sm
  have up := Nat.prime_of_mem_primeFactors um
  have core_exp (p : ℕ) (ic : p∈core) : n.factorization p=1 := (Finset.mem_filter.mp (h.simple_core ic)).2
  have cp {p : ℕ} (ic : p∈coreSix) : p∈n.primeFactors ∧ Odd (n.factorization p) := by
    rw [fixed] at ic
    rcases Finset.mem_union.mp ic with ic|ie
    · exact ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp (h.simple_core ic)).1,by rw [core_exp _ ic]; decide⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ie
    rcases ie with rfl|rfl
    all_goals refine ⟨?_,?_⟩
    all_goals first | rw [←Nat.support_factorization,Finsupp.mem_support_iff,e37]; decide |
      rw [←Nat.support_factorization,Finsupp.mem_support_iff,e67]; decide | rw [e37]; decide | rw [e67]; decide
  have split_set : n.primeFactors=E ∪ O := by
    ext p
    simp only [E,O,Finset.mem_union,Finset.mem_filter,Finset.mem_insert]
    constructor
    · intro pm
      by_cases ev : Even (n.factorization p)
      · exact Or.inl ⟨pm,ev⟩
      right
      by_cases ic : p∈coreSix
      · exact Or.inr (Or.inr ic)
      rw [fixed,Finset.mem_union,not_or] at ic
      have inc : p∈residual n := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨pm,Nat.not_even_iff_odd.mp ev⟩,ic.1⟩,ic.2⟩
      rw [pair] at inc
      simp only [Finset.mem_insert,Finset.mem_singleton] at inc
      exact inc.elim Or.inl (fun hu => Or.inr (Or.inl hu))
    · rintro (⟨pm,_⟩|rfl|rfl|ic)
      · exact pm
      · exact sm
      · exact um
      · exact (cp ic).1
  have disjoint : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro p pm add
    have ev := (Finset.mem_filter.mp pm).2
    rcases Finset.mem_insert.mp add with rfl|mem
    · exact (Nat.not_even_iff_odd.mpr so) ev
    rcases Finset.mem_insert.mp mem with rfl|ic
    · exact (Nat.not_even_iff_odd.mpr uo) ev
    exact (Nat.not_even_iff_odd.mpr (cp ic).2) ev
  have known : (∏p∈coreSix,f p)=shiftedFixed := by
    norm_num [coreSix,Finset.prod_insert,f,core_exp 3 (by decide),core_exp 5 (by decide),
      core_exp 7 (by decide),core_exp 13 (by decide),e37,e67]
  have bal := h.balance
  change (∏p∈n.primeFactors,f p)=2*n at bal
  rw [split_set,Finset.prod_union disjoint] at bal
  change (∏p∈E,f p)*(∏p∈insert s (insert u coreSix),f p)=2*n at bal
  rw [Finset.prod_insert (by simp [su,sf]),Finset.prod_insert uf,known] at bal
  have own {p : ℕ} (pm : p∈n.primeFactors) : ¬p∣f p := by
    have prime := Nat.prime_of_mem_primeFactors pm
    have ep := prime.factorization_pos_of_dvd h.pos.ne' (Nat.dvd_of_mem_primeFactors pm)
    intro hit
    exact prime.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p ep.ne')).mp hit)
  have even_clear : ¬u∣∏p∈E,f p := by
    intro dv
    obtain ⟨p,pm,div⟩ := (up.prime.dvd_finsetProd_iff _).mp dv
    exact inert_no_even up ui (Finset.mem_filter.mp pm).2 div
  have fixed_cap : ¬u^2∣shiftedFixed := by
    intro bad
    have list := fixed_primes up ((dvd_pow_self u (by decide : 2≠0)).trans bad)
    rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | norm_num at ui; done | revert bad; decide +kernel
  have fwd : u∣f s := by
    by_contra absent
    have clear := (Nat.Prime.coprime_iff_not_dvd up).mpr
        (show ¬u ∣ (∏p∈E,f p)*f s*f u from fun d => (up.dvd_mul.mp d).elim
          (fun m => (up.dvd_mul.mp m).elim even_clear absent) (own um))
    have sq := (up.pow_dvd_iff_le_factorization h.pos.ne').mpr ur
    have combo : ((∏p∈E,f p)*f s*f u)*shiftedFixed=2*n := by simpa only [Nat.mul_assoc] using bal
    exact fixed_cap ((clear.pow_left 2).dvd_of_dvd_mul_left (combo ▸ sq.trans (dvd_mul_left n 2)))
  have back := no_return up sp ui split uo so fwd
  have plain : ¬s∣shiftedFixed := by
    intro d
    rcases fixed_primes sp d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at ss
  have co := (Nat.Prime.coprime_iff_not_dvd sp).mpr
    (show ¬s∣f s*(f u*shiftedFixed) from fun d => (sp.dvd_mul.mp d).elim (own sm)
      (fun m => (sp.dvd_mul.mp m).elim back plain))
  have all : s^n.factorization s∣2*n := (Nat.ordProj_dvd n s).trans (dvd_mul_left n 2)
  exact ⟨fwd,back,(co.pow_left _).dvd_of_dvd_mul_right (bal ▸ all)⟩

end PairFlow
#print axioms PairFlow.even_sources
