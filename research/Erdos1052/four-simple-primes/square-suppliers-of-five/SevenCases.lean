import SevenProduct

/-! The three product estimates under a six-repeat cap. -/

namespace Erdos1052Seven

private theorem at_square {n p : ℕ} (hp : p∈repeats n) : factor n p ≤ bump (p^2) :=
  degree_bound ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).pos)
    (le_refl _) (Finset.mem_filter.mp hp).2

private theorem six_conflict {n : ℕ} (h : Context n) (cap : (repeats n).card ≤6)
    {A : Finset ℕ} (ac : A.card=6) (ha : A⊆repeats n) {C : ℚ}
    (hc : (∏ p∈A, factor n p) ≤ C) (numerical : limit*C<2) : False := by
  have eq : A = repeats n := Finset.eq_of_subset_of_card_le ha (ac ▸ cap)
  have emp : repeats n \ A = ∅ := by rw [←eq]; simp
  have up := upper_packet h ha hc (T:=1) (by decide) (k:=0)
    (by rw [emp]; simp) (by rw [emp]; decide)
  simpa using (not_le_of_gt numerical) (by simpa using up)

theorem large_case {n r d : ℕ} (h : Context n) (cap : (repeats n).card≤6)
    (s : ({11,19,61,181} : Finset ℕ) ⊆ repeats n)
    (hr : r∈repeats n) (hd : d∈repeats n) (rlo : 23≤r) (dlo : 53≤d)
    (rn : r∉({11,19,61,181}:Finset ℕ)) (dn : d∉insert r ({11,19,61,181}:Finset ℕ)) : False := by
  let base : Finset ℕ := {11,19,61,181}
  let A := insert d (insert r base)
  have hrn : r∉base := rn
  have hdn : d∉insert r base := dn
  have card : base.card=4 := by decide
  have ac : A.card=6 := by simp only [A,Finset.card_insert_of_notMem hdn,Finset.card_insert_of_notMem hrn,card]
  have sub : A⊆repeats n := Finset.insert_subset hd (Finset.insert_subset hr s)
  have four : (∏ p∈base, factor n p) = factor n 11*(factor n 19*(factor n 61*factor n 181)) := by
    norm_num [base,Finset.prod_insert]
  have pr := degree_bound (by decide : 0<23) rlo (Finset.mem_filter.mp hr).2
  have pd := degree_bound (by decide : 0<53) dlo (Finset.mem_filter.mp hd).2
  have u11 := at_square (s (by decide : 11∈({11,19,61,181}:Finset ℕ)))
  have u19 := at_square (s (by decide : 19∈({11,19,61,181}:Finset ℕ)))
  have u61 := at_square (s (by decide : 61∈({11,19,61,181}:Finset ℕ)))
  have u181 := at_square (s (by decide : 181∈({11,19,61,181}:Finset ℕ)))
  apply six_conflict h cap ac sub (C:=bump (53^2)*(bump (23^2)*(bump (11^2)*(bump (19^2)*(bump (61^2)*bump (181^2)))))) _ (by norm_num [limit,bump])
  rw [Finset.prod_insert hdn,Finset.prod_insert hrn,four]
  gcongr

theorem with_nineteen {n : ℕ} (h : Context n) (cap : (repeats n).card≤6)
    (s : ({11,17,19,29,61,181} : Finset ℕ) ⊆ repeats n)
    (h11 : n.factorization 11=2) (h17 : n.factorization 17=2) (h19 : n.factorization 19=2) : False := by
  have e29 := (Finset.mem_filter.mp (s (by decide : 29∈({11,17,19,29,61,181}:Finset ℕ)))).2
  have more : 3≤n.factorization 29 := by
    by_contra! small
    have h29 : n.factorization 29=2 := by omega
    have sub : ({11,17,19,29}:Finset ℕ) ⊆ ({11,17,19,29,61,181}:Finset ℕ) := by decide
    have lo := lower_packet h (sub.trans s)
    norm_num [Finset.prod_insert,factor,h11,h17,h19,h29] at lo
  have u11 := at_square (s (by decide : 11∈({11,17,19,29,61,181}:Finset ℕ)))
  have u17 := at_square (s (by decide : 17∈({11,17,19,29,61,181}:Finset ℕ)))
  have u19 := at_square (s (by decide : 19∈({11,17,19,29,61,181}:Finset ℕ)))
  have u29 := degree_bound (by decide : 0<29) (le_refl 29) more
  have u61 := at_square (s (by decide : 61∈({11,17,19,29,61,181}:Finset ℕ)))
  have u181 := at_square (s (by decide : 181∈({11,17,19,29,61,181}:Finset ℕ)))
  apply six_conflict h cap (by decide) s (C:=bump (11^2)*(bump (17^2)*(bump (19^2)*(bump (29^3)*(bump (61^2)*bump (181^2)))))) _ (by norm_num [limit,bump])
  have product : (∏ p∈({11,17,19,29,61,181}:Finset ℕ),factor n p) = factor n 11*(factor n 17*(factor n 19*(factor n 29*(factor n 61*factor n 181)))) := by norm_num [Finset.prod_insert]
  rw [product]
  gcongr

theorem without_nineteen {n : ℕ} (h : Context n) (cap : (repeats n).card≤6)
    (s : ({11,17,29,61} : Finset ℕ) ⊆ repeats n)
    (n19 : n.factorization 19≠2) (n23 : n.factorization 23≠2) : False := by
  let A : Finset ℕ := {11,17,29,61}
  have card : A.card=4 := by decide
  have sub : A⊆repeats n := s
  have extra : (repeats n \ A).card≤2 := by rw [Finset.card_sdiff_of_subset sub,card]; omega
  have tail {p : ℕ} (hp : p∈repeats n \ A) : factor n p≤bump (31^2) := by
    obtain ⟨pr,pa⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨po,pe⟩ := Finset.mem_filter.mp pr
    by_cases big : 31≤p
    · exact degree_bound (by decide) big pe
    have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase po)
    have ne2 := (Finset.mem_erase.mp po).1
    have unc : p∉core := fun c => by have := (Finset.mem_filter.mp (h.simple_core c)).2; omega
    have choices : ∀ x∈Finset.range 31, x.Prime → x≠2 → x∉core → x∉({11,17,29,61}:Finset ℕ) → x=19 ∨ x=23 := by decide +kernel
    rcases choices p (Finset.mem_range.mpr (by omega)) prime ne2 unc pa with rfl|rfl
    · exact factor_bound (by decide) (le_trans (by decide : 31^2≤19^3) (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact factor_bound (by decide) (le_trans (by decide : 31^2≤23^3) (Nat.pow_le_pow_right (by decide) (by omega)))
  have u11 := at_square (s (by decide : 11∈({11,17,29,61}:Finset ℕ)))
  have u17 := at_square (s (by decide : 17∈({11,17,29,61}:Finset ℕ)))
  have u29 := at_square (s (by decide : 29∈({11,17,29,61}:Finset ℕ)))
  have u61 := at_square (s (by decide : 61∈({11,17,29,61}:Finset ℕ)))
  have product : (∏ p∈A, factor n p)=factor n 11*(factor n 17*(factor n 29*factor n 61)) := by norm_num [A,Finset.prod_insert]
  have up := upper_packet h sub (C:=bump (11^2)*(bump (17^2)*(bump (29^2)*bump (61^2))))
    (by rw [product]; gcongr)
    (T:=bump (31^2)) (by norm_num [bump]) (fun _ hh => tail hh) extra
  norm_num [limit,bump] at up

end Erdos1052Seven
