import EightSupport

/-! The exact Euler-product bounds under a seven-repeat cap. -/

namespace Erdos1052Eight
open Erdos1052Seven
private theorem at_square {n p : ℕ} (hp : p∈repeats n) : factor n p ≤ bump (p^2) :=
  degree_bound ((Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).pos)
    (le_refl _) (Finset.mem_filter.mp hp).2

theorem large_case {n r d : ℕ} (h : Context n) (cap : (repeats n).card≤7)
    (n17 : n.factorization 17≠2)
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
  have classbase : ∀ p∈Finset.range 23, p.Prime → p≠2 → p∉core → p∉base → p∈({17}:Finset ℕ) ∧ 23^2≤p^3 := by decide +kernel
  have tails := tail_bound h (A:=A) (B:={17}) (by decide : 0<23) (by simpa using n17)
    (fun p wp pp p2 uc pa => classbase p wp pp p2 uc (fun pb => pa (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem pb))))
  apply packet_contradiction h cap sub (k:=1) (by omega) (C:=bump (53^2)*(bump (23^2)*(bump (11^2)*(bump (19^2)*(bump (61^2)*bump (181^2)))))) _ tails (by norm_num [limit,bump])
  rw [Finset.prod_insert hdn,Finset.prod_insert hrn,four]
  gcongr

theorem with_nineteen {n : ℕ} (h : Context n) (cap : (repeats n).card≤7)
    (n23 : n.factorization 23≠2) (n31 : n.factorization 31≠2) (n37 : n.factorization 37≠2)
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
  let A : Finset ℕ := {11,17,19,29,61,181}
  have tails := tail_bound h (A:=A) (B:={23,31,37}) (by decide : 0<41)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl <;> assumption)
    (by decide +kernel)
  apply packet_contradiction h cap s (k:=1) (by decide) (C:=bump (11^2)*(bump (17^2)*(bump (19^2)*(bump (29^3)*(bump (61^2)*bump (181^2)))))) _ tails (by norm_num [limit,bump])
  have product : (∏ p∈({11,17,19,29,61,181}:Finset ℕ),factor n p) = factor n 11*(factor n 17*(factor n 19*(factor n 29*(factor n 61*factor n 181)))) := by norm_num [Finset.prod_insert]
  rw [product]
  gcongr

theorem no_nineteen_no_thirty_one {n : ℕ} (h : Context n) (cap : (repeats n).card≤7)
    (s : ({11,17,29,61} : Finset ℕ) ⊆ repeats n)
    (n19 : n.factorization 19≠2) (n23 : n.factorization 23≠2)
    (n31 : n.factorization 31≠2) (n37 : n.factorization 37≠2) : False := by
  let A : Finset ℕ := {11,17,29,61}
  have tail := tail_bound h (A:=A) (B:={19,23,31,37}) (by decide : 0<41)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption)
    (by decide +kernel)
  have product : (∏p∈A,factor n p)=factor n 11*(factor n 17*(factor n 29*factor n 61)) := by norm_num [A,Finset.prod_insert]
  have u11 := at_square (s (by decide : 11∈A))
  have u17 := at_square (s (by decide : 17∈A))
  have u29 := at_square (s (by decide : 29∈A))
  have u61 := at_square (s (by decide : 61∈A))
  apply packet_contradiction h cap s (k:=3) (by decide) (C:=bump (11^2)*(bump (17^2)*(bump (29^2)*bump (61^2)))) _ tail (by norm_num [limit,bump])
  rw [product]; gcongr

theorem no_nineteen_with_thirty_one {n : ℕ} (h : Context n) (cap : (repeats n).card≤7)
    (s : ({11,17,29,37,61}:Finset ℕ) ⊆ repeats n)
    (n19 : n.factorization 19≠2) (n23 : n.factorization 23≠2) (n37 : n.factorization 37≠2) : False := by
  let A : Finset ℕ := {11,17,29,37,61}
  have tail := tail_bound h (A:=A) (B:={19,23}) (by decide : 0<31)
    (by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; rcases hp with rfl|rfl <;> assumption)
    (by decide +kernel)
  have product : (∏p∈A,factor n p)=factor n 11*(factor n 17*(factor n 29*(factor n 37*factor n 61))) := by norm_num [A,Finset.prod_insert]
  have u11 := at_square (s (by decide : 11∈A))
  have u17 := at_square (s (by decide : 17∈A))
  have u29 := at_square (s (by decide : 29∈A))
  have u61 := at_square (s (by decide : 61∈A))
  have e37 := (Finset.mem_filter.mp (s (by decide : 37∈A))).2
  have u37 := degree_bound (by decide : 0<37) (le_refl 37) (by omega : 3≤n.factorization 37)
  apply packet_contradiction h cap s (k:=2) (by decide) (C:=bump (11^2)*(bump (17^2)*(bump (29^2)*(bump (37^3)*bump (61^2))))) _ tail (by norm_num [limit,bump])
  rw [product]; gcongr

end Erdos1052Eight
