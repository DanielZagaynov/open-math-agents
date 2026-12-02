import Mathlib

/-! A prime-factor ledger for the simple vertices reachable from one root.
Sources are components indexed by U. Edges only lead to simple primes.
The product over all sources has multiplicity at most one at each simple
prime. No assumption of numerical acyclicity is required for the cut identity.
Daniel Zagaynov with OpenAI Codex. -/
namespace RootedCut

def Edge (simple : Finset ℕ) (shift : ℕ → ℕ) (x y : ℕ) : Prop :=
  y∈simple ∧ y∣shift x

noncomputable def descendants (simple : Finset ℕ) (shift : ℕ → ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact simple.filter (Relation.TransGen (Edge simple shift) r)

private theorem ends_simple {S : Finset ℕ} {f : ℕ → ℕ} {r q : ℕ}
    (reach : Relation.TransGen (Edge S f) r q) : q∈S := by
  cases reach with
  | single edge => exact edge.1
  | tail _ edge => exact edge.1

theorem in_descendants {S : Finset ℕ} {f : ℕ → ℕ} {r q : ℕ} :
    q∈descendants S f r ↔ Relation.TransGen (Edge S f) r q := by
  classical
  rw [descendants,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨ends_simple h,h⟩⟩

theorem in_descendants_iff_source {S : Finset ℕ} {f : ℕ → ℕ} {r q : ℕ} :
    q∈descendants S f r ↔ q∈S ∧ ∃ x∈insert r (descendants S f r), q∣f x := by
  classical
  constructor
  · intro h
    have reach := in_descendants.mp h
    refine ⟨ends_simple reach,?_⟩
    cases reach with
    | single edge => exact ⟨r,Finset.mem_insert_self _ _,edge.2⟩
    | tail path edge => exact ⟨_,Finset.mem_insert_of_mem (in_descendants.mpr path),edge.2⟩
  · rintro ⟨qs,x,xm,div⟩
    apply in_descendants.mpr
    rcases Finset.mem_insert.mp xm with rfl|xd
    · exact .single ⟨qs,div⟩
    · exact (in_descendants.mp xd).tail ⟨qs,div⟩

/-- A simple recipient and its known predecessor belong to the same rooted component. -/
theorem membership_transfer {U S : Finset ℕ} {f : ℕ → ℕ} {r q p : ℕ}
    (root : r∈U) (su : S⊆U) (qs : q∈S) (pu : p∈U) (qd : q∣f p)
    (cap : ¬q^2∣∏x∈U,f x) :
    q∈descendants S f r ↔ p∈insert r (descendants S f r) := by
  classical
  constructor
  · intro reached
    obtain ⟨_,v,vm,d⟩ := in_descendants_iff_source.mp reached
    by_contra missing
    have diff : p≠v := fun eq => missing (eq ▸ vm)
    have vu : v∈U := by
      rcases Finset.mem_insert.mp vm with rfl|vg
      · exact root
      · exact su (ends_simple (in_descendants.mp vg))
    have both := Finset.prod_dvd_prod_of_subset _ _ f
      (show ({p,v}:Finset ℕ)⊆U from Finset.insert_subset pu (Finset.singleton_subset_iff.mpr vu))
    rw [Finset.prod_pair diff] at both
    exact cap (by rw [pow_two]; exact (Nat.mul_dvd_mul qd d).trans both)
  · intro h
    exact in_descendants_iff_source.mpr ⟨qs,p,h,qd⟩

/-- The simple vertices in a given root's descendant set cancel exactly in
the product of its shifts. All remaining factors are supported on K.
Their exponents are the sums of their valuations at the sources of this cut. -/
theorem cut_product {U K S : Finset ℕ} {f : ℕ → ℕ} {r : ℕ}
    (root : r∈U) (su : S⊆U) (apart : Disjoint S K)
    (nz : ∀x∈U, f x≠0)
    (sp : ∀q∈S, q.Prime ∧ ¬q^2∣∏x∈U,f x)
    (cover : ∀q, q.Prime → q∣∏x∈U,f x → q∉K → q∈S) :
    let D := descendants S f r
    let V := insert r D
    (∏x∈V,f x) = (∏q∈D,q) * ∏k∈K,k^(∑x∈V,(f x).factorization k) := by
  classical
  let D := descendants S f r
  let V := insert r D
  let N := ∏x∈V,f x
  change N = (∏q∈D,q) * ∏k∈K,k^(∑x∈V,(f x).factorization k)
  have ds : D⊆S := fun _ h => ends_simple (in_descendants.mp h)
  have vu : V⊆U := Finset.insert_subset root (ds.trans su)
  have pos : N≠0 := Finset.prod_ne_zero_iff.mpr (fun x xm => nz x (vu xm))
  have divides : N∣∏x∈U,f x := Finset.prod_dvd_prod_of_subset _ _ f vu
  have primeD (q : ℕ) (hq : q∈D) : q.Prime ∧ q∣N ∧ N.factorization q=1 := by
    obtain ⟨prime,cap⟩ := sp q (ds hq)
    obtain ⟨_,x,xv,xd⟩ := in_descendants_iff_source.mp hq
    have dv : q∣N := xd.trans (Finset.dvd_prod_of_mem f xv)
    have low := prime.factorization_pos_of_dvd pos dv
    have high : ¬q^2∣N := fun d => cap (d.trans divides)
    rw [prime.pow_dvd_iff_le_factorization pos] at high
    exact ⟨prime,dv,by omega⟩
  have all : N.primeFactors⊆D∪K := by
    intro q qm
    have prime := Nat.prime_of_mem_primeFactors qm
    have dv := Nat.dvd_of_mem_primeFactors qm
    by_cases qk : q∈K
    · exact Finset.mem_union_right _ qk
    apply Finset.mem_union_left
    apply in_descendants_iff_source.mpr
    refine ⟨cover q prime (dv.trans divides) qk,?_⟩
    exact (prime.prime.dvd_finsetProd_iff f).mp dv
  calc
    N = ∏q∈N.primeFactors,q^N.factorization q := Nat.prod_primeFactors_pow_factorization pos
    _ = ∏q∈D∪K,q^N.factorization q := by
      apply Finset.prod_subset all
      intro q _ hn
      have e : N.factorization q=0 := by rwa [←Nat.support_factorization,Finsupp.mem_support_iff,not_ne_iff] at hn
      rw [e,pow_zero]
    _ = (∏q∈D,q) * ∏k∈K,k^(∑x∈V,(f x).factorization k) := by
      rw [Finset.prod_union (Finset.disjoint_left.mpr fun _ hD hK => Finset.disjoint_left.mp apart (ds hD) hK)]
      congr 1
      · exact Finset.prod_congr rfl fun q qm => by rw [(primeD q qm).2.2,pow_one]
      · exact Finset.prod_congr rfl fun k _ => by
          congr 1
          exact Nat.factorization_prod_apply (fun x hx => nz x (vu hx))

end RootedCut

#print axioms RootedCut.in_descendants_iff_source
#print axioms RootedCut.membership_transfer
#print axioms RootedCut.cut_product
