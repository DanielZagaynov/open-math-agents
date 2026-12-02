import CutAccounting

/-! The simple descendants of two distinct roots are disjoint. Their Euler
products fit simultaneously below the remaining global abundance. -/
namespace UnitaryCut

theorem forest_disjoint {n r s : ℕ} {K : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (rk : r∈K) (sk : s∈K)
    (distinct : r≠s) (simple : ∀q∈ordinary n K,n.factorization q=1) :
    Disjoint (insert r (forest n r K)) (insert s (forest n s K)) := by
  classical
  have stored {a q : ℕ} (h : q∈forest n a K) : q∈ordinary n K :=
    (Finset.mem_filter.mp h).1
  have excluded {a k : ℕ} (hk : k∈K) : k∉forest n a K :=
    fun h => (Finset.mem_sdiff.mp (stored h)).2 hk
  have outside {q : ℕ} (path : Relation.TransGen (RootedCut.Edge (ordinary n K) (shift n)) s q) :
      q∉forest n r K := by
    induction path with
    | single e =>
      intro qd
      have back := (transfer hu two simple rm e.1 sm e.2).mp qd
      exact (Finset.mem_insert.mp back).elim distinct.symm (excluded sk)
    | tail path edge ih =>
      intro qd
      have pred := RootedCut.in_descendants.mpr path
      have pm := Finset.mem_sdiff.mp (stored pred)
      have back := (transfer hu two simple rm edge.1 pm.1 edge.2).mp qd
      exact (Finset.mem_insert.mp back).elim (fun eq => pm.2 (eq ▸ rk)) ih
  apply Finset.disjoint_left.mpr
  intro q qr qs
  rcases Finset.mem_insert.mp qr with eq|h
  · subst q
    exact (Finset.mem_insert.mp qs).elim distinct (excluded rk)
  · rcases Finset.mem_insert.mp qs with eq|m
    · exact excluded sk (eq ▸ h)
    · exact outside (RootedCut.in_descendants.mp m) h

noncomputable def forestRatio (n r : ℕ) (K : Finset ℕ) : ℚ :=
  (∏k∈K,(k:ℚ)^incoming n r K k)/(r:ℚ)^n.factorization r

theorem paired_window {n r s : ℕ} {K H : Finset ℕ}
    (hu : Erdos1052.IsUnitaryPerfect n) (two : 2∈K) (binary : 2∈n.primeFactors)
    (rm : r∈n.primeFactors) (sm : s∈n.primeFactors) (rk : r∈K) (sk : s∈K)
    (distinct : r≠s) (r2 : r≠2) (s2 : s≠2)
    (simple : ∀q∈ordinary n K,n.factorization q=1) (hs : H⊆ordinary n K) :
    let A := forest n r K ∩ H
    let B := forest n s K ∩ H
    Disjoint A B ∧ forestRatio n r K * forestRatio n s K *
        (∏q∈H,(1+1/(q:ℚ))) < 2*(∏q∈A,(1+1/(q:ℚ)))*(∏q∈B,(1+1/(q:ℚ))) := by
  classical
  let Dr := forest n r K
  let Ds := forest n s K
  let Vr := insert r Dr
  let Vs := insert s Ds
  have stored {a q : ℕ} (h : q∈forest n a K) : q∈ordinary n K :=
    (Finset.mem_filter.mp h).1
  have cdis : Disjoint Vr Vs := forest_disjoint hu two rm sm rk sk distinct simple
  have ddis : Disjoint (Dr∩H) (Ds∩H) :=
    Finset.disjoint_left.mpr fun q qa qb => Finset.disjoint_left.mp cdis
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp qa).1)
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp qb).1)
  have vsub {a : ℕ} (u : a∈n.primeFactors) :
      insert a (forest n a K)⊆n.primeFactors :=
    Finset.insert_subset u fun _ h => (Finset.mem_sdiff.mp (stored h)).1
  have nh {q : ℕ} (hq : q∈K) : q∉H := fun e => (Finset.mem_sdiff.mp (hs e)).2 hq
  have nd {q a : ℕ} (hq : q∈K) : q∉forest n a K :=
    fun e => (Finset.mem_sdiff.mp (stored e)).2 hq
  have ssub : ∀ {q}, q∈H → q∈n.primeFactors := fun e => (Finset.mem_sdiff.mp (hs e)).1
  have ri : Vr∩H=Dr∩H := by ext q; by_cases e : q=r <;> simp_all [Vr]
  have si : Vs∩H=Ds∩H := by ext q; by_cases e : q=s <;> simp_all [Vs]
  have m := (strict_box hu (r:=r) (t:=2) (V:=Vr∪Vs) (H:=H)
    (Finset.union_subset (vsub rm) (vsub sm)) (fun _ e => ssub e)
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)) (nh rk) binary
    (by simp [Vr,Vs,Dr,Ds,Ne.symm r2,Ne.symm s2,nd two]) (nh two)).2
  have cardRatio {a : ℕ} (am : a∈n.primeFactors) (ak : a∈K) :
      (∏q∈insert a (forest n a K),gain n q)=forestRatio n a K := by
    rw [Finset.prod_insert (nd ak),forestRatio,←ratio hu two simple am ak]
    congr 1
    exact Finset.prod_congr rfl fun q qh => by rw [gain,simple q (stored qh),pow_one]
  have equalH {L : Finset ℕ} (sub : L⊆H) :
      (∏q∈L,gain n q) = ∏q∈L,(1+1/(q:ℚ)) :=
    Finset.prod_congr rfl fun q qm => by rw [gain,simple q (hs (sub qm)),pow_one]
  dsimp only at m ⊢
  rw [Finset.prod_union cdis,Finset.union_inter_distrib_right,ri,si,Finset.prod_union ddis,
    equalH (Finset.Subset.refl H),equalH Finset.inter_subset_right,equalH Finset.inter_subset_right] at m
  change (∏q∈insert r (forest n r K),gain n q)*(∏q∈insert s (forest n s K),gain n q)*_ < _ at m
  rw [cardRatio rm rk,cardRatio sm sk] at m
  exact ⟨ddis, by simpa only [mul_assoc] using m⟩

end UnitaryCut
#print axioms UnitaryCut.forest_disjoint
#print axioms UnitaryCut.paired_window
