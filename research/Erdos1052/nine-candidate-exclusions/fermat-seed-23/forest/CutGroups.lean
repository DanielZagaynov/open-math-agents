import CutBox
/-! Membership of the known simple components in any cut rooted away from
3967 in the six-candidate case. Daniel Zagaynov with OpenAI Codex. -/
namespace Seed23CutGroups
open UnitaryCut

def H : Finset ℕ := {3,5,7,19,31,223,607,7933,8191,16381,19423}
def A : Finset ℕ := {3,5,19,607,19423}
def B : Finset ℕ := {7,223}
def C : Finset ℕ := {8191,16381}
def E : Finset ℕ := {7933}
def choices (a b c e : Bool) : Finset ℕ :=
  (if a then A else ∅) ∪ (if b then B else ∅) ∪
  (if c then C else ∅) ∪ (if e then E else ∅)

private theorem mask_of_pairs (V : Finset ℕ) (f5 : 3∈V ↔ 5∈V) (f19 : 5∈V ↔ 19∈V)
    (f607 : 19∈V ↔ 607∈V) (f19423 : 607∈V ↔ 19423∈V) (f223 : 7∈V ↔ 223∈V)
    (f16381 : 8191∈V ↔ 16381∈V) (no31 : 31∉V) :
    ∃a b c e : Bool, V∩H=choices a b c e := by
  classical
  have sel (q : ℕ) (b : Prop) [Decidable b] (s : Finset ℕ) :
      q∈(if b then s else ∅) ↔ b ∧ q∈s := by by_cases h : b <;> simp [h]
  refine ⟨decide (3∈V), decide (7∈V), decide (8191∈V), decide (7933∈V), ?_⟩
  ext q
  rw [Finset.mem_inter]
  by_cases qh : q∈H
  · rw [and_iff_left qh]
    simp only [H,Finset.mem_insert,Finset.mem_singleton] at qh
    rcases qh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [choices,Finset.mem_union,sel,decide_eq_true_eq]
    all_goals norm_num [A,B,C,E] <;> tauto
  · have sub : ∀a b c e : Bool, choices a b c e⊆H := by decide +kernel
    exact ⟨fun h => (qh h.2).elim,fun h => (qh (sub _ _ _ _ h)).elim⟩

theorem choice_set {n r : ℕ} {K : Finset ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (two : 2∈K) (fixed : 3967∈K) (root : r∈n.primeFactors) (rk : r∈K) (ne : r≠3967)
    (fm : 3967∈n.primeFactors) (odd : Odd (n.factorization 3967))
    (simple : ∀q∈ordinary n K,n.factorization q=1) (known : H⊆ordinary n K) :
    ∃a b c e : Bool, (forest n r K)∩H=choices a b c e := by
  classical
  let D := forest n r K
  let V := insert r D
  have inside {q : ℕ} (qh : q∈H) : q∈V ↔ q∈D := by
    have qk := (Finset.mem_sdiff.mp (known qh)).2
    have qr : q≠r := fun h => qk (h ▸ rk)
    simp [V,qr]
  have pair {p q : ℕ} (ph : p∈H) (qh : q∈H) (dv : q∣1+p) : q∈V ↔ p∈V := by
    have d : q∣shift n p := by simpa [shift,simple p (known ph)] using dv
    exact (inside qh).trans (transfer hu two simple root (known qh) (Finset.mem_sdiff.mp (known ph)).1 d)
  have f5 := pair (p:=5) (q:=3) (by decide) (by decide) (by decide)
  have f19 := pair (p:=19) (q:=5) (by decide) (by decide) (by decide)
  have f607 := pair (p:=607) (q:=19) (by decide) (by decide) (by decide)
  have f19423 := pair (p:=19423) (q:=607) (by decide) (by decide) (by decide)
  have f223 := pair (p:=223) (q:=7) (by decide) (by decide) (by decide)
  have f16381 := pair (p:=16381) (q:=8191) (by decide) (by decide) (by decide)
  have no31 : 31∉V := by
    intro v31
    have shift31 : 31∣shift n 3967 := by
      have f := odd.nat_add_dvd_pow_add_pow 3967 1
      rw [one_pow] at f
      exact (by decide : 31∣3967+1).trans (show 3967+1∣shift n 3967 by simpa [shift,add_comm 1] using f)
    have prev := (transfer hu two simple root (known (by decide : 31∈H)) fm shift31).mp
      ((inside (by decide : 31∈H)).mp v31)
    rcases Finset.mem_insert.mp prev with eq|reached
    · exact ne eq.symm
    · have fs : 3967∈ordinary n K := (Finset.mem_filter.mp reached).1
      exact (Finset.mem_sdiff.mp fs).2 fixed
  obtain ⟨a,b,c,e,eq⟩ := mask_of_pairs V f5 f19 f607 f19423 f223 f16381 no31
  refine ⟨a,b,c,e,?_⟩
  rw [←eq]
  ext q
  simp only [Finset.mem_inter]
  exact ⟨fun h => ⟨(inside h.2).mpr h.1,h.2⟩,fun h => ⟨(inside h.2).mp h.1,h.2⟩⟩

end Seed23CutGroups
#print axioms Seed23CutGroups.choice_set
