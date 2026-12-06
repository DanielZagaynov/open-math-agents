import OMAStatements.S_mo_439233
import Mathlib

namespace OMA.P439233
open OMA.S_mo_439233

def pt : Fin 13 → (Fin 3 → ZMod 3) := ![![1,0,0],![1,0,1],![1,0,2],![1,1,0],![1,1,1],![1,1,2],![1,2,0],![1,2,1],![1,2,2],![0,1,0],![0,1,1],![0,1,2],![0,0,1]]

theorem pt_inj : Function.Injective pt := by decide

theorem points_eq : points = Finset.univ.map ⟨pt, pt_inj⟩ := by decide

def inc : Fin 13 → Fin 13 → Bool :=
![![false,false,false,false,false,false,false,false,false,true,true,true,true],
  ![false,false,true,false,false,true,false,false,true,true,false,false,false],
  ![false,true,false,false,true,false,false,true,false,true,false,false,false],
  ![false,false,false,false,false,false,true,true,true,false,false,false,true],
  ![false,false,true,false,true,false,true,false,false,false,false,true,false],
  ![false,true,false,false,false,true,true,false,false,false,true,false,false],
  ![false,false,false,true,true,true,false,false,false,false,false,false,true],
  ![false,false,true,true,false,false,false,true,false,false,true,false,false],
  ![false,true,false,true,false,false,false,false,true,false,false,true,false],
  ![true,true,true,false,false,false,false,false,false,false,false,false,true],
  ![true,false,false,false,false,true,false,true,false,false,false,true,false],
  ![true,false,false,false,true,false,false,false,true,false,true,false,false],
  ![true,false,false,true,false,false,true,false,false,true,false,false,false]]

theorem inc_iff : ∀ v w, OnLine (pt v) (pt w) ↔ inc v w = true := by decide

def check : Bool := (List.sublistsLen 5 (List.finRange 13)).all fun S =>
  (List.finRange 13).any fun w => decide (2 < (S.filter fun v => inc v w).length)

set_option maxRecDepth 100000 in
theorem check_true : check = true := by decide +kernel

theorem univ_val : (Finset.univ : Finset (Fin 13)).val = (List.finRange 13 : Multiset (Fin 13)) := rfl

theorem key (S : Finset (Fin 13)) (hS : S.card = 5) :
    ∃ w, 2 < (S.filter (fun v => inc v w = true)).card := by
  have h1 : S.val ∈ Multiset.powersetCard 5 (Finset.univ : Finset (Fin 13)).val :=
    Multiset.mem_powersetCard.2 ⟨Finset.val_le_iff.2 (Finset.subset_univ S), hS⟩
  rw [univ_val, Multiset.powersetCard_coe, Multiset.mem_coe, List.mem_map] at h1
  obtain ⟨l, hl, hlS⟩ := h1
  have h2 := check_true
  unfold check at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 l hl
  rw [List.any_eq_true] at h3
  obtain ⟨w, _, hw⟩ := h3
  refine ⟨w, ?_⟩
  rw [Finset.card_def, Finset.filter_val, ← hlS, Multiset.filter_coe, Multiset.coe_card]
  simpa using hw

end OMA.P439233

open OMA.S_mo_439233 OMA.P439233 in
theorem OMA.solution : type_of% @OMA.S_mo_439233.main := by
  intro A ⟨hA, hl⟩
  by_contra h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (s := A) (n := 5) (by omega)
  have hBp : B ⊆ points := hBA.trans hA
  rw [points_eq] at hBp
  obtain ⟨S, hS, rfl⟩ := Finset.subset_map_iff.1 hBp
  rw [Finset.card_map] at hB
  obtain ⟨w, hw⟩ := key S hB
  have hwp : pt w ∈ points := by rw [points_eq]; simp
  have := (Finset.card_le_card (Finset.filter_subset_filter (fun v => OnLine v (pt w)) hBA)).trans (hl _ hwp)
  rw [Finset.filter_map, Finset.card_map] at this
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, inc_iff] at this
  omega
