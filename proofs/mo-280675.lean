import OMAStatements.S_mo_280675
import Mathlib

open OMA.S_mo_280675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280675.main) := by
  intro hall
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F : Sh ℤ_[2] ℚ_[2] := { A := PUnit, B := ℚ_[2], res := 0, compat := by intros; simp }
  let H : Sh ℤ_[2] ℚ_[2] := { A := ℚ_[2], B := ℚ_[2], res := AddMonoidHom.id _, compat := by intro r a; simp [Algebra.smul_def] }
  have hinj : Module.Injective ℤ_[2] F.A := by
    constructor
    intro X Y _ _ _ _ f hf g
    exact ⟨0, fun x => Subsingleton.elim _ _⟩
  have hK : Module.Injective ℚ_[2] F.B := Module.injective_of_isSemisimpleRing ℚ_[2] ℚ_[2]
  have hF := ((hall ℤ_[2] ℚ_[2] F).2 ⟨hinj, hK⟩)
  let i : Hom F H := { a := 0, b := LinearMap.id, comm := by intro x; simp [F, H] }
  let f : Hom F F := { a := LinearMap.id, b := LinearMap.id, comm := by intro x; rfl }
  obtain ⟨g, -, hgb⟩ := hF F H i (fun x y _ => Subsingleton.elim x y) (fun x y h => h) f
  have h1 := g.comm (1 : ℚ_[2])
  have h2 := hgb 1
  simp [F, H, i, f] at h1 h2
  rw [h2] at h1
  exact one_ne_zero h1.symm
