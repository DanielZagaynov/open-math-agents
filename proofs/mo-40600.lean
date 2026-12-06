import OMAStatements.S_mo_40600
import Mathlib

def OMA.tbl40600 : Fin 10 → Fin 10 → Bool := ![
 ![true,true,true,true,true,true,true,true,true,true],
 ![false,true,false,false,false,false,false,false,false,false],
 ![false,true,true,false,false,false,false,false,false,false],
 ![false,true,false,true,false,false,false,false,false,false],
 ![false,true,false,true,true,false,false,false,false,true],
 ![false,true,true,false,false,true,false,false,false,true],
 ![false,true,true,true,true,true,true,false,false,true],
 ![false,true,true,true,false,false,false,true,false,false],
 ![false,true,true,true,false,true,false,true,true,true],
 ![false,true,false,false,false,false,false,false,false,true]]

def OMA.rk40600 : Fin 10 → ℕ := ![0,4,3,3,2,2,1,2,1,3]

theorem OMA.solution : type_of% @OMA.S_mo_40600.main := by
  refine ⟨OMA.tbl40600, OMA.rk40600, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩
