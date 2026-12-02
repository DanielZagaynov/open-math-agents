import OMAStatements.S_mo_194963
import Mathlib

set_option maxHeartbeats 4000000 in
theorem OMA.a194963 : [OMA.S_mo_194963.cuts (ZMod 4) 1, OMA.S_mo_194963.cuts (ZMod 4) 2,
    OMA.S_mo_194963.cuts (ZMod 4) 3, OMA.S_mo_194963.cuts (ZMod 4) 4] = [4, 4, 16, 0] := by
  decide

set_option maxHeartbeats 4000000 in
theorem OMA.b194963 : [OMA.S_mo_194963.cuts (ZMod 2 × ZMod 2) 1, OMA.S_mo_194963.cuts (ZMod 2 × ZMod 2) 2,
    OMA.S_mo_194963.cuts (ZMod 2 × ZMod 2) 3, OMA.S_mo_194963.cuts (ZMod 2 × ZMod 2) 4] = [4, 12, 0, 8] := by
  decide

set_option maxHeartbeats 40000000 in
theorem OMA.c194963 : [OMA.S_mo_194963.cuts (ZMod 5) 1, OMA.S_mo_194963.cuts (ZMod 5) 2,
    OMA.S_mo_194963.cuts (ZMod 5) 3, OMA.S_mo_194963.cuts (ZMod 5) 4,
    OMA.S_mo_194963.cuts (ZMod 5) 5] = [5, 0, 100, 0, 15] := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_194963.main := by
  exact ⟨OMA.a194963, OMA.b194963, OMA.c194963⟩
