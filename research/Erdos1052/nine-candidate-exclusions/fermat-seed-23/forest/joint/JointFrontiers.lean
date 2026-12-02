import JointNumerics

/-! Witnesses for the sharpness of the paired integer windows, including the
cross-budgets between the two forests. These are integer data only. -/
namespace Seed23JointFrontiers
open Seed23JointNumerics Seed23CutNumerics

structure Sample where
  w : ℕ
  j : ℕ
  k : ℕ
  iz : ℕ
  iw : ℕ
  bz : ℕ
  cz : ℕ
  dz : ℕ
  bw : ℕ
  cw : ℕ
  hw : ℕ

def samples : List Sample := [
  ⟨15391,13,19,1,2,27,10,15,44,7,5⟩,
  ⟨15619,14,17,10,0,200,13,2,119,3,3⟩,
  ⟨16651,12,24,1,4,132,7,8,55,3,9⟩,
  ⟨17029,6,27,10,0,55,8,1,178,10,3⟩,
  ⟨17839,14,22,12,2,152,17,2,87,5,6⟩,
  ⟨18121,19,26,1,14,394,1,8,116,12,4⟩ ]

def meets (s : Sample) : Bool :=
  let xz := Z^s.j
  let xw := s.w^s.k
  let vz := (3967^s.cz*s.w^s.dz)*2^s.bz
  let vw := (3967^s.cw*Z^s.hw)*2^s.bw
  decide (debtFloor s.w ≤ s.j ∧ WCutNumerics.threshold s.w true ≤ s.k ∧
    0 < s.bz ∧ 0 < s.bw ∧ xz<vz ∧ vz<2*xz ∧ xw<vw ∧ vw<2*xw ∧
    s.iz < 16 ∧ s.iw < 16 ∧ s.dz ≤ s.k ∧ s.hw < s.j) &&
    allowed xz vz s.bz s.cz (box s.iz) && allowed xw vw s.bw s.cw (box s.iw) &&
    compatible xz xw (s.iz,vz) (s.iw,vw)

/-- Each displayed total occurs for the paired window inequalities and both cross-budgets. -/
theorem checked : samples.all meets = true ∧
    samples.map (fun s => (s.w,s.j-1+s.k)) =
      [(15391,31),(15619,30),(16651,35),(17029,32),(17839,35),(18121,44)] := by
  decide +kernel

end Seed23JointFrontiers
#print axioms Seed23JointFrontiers.checked
