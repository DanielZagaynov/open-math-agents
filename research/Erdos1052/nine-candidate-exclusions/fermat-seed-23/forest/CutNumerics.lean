import Mathlib

/-! The four canonical groups of ordinary primes give sixteen possible intervals
for the normalized product on the z-rooted cut. This file excludes small
net deficits by checking exact integer inequalities for each of the six w.
Daniel Zagaynov with OpenAI Codex. -/
namespace Seed23CutNumerics

structure Box where
  lowerNum : ℕ
  lowerDen : ℕ
  upperNum : ℕ
  upperDen : ℕ
  minTwo : ℕ
  min3967 : ℕ
deriving DecidableEq

def boxes : List Box := [
  ⟨1,1,17448605820327127,17447050509549568,1,0⟩,
  ⟨7934,7933,2199496510819,2199023255552,2,1⟩,
  ⟨16384,16381,1065173421667,1064883453952,15,0⟩,
  ⟨129990656,129950473,134271199,134217728,16,1⟩,
  ⟨256,223,78244869149449,68152541052928,9,0⟩,
  ⟨2031104,1769059,9863213053,8589934592,10,1⟩,
  ⟨4194304,3652963,4776562429,4159700992,23,0⟩,
  ⟨33277607936,28978955479,602113,524288,24,1⟩,
  ⟨32768,19423,898347619849,532441726976,16,0⟩,
  ⟨259981312,154082659,113241853,67108864,17,1⟩,
  ⟨536870912,318168163,54840829,32497664,30,0⟩,
  ⟨4259533815808,2524028037079,6913,4096,31,1⟩,
  ⟨8388608,4331329,4028464663,2079850496,24,0⟩,
  ⟨66555215872,34360432957,507811,262144,25,1⟩,
  ⟨137438953472,70951500349,245923,126944,38,0⟩,
  ⟨1090440656846848,562858252268617,31,16,39,1⟩ ]

def allowed (x v b c : ℕ) (a : Box) : Bool :=
  decide (a.minTwo≤b ∧ a.min3967≤c ∧ x*a.lowerNum<v*a.lowerDen ∧ v*a.upperDen<x*a.upperNum)

def debtFloor (w : ℕ) := if w=15391 then 10 else if w=15619 ∨ w=17839 then 14
  else if w=18121 then 9 else 6

private theorem index_eq {x p b : ℕ} (bp : 0<b) (pp : 0<p) (low : x<p*2^b)
    (high : p*2^b<2*x) : b=(x/p).log2+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have small : p*2^k<x := by
    rw [pow_succ,mul_comm 2 x,←mul_assoc] at high
    exact (Nat.mul_lt_mul_right (by decide : 0<2)).mp high
  have big : 2^k≤x/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa only [mul_comm] using small.le)
  have sm : x/p<2^(k+1) := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [mul_comm] using low)
  have nz : x/p≠0 := (lt_of_lt_of_le (by positivity : 0<2^k) big).ne'
  rw [(Nat.log2_eq_iff nz).mpr ⟨big,sm⟩]

private def good (x p c : ℕ) : Bool :=
  if x=0 ∨ x≤p then true else
  let b := (x/p).log2+1
  let v := p*2^b
  !(boxes.any (allowed x v b c))

private def row (w j c : ℕ) : Bool :=
  let x := 167772161^j
  let base := 3967^c
  (List.range 32).all fun d => good x (base*w^d) c

private def block (w j : ℕ) : Bool := (List.range 32).all (row w j)
private theorem val_15391_1 : block 15391 1=true := by decide +kernel

private theorem val_15391_2 : block 15391 2=true := by decide +kernel

private theorem val_15391_3 : block 15391 3=true := by decide +kernel

private theorem val_15391_4 : block 15391 4=true := by decide +kernel

private theorem val_15391_5 : block 15391 5=true := by decide +kernel

private theorem val_15391_6 : block 15391 6=true := by decide +kernel

private theorem val_15391_7 : block 15391 7=true := by decide +kernel

private theorem val_15391_8 : block 15391 8=true := by decide +kernel

private theorem val_15391_9 : block 15391 9=true := by decide +kernel

private theorem val_15391 (j : ℕ) (jp : 0<j) (jl : j<10) : block 15391 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact val_15391_1
  · exact val_15391_2
  · exact val_15391_3
  · exact val_15391_4
  · exact val_15391_5
  · exact val_15391_6
  · exact val_15391_7
  · exact val_15391_8
  · exact val_15391_9

private theorem val_15619_1 : block 15619 1=true := by decide +kernel

private theorem val_15619_2 : block 15619 2=true := by decide +kernel

private theorem val_15619_3 : block 15619 3=true := by decide +kernel

private theorem val_15619_4 : block 15619 4=true := by decide +kernel

private theorem val_15619_5 : block 15619 5=true := by decide +kernel

private theorem val_15619_6 : block 15619 6=true := by decide +kernel

private theorem val_15619_7 : block 15619 7=true := by decide +kernel

private theorem val_15619_8 : block 15619 8=true := by decide +kernel

private theorem val_15619_9 : block 15619 9=true := by decide +kernel

private theorem val_15619_10 : block 15619 10=true := by decide +kernel

private theorem val_15619_11 : block 15619 11=true := by decide +kernel

private theorem val_15619_12 : block 15619 12=true := by decide +kernel

private theorem val_15619_13 : block 15619 13=true := by decide +kernel

private theorem val_15619 (j : ℕ) (jp : 0<j) (jl : j<14) : block 15619 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact val_15619_1
  · exact val_15619_2
  · exact val_15619_3
  · exact val_15619_4
  · exact val_15619_5
  · exact val_15619_6
  · exact val_15619_7
  · exact val_15619_8
  · exact val_15619_9
  · exact val_15619_10
  · exact val_15619_11
  · exact val_15619_12
  · exact val_15619_13

private theorem val_16651_1 : block 16651 1=true := by decide +kernel

private theorem val_16651_2 : block 16651 2=true := by decide +kernel

private theorem val_16651_3 : block 16651 3=true := by decide +kernel

private theorem val_16651_4 : block 16651 4=true := by decide +kernel

private theorem val_16651_5 : block 16651 5=true := by decide +kernel

private theorem val_16651 (j : ℕ) (jp : 0<j) (jl : j<6) : block 16651 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact val_16651_1
  · exact val_16651_2
  · exact val_16651_3
  · exact val_16651_4
  · exact val_16651_5

private theorem val_17029_1 : block 17029 1=true := by decide +kernel

private theorem val_17029_2 : block 17029 2=true := by decide +kernel

private theorem val_17029_3 : block 17029 3=true := by decide +kernel

private theorem val_17029_4 : block 17029 4=true := by decide +kernel

private theorem val_17029_5 : block 17029 5=true := by decide +kernel

private theorem val_17029 (j : ℕ) (jp : 0<j) (jl : j<6) : block 17029 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact val_17029_1
  · exact val_17029_2
  · exact val_17029_3
  · exact val_17029_4
  · exact val_17029_5

private theorem val_17839_1 : block 17839 1=true := by decide +kernel

private theorem val_17839_2 : block 17839 2=true := by decide +kernel

private theorem val_17839_3 : block 17839 3=true := by decide +kernel

private theorem val_17839_4 : block 17839 4=true := by decide +kernel

private theorem val_17839_5 : block 17839 5=true := by decide +kernel

private theorem val_17839_6 : block 17839 6=true := by decide +kernel

private theorem val_17839_7 : block 17839 7=true := by decide +kernel

private theorem val_17839_8 : block 17839 8=true := by decide +kernel

private theorem val_17839_9 : block 17839 9=true := by decide +kernel

private theorem val_17839_10 : block 17839 10=true := by decide +kernel

private theorem val_17839_11 : block 17839 11=true := by decide +kernel

private theorem val_17839_12 : block 17839 12=true := by decide +kernel

private theorem val_17839_13 : block 17839 13=true := by decide +kernel

private theorem val_17839 (j : ℕ) (jp : 0<j) (jl : j<14) : block 17839 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact val_17839_1
  · exact val_17839_2
  · exact val_17839_3
  · exact val_17839_4
  · exact val_17839_5
  · exact val_17839_6
  · exact val_17839_7
  · exact val_17839_8
  · exact val_17839_9
  · exact val_17839_10
  · exact val_17839_11
  · exact val_17839_12
  · exact val_17839_13

private theorem val_18121_1 : block 18121 1=true := by decide +kernel

private theorem val_18121_2 : block 18121 2=true := by decide +kernel

private theorem val_18121_3 : block 18121 3=true := by decide +kernel

private theorem val_18121_4 : block 18121 4=true := by decide +kernel

private theorem val_18121_5 : block 18121 5=true := by decide +kernel

private theorem val_18121_6 : block 18121 6=true := by decide +kernel

private theorem val_18121_7 : block 18121 7=true := by decide +kernel

private theorem val_18121_8 : block 18121 8=true := by decide +kernel

private theorem val_18121 (j : ℕ) (jp : 0<j) (jl : j<9) : block 18121 j=true := by
  have cases : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact val_18121_1
  · exact val_18121_2
  · exact val_18121_3
  · exact val_18121_4
  · exact val_18121_5
  · exact val_18121_6
  · exact val_18121_7
  · exact val_18121_8
theorem debt_bound (w j b c d : ℕ) (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ))
    (jp : 0<j) (bp : 0<b)
    (low : 167772161^j<(3967^c*w^d)*2^b) (high : (3967^c*w^d)*2^b<2*167772161^j)
    (valid : ∃ A∈boxes, allowed (167772161^j) ((3967^c*w^d)*2^b) b c A=true) :
    debtFloor w≤j := by
  by_contra! small
  have ws' := ws
  simp only [Finset.mem_insert,Finset.mem_singleton] at ws'
  have blk : block w j=true := by
    rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact val_15391 j jp (by simpa [debtFloor] using small)
    · exact val_15619 j jp (by simpa [debtFloor] using small)
    · exact val_16651 j jp (by simpa [debtFloor] using small)
    · exact val_17029 j jp (by simpa [debtFloor] using small)
    · exact val_17839 j jp (by simpa [debtFloor] using small)
    · exact val_18121 j jp (by simpa [debtFloor] using small)

  have jl : j≤13 := by rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [debtFloor] at small <;> omega
  have wlow : 15391≤w := by rcases ws' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have wp : 0<w := by omega
  have power : 0<3967^c*w^d := by positivity
  have xh := Nat.pow_le_pow_right (by decide : 0<167772161) jl
  have cd : 3967^c*w^d < 2*167772161^13 := by
    have le := Nat.le_mul_of_pos_right (3967^c*w^d) (by positivity : 0<2^b)
    clear * - le high xh
    omega
  have cl : c<32 := by
    by_contra! h
    have l := Nat.pow_le_pow_right (by decide : 0<3967) h
    have u := Nat.le_mul_of_pos_right (3967^c) (by positivity : 0<w^d)
    have t : 2*167772161^13≤3967^32 := by decide +kernel
    clear * - l u cd t
    omega
  have dl : d<32 := by
    by_contra! h
    have l := Nat.pow_le_pow_right (by decide : 0<15391) h
    have mid := Nat.pow_le_pow_left wlow d
    have u := Nat.le_mul_of_pos_left (w^d) (by positivity : 0<3967^c)
    have t : 2*167772161^13≤15391^32 := by decide +kernel
    clear * - l mid u cd t
    omega
  have idx := index_eq bp power low high
  have bounded : 3967^c*w^d<167772161^j := by
    have t := Nat.pow_le_pow_right (by decide : 0<2) bp
    have t' := Nat.mul_le_mul_left (3967^c*w^d) t
    clear * - t' high
    omega
  have xne : 167772161^j ≠ 0 := by positivity
  have rowok := (List.all_eq_true.mp blk) c (List.mem_range.mpr cl)
  have ok := (List.all_eq_true.mp rowok) d (List.mem_range.mpr dl)
  change good (167772161^j) (3967^c*w^d) c = true at ok
  simp only [good,if_neg (not_or.mpr ⟨xne,not_le_of_gt bounded⟩),←idx,Bool.not_eq_true'] at ok
  obtain ⟨A,hm,va⟩ := valid
  have yes := List.any_eq_true.mpr ⟨A,hm,va⟩
  rw [ok] at yes
  contradiction

end Seed23CutNumerics
#print axioms Seed23CutNumerics.debt_bound
