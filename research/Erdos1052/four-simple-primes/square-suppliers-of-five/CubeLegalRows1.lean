import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group1 : List ℕ := [2311,2339,2399,2411,2551,2683,2741,2767,2861,2879,2939,2971,3041,3061,3121,3169,3209,3251,3259,3271,3299,3319,3343,3361,3371,3449,3469,3607,3659,3719,3761,3769,3779,3821,3889,3907,3911,3929,4001,4091,4229,4261,4271,4339,4409,4591,4679,4751,4861,4951,5011,5051,5059,5099,5119,5171,5189,5419,5449,5479,5501,5519,5521,5581,5641,5749,5801,5861,5869,5981,6151,6211,6269,6311,6451,6481,6551,6569,6691,6709]
private def part0 : List ℕ := [2311,2339,2399,2411,2551,2683,2741,2767,2861,2879]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [2939,2971,3041,3061,3121,3169,3209,3251,3259,3271]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [3299,3319,3343,3361,3371,3449,3469,3607,3659,3719]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [3761,3769,3779,3821,3889,3907,3911,3929,4001,4091]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [4229,4261,4271,4339,4409,4591,4679,4751,4861,4951]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [5011,5051,5059,5099,5119,5171,5189,5419,5449,5479]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [5501,5519,5521,5581,5641,5749,5801,5861,5869,5981]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [6151,6211,6269,6311,6451,6481,6551,6569,6691,6709]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group1_ok : group1.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
