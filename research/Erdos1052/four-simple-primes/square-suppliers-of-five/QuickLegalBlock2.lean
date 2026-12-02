import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock2 : List ℕ := [3271,3299,3313,3319,3331,3343,3361,3371,3449,3469,3559,3581,3607,3631,3659,3697,3719,3761,3769,3779,3821,3823,3881,3889,3907,3911,3929,4001,4091,4111,4153,4211,4229,4243,4261,4271,4327,4339,4363,4409,4447,4481,4549,4591,4657,4663,4679,4751,4831,4861,4951,4969,4993,5011,5023,5051,5059,5077,5081,5099,5107,5119,5167,5171,5189,5209,5233,5381,5413,5419,5443,5449,5479,5501,5519,5521,5581,5623,5641,5653,5659,5749,5801,5861,5869,5881,5923,5939,5981,6073,6121,6151,6211,6269,6311,6379]
private def part0 : List ℕ := [3271,3299,3313,3319,3331,3343,3361,3371,3449,3469,3559,3581]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [3607,3631,3659,3697,3719,3761,3769,3779,3821,3823,3881,3889]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [3907,3911,3929,4001,4091,4111,4153,4211,4229,4243,4261,4271]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [4327,4339,4363,4409,4447,4481,4549,4591,4657,4663,4679,4751]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [4831,4861,4951,4969,4993,5011,5023,5051,5059,5077,5081,5099]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [5107,5119,5167,5171,5189,5209,5233,5381,5413,5419,5443,5449]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [5479,5501,5519,5521,5581,5623,5641,5653,5659,5749,5801,5861]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [5869,5881,5923,5939,5981,6073,6121,6151,6211,6269,6311,6379]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block2_ok : slotBlock2.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
