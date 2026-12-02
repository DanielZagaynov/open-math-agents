import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group2 : List ℕ := [6959,6961,7219,7309,7331,7369,7529,7591,7621,7699,7919,7949,8101,8171,8179,8191,8209,8291,8539,8581,8599,8669,8699,8849,8929,8999,9011,9029,9059,9161,9281,9311,9421,9431,9439,9461,9491,9649,9679,9749,9769,9811,9871,9931,9941,9949,10009,10091,10141,10159,10169,10181,10211,10259,10391,10429,10651,10709,10781,10909,11069,11131,11161,11489,11579,11701,11789,12049,12149,12211,12269,12289,12391,12401,12611,12619,12689,12721,12739,12799]
private def part0 : List ℕ := [6959,6961,7219,7309,7331,7369,7529,7591,7621,7699]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [7919,7949,8101,8171,8179,8191,8209,8291,8539,8581]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [8599,8669,8699,8849,8929,8999,9011,9029,9059,9161]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [9281,9311,9421,9431,9439,9461,9491,9649,9679,9749]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [9769,9811,9871,9931,9941,9949,10009,10091,10141,10159]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [10169,10181,10211,10259,10391,10429,10651,10709,10781,10909]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [11069,11131,11161,11489,11579,11701,11789,12049,12149,12211]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [12269,12289,12391,12401,12611,12619,12689,12721,12739,12799]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group2_ok : group2.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
