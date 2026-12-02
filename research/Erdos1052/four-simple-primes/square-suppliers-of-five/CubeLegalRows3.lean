import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group3 : List ℕ := [12821,12841,12919,13001,13049,13309,13591,13709,13721,13781,13829,13901,14029,14341,14369,14449,14549,14621,14629,14969,15131,15139,15161,15199,15349,15359,15391,15541,15601,15671,15731,15749,15971,16069,16231,16249,16481,16631,16829,16901,17029,17539,17569,17579,17729,17791,18061,18089,18119,18131,18211,18289,18371,18521,18541,18671,18679,18691,18839,18869,18899,19301,19381,19489,19801,19861,19891,19949,19991,20011,20071,20089,20161,20261,20369,20771,21001,21031,21059,21121]
private def part0 : List ℕ := [12821,12841,12919,13001,13049,13309,13591,13709,13721,13781]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [13829,13901,14029,14341,14369,14449,14549,14621,14629,14969]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [15131,15139,15161,15199,15349,15359,15391,15541,15601,15671]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [15731,15749,15971,16069,16231,16249,16481,16631,16829,16901]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [17029,17539,17569,17579,17729,17791,18061,18089,18119,18131]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [18211,18289,18371,18521,18541,18671,18679,18691,18839,18869]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [18899,19301,19381,19489,19801,19861,19891,19949,19991,20011]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [20071,20089,20161,20261,20369,20771,21001,21031,21059,21121]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group3_ok : group3.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
