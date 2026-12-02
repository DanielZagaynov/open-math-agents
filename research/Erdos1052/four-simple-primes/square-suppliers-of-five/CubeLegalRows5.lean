import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group5 : List ℕ := [30671,30689,30941,31069,31121,31151,31219,31259,31271,31391,31991,32119,32159,32299,32341,32369,32411,32441,32561,32779,33091,33331,33409,33469,33479,33529,33569,33581,33629,34171,34231,34499,34589,34781,35059,35089,35449,35461,35491,35731,35879,36011,36229,36251,36269,36451,36599,36791,36809,36901,37199,37309,37321,37339,37361,37561,37571,37649,37811,37831,37951,38011,38039,38671,38749,39041,39251,39439,39451,39461,39679,39761,39769,39779,39791,39839,39929,40151,40189,40289]
private def part0 : List ℕ := [30671,30689,30941,31069,31121,31151,31219,31259,31271,31391]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [31991,32119,32159,32299,32341,32369,32411,32441,32561,32779]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [33091,33331,33409,33469,33479,33529,33569,33581,33629,34171]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [34231,34499,34589,34781,35059,35089,35449,35461,35491,35731]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [35879,36011,36229,36251,36269,36451,36599,36791,36809,36901]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [37199,37309,37321,37339,37361,37561,37571,37649,37811,37831]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [37951,38011,38039,38671,38749,39041,39251,39439,39451,39461]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [39679,39761,39769,39779,39791,39839,39929,40151,40189,40289]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group5_ok : group5.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
