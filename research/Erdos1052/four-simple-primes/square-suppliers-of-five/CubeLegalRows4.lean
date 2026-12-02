import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group4 : List ℕ := [21139,21149,21491,21649,21661,21701,21739,21799,21821,21839,21859,22051,22109,22129,22229,22349,22409,22541,23029,23131,23279,23321,23549,23689,23789,23801,23911,24179,24181,24229,24281,24481,24509,24611,24659,24821,24919,25171,25321,25339,25411,25609,25931,26111,26119,26249,26371,26399,26449,26641,26729,26951,27179,27241,27361,27479,27779,27941,28001,28069,28151,28279,28559,28979,29101,29179,29201,29221,29269,29429,29569,29611,29641,29851,29959,30071,30161,30341,30391,30431]
private def part0 : List ℕ := [21139,21149,21491,21649,21661,21701,21739,21799,21821,21839]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [21859,22051,22109,22129,22229,22349,22409,22541,23029,23131]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [23279,23321,23549,23689,23789,23801,23911,24179,24181,24229]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [24281,24481,24509,24611,24659,24821,24919,25171,25321,25339]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [25411,25609,25931,26111,26119,26249,26371,26399,26449,26641]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [26729,26951,27179,27241,27361,27479,27779,27941,28001,28069]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [28151,28279,28559,28979,29101,29179,29201,29221,29269,29429]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [29569,29611,29641,29851,29959,30071,30161,30341,30391,30431]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group4_ok : group4.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
