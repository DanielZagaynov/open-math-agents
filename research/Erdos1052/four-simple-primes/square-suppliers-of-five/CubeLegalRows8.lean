import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group8 : List ℕ := [58129,58151,58211,58229,58439,58549,58601,59009,59021,59159,59219,59281,59359,59419,59539,59629,59659,59669,59791,59971,60041,60509,60521,60589,60631,60649,60779,60821,60889,61099,61409,61519,61559,61681,61819,61879,61981,62129,62191,62311,62351,62731,62819,62869,62969,63079,63131,63281,63311,63541,63559,63671,63691,11,19,59,61,71,79,89,101,131,139,149]
private def part0 : List ℕ := [58129,58151,58211,58229,58439,58549,58601,59009,59021,59159]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [59219,59281,59359,59419,59539,59629,59659,59669,59791,59971]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [60041,60509,60521,60589,60631,60649,60779,60821,60889,61099]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [61409,61519,61559,61681,61819,61879,61981,62129,62191,62311]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [62351,62731,62819,62869,62969,63079,63131,63281,63311,63541]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [63559,63671,63691,11,19,59,61,71,79,89]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [101,131,139,149]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
theorem group8_ok : group8.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,Bool.and_true]

end Erdos1052CubeData
