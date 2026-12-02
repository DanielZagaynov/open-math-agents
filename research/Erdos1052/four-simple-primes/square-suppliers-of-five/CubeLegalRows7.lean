import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group7 : List ℕ := [49279,49429,49871,49919,50111,50131,50221,50261,50359,50599,50741,50971,51031,51061,51151,51229,51239,51341,51361,51419,51461,51659,51769,51991,52201,52249,52361,52571,52631,52981,53089,53101,53309,53411,53419,53479,53569,53681,53719,53791,53891,53959,54121,54151,54331,54401,54419,54521,54539,54581,54949,55009,55259,55399,55439,55441,55469,55621,55691,55799,55829,55889,55901,56131,56179,56209,56299,56369,56431,56489,56671,56999,57131,57329,57529,57571,57719,57839,57899,58061]
private def part0 : List ℕ := [49279,49429,49871,49919,50111,50131,50221,50261,50359,50599]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [50741,50971,51031,51061,51151,51229,51239,51341,51361,51419]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [51461,51659,51769,51991,52201,52249,52361,52571,52631,52981]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [53089,53101,53309,53411,53419,53479,53569,53681,53719,53791]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [53891,53959,54121,54151,54331,54401,54419,54521,54539,54581]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [54949,55009,55259,55399,55439,55441,55469,55621,55691,55799]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [55829,55889,55901,56131,56179,56209,56299,56369,56431,56489]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [56671,56999,57131,57329,57529,57571,57719,57839,57899,58061]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group7_ok : group7.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
