import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group6 : List ℕ := [40361,40499,40639,40759,40879,41039,41299,41351,41521,41611,41729,41911,41999,42101,42131,42139,42221,42239,42379,42509,42649,42689,42719,42859,43151,43319,43391,43481,44021,44029,44089,44189,44371,44381,44519,44531,44579,44641,44729,45191,45319,45541,45631,45691,45979,46199,46219,46271,46349,46471,46589,46619,46679,46681,46811,47041,47059,47129,47149,47189,47309,47441,47569,47581,47591,47599,47699,48049,48119,48179,48371,48539,48571,48649,48661,48799,48809,48871,48889,49019]
private def part0 : List ℕ := [40361,40499,40639,40759,40879,41039,41299,41351,41521,41611]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [41729,41911,41999,42101,42131,42139,42221,42239,42379,42509]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [42649,42689,42719,42859,43151,43319,43391,43481,44021,44029]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [44089,44189,44371,44381,44519,44531,44579,44641,44729,45191]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [45319,45541,45631,45691,45979,46199,46219,46271,46349,46471]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [46589,46619,46679,46681,46811,47041,47059,47129,47149,47189]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [47309,47441,47569,47581,47591,47599,47699,48049,48119,48179]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [48371,48539,48571,48649,48661,48799,48809,48871,48889,49019]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group6_ok : group6.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
