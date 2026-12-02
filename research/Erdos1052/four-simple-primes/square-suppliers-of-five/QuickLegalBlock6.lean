import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock6 : List ℕ := [19861,19891,19949,19979,19991,20011,20029,20071,20089,20101,20149,20161,20261,20269,20369,20551,20719,20759,20771,21001,21011,21031,21059,21101,21121,21139,21149,21379,21491,21569,21649,21661,21701,21739,21799,21821,21839,21841,21851,21859,21881,22051,22109,22129,22189,22229,22291,22349,22409,22531,22541,22549,22621,22669,22691,22699,22741,22861,23011,23029,23039,23099,23131,23201,23209,23269,23279,23311,23321,23371,23399,23549,23599,23609,23669,23689,23719,23789,23801,23911,23981,24049,24179,24181,24229,24251,24281,24391,24439,24481,24509,24611,24659,24671,24781,24821]
private def part0 : List ℕ := [19861,19891,19949,19979,19991,20011,20029,20071,20089,20101,20149,20161]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [20261,20269,20369,20551,20719,20759,20771,21001,21011,21031,21059,21101]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [21121,21139,21149,21379,21491,21569,21649,21661,21701,21739,21799,21821]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [21839,21841,21851,21859,21881,22051,22109,22129,22189,22229,22291,22349]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [22409,22531,22541,22549,22621,22669,22691,22699,22741,22861,23011,23029]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [23039,23099,23131,23201,23209,23269,23279,23311,23321,23371,23399,23549]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [23599,23609,23669,23689,23719,23789,23801,23911,23981,24049,24179,24181]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [24229,24251,24281,24391,24439,24481,24509,24611,24659,24671,24781,24821]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block6_ok : slotBlock6.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
