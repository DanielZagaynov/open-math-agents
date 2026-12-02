import CubeLegalCommon

/-! Admissibility checks for a block of allowed powers. -/
set_option maxRecDepth 120000
set_option maxHeartbeats 4000000

namespace Erdos1052CubeData
def group0 : List ℕ := [17,37,43,53,67,109,137,151,163,167,179,181,191,193,233,239,241,251,269,277,331,373,383,401,409,419,433,439,449,461,479,487,491,509,521,569,599,601,641,659,661,691,701,709,761,769,809,821,881,919,1109,1201,1229,1231,1289,1291,1301,1319,1361,1381,1423,1429,1511,1601,1619,1621,1747,1801,1861,1951,2011,2029,2081,2083,2089,2131,2141,2221,2251,2293]
private def part0 : List ℕ := [17,37,43,53,67,109,137,151,163,167]
private theorem ok0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [179,181,191,193,233,239,241,251,269,277]
private theorem ok1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [331,373,383,401,409,419,433,439,449,461]
private theorem ok2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [479,487,491,509,521,569,599,601,641,659]
private theorem ok3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [661,691,701,709,761,769,809,821,881,919]
private theorem ok4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [1109,1201,1229,1231,1289,1291,1301,1319,1361,1381]
private theorem ok5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [1423,1429,1511,1601,1619,1621,1747,1801,1861,1951]
private theorem ok6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [2011,2029,2081,2083,2089,2131,2141,2221,2251,2293]
private theorem ok7 : part7.all admissibleTest=true := by decide +kernel
theorem group0_ok : group0.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,Bool.and_true]

end Erdos1052CubeData
