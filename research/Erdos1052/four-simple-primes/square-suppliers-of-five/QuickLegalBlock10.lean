import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock10 : List ℕ := [42649,42689,42719,42751,42859,42929,42989,43151,43159,43189,43201,43261,43271,43319,43331,43391,43481,43499,43609,43669,43801,44021,44029,44089,44111,44119,44189,44281,44371,44381,44501,44519,44531,44579,44641,44729,44789,11,19,59,61,71,79,89,101,131,139,149,179,181,199]
private def part0 : List ℕ := [42649,42689,42719,42751,42859,42929,42989,43151,43159,43189,43201,43261]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [43271,43319,43331,43391,43481,43499,43609,43669,43801,44021,44029,44089]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [44111,44119,44189,44281,44371,44381,44501,44519,44531,44579,44641,44729]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [44789,11,19,59,61,71,79,89,101,131,139,149]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [179,181,199]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
theorem block10_ok : slotBlock10.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,Bool.and_true]
end Erdos1052Data197
