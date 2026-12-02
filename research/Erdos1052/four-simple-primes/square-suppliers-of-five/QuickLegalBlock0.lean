import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock0 : List ℕ := [17,37,43,47,53,67,73,83,97,109,113,127,137,151,157,163,167,173,191,193,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,311,313,317,331,337,349,353,359,373,383,389,397,401,409,419,421,431,433,439,449,457,461,467,479,487,491,499,509,521,541,547,563,569,577,587,593,599,601,641,647,653,659,661,677,683,691,701,709,719,727,733,743,761,769,773,787,797,809,823,853]
private def part0 : List ℕ := [17,37,43,47,53,67,73,83,97,109,113,127]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [137,151,157,163,167,173,191,193,211,223,227,229]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [233,239,241,251,257,263,269,271,277,281,283,293]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [311,313,317,331,337,349,353,359,373,383,389,397]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [401,409,419,421,431,433,439,449,457,461,467,479]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [487,491,499,509,521,541,547,563,569,577,587,593]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [599,601,641,647,653,659,661,677,683,691,701,709]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [719,727,733,743,761,769,773,787,797,809,823,853]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block0_ok : slotBlock0.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
