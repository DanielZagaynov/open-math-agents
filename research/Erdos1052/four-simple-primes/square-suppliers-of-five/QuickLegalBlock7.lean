import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock7 : List ℕ := [24919,25171,25301,25309,25321,25339,25411,25439,25609,25759,25799,25801,25819,25841,25931,25939,26111,26119,26249,26261,26309,26371,26399,26449,26459,26561,26641,26669,26711,26729,26839,26881,26891,26951,27059,27179,27241,27281,27329,27361,27431,27479,27689,27749,27779,27791,27901,27941,27961,28001,28069,28099,28151,28219,28279,28351,28411,28559,28571,28649,28759,28771,28789,28879,28921,28961,28979,29101,29179,29201,29221,29269,29339,29429,29569,29611,29641,29669,29761,29851,29959,30071,30161,30271,30341,30391,30431,30671,30689,30851,30859,30869,30941,30949,31069,31081]
private def part0 : List ℕ := [24919,25171,25301,25309,25321,25339,25411,25439,25609,25759,25799,25801]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [25819,25841,25931,25939,26111,26119,26249,26261,26309,26371,26399,26449]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [26459,26561,26641,26669,26711,26729,26839,26881,26891,26951,27059,27179]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [27241,27281,27329,27361,27431,27479,27689,27749,27779,27791,27901,27941]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [27961,28001,28069,28099,28151,28219,28279,28351,28411,28559,28571,28649]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [28759,28771,28789,28879,28921,28961,28979,29101,29179,29201,29221,29269]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [29339,29429,29569,29611,29641,29669,29761,29851,29959,30071,30161,30271]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [30341,30391,30431,30671,30689,30851,30859,30869,30941,30949,31069,31081]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block7_ok : slotBlock7.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
