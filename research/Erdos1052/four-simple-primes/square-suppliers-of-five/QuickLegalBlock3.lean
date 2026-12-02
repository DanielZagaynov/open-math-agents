import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock3 : List ℕ := [6389,6451,6481,6547,6551,6569,6689,6691,6701,6709,6719,6761,6763,6779,6949,6959,6961,6991,7019,7057,7079,7121,7177,7207,7219,7229,7309,7331,7333,7351,7369,7459,7477,7529,7549,7561,7591,7603,7621,7669,7699,7723,7841,7879,7901,7919,7949,7963,8011,8017,8101,8171,8179,8191,8209,8291,8353,8461,8521,8539,8581,8599,8609,8641,8669,8699,8731,8737,8803,8821,8849,8887,8929,8951,8999,9011,9029,9059,9067,9091,9157,9161,9221,9277,9281,9283,9311,9349,9371,9421,9431,9433,9439,9461,9491,9601]
private def part0 : List ℕ := [6389,6451,6481,6547,6551,6569,6689,6691,6701,6709,6719,6761]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [6763,6779,6949,6959,6961,6991,7019,7057,7079,7121,7177,7207]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [7219,7229,7309,7331,7333,7351,7369,7459,7477,7529,7549,7561]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [7591,7603,7621,7669,7699,7723,7841,7879,7901,7919,7949,7963]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [8011,8017,8101,8171,8179,8191,8209,8291,8353,8461,8521,8539]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [8581,8599,8609,8641,8669,8699,8731,8737,8803,8821,8849,8887]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [8929,8951,8999,9011,9029,9059,9067,9091,9157,9161,9221,9277]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [9281,9283,9311,9349,9371,9421,9431,9433,9439,9461,9491,9601]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block3_ok : slotBlock3.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
