import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock1 : List ℕ := [877,881,887,911,919,929,937,947,967,971,977,1021,1033,1049,1069,1087,1093,1109,1129,1181,1201,1229,1231,1249,1289,1291,1301,1303,1319,1327,1361,1381,1423,1429,1471,1481,1489,1511,1571,1579,1597,1609,1619,1621,1747,1759,1801,1861,1871,1873,1889,1951,2011,2029,2069,2081,2083,2089,2099,2131,2137,2141,2143,2221,2251,2293,2311,2339,2347,2399,2411,2437,2473,2503,2521,2551,2683,2689,2741,2749,2767,2791,2851,2861,2879,2939,2971,3041,3061,3121,3169,3181,3187,3209,3251,3259]
private def part0 : List ℕ := [877,881,887,911,919,929,937,947,967,971,977,1021]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [1033,1049,1069,1087,1093,1109,1129,1181,1201,1229,1231,1249]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [1289,1291,1301,1303,1319,1327,1361,1381,1423,1429,1471,1481]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [1489,1511,1571,1579,1597,1609,1619,1621,1747,1759,1801,1861]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [1871,1873,1889,1951,2011,2029,2069,2081,2083,2089,2099,2131]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [2137,2141,2143,2221,2251,2293,2311,2339,2347,2399,2411,2437]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [2473,2503,2521,2551,2683,2689,2741,2749,2767,2791,2851,2861]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [2879,2939,2971,3041,3061,3121,3169,3181,3187,3209,3251,3259]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block1_ok : slotBlock1.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
