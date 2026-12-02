import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock8 : List ℕ := [31121,31151,31159,31219,31259,31271,31391,31489,31531,31769,31799,31891,31981,31991,32099,32119,32159,32191,32299,32321,32341,32369,32411,32441,32491,32561,32779,32789,32831,32839,32909,32969,32971,33049,33091,33199,33211,33331,33409,33461,33469,33479,33529,33569,33629,33749,33791,33809,33829,33851,33911,34031,34141,34171,34231,34259,34361,34421,34439,34499,34501,34589,34591,34651,34721,34729,34781,35059,35081,35089,35159,35279,35449,35461,35491,35509,35591,35671,35731,35851,35879,35951,36011,36061,36229,36251,36269,36299,36341,36451,36469,36479,36529,36571,36599,36781]
private def part0 : List ℕ := [31121,31151,31159,31219,31259,31271,31391,31489,31531,31769,31799,31891]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [31981,31991,32099,32119,32159,32191,32299,32321,32341,32369,32411,32441]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [32491,32561,32779,32789,32831,32839,32909,32969,32971,33049,33091,33199]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [33211,33331,33409,33461,33469,33479,33529,33569,33629,33749,33791,33809]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [33829,33851,33911,34031,34141,34171,34231,34259,34361,34421,34439,34499]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [34501,34589,34591,34651,34721,34729,34781,35059,35081,35089,35159,35279]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [35449,35461,35491,35509,35591,35671,35731,35851,35879,35951,36011,36061]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [36229,36251,36269,36299,36341,36451,36469,36479,36529,36571,36599,36781]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block8_ok : slotBlock8.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
