import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock5 : List ℕ := [14281,14341,14369,14431,14449,14479,14549,14561,14621,14629,14639,14879,14939,14969,15131,15139,15161,15199,15259,15349,15359,15391,15401,15541,15551,15559,15601,15649,15661,15671,15731,15749,15971,16001,16061,16069,16231,16249,16301,16421,16481,16561,16631,16741,16759,16811,16829,16831,16901,16979,17021,17029,17341,17401,17489,17539,17569,17579,17599,17729,17749,17761,17791,17839,17891,18041,18061,18089,18119,18131,18149,18211,18289,18341,18371,18521,18541,18661,18671,18679,18691,18701,18839,18869,18899,19121,19139,19231,19259,19301,19381,19421,19489,19571,19699,19801]
private def part0 : List ℕ := [14281,14341,14369,14431,14449,14479,14549,14561,14621,14629,14639,14879]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [14939,14969,15131,15139,15161,15199,15259,15349,15359,15391,15401,15541]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [15551,15559,15601,15649,15661,15671,15731,15749,15971,16001,16061,16069]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [16231,16249,16301,16421,16481,16561,16631,16741,16759,16811,16829,16831]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [16901,16979,17021,17029,17341,17401,17489,17539,17569,17579,17599,17729]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [17749,17761,17791,17839,17891,18041,18061,18089,18119,18131,18149,18211]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [18289,18341,18371,18521,18541,18661,18671,18679,18691,18701,18839,18869]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [18899,19121,19139,19231,19259,19301,19381,19421,19489,19571,19699,19801]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block5_ok : slotBlock5.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
