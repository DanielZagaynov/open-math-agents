import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock4 : List ℕ := [9613,9649,9679,9749,9769,9781,9811,9839,9871,9907,9929,9931,9941,9949,10009,10039,10061,10091,10111,10141,10159,10169,10181,10211,10259,10289,10331,10391,10429,10459,10651,10709,10729,10781,10789,10799,10831,10859,10861,10909,10939,11059,11069,11131,11161,11369,11411,11489,11579,11701,11789,11909,12049,12149,12211,12269,12289,12379,12391,12401,12451,12491,12601,12611,12619,12659,12671,12689,12721,12739,12791,12799,12821,12889,12899,12919,12941,12959,13001,13049,13121,13171,13259,13309,13451,13591,13669,13679,13709,13721,13751,13781,13829,13859,13901,14029]
private def part0 : List ℕ := [9613,9649,9679,9749,9769,9781,9811,9839,9871,9907,9929,9931]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [9941,9949,10009,10039,10061,10091,10111,10141,10159,10169,10181,10211]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [10259,10289,10331,10391,10429,10459,10651,10709,10729,10781,10789,10799]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [10831,10859,10861,10909,10939,11059,11069,11131,11161,11369,11411,11489]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [11579,11701,11789,11909,12049,12149,12211,12269,12289,12379,12391,12401]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [12451,12491,12601,12611,12619,12659,12671,12689,12721,12739,12791,12799]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [12821,12889,12899,12919,12941,12959,13001,13049,13121,13171,13259,13309]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [13451,13591,13669,13679,13709,13721,13751,13781,13829,13859,13901,14029]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block4_ok : slotBlock4.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
