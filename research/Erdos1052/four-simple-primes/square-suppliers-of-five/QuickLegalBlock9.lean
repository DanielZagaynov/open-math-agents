import QuickLegalCommon

/-! Exact admissibility checks for one block of prime powers. -/
namespace Erdos1052Data197
def slotBlock9 : List ℕ := [36791,36809,36901,36979,37039,37049,37181,37199,37309,37321,37339,37361,37379,37441,37489,37501,37561,37571,37619,37649,37811,37831,37889,37951,38011,38039,38561,38569,38671,38749,38791,38971,39019,39041,39079,39181,39251,39301,39409,39419,39439,39451,39461,39511,39521,39679,39719,39761,39769,39779,39791,39839,39869,39929,39971,40031,40039,40099,40151,40189,40289,40361,40471,40499,40609,40639,40759,40819,40879,40939,40949,41039,41051,41161,41299,41341,41351,41399,41521,41611,41641,41659,41681,41729,41911,41941,41999,42071,42101,42131,42139,42181,42221,42239,42379,42509]
private def part0 : List ℕ := [36791,36809,36901,36979,37039,37049,37181,37199,37309,37321,37339,37361]
private theorem checked0 : part0.all admissibleTest=true := by decide +kernel
private def part1 : List ℕ := [37379,37441,37489,37501,37561,37571,37619,37649,37811,37831,37889,37951]
private theorem checked1 : part1.all admissibleTest=true := by decide +kernel
private def part2 : List ℕ := [38011,38039,38561,38569,38671,38749,38791,38971,39019,39041,39079,39181]
private theorem checked2 : part2.all admissibleTest=true := by decide +kernel
private def part3 : List ℕ := [39251,39301,39409,39419,39439,39451,39461,39511,39521,39679,39719,39761]
private theorem checked3 : part3.all admissibleTest=true := by decide +kernel
private def part4 : List ℕ := [39769,39779,39791,39839,39869,39929,39971,40031,40039,40099,40151,40189]
private theorem checked4 : part4.all admissibleTest=true := by decide +kernel
private def part5 : List ℕ := [40289,40361,40471,40499,40609,40639,40759,40819,40879,40939,40949,41039]
private theorem checked5 : part5.all admissibleTest=true := by decide +kernel
private def part6 : List ℕ := [41051,41161,41299,41341,41351,41399,41521,41611,41641,41659,41681,41729]
private theorem checked6 : part6.all admissibleTest=true := by decide +kernel
private def part7 : List ℕ := [41911,41941,41999,42071,42101,42131,42139,42181,42221,42239,42379,42509]
private theorem checked7 : part7.all admissibleTest=true := by decide +kernel
theorem block9_ok : slotBlock9.all admissibleTest=true := by
  change (part0++part1++part2++part3++part4++part5++part6++part7).all admissibleTest=true
  simp only [List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,Bool.and_true]
end Erdos1052Data197
