import WCutNumerics

/-! Integer reflection for the simultaneous Euler windows at 167772161 and w.
The sixteen mask indices agree with the order of Seed23CutNumerics.boxes. -/
namespace Seed23JointNumerics
open Seed23CutNumerics

def jointFloor : ℕ → ℕ
  | 15391 => 31
  | 15619 => 30
  | 16651 => 35
  | 17029 => 32
  | 17839 => 35
  | 18121 => 40
  | _ => 0

def box (i : ℕ) : Box := (boxes[i]?).getD ⟨0,0,0,0,0,0⟩

abbrev Z : ℕ := 167772161

/-- The integer form of the joint strict upper bound. -/
def compatible (xz xw : ℕ) (a b : ℕ × ℕ) : Bool :=
  decide ((a.1 &&& b.1) = 0 ∧
    a.2*b.2*17447050509549568*(box a.1).lowerDen*(box b.1).lowerDen <
      xz*xw*17448605820327127*(box a.1).lowerNum*(box b.1).lowerNum)

private def atBase (x p c : ℕ) : List (ℕ × ℕ) :=
  if x ≤ p then [] else
  let b := (x/p).log2+1
  let v := p*2^b
  ((List.range 16).filter fun i => allowed x v b c (box i)).map fun i => (i,v)

private def level (x q : ℕ) : List (ℕ × ℕ) :=
  (List.range 46).flatMap fun c =>
    (List.range 40).flatMap fun d => atBase x (3967^c*q^d) c

private theorem index_eq {x p b : ℕ} (bp : 0<b) (pp : 0<p) (low : x<p*2^b)
    (high : p*2^b<2*x) : b=(x/p).log2+1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero bp.ne'
  have small : p*2^k<x := by
    rw [pow_succ,mul_comm 2 x,←mul_assoc] at high
    exact (Nat.mul_lt_mul_right (by decide : 0<2)).mp high
  have big : 2^k≤x/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa only [mul_comm] using small.le)
  have sm : x/p<2^(k+1) := (Nat.div_lt_iff_lt_mul pp).mpr (by simpa only [mul_comm] using low)
  have nz : x/p≠0 := (lt_of_lt_of_le (by positivity : 0<2^k) big).ne'
  rw [(Nat.log2_eq_iff nz).mpr ⟨big,sm⟩]

private theorem mem_level {x q b c d i : ℕ} (ql : 15391≤q) (xl : x≤Z^20)
    (bp : 0<b) (low : x<(3967^c*q^d)*2^b) (high : (3967^c*q^d)*2^b<2*x)
    (il : i<16) (valid : allowed x ((3967^c*q^d)*2^b) b c (box i)=true) :
    (i,(3967^c*q^d)*2^b) ∈ level x q := by
  have qp : 0<q := by omega
  have pp : 0<3967^c*q^d := by positivity
  have base : 3967^c*q^d<x := by
    have t := Nat.mul_le_mul_left (3967^c*q^d) (Nat.pow_le_pow_right (by decide : 0<2) bp)
    clear * - t high
    omega
  have cl : c<46 := by
    by_contra! hc
    have l := Nat.pow_le_pow_right (by decide : 0<3967) hc
    have u := Nat.le_mul_of_pos_right (3967^c) (by positivity : 0<q^d)
    have cap : Z^20≤3967^46 := by decide +kernel
    clear * - l u base xl cap
    omega
  have dl : d<40 := by
    by_contra! hd
    have l := Nat.pow_le_pow_right (by decide : 0<15391) hd
    have mid := Nat.pow_le_pow_left ql d
    have u := Nat.le_mul_of_pos_left (q^d) (by positivity : 0<3967^c)
    have cap : Z^20≤15391^40 := by decide +kernel
    clear * - l mid u base xl cap
    omega
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr cl,List.mem_flatMap.mpr ⟨d,List.mem_range.mpr dl,?_⟩⟩
  rw [atBase,if_neg (not_le_of_gt base),←index_eq bp pp low high]
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr il,valid⟩,rfl⟩

-- Finite level tables. Each level is checked by the kernel against level.

private def zTable : ℕ → ℕ → List (ℕ × ℕ)
  | 15391, 10 => [(14,34227418139991128776279352079111151445533124696869673990673425251643465929758605312)]
  | 15391, 12 => [(3,497493864654272347713426351963019074843360304944406357258626011925618768053345451905576039914405888)]
  | 15391, 13 => [(1,83451560152264210363481837527776490969744525078288470601958709844188306350467282098411937201515729174659072)]
  | 15391, 15 => [(12,4548716323752341925998141740358201367745095339231674324354205027143216998246671651828374430735087539480697126459390373658624), (9,3963006625037277664698332686022488358905610466993265571391913308971313405490354116192016939659332612744046608879742707826688), (10,3963006625037277664698332686022488358905610466993265571391913308971313405490354116192016939659332612744046608879742707826688)]
  | 15619, 14 => [(10,23621865304903851664714028700322058599890140171001278705234321915937652925201179427664546788102846409343951628664832)]
  | 15619, 17 => [(9,111548292488076477252259327919869305138160292480989720193369442488167612719196124065291843341133768302113340494140710803866600104510925832192), (10,111548292488076477252259327919869305138160292480989720193369442488167612719196124065291843341133768302113340494140710803866600104510925832192)]
  | 15619, 18 => [(11,18717050613151870876364819813125696102897678729120412933053873600960004202538555192507552621465839810507023909922707312609913157409624551213087326208)]
  | 15619, 19 => [(7,2136778433373214424211917939126940883759639828033726142535293362653536524746598221054981456673484702172916174453764937429791325036634146258985206870257434624)]
  | 16651, 6 => [(12,43193603680417989527376736688706516673942916169728), (2,22306437020172994027328581659856090199861487468544)]
  | 17029, 6 => [(9,37630198634945903672335508554106473918012275556352), (10,37630198634945903672335508554106473918012275556352)]
  | 17029, 10 => [(7,20290418837992496415748952765316976063178992863275881219651952639912836020287045632)]
  | 17839, 14 => [(12,27111763034886201930430024551808832204381432327494839738217403337466205546299847614764046547325094282122181929336832), (4,16070481778611533873362083377596335633662639303962754044310348005792138969840039217394592177859670509988989062086656)]
  | 17839, 15 => [(5,2696452229792177691940472374312618772703320480701784124253391190727979070514236972922728546448943628059335876287952895082496)]
  | 17839, 16 => [(6,452412231113602610371812436974230625613061175243737470335418821222759917173608015534741542962633498228414189331119441497977578848256), (8,664786272862609360672078806295157135685265599564239577842973437705122293009242262342255081646608090804009977521359369509718464659456), (0,394051676792935693078741702126492109096997142980518928323020762737839461489897253764862398792521362480746436174649685568525485211648), (14,763282715741003854708675943523337010150286946388534467117882502822758370962120315275981023442349728984922418117595362622236621012992), (6,452435386052215682612056701485127207630317682542939779864066925943957033368505988126193237095248144695988430285251403147803084455936)]
  | 17839, 17 => [(9,111543913399122065523900990722152930705989376709632543612239101688669688460028021180073783109124725271445758089623827855917703841798261047296), (1,66117589825826615804858200045921765432666006641733654388695776394561532053592296015324456194393142503274394483577649403933976359808551354368), (15,128070546308131926219664296670982247788762718919803421367166086404895311355762030416402401232010545073481212361500261320999064560234630479872), (7,75913741875558466722185905605791590560638131070126310209190427643263729188618350465244302988560904618167999023170120272153779782498937470976)]
  | 18121, 9 => [(9,177705183321555856244226655496806029996578554951761936405030154562812510208), (10,177705183321555856244226655496806029996578554951761936405030154562812510208)]
  | 18121, 11 => [(6,3403672468202971031513161244246313477755100005365809602648836479895511369782333238092496896)]
  | 18121, 14 => [(12,27111249448837435561404693678306160508846103840963611710274727554262287617767954982799563860996660891107073414135808)]
  | 18121, 15 => [(14,4549644233019256030489927338773365467456432466271858518613488307711553080890773795983775983606846452262858940853949661446144)]
  | 18121, 16 => [(7,452499580975923001807638165372548890510765055221038124743065721666544682026993305141895574371039024349083559079364223624873626304512), (2,394115053634985228509191677231816503570224581797323101901552559053976337667626672222318922940551025463690232091308411796711972798464), (15,763405477426751172605450870887996127765176228510732785763407715706603579847399906594696859035725545905497632180771713670681834029056), (10,664905788492419574209122829212407801332625179160253857984758755386760800540760615849000324421301953268483062469580000933743880568832)]
  | 18121, 17 => [(4,75889182645395877932493555817369450826958597196211308055990948502353066137019447538233673701174571839204392173607243912846078208865770405888)]
  | 18121, 19 => [(1,1860963156470587067680882794695918771741260107704826068451615870839407078158384649239241585528056828368469315279134298494354095113540956342788575577356894208), (8,3139241989485944405603553777590753815199214975440515951217804642244608542118096628599100906681213992383691015193860964220836815464584788066322393267775209472)]
  | 18121, 20 => [(2,312259463416600180641861055294396037181650444796787165556095917205195336937331488870980924934142790619848780669626162483881059039894791185745286722155039996816392192)]
  | _, _ => []

private theorem ck_z_15391_10 : level (Z^10) 15391 = zTable 15391 10 := by decide +kernel
private theorem ck_z_15391_11 : level (Z^11) 15391 = zTable 15391 11 := by decide +kernel
private theorem ck_z_15391_12 : level (Z^12) 15391 = zTable 15391 12 := by decide +kernel
private theorem ck_z_15391_13 : level (Z^13) 15391 = zTable 15391 13 := by decide +kernel
private theorem ck_z_15391_14 : level (Z^14) 15391 = zTable 15391 14 := by decide +kernel
private theorem ck_z_15391_15 : level (Z^15) 15391 = zTable 15391 15 := by decide +kernel
private theorem ck_z_15391_16 : level (Z^16) 15391 = zTable 15391 16 := by decide +kernel
private theorem ck_z_15391_17 : level (Z^17) 15391 = zTable 15391 17 := by decide +kernel
private theorem ck_z_15391_18 : level (Z^18) 15391 = zTable 15391 18 := by decide +kernel

private theorem checked_z_15391 (j : ℕ) (lo : 10≤j) (hi : j≤18) :
    level (Z^j) 15391 = zTable 15391 j := by
  have cases : j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_z_15391_10
  · exact ck_z_15391_11
  · exact ck_z_15391_12
  · exact ck_z_15391_13
  · exact ck_z_15391_14
  · exact ck_z_15391_15
  · exact ck_z_15391_16
  · exact ck_z_15391_17
  · exact ck_z_15391_18

private theorem ck_z_15619_14 : level (Z^14) 15619 = zTable 15619 14 := by decide +kernel
private theorem ck_z_15619_15 : level (Z^15) 15619 = zTable 15619 15 := by decide +kernel
private theorem ck_z_15619_16 : level (Z^16) 15619 = zTable 15619 16 := by decide +kernel
private theorem ck_z_15619_17 : level (Z^17) 15619 = zTable 15619 17 := by decide +kernel
private theorem ck_z_15619_18 : level (Z^18) 15619 = zTable 15619 18 := by decide +kernel
private theorem ck_z_15619_19 : level (Z^19) 15619 = zTable 15619 19 := by decide +kernel

private theorem checked_z_15619 (j : ℕ) (lo : 14≤j) (hi : j≤19) :
    level (Z^j) 15619 = zTable 15619 j := by
  have cases : j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_z_15619_14
  · exact ck_z_15619_15
  · exact ck_z_15619_16
  · exact ck_z_15619_17
  · exact ck_z_15619_18
  · exact ck_z_15619_19

private theorem ck_z_16651_6 : level (Z^6) 16651 = zTable 16651 6 := by decide +kernel
private theorem ck_z_16651_7 : level (Z^7) 16651 = zTable 16651 7 := by decide +kernel
private theorem ck_z_16651_8 : level (Z^8) 16651 = zTable 16651 8 := by decide +kernel
private theorem ck_z_16651_9 : level (Z^9) 16651 = zTable 16651 9 := by decide +kernel
private theorem ck_z_16651_10 : level (Z^10) 16651 = zTable 16651 10 := by decide +kernel
private theorem ck_z_16651_11 : level (Z^11) 16651 = zTable 16651 11 := by decide +kernel

private theorem checked_z_16651 (j : ℕ) (lo : 6≤j) (hi : j≤11) :
    level (Z^j) 16651 = zTable 16651 j := by
  have cases : j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_z_16651_6
  · exact ck_z_16651_7
  · exact ck_z_16651_8
  · exact ck_z_16651_9
  · exact ck_z_16651_10
  · exact ck_z_16651_11

private theorem ck_z_17029_6 : level (Z^6) 17029 = zTable 17029 6 := by decide +kernel
private theorem ck_z_17029_7 : level (Z^7) 17029 = zTable 17029 7 := by decide +kernel
private theorem ck_z_17029_8 : level (Z^8) 17029 = zTable 17029 8 := by decide +kernel
private theorem ck_z_17029_9 : level (Z^9) 17029 = zTable 17029 9 := by decide +kernel
private theorem ck_z_17029_10 : level (Z^10) 17029 = zTable 17029 10 := by decide +kernel

private theorem checked_z_17029 (j : ℕ) (lo : 6≤j) (hi : j≤10) :
    level (Z^j) 17029 = zTable 17029 j := by
  have cases : j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ck_z_17029_6
  · exact ck_z_17029_7
  · exact ck_z_17029_8
  · exact ck_z_17029_9
  · exact ck_z_17029_10

private theorem ck_z_17839_14 : level (Z^14) 17839 = zTable 17839 14 := by decide +kernel
private theorem ck_z_17839_15 : level (Z^15) 17839 = zTable 17839 15 := by decide +kernel
private theorem ck_z_17839_16 : level (Z^16) 17839 = zTable 17839 16 := by decide +kernel
private theorem ck_z_17839_17 : level (Z^17) 17839 = zTable 17839 17 := by decide +kernel

private theorem checked_z_17839 (j : ℕ) (lo : 14≤j) (hi : j≤17) :
    level (Z^j) 17839 = zTable 17839 j := by
  have cases : j=14 ∨ j=15 ∨ j=16 ∨ j=17 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact ck_z_17839_14
  · exact ck_z_17839_15
  · exact ck_z_17839_16
  · exact ck_z_17839_17

private theorem ck_z_18121_9 : level (Z^9) 18121 = zTable 18121 9 := by decide +kernel
private theorem ck_z_18121_10 : level (Z^10) 18121 = zTable 18121 10 := by decide +kernel
private theorem ck_z_18121_11 : level (Z^11) 18121 = zTable 18121 11 := by decide +kernel
private theorem ck_z_18121_12 : level (Z^12) 18121 = zTable 18121 12 := by decide +kernel
private theorem ck_z_18121_13 : level (Z^13) 18121 = zTable 18121 13 := by decide +kernel
private theorem ck_z_18121_14 : level (Z^14) 18121 = zTable 18121 14 := by decide +kernel
private theorem ck_z_18121_15 : level (Z^15) 18121 = zTable 18121 15 := by decide +kernel
private theorem ck_z_18121_16 : level (Z^16) 18121 = zTable 18121 16 := by decide +kernel
private theorem ck_z_18121_17 : level (Z^17) 18121 = zTable 18121 17 := by decide +kernel
private theorem ck_z_18121_18 : level (Z^18) 18121 = zTable 18121 18 := by decide +kernel
private theorem ck_z_18121_19 : level (Z^19) 18121 = zTable 18121 19 := by decide +kernel
private theorem ck_z_18121_20 : level (Z^20) 18121 = zTable 18121 20 := by decide +kernel

private theorem checked_z_18121 (j : ℕ) (lo : 9≤j) (hi : j≤20) :
    level (Z^j) 18121 = zTable 18121 j := by
  have cases : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_z_18121_9
  · exact ck_z_18121_10
  · exact ck_z_18121_11
  · exact ck_z_18121_12
  · exact ck_z_18121_13
  · exact ck_z_18121_14
  · exact ck_z_18121_15
  · exact ck_z_18121_16
  · exact ck_z_18121_17
  · exact ck_z_18121_18
  · exact ck_z_18121_19
  · exact ck_z_18121_20

private def wTable : ℕ → ℕ → List (ℕ × ℕ)
  | 15391, 13 => [(12,5267060076662923925987147880233296325593202042177847296)]
  | 15391, 14 => [(11,70632394214837364856828960580437759189515081976320756809728)]
  | 15391, 19 => [(1,36153862763858271407986295240184769372422030982540211822963529939498452771667968), (2,36153862763858271407986295240184769372422030982540211822963529939498452771667968)]
  | 15619, 11 => [(2,13499001817594907313822024244852628967141670912)]
  | 16651, 24 => [(4,236872939582933853885354020523442954185761079711630690707772753003495485307161489877893683358512185344)]
  | 16651, 25 => [(1,3436169144831261763550927849324216858111262078241162219268667098397955624271594256169430925343624985051136)]
  | 16651, 28 => [(2,15864547756497587673940215268339741778590764352443705306251675027019436582054867620965046583534824993562464877467926528)]
  | 16651, 29 => [(3,264194640252464198192377798987830075623156686480420737010528987322360765301961487462784978893477881429599924591923491241984)]
  | 17029, 22 => [(6,1400224758568260462533344010328548743672115910040832287476892172519237821755648062748960489472)]
  | 17029, 26 => [(3,102582459384318560621022794813548792903239725089708994240389613794612978166645690344881879492654178364091793408)]
  | 17839, 18 => [(11,56490410231819465566609464960298128259575799884266980909418885010725244239872)]
  | 17839, 20 => [(7,12232138511499742660634985451635619454293638400705267672168068247316066907303603863552)]
  | 18121, 20 => [(14,28237453326711601485028464410405741144266333484714035573643368395150487562540000739328)]
  | 18121, 26 => [(0,516146811273831770760872370991791737826156801840752523011827058524113239147825626710545711199042508502004137984), (14,999782422032856755179873386584198156228693375440559208392538057209549423681359502519890056800098452747778523136)]
  | 18121, 31 => [(2,1008691442799468095516948674934973615750726613728136771950032231918303287866229791583614449276095965483645018373195504164665269682176)]
  | _, _ => []

private theorem ck_w_15391_13 : level (15391^13) Z = wTable 15391 13 := by decide +kernel
private theorem ck_w_15391_14 : level (15391^14) Z = wTable 15391 14 := by decide +kernel
private theorem ck_w_15391_15 : level (15391^15) Z = wTable 15391 15 := by decide +kernel
private theorem ck_w_15391_16 : level (15391^16) Z = wTable 15391 16 := by decide +kernel
private theorem ck_w_15391_17 : level (15391^17) Z = wTable 15391 17 := by decide +kernel
private theorem ck_w_15391_18 : level (15391^18) Z = wTable 15391 18 := by decide +kernel
private theorem ck_w_15391_19 : level (15391^19) Z = wTable 15391 19 := by decide +kernel
private theorem ck_w_15391_20 : level (15391^20) Z = wTable 15391 20 := by decide +kernel
private theorem ck_w_15391_21 : level (15391^21) Z = wTable 15391 21 := by decide +kernel

private theorem checked_w_15391 (k : ℕ) (lo : 13≤k) (hi : k≤21) :
    level (15391^k) Z = wTable 15391 k := by
  have cases : k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_w_15391_13
  · exact ck_w_15391_14
  · exact ck_w_15391_15
  · exact ck_w_15391_16
  · exact ck_w_15391_17
  · exact ck_w_15391_18
  · exact ck_w_15391_19
  · exact ck_w_15391_20
  · exact ck_w_15391_21

private theorem ck_w_15619_11 : level (15619^11) Z = wTable 15619 11 := by decide +kernel
private theorem ck_w_15619_12 : level (15619^12) Z = wTable 15619 12 := by decide +kernel
private theorem ck_w_15619_13 : level (15619^13) Z = wTable 15619 13 := by decide +kernel
private theorem ck_w_15619_14 : level (15619^14) Z = wTable 15619 14 := by decide +kernel
private theorem ck_w_15619_15 : level (15619^15) Z = wTable 15619 15 := by decide +kernel
private theorem ck_w_15619_16 : level (15619^16) Z = wTable 15619 16 := by decide +kernel

private theorem checked_w_15619 (k : ℕ) (lo : 11≤k) (hi : k≤16) :
    level (15619^k) Z = wTable 15619 k := by
  have cases : k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_w_15619_11
  · exact ck_w_15619_12
  · exact ck_w_15619_13
  · exact ck_w_15619_14
  · exact ck_w_15619_15
  · exact ck_w_15619_16

private theorem ck_w_16651_24 : level (16651^24) Z = wTable 16651 24 := by decide +kernel
private theorem ck_w_16651_25 : level (16651^25) Z = wTable 16651 25 := by decide +kernel
private theorem ck_w_16651_26 : level (16651^26) Z = wTable 16651 26 := by decide +kernel
private theorem ck_w_16651_27 : level (16651^27) Z = wTable 16651 27 := by decide +kernel
private theorem ck_w_16651_28 : level (16651^28) Z = wTable 16651 28 := by decide +kernel
private theorem ck_w_16651_29 : level (16651^29) Z = wTable 16651 29 := by decide +kernel

private theorem checked_w_16651 (k : ℕ) (lo : 24≤k) (hi : k≤29) :
    level (16651^k) Z = wTable 16651 k := by
  have cases : k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_w_16651_24
  · exact ck_w_16651_25
  · exact ck_w_16651_26
  · exact ck_w_16651_27
  · exact ck_w_16651_28
  · exact ck_w_16651_29

private theorem ck_w_17029_22 : level (17029^22) Z = wTable 17029 22 := by decide +kernel
private theorem ck_w_17029_23 : level (17029^23) Z = wTable 17029 23 := by decide +kernel
private theorem ck_w_17029_24 : level (17029^24) Z = wTable 17029 24 := by decide +kernel
private theorem ck_w_17029_25 : level (17029^25) Z = wTable 17029 25 := by decide +kernel
private theorem ck_w_17029_26 : level (17029^26) Z = wTable 17029 26 := by decide +kernel

private theorem checked_w_17029 (k : ℕ) (lo : 22≤k) (hi : k≤26) :
    level (17029^k) Z = wTable 17029 k := by
  have cases : k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact ck_w_17029_22
  · exact ck_w_17029_23
  · exact ck_w_17029_24
  · exact ck_w_17029_25
  · exact ck_w_17029_26

private theorem ck_w_17839_18 : level (17839^18) Z = wTable 17839 18 := by decide +kernel
private theorem ck_w_17839_19 : level (17839^19) Z = wTable 17839 19 := by decide +kernel
private theorem ck_w_17839_20 : level (17839^20) Z = wTable 17839 20 := by decide +kernel
private theorem ck_w_17839_21 : level (17839^21) Z = wTable 17839 21 := by decide +kernel

private theorem checked_w_17839 (k : ℕ) (lo : 18≤k) (hi : k≤21) :
    level (17839^k) Z = wTable 17839 k := by
  have cases : k=18 ∨ k=19 ∨ k=20 ∨ k=21 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact ck_w_17839_18
  · exact ck_w_17839_19
  · exact ck_w_17839_20
  · exact ck_w_17839_21

private theorem ck_w_18121_20 : level (18121^20) Z = wTable 18121 20 := by decide +kernel
private theorem ck_w_18121_21 : level (18121^21) Z = wTable 18121 21 := by decide +kernel
private theorem ck_w_18121_22 : level (18121^22) Z = wTable 18121 22 := by decide +kernel
private theorem ck_w_18121_23 : level (18121^23) Z = wTable 18121 23 := by decide +kernel
private theorem ck_w_18121_24 : level (18121^24) Z = wTable 18121 24 := by decide +kernel
private theorem ck_w_18121_25 : level (18121^25) Z = wTable 18121 25 := by decide +kernel
private theorem ck_w_18121_26 : level (18121^26) Z = wTable 18121 26 := by decide +kernel
private theorem ck_w_18121_27 : level (18121^27) Z = wTable 18121 27 := by decide +kernel
private theorem ck_w_18121_28 : level (18121^28) Z = wTable 18121 28 := by decide +kernel
private theorem ck_w_18121_29 : level (18121^29) Z = wTable 18121 29 := by decide +kernel
private theorem ck_w_18121_30 : level (18121^30) Z = wTable 18121 30 := by decide +kernel
private theorem ck_w_18121_31 : level (18121^31) Z = wTable 18121 31 := by decide +kernel

private theorem checked_w_18121 (k : ℕ) (lo : 20≤k) (hi : k≤31) :
    level (18121^k) Z = wTable 18121 k := by
  have cases : k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ck_w_18121_20
  · exact ck_w_18121_21
  · exact ck_w_18121_22
  · exact ck_w_18121_23
  · exact ck_w_18121_24
  · exact ck_w_18121_25
  · exact ck_w_18121_26
  · exact ck_w_18121_27
  · exact ck_w_18121_28
  · exact ck_w_18121_29
  · exact ck_w_18121_30
  · exact ck_w_18121_31

private def rowsOK (w j k : ℕ) : Bool :=
  (zTable w j).all fun a => (wTable w k).all fun b => !(compatible (Z^j) (w^k) a b)

private def checked (w : ℕ) : Bool :=
  (List.range 21).all fun j => (List.range 32).all fun k =>
    decide (j+k>jointFloor w ∨ j<debtFloor w ∨ k<WCutNumerics.threshold w true) || rowsOK w j k

private theorem pairs_15391 : checked 15391=true := by decide +kernel
private theorem pairs_15619 : checked 15619=true := by decide +kernel
private theorem pairs_16651 : checked 16651=true := by decide +kernel
private theorem pairs_17029 : checked 17029=true := by decide +kernel
private theorem pairs_17839 : checked 17839=true := by decide +kernel
private theorem pairs_18121 : checked 18121=true := by decide +kernel

theorem bound {w j k bz cz dz bw cw hw iz iw : ℕ}
    (ws : w∈({15391,15619,16651,17029,17839,18121}:Finset ℕ))
    (zfloor : debtFloor w≤j) (wfloor : WCutNumerics.threshold w true≤k)
    (bzp : 0<bz) (bwp : 0<bw)
    (zlo : Z^j<(3967^cz*w^dz)*2^bz) (zhi : (3967^cz*w^dz)*2^bz<2*Z^j)
    (wlo : w^k<(3967^cw*Z^hw)*2^bw) (whi : (3967^cw*Z^hw)*2^bw<2*w^k)
    (izl : iz<16) (iwl : iw<16)
    (zok : allowed (Z^j) ((3967^cz*w^dz)*2^bz) bz cz (box iz)=true)
    (wok : allowed (w^k) ((3967^cw*Z^hw)*2^bw) bw cw (box iw)=true)
    (dis : (iz &&& iw)=0)
    (joint : ((3967^cz*w^dz)*2^bz)*((3967^cw*Z^hw)*2^bw)*17447050509549568*
      (box iz).lowerDen*(box iw).lowerDen < Z^j*w^k*17448605820327127*
      (box iz).lowerNum*(box iw).lowerNum) : jointFloor w+1≤j+k := by
  by_contra! small
  have smallsum : j+k≤jointFloor w := by omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at ws
  have limits : j≤20 ∧ k≤31 := by
    clear * - smallsum ws zfloor wfloor
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [jointFloor,debtFloor,WCutNumerics.threshold] at * <;> omega
  have wl : 15391≤w ∧ w≤18121 := by rcases ws with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have zmem := mem_level wl.1 (Nat.pow_le_pow_right (by decide : 0<Z) limits.1) bzp zlo zhi izl zok
  have size := (Nat.pow_le_pow_left wl.2 k).trans (Nat.pow_le_pow_right (by decide : 0<18121) limits.2)
  have wmem := mem_level (by decide : 15391≤Z) (size.trans (by decide +kernel : 18121^31≤Z^20)) bwp wlo whi iwl wok
  have reflected : level (Z^j) w = zTable w j ∧ level (w^k) Z = wTable w k := by
    clear * - ws zfloor wfloor smallsum
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [jointFloor,debtFloor,WCutNumerics.threshold] at zfloor wfloor smallsum
    · exact ⟨checked_z_15391 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_15391 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
    · exact ⟨checked_z_15619 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_15619 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
    · exact ⟨checked_z_16651 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_16651 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
    · exact ⟨checked_z_17029 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_17029 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
    · exact ⟨checked_z_17839 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_17839 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
    · exact ⟨checked_z_18121 j (by simpa using zfloor) (by norm_num at zfloor wfloor smallsum; omega),
        checked_w_18121 k (by simpa using wfloor) (by norm_num at zfloor wfloor smallsum; omega)⟩
  rw [reflected.1] at zmem
  rw [reflected.2] at wmem
  have ok : checked w=true := by
    rcases ws with rfl|rfl|rfl|rfl|rfl|rfl
    · exact pairs_15391
    · exact pairs_15619
    · exact pairs_16651
    · exact pairs_17029
    · exact pairs_17839
    · exact pairs_18121
  have first := List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))
  have second := List.all_eq_true.mp first k (List.mem_range.mpr (by omega))
  have clean : ¬(j+k>jointFloor w ∨ j<debtFloor w ∨ k<WCutNumerics.threshold w true) := by omega
  simp only [decide_eq_false clean,Bool.false_or] at second
  have a := List.all_eq_true.mp second _ zmem
  have b := List.all_eq_true.mp a _ wmem
  have c : compatible (Z^j) (w^k) (iz,(3967^cz*w^dz)*2^bz) (iw,(3967^cw*Z^hw)*2^bw)=true :=
    decide_eq_true ⟨dis,joint⟩
  rw [c] at b
  contradiction

end Seed23JointNumerics
#print axioms Seed23JointNumerics.bound
