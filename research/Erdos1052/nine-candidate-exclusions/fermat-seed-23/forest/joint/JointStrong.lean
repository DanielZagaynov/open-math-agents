import JointNumerics

/-! The z-valuation supplied by the w-forest and by the binary component lies
outside the z-forest. Retaining that cross-budget excludes the sole additional
integer pair below 44 when w=18121. -/
namespace Seed23JointStrong
open Seed23JointNumerics Seed23CutNumerics

private def atBase (x p c d : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  if x ≤ p then [] else
  let b := (x/p).log2+1
  let v := p*2^b
  ((List.range 16).filter fun i => allowed x v b c (box i)).map fun i => ((i,v),d)

private def level (x q : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (List.range 55).flatMap fun c =>
    (List.range 48).flatMap fun d => atBase x (3967^c*q^d) c d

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

private theorem mem_level {x q b c d i : ℕ} (ql : 15391≤q) (xl : x≤Z^24)
    (bp : 0<b) (low : x<(3967^c*q^d)*2^b) (high : (3967^c*q^d)*2^b<2*x)
    (il : i<16) (valid : allowed x ((3967^c*q^d)*2^b) b c (box i)=true) :
    ((i,(3967^c*q^d)*2^b),d) ∈ level x q := by
  have qp : 0<q := by omega
  have pp : 0<3967^c*q^d := by positivity
  have base : 3967^c*q^d<x := by
    have t := Nat.mul_le_mul_left (3967^c*q^d) (Nat.pow_le_pow_right (by decide : 0<2) bp)
    clear * - t high
    omega
  have cl : c<55 := by
    by_contra! hc
    have l := Nat.pow_le_pow_right (by decide : 0<3967) hc
    have u := Nat.le_mul_of_pos_right (3967^c) (by positivity : 0<q^d)
    have cap : Z^24≤3967^55 := by decide +kernel
    clear * - l u base xl cap
    omega
  have dl : d<48 := by
    by_contra! hd
    have l := Nat.pow_le_pow_right (by decide : 0<15391) hd
    have mid := Nat.pow_le_pow_left ql d
    have u := Nat.le_mul_of_pos_left (q^d) (by positivity : 0<3967^c)
    have cap : Z^24≤15391^48 := by decide +kernel
    clear * - l mid u base xl cap
    omega
  apply List.mem_flatMap.mpr
  refine ⟨c,List.mem_range.mpr cl,List.mem_flatMap.mpr ⟨d,List.mem_range.mpr dl,?_⟩⟩
  rw [atBase,if_neg (not_le_of_gt base),←index_eq bp pp low high]
  exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr il,valid⟩,rfl⟩


private def zTable : ℕ → List ((ℕ × ℕ) × ℕ)
  | 9 => [((9,177705183321555856244226655496806029996578554951761936405030154562812510208),12), ((10,177705183321555856244226655496806029996578554951761936405030154562812510208),12)]
  | 11 => [((6,3403672468202971031513161244246313477755100005365809602648836479895511369782333238092496896),7)]
  | 14 => [((12,27111249448837435561404693678306160508846103840963611710274727554262287617767954982799563860996660891107073414135808),11)]
  | 15 => [((14,4549644233019256030489927338773365467456432466271858518613488307711553080890773795983775983606846452262858940853949661446144),2)]
  | 16 => [((7,452499580975923001807638165372548890510765055221038124743065721666544682026993305141895574371039024349083559079364223624873626304512),24), ((2,394115053634985228509191677231816503570224581797323101901552559053976337667626672222318922940551025463690232091308411796711972798464),13), ((15,763405477426751172605450870887996127765176228510732785763407715706603579847399906594696859035725545905497632180771713670681834029056),13), ((10,664905788492419574209122829212407801332625179160253857984758755386760800540760615849000324421301953268483062469580000933743880568832),2)]
  | 17 => [((4,75889182645395877932493555817369450826958597196211308055990948502353066137019447538233673701174571839204392173607243912846078208865770405888),6)]
  | 19 => [((1,1860963156470587067680882794695918771741260107704826068451615870839407078158384649239241585528056828368469315279134298494354095113540956342788575577356894208),8), ((8,3139241989485944405603553777590753815199214975440515951217804642244608542118096628599100906681213992383691015193860964220836815464584788066322393267775209472),17)]
  | 20 => [((2,312259463416600180641861055294396037181650444796787165556095917205195336937331488870980924934142790619848780669626162483881059039894791185745286722155039996816392192),19)]
  | 21 => [((4,60127405013874639931728748659472980985027828325645226469949606033861876600338685707604125245831642547609166073715991435059467981296477544755397697034215795873962497895563264),12), ((12,101440072567693657498710291417705093104678068053862530263265618224538397743019700633414663357520201489396928550670851256869692825724550726403514861777922450241034971336671232),1)]
  | 22 => [((0,8787293597728693257764049470322641645839934531740585932796333266141634789427284706555916769077462809857895343570594529533150192000634670035283814687225657899004573179956586323093442),12)]
  | 23 => [((8,2487238206535546626548703425692095573059457691630045007980784254995952434057699299898619355831176751111325617418782389168644422267180533529754954332419795196277598798669747835642438081314816),23), ((9,2487524981264684466260543854494298354714739669088497267334687926426012699326104647574276194770380529539445256495307270236179343149987401978892970776930045043148433050678798872268514852339712),3)]
  | 24 => [((9,417344999583462794034137185502666017449323854277029532467347356978354825842709231714314436649115572512821717778873993114034635271187005956018705575907429287104770601261846485158185548339809022377984),34), ((10,417344999583462794034137185502666017449323854277029532467347356978354825842709231714314436649115572512821717778873993114034635271187005956018705575907429287104770601261846485158185548339809022377984),34)]
  | _ => []

private theorem z_9 : level (Z^9) 18121 = zTable 9 := by decide +kernel
private theorem z_10 : level (Z^10) 18121 = zTable 10 := by decide +kernel
private theorem z_11 : level (Z^11) 18121 = zTable 11 := by decide +kernel
private theorem z_12 : level (Z^12) 18121 = zTable 12 := by decide +kernel
private theorem z_13 : level (Z^13) 18121 = zTable 13 := by decide +kernel
private theorem z_14 : level (Z^14) 18121 = zTable 14 := by decide +kernel
private theorem z_15 : level (Z^15) 18121 = zTable 15 := by decide +kernel
private theorem z_16 : level (Z^16) 18121 = zTable 16 := by decide +kernel
private theorem z_17 : level (Z^17) 18121 = zTable 17 := by decide +kernel
private theorem z_18 : level (Z^18) 18121 = zTable 18 := by decide +kernel
private theorem z_19 : level (Z^19) 18121 = zTable 19 := by decide +kernel
private theorem z_20 : level (Z^20) 18121 = zTable 20 := by decide +kernel
private theorem z_21 : level (Z^21) 18121 = zTable 21 := by decide +kernel
private theorem z_22 : level (Z^22) 18121 = zTable 22 := by decide +kernel
private theorem z_23 : level (Z^23) 18121 = zTable 23 := by decide +kernel
private theorem z_24 : level (Z^24) 18121 = zTable 24 := by decide +kernel

private theorem checked_z (j : ℕ) (lo : 9≤j) (hi : j≤24) :
    level (Z^j) 18121 = zTable j := by
  have cases : j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z_9
  · exact z_10
  · exact z_11
  · exact z_12
  · exact z_13
  · exact z_14
  · exact z_15
  · exact z_16
  · exact z_17
  · exact z_18
  · exact z_19
  · exact z_20
  · exact z_21
  · exact z_22
  · exact z_23
  · exact z_24

private def wTable : ℕ → List ((ℕ × ℕ) × ℕ)
  | 20 => [((14,28237453326711601485028464410405741144266333484714035573643368395150487562540000739328),0)]
  | 26 => [((0,516146811273831770760872370991791737826156801840752523011827058524113239147825626710545711199042508502004137984),4), ((14,999782422032856755179873386584198156228693375440559208392538057209549423681359502519890056800098452747778523136),4)]
  | 31 => [((2,1008691442799468095516948674934973615750726613728136771950032231918303287866229791583614449276095965483645018373195504164665269682176),14)]
  | 32 => [((4,20979273350943218152241096929094361622327096956180167336479518209039116585517628770017929971872363352777273002223934982352338296500125696),9)]
  | 35 => [((3,108772897657388868394632885406164572238599485042032575345496892695042698484473341621488851913957851390992853617948881949470579415359906543480395005952),3)]
  | _ => []

private theorem w_20 : level (18121^20) Z = wTable 20 := by decide +kernel
private theorem w_21 : level (18121^21) Z = wTable 21 := by decide +kernel
private theorem w_22 : level (18121^22) Z = wTable 22 := by decide +kernel
private theorem w_23 : level (18121^23) Z = wTable 23 := by decide +kernel
private theorem w_24 : level (18121^24) Z = wTable 24 := by decide +kernel
private theorem w_25 : level (18121^25) Z = wTable 25 := by decide +kernel
private theorem w_26 : level (18121^26) Z = wTable 26 := by decide +kernel
private theorem w_27 : level (18121^27) Z = wTable 27 := by decide +kernel
private theorem w_28 : level (18121^28) Z = wTable 28 := by decide +kernel
private theorem w_29 : level (18121^29) Z = wTable 29 := by decide +kernel
private theorem w_30 : level (18121^30) Z = wTable 30 := by decide +kernel
private theorem w_31 : level (18121^31) Z = wTable 31 := by decide +kernel
private theorem w_32 : level (18121^32) Z = wTable 32 := by decide +kernel
private theorem w_33 : level (18121^33) Z = wTable 33 := by decide +kernel
private theorem w_34 : level (18121^34) Z = wTable 34 := by decide +kernel
private theorem w_35 : level (18121^35) Z = wTable 35 := by decide +kernel

private theorem checked_w (j : ℕ) (lo : 20≤j) (hi : j≤35) :
    level (18121^j) Z = wTable j := by
  have cases : j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 ∨ j=31 ∨ j=32 ∨ j=33 ∨ j=34 ∨ j=35 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact w_20
  · exact w_21
  · exact w_22
  · exact w_23
  · exact w_24
  · exact w_25
  · exact w_26
  · exact w_27
  · exact w_28
  · exact w_29
  · exact w_30
  · exact w_31
  · exact w_32
  · exact w_33
  · exact w_34
  · exact w_35

private def pairs (j k : ℕ) : Bool :=
  (zTable j).all fun a => (wTable k).all fun b =>
    decide (j≤b.2) || !(compatible (Z^j) (18121^k) a.1 b.1)

private theorem checked : ((List.range 25).all fun j => (List.range 36).all fun k =>
    decide (44<j+k ∨ j<9 ∨ k<20) || pairs j k)=true := by decide +kernel

theorem bound {j k bz cz dz bw cw hw iz iw : ℕ}
    (zfloor : 9≤j) (wfloor : 20≤k)
    (bzp : 0<bz) (bwp : 0<bw)
    (zlo : Z^j<(3967^cz*18121^dz)*2^bz) (zhi : (3967^cz*18121^dz)*2^bz<2*Z^j)
    (wlo : 18121^k<(3967^cw*Z^hw)*2^bw) (whi : (3967^cw*Z^hw)*2^bw<2*18121^k)
    (izl : iz<16) (iwl : iw<16)
    (zok : allowed (Z^j) ((3967^cz*18121^dz)*2^bz) bz cz (box iz)=true)
    (wok : allowed (18121^k) ((3967^cw*Z^hw)*2^bw) bw cw (box iw)=true)
    (dis : (iz &&& iw)=0)
    (joint : ((3967^cz*18121^dz)*2^bz)*((3967^cw*Z^hw)*2^bw)*17447050509549568*
      (box iz).lowerDen*(box iw).lowerDen < Z^j*18121^k*17448605820327127*
      (box iz).lowerNum*(box iw).lowerNum) (cross : hw<j) : 45≤j+k := by
  by_contra! small
  have limj : j≤24 := by omega
  have limk : k≤35 := by omega
  have jm := mem_level (by decide : 15391≤18121) (Nat.pow_le_pow_right (by decide : 0<Z) limj) bzp zlo zhi izl zok
  have xr := (Nat.pow_le_pow_right (by decide : 0<18121) limk).trans (by decide +kernel : 18121^35≤Z^24)
  have km := mem_level (by decide : 15391≤Z) xr bwp wlo whi iwl wok
  rw [checked_z j zfloor limj] at jm
  rw [checked_w k wfloor limk] at km
  have first := List.all_eq_true.mp checked j (List.mem_range.mpr (by omega))
  have second := List.all_eq_true.mp first k (List.mem_range.mpr (by omega))
  have clean : ¬(44<j+k ∨ j<9 ∨ k<20) := by omega
  simp only [decide_eq_false clean,Bool.false_or] at second
  have a := List.all_eq_true.mp second _ jm
  have b := List.all_eq_true.mp a _ km
  have c : compatible (Z^j) (18121^k) (iz,(3967^cz*18121^dz)*2^bz) (iw,(3967^cw*Z^hw)*2^bw)=true :=
    decide_eq_true ⟨dis,joint⟩
  simp only [decide_eq_false (not_le_of_gt cross),Bool.false_or,c,Bool.not_true] at b
  contradiction

end Seed23JointStrong
#print axioms Seed23JointStrong.bound
