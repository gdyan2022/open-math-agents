import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets17
import BinaryRank56Sets18
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets08
import FermatRank60Sets09
import FermatRank60Sets10
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets07
import FermatRank62Sets12
import FermatRank62Sets22
import FermatRank62Tree019
import FermatRank62Tree020

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank62Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n723 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab469) : False:=by
  exact c.finish FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab469 h 3000000000000001 36 1872818589012598334595612198472981399548147939825737673215673148785092686912881218803985275574226311790460928 936409294506303134002186115547700246161557007678496085520760262143111066801890011574489034876489566316534099 [8498423722235709,8968043765897204,9525375718595145,10197523952855285,11024042831355081,12065012475014774,13416337679870761]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n721 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab718) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n722 c (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n723 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n717 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab469 FermatRank60Midwindow.lab876) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n718 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n721 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n725 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab595 FermatRank60Midwindow.lab1288) : False:=by
  exact c.finish lab595 FermatRank60Midwindow.lab1288 h 1219767446077951 36 3657792993173513997104511366167838307248774528856896442797292568236139339988842882751882375963211131256832 1828896496586768198637614408109015353804681729233403989213804789895069515335825620204469043083897882350083 [5878551079598080,6598632117832647,7582006303534409,9005388170823933,11249209238585282,15310033191964897,24896522089827430]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n726 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 lab1786) : False:=by
  exact c.finish FermatRank56Midwindow.set378 lab1786 h 1219767446077951 37 7144126939792019525594748762046559193845262751673625864838462047336209648415708755374770265553146740736 3572063469896035948653406103770363270122237590662018764249367850411970684142165900888983511087215369091 [5047241847890745,5529182645191064,6149975392320365,6979726166412322,8145286494513173,9902232576509055,12853651312788560,18844959087743791]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n724 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1288) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:828652498124287∈X
  · exact n725 c (admitChoice h (req 828652498124287 hp) (FermatRank56Midwindow.kill828652498124287 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n726 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n716 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank60Midwindow.lab1290) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n717 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n724 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n708 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab80) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n709 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n716 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n694 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab82) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n695 c (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n708 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n676 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank58Midwindow.lab83) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n677 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n694 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n666 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set717) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n667 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n676 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n664 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank56Midwindow.set378 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n665 c (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n666 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n729 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52) : False:=by
  exact c.finish FermatRank58Midwindow.lab21 FermatRank58Midwindow.lab52 h 1219767446077951 36 6976580010477886531853211480094904991166773213713048435992821933099125951731164996017292475935752192 3488290005238963823923367353001548312730462086595160041990051753325055412246903286665579254004757589 [6108495961196463,6898451098058663,7992901780620174,9609935981318688,12241224963093162,17277037825364642,30786260870354250]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n732 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab730) : False:=by
  exact c.finish FermatRank60Midwindow.lab479 FermatRank60Midwindow.lab730 h 1219767446077951 35 479434243201238826628482513786350902607711375046331130550326731503847255571017614328054726782250009396095483904 239717121600620669381064741616722290340186780575887967942473804315277374930190935510048459500003847169763492307 [6679659950531099,7692378546606344,9166333413610652,11509539074616465,15812501906109476,26300893321307325]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n733 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259) : False:=by
  exact c.finish FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259 h 1219767446077951 36 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365164804954897452423216838557666143475922156733333370024606369619726419093017405098017295363 [4319424042853169,4657589890435293,5078577772097635,5617060195023931,6330202066211607,7319429985618086,8783553705014704]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n731 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n732 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n733 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n735 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720) : False:=by
  exact c.finish FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720 h 1219767446077951 36 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005146274317213010494782549379506696261609591544298698510400257132392624225640277174174163 [4094394841048062,4389991963819807,4753349174507431,5210781699854124,5804257376186704,6605067492067242,7744858110095483]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n736 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251) : False:=by
  exact c.finish FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251 h 1219767446077951 37 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [3112600868998768,3252815147111865,3415464469193324,3606401670767466,3833709328845407,4108873362350580,4448785097616926,4879345076655875]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n734 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1263) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n735 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n736 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n730 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n731 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n734 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n728 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab74) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n729 c (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n730 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n739 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190) : False:=by
  exact c.finish FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190 h 1219767446077951 36 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060297879032970089672230871540671667731422209315982925588385935675767198134482590549561 [3408142568242999,3592282138425724,3810257433429858,4072337959733748,4393416873921537,4795943160210165,5315409331791945]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n740 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200) : False:=by
  exact c.finish FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200 h 1219767446077951 37 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317907974142001412553252153909561399920229972722475317279977256028274178897726111531 [2379782322285089,2444354924123398,2516540197127920,2597768690660733,2689853338744575,2795126373129383,2916639600008473,3058465112166283]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n738 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1219) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n739 c (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n740 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n743 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244) : False:=by
  exact c.finish FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244 h 1219767446077951 36 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335295272158833092358328393060829494543384989183559408816122359950310397583908047410073298687 [2768389217300525,2872590732150746,2991826591263557,3129603538870492,3290610853081198,3481264700499537,3710583680749951]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n744 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241) : False:=by
  exact c.finish FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241 h 1219767446077951 37 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271632316160323848887223782251073791559468129461511659080276765735802870998151587583 [2234748588720285,2287625161579943,2346313851012365,2411828675964841,2485434103250993,2568727457254284,2663756162186962,2773188295307799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n742 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1244) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n743 c (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n744 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n747 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab458 lab997) : False:=by
  exact c.finish lab458 lab997 h 1219767446077951 36 3406585187812814486310362225554732891962653518521130497378569625537972282607893350303063519264768 1703292593906430441325198963654888589668321336203894241823393104904010978982284460591212285301933 [2643248727526662,2734423015124511,2838076034362054,2956957868598567,3094690761045542,3256144633018541,3448024904343626]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n748 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab302 lab1788) : False:=by
  exact c.finish FermatRank60Midwindow.lab302 lab1788 h 1219767446077951 37 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369255963925860511459027298277837798094523114725575599368084778294531385855324797 [2213678558315634,2264944093264086,2321785753825114,2385165631527210,2456280653204978,2536638888112492,2628167677266820,2733370224082919]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n746 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank60Midwindow.lab1267) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n747 c (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n748 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n751 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab461 lab1000) : False:=by
  exact c.finish lab461 lab1000 h 1219767446077951 36 14288253879584039051189497524093118387690525503347251729676924094672419296831417510749540531106293481472 7144126939792125930200658351642919441292904557271660804466779262521697971148418560456540139396485998253 [2417081174578531,2486825386542034,2565197456976470,2653903933798739,2755133195174420,2871738415440751,3007510756749801]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n752 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 60 3200 595589187300 X) (h:Bounds X lab288 lab1791) : False:=by
  exact c.finish lab288 lab1791 h 1219767446077951 37 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929734496627080642702451730306203184721148935721325685765821327881707460295160184087677 [2056852067649651,2096823686552268,2140804097965726,2189428208117334,2243472469802598,2303896656314414,2371901357613962,2449008564282029]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank62Midwindow
#print axioms FermatRank62Midwindow.n752
