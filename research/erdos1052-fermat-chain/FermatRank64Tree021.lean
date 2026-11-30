import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatMiddleSixteen
import FermatOrdinaryCountContext
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
import FermatRank60Sets06
import FermatRank60Sets09
import FermatRank60Sets14
import FermatRank60Sets15
import FermatRank60Sets16
import FermatRank62Sets03
import FermatRank62Sets05
import FermatRank62Sets12
import FermatRank62Sets16
import FermatRank62Sets22
import FermatRank64NineGate
import FermatRank64Sets04
import FermatRank64Sets09
import FermatRank64Tree020

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank64Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n719 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720) : False:=by
  exact c.finish FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720 h 1219767446077951 38 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005146274317213010494782549379506696261609591544298698510400257132392624225640277174174163 [4321861221106287,4640848647466654,5032957949478456,5526586651360434,6167023462198373,7031200878652225,8261181984101848,10151588392159633,13429543139283799]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n720 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251) : False:=by
  exact c.finish FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251 h 1219767446077951 39 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [3280849564620324,3433527099729191,3610633867432942,3818542945518493,4066055348775432,4365677947497491,4735803491011566,5204634748432934,5817731169020279,6653788896361636]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n718 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1263) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n719 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n720 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n712 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n713 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n718 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n708 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab74) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n709 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n712 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n723 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190) : False:=by
  exact c.finish FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190 h 1219767446077951 38 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060297879032970089672230871540671667731422209315982925588385935675767198134482590549561 [3597483822034277,3797555403478622,4034390223631614,4319146320929733,4668005428541633,5105358847965660,5669769953911408,6426016412429939,7491925284159487]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n724 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200) : False:=by
  exact c.finish FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200 h 1219767446077951 39 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317907974142001412553252153909561399920229972722475317279977256028274178897726111531 [2508419204570769,2580152419908031,2660342494106658,2750578613640777,2852874753213944,2969821771449969,3104809896783214,3262362786310702,3448654388425880,3672337027693021]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n722 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1219) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n723 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n724 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n727 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244) : False:=by
  exact c.finish FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244 h 1219767446077951 38 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335295272158833092358328393060829494543384989183559408816122359950310397583908047410073298687 [2922188618261666,3036738773987931,3167816390749648,3319276480620219,3496274031398773,3705862423112410,3957955926133281,4266943871708982,4654536732075337]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n728 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241) : False:=by
  exact c.finish FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241 h 1219767446077951 39 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271632316160323848887223782251073791559468129461511659080276765735802870998151587583 [2355545809732192,2414715448334385,2480388928213072,2553700951021596,2636066473144993,2729272923332677,2835611398457089,2958067514994986,3100606158144727,3268608839292755]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n726 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1244) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n727 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n728 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n731 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997) : False:=by
  exact c.finish FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997 h 1219767446077951 38 3406585187812814486310362225554732891962653518521130497378569625537972282607893350303063519264768 1703292593906430441325198963654888589668321336203894241823393104904010978982284460591212285301933 [2790095879055921,2890675758845912,3005021683442174,3136167436392419,3288108933610889,3466218480310060,3677893231299867,3933608401450843,4248704186458904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n732 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788) : False:=by
  exact c.finish FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788 h 1219767446077951 39 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369255963925860511459027298277837798094523114725575599368084778294531385855324797 [2333336858765127,2390774320667647,2454459225472263,2525469492205281,2605146147338613,2695178818619523,2797726882251776,2915594905688447,3052493067687228,3213434791876233]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n730 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank60Midwindow.lab1267) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n731 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n732 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n735 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000) : False:=by
  exact c.finish FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000 h 1219767446077951 38 14288253879584039051189497524093118387690525503347251729676924094672419296831417510749540531106293481472 7144126939792125930200658351642919441292904557271660804466779262521697971148418560456540139396485998253 [2551363462055116,2628929694344436,2716091425033909,2814746596453208,2927329019872821,3057011861598219,3208011473866455,3386054470180928,3599120436856680]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n736 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791) : False:=by
  exact c.finish FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791 h 1219767446077951 39 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929734496627080642702451730306203184721148935721325685765821327881707460295160184087677 [2168033260495578,2213313891360728,2263135760706624,2318218102712471,2379440498275482,2447890197334065,2524927251653573,2612275801900831,2712154650578022,2827468369584159]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n734 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1797) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n735 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n736 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n738 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287) : False:=by
  exact c.finish FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287 h 828652498124287 39 26613946779787613174299704887146350718458230613446332010770075199515408457874166799242683744256 13306973389894052057129463214234328670982288343637510429997803026768154806028835536739467912877 [2114197275890011,2204184123451207,2307717169869729,2428104152886040,2569825151762030,2739102464201592,2944838703333969,3200234189556697,3525736274783158,3954803839246513]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n739 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1801) : False:=by
  exact c.finish FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1801 h 828652498124287 40 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1856891733655281,1917913697682078,1986635441692946,2064612443938517,2153849408090886,2256975054860551,2377505413355196,2520252707137238,2691983299999046,2902521690860464,3166698292704879]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n737 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1804) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:323137607512171∈X
  · exact n738 c card cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n739 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n733 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1291) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:281474439839743∈X
  · exact n734 c card cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n737 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n729 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1295) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:207163124531071∈X
  · exact n730 c card cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n733 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n725 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1301) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:200613794127871∈X
  · exact n726 c card cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n729 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n721 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank58Midwindow.lab85) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:166840907614207∈X
  · exact n722 c card cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n725 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n707 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:103581759832063∈X
  · exact n708 c card cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n721 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n633 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:70369817919487∈X
  · exact n634 c card cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n707 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n744 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X lab358 FermatRank58Midwindow.lab53) : False:=by
  exact c.finish lab358 FermatRank58Midwindow.lab53 h 1899534375366751 37 4568736581186646919677217778985785148814659917230373217884970437817457620907479127470439728964948548099072996141879877697536 2284368290593335050559250777533957875349513679258605414511822409962592490725313482531845607686286332050767770737034448907517 [7292180474654720,7916466541974662,8704218912693238,9729313972626883,11118040354823365,13105600778663292,16185797402853603,21601156047008492]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n745 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 lab790) : False:=by
  exact c.finish FermatRank58Midwindow.lab22 lab790 h 1899534375366751 38 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [6447500750053154,6893581275929415,7436684411844307,8112326187579078,8975766393197948,10117942805934047,11699807366078331,14035767894093006,17833808584403317]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n743 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n744 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n745 c card cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n749 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731) : False:=by
  exact c.finish FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731 h 3000000000000001 36 313965977871297312640085075250529070007311523638701687654871002076406318473059719789444027926106166260419995315103734478576986968031232 156982988935649350229559860533951577451963145964493982939985057527381810111223429714589420847782611598949777469635657596717982341016171 [8144271638593941,8563840413414638,9057927295248717,9648319390060049,10366214212457966,11257915469840656,12395235552279395]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n750 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab480) : False:=by
  exact c.finish FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab480 h 3000000000000001 37 257398226916799192930311032881283720021619346525482215857166442517034087123826945148663583777819188148567324496825942016 128699113458400270863077371405683369314578937896210455310050598223219064274916942188417258585579023458333308406752739221 [7060916179668907,7336787273615324,7652871817468729,8018653862270646,8446854242770836,8954940223501437,9567566992589795,10320699017090904]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n748 {X:Finset ℕ} (c:FermatOrdinaryCountContext.Context 62 3300 595589187300 X) (card:16≤X.card) (cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab480 FermatRank60Midwindow.lab731) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:1219767446077951∈X
  · exact n749 c card cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n750 c card cover (exclude h req hp (by decide +kernel))

end FermatRank64Midwindow
#print axioms FermatRank64Midwindow.n748
