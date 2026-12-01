import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
import FermatRank58Clash00
import FermatRank58Sets00
import FermatRank58Sets01
import FermatRank58Sets02
import FermatRank60Sets02
import FermatRank60Sets03
import FermatRank60Sets05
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
import FermatRank68Tree024

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank68Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n845 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n846 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n847 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n848 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251) : False:=by
  exact _c.finish FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251 h 1219767446077951 43 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [3617346955863434,3794951004963843,4000972663912179,4242825495020548,4530747388635481,4879287117791313,5309840277800847,5855214091987051,6568406158571283,7540960749209854,8945802473931793,11153507964616544,15127676839109999,24402232783796380]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n844 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1263) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n845 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n848 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n836 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n837 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n844 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n828 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab74) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n829 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n836 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n851 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190) : False:=by
  exact _c.finish FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190 h 1219767446077951 42 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060297879032970089672230871540671667731422209315982925588385935675767198134482590549561 [3976166329616832,4208101933584420,4482655804035127,4812763043321702,5217182537781825,5724190223476649,6378491198150334,7255179820485416,8490848655380753,10362750429374668,13532633236770231,20066985655160077,41379450981404813]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n852 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200) : False:=by
  exact _c.finish FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200 h 1219767446077951 43 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317907974142001412553252153909561399920229972722475317279977256028274178897726111531 [2765692969142130,2851747411477298,2947947088064135,3056198459600863,3178917582152680,3319212568091142,3481150490332694,3670158134599540,3893642051448574,4161981964718757,4490189074492329,4900813630016450,5429357409388839,6135130888131876]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n850 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1219) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n851 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n852 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n855 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244) : False:=by
  exact _c.finish FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244 h 1219767446077951 42 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335295272158833092358328393060829494543384989183559408816122359950310397583908047410073298687 [3229787420183946,3365034857662302,3519795989721831,3698622364119672,3907600388033922,4155057868338157,4452700416899942,4817517274510141,5275141629685383,5866149222080344,6658804050743245,7777533708260527,9475646294777765]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n856 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241) : False:=by
  exact _c.finish FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241 h 1219767446077951 43 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271632316160323848887223782251073791559468129461511659080276765735802870998151587583 [2597140251756007,2668896021843267,2748539082614485,2837445501135107,2937331212932992,3050363855489462,3179321870997342,3327825954369359,3500684372098885,3704423351198456,3948129605770076,4244842618885138,4613966252813444,5085691350006365]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n854 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1244) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n855 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n856 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n859 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997) : False:=by
  exact _c.finish FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997 h 1219767446077951 42 3406585187812814486310362225554732891962653518521130497378569625537972282607893350303063519264768 1703292593906430441325198963654888589668321336203894241823393104904010978982284460591212285301933 [3083790182114439,3203181246288713,3338912981602416,3494586571980124,3674945278741582,3886366174893098,4137629885212351,4441170775831597,4815198077986758,5287488778724691,5902621946287289,6736946512153470,7933018286997303]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n860 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788) : False:=by
  exact _c.finish FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788 h 1219767446077951 43 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369255963925860511459027298277837798094523114725575599368084778294531385855324797 [2572653459664115,2642434775474768,2719806168766562,2806077213561423,2902877135605884,3012258679633584,3136845292221688,3280044268899503,3446363140937193,3641892764126398,3875069447721744,4157924195860719,4508225592962338,4953363101119555]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n858 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank60Midwindow.lab1267) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n859 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n860 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n863 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000) : False:=by
  exact _c.finish FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000 h 1219767446077951 42 14288253879584039051189497524093118387690525503347251729676924094672419296831417510749540531106293481472 7144126939792125930200658351642919441292904557271660804466779262521697971148418560456540139396485998253 [2819928037008286,2913138309949240,3017879361148788,3136431921762146,3271720669269624,3427558753913155,3609012908099762,3822964724397822,4079003161770904,4390901202907323,4779177330103079,5275801329173249,5933478307927028]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n864 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791) : False:=by
  exact _c.finish FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791 h 1219767446077951 43 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929734496627080642702451730306203184721148935721325685765821327881707460295160184087677 [2390395646187432,2446294300977647,2507799086188422,2575797891902746,2651376555221252,2735877279373367,2830979039732794,2938810277138435,3062110089362283,3204464152195380,3370659174242111,3567231715974481,3803348222102633,4092275549283456]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n862 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1797) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n863 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n864 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n866 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287) : False:=by
  exact _c.finish FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287 h 828652498124287 43 26613946779787613174299704887146350718458230613446332010770075199515408457874166799242683744256 13306973389894052057129463214234328670982288343637510429997803026768154806028835536739467912877 [2331038022135141,2436203504867123,2557200107152943,2697893503206711,2863519454820548,3061349812931191,3301788849192632,3600263463251284,3980669987658405,4482111017812715,5173279158711117,6186977057268242,7817670096191550,10875092023293991]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n867 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1801) : False:=by
  exact lower_fail h _c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n865 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1804) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n866 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n867 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n861 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1291) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n862 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n865 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n857 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1295) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n858 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n861 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n853 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1301) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n854 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n857 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n849 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank58Midwindow.lab85) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n850 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n853 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n827 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n828 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n849 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n747 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n748 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n827 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n873 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab53 FermatRank58Midwindow.lab53) : False:=by
  exact _c.finish FermatRank58Midwindow.lab53 FermatRank58Midwindow.lab53 h 3000000000000001 40 146199570597972701429670968927545124762069117351371942972319054010158643869039332079054071326878353539170335876540156086321152 73099785298986683134893955032783094580158818738615221225377769842702343906924341292115945346464581461179531533925324890788897 [8796073935527402,9254535220816231,9791753345119704,10429929071811953,11200472758540841,12149332472597932,13346505148595369,14904138995598842,17013885421811752,20032525370800258,24708643029431860]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n874 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab358 FermatRank64Midwindow.lab358) : False:=by
  exact _c.finish FermatRank64Midwindow.lab358 FermatRank64Midwindow.lab358 h 3000000000000001 41 4568736581186646919677217778985785148814659917230373217884970437817457620907479127470439728964948548099072996141879877697536 2284368290593335050559250777533957875349513679258605414511822409962592490725313482531845607686286332050767770737034448907517 [8080524309752527,8437759669074024,8849032417718448,9327606753517140,9891474891591742,10565669780530394,11386082548695022,12406065802886685,13708523076837422,15429656782259345,17810003326809180,21317999339456594]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n872 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab358 FermatRank58Midwindow.lab53) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n873 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n874 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n876 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab790 FermatRank64Midwindow.lab790) : False:=by
  exact _c.finish FermatRank64Midwindow.lab790 FermatRank64Midwindow.lab790 h 3000000000000001 41 119858560800309706657120628446587725651927843761582782637581682875961813892754403582013681695562502349023870976 59929280400155174987693071280176985458585310158484945919120479481431400171067757958004269074320082061418785247 [7638833305759622,7946001440161582,8296733543180445,8701004622508595,9172086681701660,9728033594554393,10394047914071342,11206407883008511,12219302646251596,13517442124927611,15241066111483803,17640364668581447]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n877 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab22) : False:=by
  exact _c.finish FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab22 h 3000000000000001 42 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [7126185039532433,7373539413654579,7652441535886986,7969337936122328,8332559919572721,8753066700287112,9245570239842707,9830291942763557,10535808069925466,11403861739904083,12497933684931748,13919509827613804,15841529076949079]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n875 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 66 3500 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank64Midwindow.lab790) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1899534375366751∈X
  · exact n876 _c _card _cover (admitChoice h (req 1899534375366751 hp) (FermatRank58Midwindow.kill1899534375366751 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n877 _c _card _cover (exclude h req hp (by decide +kernel))

end FermatRank68Midwindow
#print axioms FermatRank68Midwindow.n875
