import BinaryRank56Clash11
import BinaryRank56Clash12
import BinaryRank56Sets09
import BinaryRank56Sets18
import FermatErasedOrdinaryContext
import FermatMiddleSixteen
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
import FermatRank66Tree021

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank66Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n751 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259) : False:=by
  exact _c.finish FermatRank60Midwindow.lab441 FermatRank60Midwindow.lab1259 h 1219767446077951 40 1828868590266715087006128270237998774004422597335593369204902312830337273490614516715957118811701822619648 914434295133365164804954897452423216838557666143475922156733333370024606369619726419093017405098017295363 [4799360047614633,5189885877913613,5676057509991474,6297915976238953,7121477324488058,8263872564407517,9954694199016664,12713599677403688,18019872070659990,32427155992951978,220328283243228986]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n747 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab441 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n748 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n751 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n753 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720) : False:=by
  exact _c.finish FermatRank60Midwindow.lab471 FermatRank60Midwindow.lab720 h 1219767446077951 40 893015867474002440699343595255819899230657843959203233104807755917026206051963594421846283194143342592 446507933737005146274317213010494782549379506696261609591544298698510400257132392624225640277174174163 [4549327601164513,4891705331113500,5312566724449481,5842391602866745,6529789548210042,7457334265237208,8777505858108214,10806529578750577,14324846015236052,21922806949495124,50486003851365995]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n754 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251) : False:=by
  exact _c.finish FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1251 h 1219767446077951 41 3406533208241155533131450918015090327718150983258324431637120084521057593618732908211568591765504 1703266604120598013576828020982723473027480572397015924040619212499534962880632401476484072868867 [3449098260241879,3614239052346517,3805803265672561,4030684220269521,4298401368705456,4622482532644402,5022821884406207,5529924420209992,6193068663795781,7097374822785745,8403632627026836,10456413716828010]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n752 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank60Midwindow.lab1263) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n753 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n754 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n746 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab67) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n747 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n752 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n742 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab16 FermatRank58Midwindow.lab74) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n743 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n746 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n757 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190) : False:=by
  exact _c.finish FermatRank60Midwindow.lab274 FermatRank60Midwindow.lab1190 h 1219767446077951 40 1703266604120577766565725459007545163859075491629162215818560042260528796809366454105784295882752 851633302060297879032970089672230871540671667731422209315982925588385935675767198134482590549561 [3786825075825555,4002828668531521,4258523013833370,4565954682125717,4942593983161729,5414774535721154,6024130576030871,6840598116457677,7991386969770120,9734704948806506,12686843659472092]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n758 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200) : False:=by
  exact _c.finish FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1200 h 1219767446077951 41 207918286635812715645230158570256978010141051224262965798164067658755956641768365979709997056 103959143317907974142001412553252153909561399920229972722475317279977256028274178897726111531 [2637056086856450,2715949915692664,2804144791085396,2903388536620820,3015896167683312,3144517169770555,3292980193557954,3466260460455121,3671148219937227,3917159496205889,4218056403310976,4594512778140422]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n756 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab204 FermatRank60Midwindow.lab1219) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n757 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n758 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n761 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244) : False:=by
  exact _c.finish FermatRank60Midwindow.lab459 FermatRank60Midwindow.lab1244 h 1219767446077951 40 446501120670584738038605534726073919434673485677635099903540603718344060910794559745106718459888140288 223250560335295272158833092358328393060829494543384989183559408816122359950310397583908047410073298687 [3075988019222806,3200886815825116,3343806190235740,3508949422369945,3701937209716348,3930460145725284,4205328171516612,4542230573109561,4964839180880360,5510625026802747,6242628797571792]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n762 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241) : False:=by
  exact _c.finish FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1241 h 1219767446077951 41 831673146543250862580920634281027912040564204897051863192656270635023826567073463918839988224 415836573271632316160323848887223782251073791559468129461511659080276765735802870998151587583 [2476343030744100,2541805735088826,2614464005413779,2695573226078351,2786698843038992,2889818389411070,3007466634727215,3142946734682172,3300645265121806,3486516095245606,3708849023602192,3979539955204817]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n760 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab270 FermatRank60Midwindow.lab1244) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n761 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n762 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n765 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997) : False:=by
  exact _c.finish FermatRank62Midwindow.lab458 FermatRank62Midwindow.lab997 h 1219767446077951 40 3406585187812814486310362225554732891962653518521130497378569625537972282607893350303063519264768 1703292593906430441325198963654888589668321336203894241823393104904010978982284460591212285301933 [2936943030585180,3046928502567312,3171967332522295,3315377004186272,3481527106176235,3676292327601579,3907761558256109,4187389588641220,4531951132222831,4967034913347437,5533708074644333]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n766 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788) : False:=by
  exact _c.finish FermatRank60Midwindow.lab302 FermatRank62Midwindow.lab1788 h 1219767446077951 41 12994892914738294727826884910641061125633815701516435362385254228672247290110522873731874816 6497446457369255963925860511459027298277837798094523114725575599368084778294531385855324797 [2452995159214621,2516604548071207,2587132697119412,2665773352883352,2754011641472249,2853718749126553,2967286087236732,3097819587293975,3249428104312211,3427663778001316,3640216753920426,3898053933619424]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n764 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab302 FermatRank60Midwindow.lab1267) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n765 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n766 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n769 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000) : False:=by
  exact _c.finish FermatRank62Midwindow.lab461 FermatRank62Midwindow.lab1000 h 1219767446077951 40 14288253879584039051189497524093118387690525503347251729676924094672419296831417510749540531106293481472 7144126939792125930200658351642919441292904557271660804466779262521697971148418560456540139396485998253 [2685645749531701,2771034002146838,2866985393091349,2975589259107677,3099524844571223,3242285307755687,3408512190983108,3604509597289375,3839061799313792,4124785978488697,4480478746971637]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n770 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791) : False:=by
  exact _c.finish FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1791 h 1219767446077951 41 54504531331858488530103214688241445243490415732133190906193921352336921497899726531385097468248064 27252265665929734496627080642702451730306203184721148935721325685765821327881707460295160184087677 [2279214453341505,2329804096169187,2385467423447523,2447007997307608,2515408526748367,2591883738353716,2677953145693183,2775543039519633,2887132369970153,3015966260889770,3166376800045619,3344279733726076]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n768 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab288 FermatRank62Midwindow.lab1797) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n769 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n770 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n772 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287) : False:=by
  exact _c.finish FermatRank62Midwindow.lab454 FermatRank62Midwindow.lab1287 h 828652498124287 41 26613946779787613174299704887146350718458230613446332010770075199515408457874166799242683744256 13306973389894052057129463214234328670982288343637510429997803026768154806028835536739467912877 [2222617649012576,2320193814159165,2432458638511336,2562998828046375,2716672303291289,2900226138566391,3123313776263300,3400248826403990,3753203131220781,4218457428529614,4859747088486201,5800290991188976]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n773 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1801) : False:=by
  exact _c.finish FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1801 h 828652498124287 42 101522600896392927561147538364383290044014185168097151268634798661501931953988459951030272 50761300448197557248750252992539960659136669121569838438893223407833466051838612871226493 [1949736320338045,2016268246281159,2091195201782048,2176213116583843,2273507708540379,2385945057995440,2517358672964326,2672995295448586,2860232256248987,3089781154786945,3377811512218538,3749934473484925,4249272138542545]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n771 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank62Midwindow.lab1804) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:323137607512171∈X
  · exact n772 _c _card _cover (admitChoice h (req 323137607512171 hp) (FermatRank56Midwindow.kill323137607512171 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n773 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n767 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1291) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:281474439839743∈X
  · exact n768 _c _card _cover (admitChoice h (req 281474439839743 hp) (FermatRank56Midwindow.kill281474439839743 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n771 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n763 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1295) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:207163124531071∈X
  · exact n764 _c _card _cover (admitChoice h (req 207163124531071 hp) (FermatRank56Midwindow.kill207163124531071 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n767 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n759 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank60Midwindow.lab1301) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:200613794127871∈X
  · exact n760 _c _card _cover (admitChoice h (req 200613794127871 hp) (FermatRank56Midwindow.kill200613794127871 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n763 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n755 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank58Midwindow.lab85) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:166840907614207∈X
  · exact n756 _c _card _cover (admitChoice h (req 166840907614207 hp) (FermatRank56Midwindow.kill166840907614207 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n759 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n741 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set721) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:103581759832063∈X
  · exact n742 _c _card _cover (admitChoice h (req 103581759832063 hp) (FermatRank56Midwindow.kill103581759832063 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n755 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n665 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank56Midwindow.set370 FermatRank56Midwindow.set725) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:70369817919487∈X
  · exact n666 _c _card _cover (admitChoice h (req 70369817919487 hp) (FermatRank56Midwindow.kill70369817919487 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n741 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n778 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank64Midwindow.lab358 FermatRank58Midwindow.lab53) : False:=by
  exact _c.finish FermatRank64Midwindow.lab358 FermatRank58Midwindow.lab53 h 1899534375366751 39 4568736581186646919677217778985785148814659917230373217884970437817457620907479127470439728964948548099072996141879877697536 2284368290593335050559250777533957875349513679258605414511822409962592490725313482531845607686286332050767770737034448907517 [7686352392203623,8356270238751032,9201602850561423,10301626559251994,11791860982388418,13924700827329747,17230042396586093,23041233116809059,35947457339754095,89305661183013164]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n779 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank64Midwindow.lab790) : False:=by
  exact _c.finish FermatRank58Midwindow.lab22 FermatRank64Midwindow.lab790 h 1899534375366751 40 3745580025009678333035019638955866426622745117549461957424427589873806684148575111937927552986328198406995968 1872790012504850204285977639757129271961899609001291036332972254441852820623085077244679559049312680003524867 [6786842894792794,7266207290844519,7849833545835658,8575887684012168,9503752651621356,10731151460839141,12431045326458226,14941301306615135,19022729156696872,26822331764346813,47671368475086179]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n777 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank58Midwindow.lab22 FermatRank58Midwindow.lab53) : False:=by
  have req:=forces _c.law _c.sub
  by_cases hp:1219767446077951∈X
  · exact n778 _c _card _cover (admitChoice h (req 1219767446077951 hp) (FermatRank56Midwindow.kill1219767446077951 _c.law _c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n779 _c _card _cover (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n783 {X:Finset ℕ} (_c:FermatErasedOrdinaryContext.Context 64 3400 397059458144 X) (_card:16≤X.card) (_cover:FermatNineWindowBoxes.covered (X∩FermatNineWindowBoxes.oldPool)) (h:Bounds X FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731) : False:=by
  exact _c.finish FermatRank60Midwindow.lab731 FermatRank60Midwindow.lab731 h 3000000000000001 38 313965977871297312640085075250529070007311523638701687654871002076406318473059719789444027926106166260419995315103734478576986968031232 156982988935649350229559860533951577451963145964493982939985057527381810111223429714589420847782611598949777469635657596717982341016171 [8596731174071382,9053202722752618,9590746547910406,10233066019760658,11014102600736588,11984232596927150,13221584589098021,14854202761462564,17107487488429531]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FermatRank66Midwindow
#print axioms FermatRank66Midwindow.n783
